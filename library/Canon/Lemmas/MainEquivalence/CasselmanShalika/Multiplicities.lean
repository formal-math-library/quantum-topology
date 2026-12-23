import Canon.Lemmas.LanglandsSatake.Semisimple.Dominance
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Doubling
import Canon.Lemmas.SatakeCategory.DualGroup.HighestWeightObjects

/-!
# Doubling for the representations of a reductive group

For a connected reductive group in characteristic zero let `V κ` be the irreducible representations.
The product of `V κ` with the dual of `V μ` contains the trivial one for `κ = μ` only, and each
`V η` with `η` a sum of positive roots is in the product of some `V κ` with its dual.  So doubling
applies to complexes that depend additively on a representation.

## Main results

* `SatakeTheory.MainEquivalence.exists_simple_hom_tensor_dual`: the products with the duals.
* `SatakeTheory.MainEquivalence.eq_empty_of_isFilteredBy_tensor`: doubling.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra Limits MonoidalCategory
open scoped Pointwise

namespace SatakeTheory.MainEquivalence

/-- A family of sets on the objects of a category that takes direct sums to unions is on a
semisimple object the union over the simple objects with a map to it. -/
theorem eq_biUnion_of_isSemisimpleObject {C : Type*} [Category* C] [Preadditive C] [HasKernels C]
    {A : Type*} {T : C → Set A} (hT : ∀ {M N : C}, (M ≅ N) → T M = T N)
    (hT' : ∀ {n : ℕ} {N : Fin n → C} {b : Bicone N}, b.IsBilimit → T b.pt = ⋃ i, T (N i))
    {ι : Type*} {V : ι → C} (hV : ∀ κ, Simple (V κ))
    (hV' : ∀ S : C, Simple S → ∃ κ, Nonempty (S ≅ V κ)) {M : C}
    (hM : TensorCat.IsSemisimpleObject M) :
    T M = ⋃ κ ∈ {κ | ∃ f : V κ ⟶ M, f ≠ 0}, T (V κ) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hM
  rw [hT e, hT' hb]
  refine subset_antisymm (Set.iUnion_subset fun i => ?_) (Set.iUnion₂_subset fun κ hκ => ?_)
  · obtain ⟨κ, ⟨j⟩⟩ := hV' (S i) (hS i)
    rw [hT j]
    refine Set.subset_biUnion_of_mem (u := fun κ => T (V κ)) ⟨j.inv ≫ b.ι i ≫ e.inv, fun h => ?_⟩
    have := hS i
    refine id_nonzero (S i) ?_
    have := congrArg (fun f => j.hom ≫ f ≫ e.hom ≫ b.π i) h
    simpa using this
  · obtain ⟨f, hf⟩ := hκ
    obtain ⟨i, hi⟩ : ∃ i, f ≫ e.hom ≫ b.π i ≠ 0 := by
      by_contra! h
      refine hf ?_
      rw [← cancel_mono e.hom, zero_comp, ← Category.comp_id (f ≫ e.hom),
        ← IsBilimit.total hb, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Category.assoc, Category.assoc f, h i, zero_comp]
    have := hV κ
    have := hS i
    have := isIso_of_hom_simple hi
    rw [hT (asIso (f ≫ e.hom ≫ b.π i))]
    exact Set.subset_iUnion_of_subset i subset_rfl

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X}

include hH

/-- **Dominance.**  If the highest weight of a representation of a connected reductive group is a
sum of positive roots, its product with some irreducible `W` contains `W`. -/
theorem exists_simple_hom_tensorObj {V : FDComod k H} {v : X} (hV : P.IsHighestWeight V v)
    (hv : v ∈ AddSubmonoid.closure P.positiveRoots) :
    ∃ (W : FDComod k H) (_ : Simple W) (g : W ⟶ FDComod.tensorObj W V), g ≠ 0 := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  have := Fintype.ofFinite ι
  obtain ⟨b, T, hb, hpos, hT⟩ := F.exists_triangularFrame_borelLie
  have h (μ : X) : ∃ L : FDComod k H, (∀ i : b.support, 0 ≤ R.coroot' i μ) →
      Simple L ∧ P.IsHighestWeight L μ := by
    by_cases hμ : ∀ i : b.support, 0 ≤ R.coroot' i μ
    · obtain ⟨L, hL⟩ := BorelTorus.exists_simple_isHighestWeight F
        ((BorelTorus.isDominantWeight_iff hb hpos).2 fun i hi => hμ ⟨i, hi⟩)
      exact ⟨L, fun _ => hL⟩
    · exact ⟨V, fun h => (hμ h).elim⟩
  choose L hL using h
  have hmem : v ∈ AddSubmonoid.closure (R.root '' b.support) := by
    refine (AddSubmonoid.closure_le.2 ?_) hv
    rw [hpos]
    rintro _ ⟨i, hi, rfl⟩
    exact b.root_mem_closure_of_isPos hi
  have htop {V : FDComod k H} {μ : X} (h : P.IsHighestWeight V μ) :
      FDComod.weightSpace P.torus V μ ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := (BorelTorus.isHighestWeight_iff hT).1 h
    exact (Submodule.ne_bot_iff _).2 ⟨x, hx.mem, hx0⟩
  obtain ⟨a, ha, g, hg⟩ := LanglandsSatake.exists_ne_zero_hom_tensorObj T (L := L)
    (fun μ hμ => (hL μ hμ).1) (fun μ hμ => htop (hL μ hμ).2) (fun μ hμ χ hχ => by
      have := (hL μ hμ).1
      obtain ⟨x, hx, hx0⟩ := (BorelTorus.isHighestWeight_iff hT).1 (hL μ hμ).2
      exact (TriangularFrame.simple_iff_isSimple (F := T).1 this).sub_mem_closure hx hx0 hχ)
    hmem (htop hV)
  exact ⟨L a, (hL a ha).1, g, hg⟩

/-- An irreducible representation whose highest weight is a sum of positive roots is in the product
of some irreducible `W` with its dual. -/
theorem exists_simple_hom_tensor_dual {V : FDComod k H} [Simple V] {v : X}
    (hV : P.IsHighestWeight V v) (hv : v ∈ AddSubmonoid.closure P.positiveRoots) :
    ∃ (W : FDComod k H) (_ : Simple W), ∀ (D : FDComod k H) [ExactPairing W D],
      ∃ g : V ⟶ W ⊗ D, g ≠ 0 := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨W, hW, g, hg⟩ := exists_simple_hom_tensorObj hH hV hv
  refine ⟨W, hW, fun D _ => ?_⟩
  have := mono_of_nonzero_from_simple hg
  obtain ⟨r, hr⟩ := SatakeCategory.exists_retraction_of_isActSemisimple
    (hH.isActSemisimple _) g
  have hr : r ≠ 0 := fun h => id_nonzero W (by rw [← hr, h, comp_zero])
  refine ⟨tensorRightHomEquiv V W D W ((β_ V W).hom ≫ r), fun h => hr ?_⟩
  have h₀ : tensorRightHomEquiv V W D W 0 = 0 := by simp [tensorRightHomEquiv]
  rw [← cancel_epi (β_ V W).hom, comp_zero]
  exact (tensorRightHomEquiv V W D W).injective (h.trans h₀.symm)

/-- **Doubling for the representations of a reductive group.**  Let `V κ` be the irreducible
representations, `D κ` their duals, and let `T` take direct sums of representations to unions of
sets of degrees.  If the degrees of `V κ ⊗ D μ` are built from two triangular families `s ν κ` and
`t ν μ` with `{0}` on the diagonal, and those of `V η` are positive for `η ≠ 0` and none unless `η`
is a sum of positive roots, then both families vanish off the diagonal. -/
theorem eq_empty_of_isFilteredBy_tensor {T : FDComod k H → Set ℤ}
    (hT : ∀ {M N : FDComod k H}, (M ≅ N) → T M = T N)
    (hT' : ∀ {n : ℕ} {N : Fin n → FDComod k H} {b : Bicone N}, b.IsBilimit →
      T b.pt = ⋃ i, T (N i))
    {V D : Subtype P.IsDominantWeight → FDComod k H}
    (hV : ∀ κ, Simple (V κ) ∧ P.IsHighestWeight (V κ) κ)
    (hD : ∀ κ, Nonempty (ExactPairing (V κ) (D κ)))
    (hcone : ∀ κ, (T (V κ)).Nonempty → ↑κ ∈ AddSubmonoid.closure P.positiveRoots)
    (hpos : ∀ κ, ∀ n ∈ T (V κ), (κ : X) ≠ 0 → 1 ≤ n)
    {s t : Subtype P.IsDominantWeight → Subtype P.IsDominantWeight → Set ℤ}
    {d : Subtype P.IsDominantWeight → ℕ} (hs : ∀ ν κ, (s ν κ).Nonempty → ν = κ ∨ d ν < d κ)
    (ht : ∀ ν κ, (t ν κ).Nonempty → ν = κ ∨ d ν < d κ) (hs₀ : ∀ κ, s κ κ = {0})
    (ht₀ : ∀ κ, t κ κ = {0}) (h : ∀ κ μ, IsFilteredBy (T (V κ ⊗ D μ)) fun ν => s ν κ + t ν μ)
    {ν κ : Subtype P.IsDominantWeight} (hνκ : ν ≠ κ) : s ν κ = ∅ ∧ t ν κ = ∅ := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  obtain ⟨hss, hall, hiso, -, -⟩ := BorelTorus.representations_of_rootDecomposition F hH
  have hV' (S : FDComod k H) (hS : Simple S) : ∃ κ, Nonempty (S ≅ V κ) := by
    obtain ⟨-, ⟨μ, hμ, -⟩, hdom⟩ := hall S hS
    exact ⟨⟨μ, hdom μ hμ⟩, (hiso _ _ hS (hV _).1 _ _ hμ (hV _).2).2 rfl⟩
  have hV₀ (κ) := (hV κ).1
  have hiso' {κ μ} (e : V κ ≅ V μ) : κ = μ :=
    Subtype.ext ((hiso _ _ (hV κ).1 (hV μ).1 _ _ (hV κ).2 (hV μ).2).1 ⟨e⟩)
  let o : Subtype P.IsDominantWeight := ⟨0, fun l _ => (map_zero l).ge⟩
  have hone : Nonempty (V o ≅ 𝟙_ (FDComod k H)) := by
    have h₁ := FDComod.simple_of_finrank_eq_one _ (FDComod.finrank_tensorUnit (k := k) (A := H))
    obtain ⟨-, ⟨μ, ⟨L, hL, hμ⟩, -⟩, -⟩ := hall _ h₁
    obtain ⟨c, hc, hc₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.one_le_finrank_iff.1 hL.1.ge)
    obtain rfl : μ = 0 := by
      by_contra h₀
      exact hc₀ (Submodule.disjoint_def.1 ((FDComod.iSupIndep_weightSpace P.torus
        (FDComod.unitObj k H)).pairwiseDisjoint h₀) c (hμ hc)
          (SatakeCategory.mem_weightSpace_unitObj_zero P.torus c))
    exact (hiso _ _ (hV o).1 h₁ _ _ (hV o).2 ⟨L, hL, hμ⟩).2 rfl
  obtain ⟨e₀⟩ := hone
  refine eq_empty_of_isFilteredBy (o := o) (e := fun κ => T (V κ))
    (m := fun κ μ => {η | ∃ f : V η ⟶ V κ ⊗ D μ, f ≠ 0}) hs ht hs₀ ht₀ ?_ ?_ (fun κ μ => ?_)
    (fun η hη n hn => hpos η n hn fun h => hη (Subtype.ext h)) hνκ
  · rintro κ μ ⟨f, hf⟩
    obtain ⟨p⟩ := hD μ
    let g : V μ ⟶ V κ :=
      (λ_ _).inv ≫ (tensorRightHomEquiv (𝟙_ _) (V μ) (D μ) (V κ)).symm (e₀.inv ≫ f)
    have hg : g ≠ 0 := fun h => hf (by
      rw [← comp_zero (f := (λ_ (V μ)).inv), cancel_epi, Equiv.symm_apply_eq] at h
      rw [← cancel_epi e₀.inv, h, comp_zero]
      simp [tensorRightHomEquiv])
    have := hV₀ κ
    have := hV₀ μ
    have := isIso_of_hom_simple hg
    exact (hiso' (asIso g)).symm
  · intro η hη
    have := hV₀ η
    obtain ⟨W, hW, h⟩ := exists_simple_hom_tensor_dual hH (hV η).2 (hcone η hη)
    obtain ⟨κ, ⟨e⟩⟩ := hV' W hW
    obtain ⟨p⟩ := hD κ
    let : ExactPairing W (D κ) := exactPairingCongrLeft e
    obtain ⟨g, hg⟩ := h (D κ)
    refine ⟨κ, g ≫ e.hom ▷ D κ, fun h => hg ?_⟩
    rw [← cancel_mono (e.hom ▷ D κ), h, zero_comp]
  · rw [← eq_biUnion_of_isSemisimpleObject hT hT' hV₀ hV' (hss.isSemisimpleObject _)]
    exact h κ μ

end SatakeTheory.MainEquivalence

end
