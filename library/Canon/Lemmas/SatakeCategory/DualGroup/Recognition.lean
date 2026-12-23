/-
Recognition of a connected reductive group from a semisimple category with highest weights.
-/
import Canon.Lemmas.Comodule.Tannaka.FixedWeights
import Canon.Lemmas.RootDatum.DominantMonoid
import Canon.Lemmas.SatakeCategory.DualGroup.Connected
import Canon.Lemmas.SatakeCategory.DualGroup.FiniteType
import Canon.Lemmas.SatakeCategory.DualGroup.MaximalTorus
import Canon.Lemmas.SatakeCategory.DualGroup.Reductive
import Canon.Lemmas.SatakeCategory.DualGroup.RootData

/-!
# Recognition of the Tannakian group

Let every comodule of `H` be semisimple, the simple ones being `L μ` for `μ` dominant for given
forms, with weight `μ` and the others lower, `L 0` trivial and `L (μ + ν)` inside `L μ ⊗ L ν`.
Then `Spec H` is a connected reductive group of finite type and the given torus is a maximal
one (Zhu, proof of Theorem 5.3.14 and Lemma 5.3.17).

## Main results

* `SatakeCategory.finiteType_of_highestWeights`: finite type.
* `SatakeCategory.connectedSpace_of_highestWeights`: connectedness.
* `SatakeCategory.isReductive_and_minimal_isTorus_of_highestWeights`: the torus is closed and
  maximal and the group reductive.
-/

noncomputable section

open CategoryTheory HopfAlgebra Set

universe u v w

namespace SatakeCategory

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X] [Module.Free ℤ X] (φ : H →ₐc[k] AddMonoidAlgebra k X)
  {I : Type*} [Fintype I] {c : I → Module.Dual ℤ X} {L : X → FDComod k H}

/-- With finitely many generators of the dominant monoid the group is of finite type. -/
theorem finiteType_of_highestWeights [Module.Finite ℤ X]
    (hss : ∀ M : FDComod k H, FDComod.IsActSemisimple M)
    (hall : ∀ Z : FDComod k H, Simple Z → ∃ μ, (∀ i, 0 ≤ c i μ) ∧ Nonempty (Z ≅ L μ))
    (hzero : FDComod.coeffSpan (L 0) ≤ Submodule.span k {1})
    (hadd : ∀ μ ν, (∀ i, 0 ≤ c i μ) → (∀ i, 0 ≤ c i ν) →
      ∃ f : L (μ + ν) ⟶ FDComod.tensorObj (L μ) (L ν),
        Function.Injective (FDComod.Hom.toLinearMap f)) :
    Algebra.FiniteType k H := by
  have : AddMonoid.FG (RootDatum.dominantMonoid c) :=
    (AddMonoid.fg_iff_addSubmonoid_fg _).2 (RootDatum.fg_dominantMonoid c)
  refine finiteType_of_fg_weights (ι := RootDatum.dominantMonoid c) (fun μ => L μ) (fun Z hZ => ?_)
    hss hzero fun μ ν => hadd μ ν μ.2 ν.2
  obtain ⟨μ, hμ, h⟩ := hall Z hZ
  exact ⟨⟨μ, hμ⟩, h⟩

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]

omit [Fintype I] in
/-- A torus whose weight zero detects the trivial representation gives a connected group. -/
theorem connectedSpace_of_highestWeights
    (hss : ∀ M : FDComod k H, FDComod.IsActSemisimple M)
    (hall : ∀ Z : FDComod k H, Simple Z → ∃ μ, (∀ i, 0 ≤ c i μ) ∧ Nonempty (Z ≅ L μ))
    (hzero : FDComod.coeffSpan (L 0) ≤ Submodule.span k {1})
    (htop : ∀ μ, (∀ i, 0 ≤ c i μ) → FDComod.weightSpace φ (L μ) μ ≠ ⊥) :
    ConnectedSpace (PrimeSpectrum H) := by
  have : UniqueSums X :=
    (Module.Free.chooseBasis ℤ X).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  refine connectedSpace_of_torus φ
    (forall_act_eq_of_weightSpace_zero_eq_top φ hss fun Z hZ h0 ψ z => ?_)
  obtain ⟨μ, hμ, ⟨e⟩⟩ := hall Z hZ
  have hμ0 : μ = 0 := by
    by_contra hne
    refine FDComod.weightSpace_ne_bot_of_iso φ e.symm (htop μ hμ) ?_
    refine disjoint_self.1 ((FDComod.iSupIndep_weightSpace φ Z μ).mono le_rfl ?_)
    exact le_trans (h0 ▸ le_top) (le_iSup₂_of_le (f := fun χ (_ : χ ≠ μ) =>
      FDComod.weightSpace φ Z χ) 0 (Ne.symm hne) le_rfl)
  subst hμ0
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 (fun ξ => ?_) |> sub_eq_zero.1
  rw [map_sub, sub_eq_zero, map_smul, FDComod.apply_act]
  have hinj : Function.Injective (FDComod.Hom.toLinearMap e.hom) := fun a b hab => by
    have h := congrArg (FDComod.Hom.toLinearMap e.inv) hab
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← FDComod.toLinearMap_comp,
      e.hom_inv_id, FDComod.toLinearMap_id, LinearMap.id_apply, LinearMap.id_apply] at h
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1
    (hzero (coeffSpan_le_of_injective e.hom hinj (FDComod.coeffMap_mem_coeffSpan Z ξ z)))
  have h1 := congrArg (Coalgebra.counit (R := k)) hd
  rw [map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one, FDComod.counit_coeffMap] at h1
  rw [← hd, map_smul, h1, smul_eq_mul, smul_eq_mul, mul_comm]

/-- The group is reductive and the torus is a maximal torus. -/
theorem isReductive_and_minimal_isTorus_of_highestWeights {α : I → X}
    (hα : LinearIndependent ℤ α) (hc : LinearIndependent ℤ c)
    (hss : ∀ M : FDComod k H, FDComod.IsActSemisimple M)
    (hsimple : ∀ μ, (∀ i, 0 ≤ c i μ) → Simple (L μ))
    (hall : ∀ Z : FDComod k H, Simple Z → ∃ μ, (∀ i, 0 ≤ c i μ) ∧ Nonempty (Z ≅ L μ))
    (htop : ∀ μ, (∀ i, 0 ≤ c i μ) → FDComod.weightSpace φ (L μ) μ ≠ ⊥)
    (hle : ∀ μ, (∀ i, 0 ≤ c i μ) → ∀ χ, FDComod.weightSpace φ (L μ) χ ≠ ⊥ →
      μ - χ ∈ AddSubmonoid.closure (range α)) :
    IsReductive k H ∧ Function.Surjective φ ∧
      Minimal (IsOppositeBorelPair.IsTorus k)
        (RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X)) := by
  have : UniqueSums X :=
    (Module.Free.chooseBasis ℤ X).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  have : IsReduced H := isReduced_of_charZero (k := k)
  have hsurj : Function.Surjective φ := surjective_of_weights φ <| top_le_iff.1 <|
    (closure_dominant_eq_top hc).ge.trans
      ((AddSubgroup.closure_mono fun μ hμ => ⟨L μ, htop μ hμ⟩))
  refine ⟨isReductive_of_isActSemisimple hss, hsurj,
    minimal_isTorus_ker φ hsurj fun f hf h0 => ?_⟩
  let D := {μ : X // ∀ i, 0 ≤ c i μ}
  let W : D → FDComod k H := fun μ => L μ
  have : ∀ μ : D, Simple (W μ) := fun μ => hsimple μ μ.2
  let r : X → X → Prop := fun x y => y - x ∈ AddSubmonoid.closure (range α)
  have : IsPartialOrder X r :=
    { refl := fun x => by simp [r]
      trans := fun x y z h h' => by
        simpa only [r, sub_add_sub_cancel] using add_mem h' h
      antisymm := fun x y h h' => eq_of_sub_eq_zero
        (eq_zero_of_mem_closure_of_neg_mem hα h' (by rw [neg_sub]; exact h)) }
  refine eq_zero_of_mem_classFunctions W φ (fun i j ⟨e⟩ => Subtype.ext ?_) (fun Z hZ => ?_) hss
    (linearIndependent_map_character φ W (fun μ => (μ : X)) Subtype.val_injective r
      (fun μ => htop μ μ.2) (fun μ χ h => hle μ μ.2 χ h)) hf h0
  · exact antisymm_of r (hle j j.2 i (FDComod.weightSpace_ne_bot_of_iso φ e (htop i i.2)))
      (hle i i.2 j (FDComod.weightSpace_ne_bot_of_iso φ e.symm (htop j j.2)))
  · obtain ⟨μ, hμ, h⟩ := hall Z hZ
    exact ⟨⟨μ, hμ⟩, h⟩

end SatakeCategory
