/-
Chevalley's restriction theorem for the class functions of a reductive group.
-/
import Canon.Lemmas.ClassicalLanglands.Representation.WeightFunctions
import Canon.Lemmas.SatakeCategory.DualGroup.Characters
import Canon.Lemmas.StatementNotions.GenusOne.SquarefreeDiscriminant
import Canon.Lemmas.StatementNotions.GenusOne.TorusPoints

/-!
# Chevalley's restriction theorem

The class functions of a reductive group restrict to the functions on the torus that the Weyl group
fixes.

## Main result

* `StatementNotions.GenusOne.map_classFunctions`
-/

noncomputable section

open HopfAlgebra SatakeCategory RootPairing WithConv
open RootPairing.Base.WeightRep (height)

universe u

namespace StatementNotions.GenusOne

section Invariants

variable {k X : Type*} [Field k] [AddCommGroup X] {f : AddMonoidAlgebra k X}

/-- Functions that an automorphism fixes. -/
private theorem domCongr_eq_iff {w : X ≃ₗ[ℤ] X} :
    AddMonoidAlgebra.domCongr k k w.toAddEquiv f = f ↔ ∀ x, f.coeff (w x) = f.coeff x := by
  refine ⟨fun h x => ?_, fun h => AddMonoidAlgebra.ext (Finsupp.ext fun x => ?_)⟩
  · conv_lhs => rw [← h, AddMonoidAlgebra.coeff_domCongr]
    simp
  · rw [AddMonoidAlgebra.coeff_domCongr, ← h]
    simp

/-- Functions that generators of a group fix. -/
private theorem mem_torusInvariants_closure {S : Set (X ≃ₗ[ℤ] X)} :
    f ∈ torusInvariants k (Subgroup.closure S) ↔ ∀ s ∈ S, ∀ x, f.coeff (s x) = f.coeff x := by
  refine ⟨fun h s hs => domCongr_eq_iff.1 (h s (Subgroup.subset_closure hs)),
    fun h w hw => domCongr_eq_iff.2 ?_⟩
  induction hw using Subgroup.closure_induction with
  | mem w hw => exact h w hw
  | one => exact fun _ => rfl
  | mul v w _ _ hv hw => exact fun x => (hv (w x)).trans (hw x)
  | inv w _ hw => exact fun x => (hw _).symm.trans (congrArg _ (w.apply_symm_apply x))

end Invariants

/-- Characters are class functions. -/
private theorem character_mem_classFunctions {k H : Type*} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [IsReduced H] (M : FDComod k H) :
    character M ∈ classFunctions k H := by
  refine mem_classFunctions.2 fun g => sub_eq_zero.1
    (OpenOrbit.eq_zero_of_forall_point (k := k) _ fun h => ?_)
  have hconj (f : H) : h (pointConjugation g f) =
      (toConv g * toConv h * (toConv g)⁻¹).ofConv.toLinearMap f := by
    rw [pointConjugation, AlgHom.comp_apply, apply_leftShift]
    exact apply_rightShift (pointInv g) (toConv g * toConv h).ofConv f
  rw [map_sub, sub_eq_zero, hconj, ← AlgHom.toLinearMap_apply h, apply_character, apply_character,
    act_toLinearMap_mul, LinearMap.trace_comp_comm', ← act_toLinearMap_mul, ← mul_assoc,
    inv_mul_cancel, one_mul]

section Height

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Fintype ι] {P : RootDatum ι X Y}
  {b : P.Base}

/-- The heights of dominant weights are not negative. -/
private theorem height_nonneg {x : X} (hx : ∀ i ∈ b.support, 0 ≤ P.coroot' i x) :
    0 ≤ height b x := by
  have h1 (i : ι) (hi : b.flip.IsPos i) : 0 ≤ P.coroot' i x := by
    refine hi.induction_on_add (p := fun i => 0 ≤ P.coroot' i x) hx fun i j k hk hi hj => ?_
    have h2 : P.coroot' k x = P.coroot' i x + P.coroot' j x :=
      (congrArg (P.toLinearMap x) hk).trans (map_add _ _ _)
    exact h2 ▸ add_nonneg hi (hx j hj)
  rw [height, Base.twoRho, map_sum]
  exact Finset.sum_nonneg fun i hi => h1 i (by simpa using hi)

/-- The greatest weights of an invariant function are dominant. -/
private theorem dominant_of_forall_le [P.IsReduced] {k : Type*} [Field k] {f : AddMonoidAlgebra k X}
    (hf : ∀ i x, f.coeff (P.reflection i x) = f.coeff x) {x : X} (hx : f.coeff x ≠ 0)
    (h : ∀ y, f.coeff y ≠ 0 → height b y ≤ height b x) {i : ι} (hi : i ∈ b.support) :
    0 ≤ P.coroot' i x := by
  have h1 := h (P.reflection i x) (by rwa [hf])
  rw [height, height, P.reflection_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, b.toLinearMap_root_twoRho_flip hi, smul_eq_mul] at h1
  linarith

/-- A class function with a given greatest weight. -/
private theorem exists_mem_classFunctions [P.IsReduced] {k H : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}
    (T : TriangularFrame φ b) {x : X} (hx : ∀ i ∈ b.support, 0 ≤ P.coroot' i x) :
    ∃ c ∈ classFunctions k H, (φ c).coeff x = 1 ∧
      ∀ y ≠ x, height b x ≤ height b y → (φ c).coeff y = 0 := by
  obtain ⟨M, hM, v, hv, hv0⟩ := TriangularFrame.exists_simple_of_dominant (F := T) hx
  have hS := (TriangularFrame.simple_iff_isSimple (F := T)).1 hM
  have : IsReduced H := isReduced_of_charZero (k := k)
  have h0 : (Module.finrank k (FDComod.weightSpace φ M x) : k) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Submodule.finrank_eq_zero]
    exact fun h => hv0 ((Submodule.mem_bot k).1 (h ▸ hv.mem))
  refine ⟨(Module.finrank k (FDComod.weightSpace φ M x) : k)⁻¹ • character M,
    Subalgebra.smul_mem _ (character_mem_classFunctions M) _, ?_, fun y hy h => ?_⟩
  · rw [map_smul, AddMonoidAlgebra.coeff_smul_apply, coeff_map_character, smul_eq_mul,
      inv_mul_cancel₀ h0]
  · have h' : FDComod.weightSpace φ M y = ⊥ :=
      by_contra fun h' => (hS.height_lt hv hv0 h' hy).not_ge h
    rw [map_smul, AddMonoidAlgebra.coeff_smul_apply, coeff_map_character, h', finrank_bot,
      Nat.cast_zero, smul_zero]

end Height

/-- **Chevalley's restriction theorem**: the restrictions of the class functions to the torus are
the functions that the Weyl group fixes. -/
theorem map_classFunctions {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {ι X Y : Type u}
    [AddCommGroup X] [Module.Free ℤ X] [AddCommGroup Y] [Finite ι] (D : CellDatum k H ι X Y)
    [D.P.IsReduced] (F : RootDecomposition D.torus D.P) (b : D.P.Base) {W : Subgroup (X ≃ₗ[ℤ] X)}
    (hW : W = Subgroup.closure (Set.range D.P.reflection)) :
    (classFunctions k H).map (D.torus : H →ₐ[k] AddMonoidAlgebra k X) = torusInvariants k W := by
  classical
  subst hW
  have := Fintype.ofFinite ι
  obtain ⟨T, -, -⟩ := F.exists_triangularFrame b (fun i => F.rootVec i)
    (fun i l => F.lie_torus l i) fun i => F.rootVec_ne_zero i
  have h1 : (classFunctions k H).map (D.torus : H →ₐ[k] AddMonoidAlgebra k X) ≤
      torusInvariants k (Subgroup.closure (Set.range D.P.reflection)) := by
    rintro _ ⟨c, hc, rfl⟩
    refine mem_torusInvariants_closure.2 ?_
    rintro _ ⟨i, rfl⟩
    have h2 (t : Multiplicative X →* AddMonoidAlgebra k X) :
        (D.tor t).toAlgHom c = AddMonoidAlgebra.lift k _ X t (D.torus c) := by
      rw [CellDatum.tor, HopfAlgebra.torusPoint, Points.toAlgHom_ofAlgHom]
      rfl
    have h3 := toAlgHom_conj hc (D.w i) (D.tor (AddMonoidAlgebra.of k X))
    rw [D.w_tor, mul_inv_cancel_right, h2, h2] at h3
    have h4 (g : AddMonoidAlgebra k X) : AddMonoidAlgebra.domCongr k k
        (D.P.reflection i).toAddEquiv (AddMonoidAlgebra.lift k _ X (AddMonoidAlgebra.of k X) g) =
          AddMonoidAlgebra.lift k _ X (D.reflect i (AddMonoidAlgebra.of k X)) g := by
      induction g using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add g h hg hh => rw [map_add, map_add, map_add, hg, hh]
      | single x a => simp [CellDatum.reflect]
    have h5 (g : AddMonoidAlgebra k X) :
        AddMonoidAlgebra.lift k _ X (AddMonoidAlgebra.of k X) g = g := by
      induction g using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add g h hg hh => rw [map_add, hg, hh]
      | single x a => simp
    have h6 := (h4 (D.torus c)).trans h3
    rw [h5] at h6
    exact domCongr_eq_iff.1 h6
  refine le_antisymm h1 fun f hf => ?_
  have h2 (n : ℕ) : ∀ f ∈ torusInvariants k (Subgroup.closure (Set.range D.P.reflection)),
      (∀ x, f.coeff x ≠ 0 → height b x < n) →
        f ∈ (classFunctions k H).map (D.torus : H →ₐ[k] AddMonoidAlgebra k X) := by
    induction n with
    | zero =>
      intro f hf h
      have hf := fun i => mem_torusInvariants_closure.1 hf _ ⟨i, rfl⟩
      obtain rfl | h0 := eq_or_ne f 0
      · exact zero_mem _
      obtain ⟨x, hx, hmax⟩ := f.coeff.support.exists_max_image (height b) (by simpa using h0)
      simp only [Finsupp.mem_support_iff] at hx hmax
      exact ((h x hx).not_ge (height_nonneg fun i => dominant_of_forall_le hf hx hmax)).elim
    | succ n ih =>
      intro f hf h
      have hf' := fun i => mem_torusInvariants_closure.1 hf _ ⟨i, rfl⟩
      have h3 (x : X) : f.coeff x ≠ 0 ∧ height b x = n → ∃ c ∈ classFunctions k H,
          (D.torus c).coeff x = 1 ∧ ∀ y ≠ x, height b x ≤ height b y → (D.torus c).coeff y = 0 :=
        fun ⟨hx, hn⟩ => exists_mem_classFunctions T fun i => dominant_of_forall_le hf' hx
          fun y hy => by have := h y hy; rw [hn]; omega
      choose! c hc hcx hcy using h3
      let S := f.coeff.support.filter (height b · = n)
      let g := ∑ x ∈ S, f.coeff x • c x
      have hS (x : X) (hx : x ∈ S) : f.coeff x ≠ 0 ∧ height b x = n := by simpa [S] using hx
      have hg : g ∈ classFunctions k H :=
        sum_mem fun x hx => Subalgebra.smul_mem _ (hc x (hS x hx)) _
      have h4 := ih (f - D.torus g) (sub_mem hf (h1 ⟨g, hg, rfl⟩)) fun y hy => ?_
      · rw [← sub_add_cancel f (D.torus g)]
        exact add_mem h4 ⟨g, hg, rfl⟩
      · contrapose! hy
        have h5 : f.coeff y ≠ 0 → y ∈ S := fun h' => by
          have := h y h'
          simp only [S, Finset.mem_filter, Finsupp.mem_support_iff]
          exact ⟨h', by omega⟩
        rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero, map_sum,
          AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        simp only [map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single y (fun x hx hxy => by
          rw [hcy x (hS x hx) y hxy.symm ((hS x hx).2.trans_le hy), mul_zero]) fun hy' => by
            rw [not_not.1 (mt h5 hy'), zero_mul]]
        by_cases hy' : f.coeff y = 0
        · rw [hy', zero_mul]
        · rw [hcx y (hS y (h5 hy')), mul_one]
  obtain ⟨n, hn⟩ := (f.coeff.support.image (height b)).exists_le
  refine h2 (n + 1).toNat f hf fun x hx => ?_
  have := hn _ (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hx))
  omega

end StatementNotions.GenusOne
