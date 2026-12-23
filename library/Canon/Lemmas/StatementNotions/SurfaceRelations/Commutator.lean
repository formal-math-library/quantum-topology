/-
The equations of one commutator, bounded by the pairs which commute with both of its matrices.
-/
import Canon.Lemmas.StatementNotions.SurfaceRelations.Basic
import Mathlib.Algebra.Lie.Killing
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# The equations of one commutator

For two invertible matrices `X`, `Y` which preserve a Killing Lie algebra `L` of matrices, the
pairs `(p, q)` with `Y⁻¹ p Y - p = X⁻¹ q X - q` satisfy at least `dim L - dim Z` independent
conditions, where `Z` is the part of `L` which commutes with `X` and `Y`: the Killing form of `L`
identifies `Z` with the orthogonal of the differences.

## Main results

* `StatementNotions.SurfaceRelations.finrank_add_finrank_le`: the bound.
-/

open Module

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace StatementNotions.SurfaceRelations

variable {N : ℕ} {K : Type*} [Field K]

/-- Conjugation by an invertible matrix is an automorphism of every Lie algebra of matrices which it
preserves. -/
theorem exists_conjugation {L : LieSubalgebra K (Matrix (Fin N) (Fin N) K)} (X : GL (Fin N) K)
    (hX : ∀ y ∈ L, (X⁻¹).val * y * X.val ∈ L) :
    ∃ e : L ≃ₗ⁅K⁆ L, ∀ y : L, (e y : Matrix (Fin N) (Fin N) K) = (X⁻¹).val * y * X.val := by
  let f : L →ₗ⁅K⁆ L :=
    { toFun := fun y => ⟨(X⁻¹).val * y * X.val, hX y y.2⟩
      map_add' := fun y z => Subtype.ext (by simp [mul_add, add_mul])
      map_smul' := fun c y => Subtype.ext (by simp)
      map_lie' := fun {y z} => Subtype.ext (by
        have key : ∀ a b : Matrix (Fin N) (Fin N) K, (X⁻¹).val * (a * b) * X.val =
            ((X⁻¹).val * a * X.val) * ((X⁻¹).val * b * X.val) := fun a b => by
          simp only [mul_assoc, Units.mul_inv_cancel_left]
        show (X⁻¹).val * (y.1 * z.1 - z.1 * y.1) * X.val = _
        rw [mul_sub, sub_mul, key, key]
        rfl) }
  have hf : Function.Injective f := fun y z h => by
    have h2 : (X⁻¹).val * y * X.val = (X⁻¹).val * z * X.val := congrArg Subtype.val h
    exact Subtype.ext ((Units.mul_right_inj (X⁻¹)).1 ((Units.mul_left_inj X).1 h2))
  exact ⟨LieEquiv.ofBijective f
    ⟨hf, (LinearMap.injective_iff_surjective (f := (f : L →ₗ[K] L))).1 hf⟩, fun y => rfl⟩

/-- An element of a Killing Lie algebra is fixed by an automorphism if it is orthogonal to all
differences `e x - x`. -/
theorem eq_of_forall_killingForm_eq_zero {𝔩 : Type*} [LieRing 𝔩] [LieAlgebra K 𝔩]
    [FiniteDimensional K 𝔩] [LieAlgebra.IsKilling K 𝔩] (e : 𝔩 ≃ₗ⁅K⁆ 𝔩) {w : 𝔩}
    (h : ∀ x, killingForm K 𝔩 (e x - x) w = 0) : e w = w := by
  refine sub_eq_zero.1 ((LieAlgebra.IsKilling.killingForm_nondegenerate K 𝔩).1 _ fun y => ?_)
  obtain ⟨x, rfl⟩ : ∃ x, e x = y := e.surjective y
  have h1 := h x
  rw [LieModule.traceForm_comm, map_sub] at h1
  rw [map_sub, LinearMap.sub_apply, LieAlgebra.killingForm_of_equiv_apply]
  exact neg_eq_zero.1 ((neg_sub _ _).trans h1)

/-- The solutions in `𝔤` of the equation of one commutator have at most the dimension
`2 dim 𝔤 - dim L + dim Z`, where `Z` is the part of `L` which commutes with both matrices. -/
theorem finrank_add_finrank_le
    {𝔤 : Submodule K (Matrix (Fin N) (Fin N) K)} {L : LieSubalgebra K (Matrix (Fin N) (Fin N) K)}
    [LieAlgebra.IsKilling K L] (h : L.toSubmodule ≤ 𝔤) (X Y : GL (Fin N) K)
    (hX : ∀ y ∈ L, (X⁻¹).val * y * X.val ∈ L) (hY : ∀ y ∈ L, (Y⁻¹).val * y * Y.val ∈ L)
    (S : Submodule K (Matrix (Fin N) (Fin N) K × Matrix (Fin N) (Fin N) K))
    (hS : ∀ p ∈ S, p.1 ∈ 𝔤 ∧ p.2 ∈ 𝔤 ∧
      (Y⁻¹).val * p.1 * Y.val - p.1 = (X⁻¹).val * p.2 * X.val - p.2) :
    finrank K S + finrank K L ≤ 2 * finrank K 𝔤 + finrank K (fixedPart L.toSubmodule X Y) := by
  obtain ⟨a, ha⟩ := exists_conjugation X hX
  obtain ⟨b, hb⟩ := exists_conjugation Y hY
  let c : GL (Fin N) K → Matrix (Fin N) (Fin N) K →ₗ[K] Matrix (Fin N) (Fin N) K := fun Z =>
    LinearMap.mulLeft K (Z⁻¹).val ∘ₗ LinearMap.mulRight K Z.val - LinearMap.id
  -- the differential of the commutator, on `𝔤` and on `L`
  let σ : Matrix (Fin N) (Fin N) K × Matrix (Fin N) (Fin N) K →ₗ[K] Matrix (Fin N) (Fin N) K :=
    c Y ∘ₗ LinearMap.fst K _ _ - c X ∘ₗ LinearMap.snd K _ _
  let s : L × L →ₗ[K] L := ((b : L →ₗ[K] L) - LinearMap.id) ∘ₗ LinearMap.fst K _ _ -
    ((a : L →ₗ[K] L) - LinearMap.id) ∘ₗ LinearMap.snd K _ _
  have hsL : ∀ p : L × L, σ (p.1, p.2) = s p := fun p => by
    simp [σ, s, c, ha, hb, mul_assoc]
  have h1 := LinearMap.finrank_range_add_finrank_ker (σ.domRestrict (𝔤.prod 𝔤))
  have h2 : finrank K (𝔤.prod 𝔤) = 2 * finrank K 𝔤 := by
    have e := LinearMap.range_prodMap 𝔤.subtype 𝔤.subtype
    rw [Submodule.range_subtype] at e
    rw [← e, LinearMap.finrank_range_of_inj (𝔤.injective_subtype.prodMap 𝔤.injective_subtype),
      Module.finrank_prod, two_mul]
  have h3 : finrank K S ≤ finrank K (LinearMap.ker (σ.domRestrict (𝔤.prod 𝔤))) := by
    have hS' : S ≤ 𝔤.prod 𝔤 := fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩
    rw [← (Submodule.comapSubtypeEquivOfLe hS').finrank_eq]
    refine Submodule.finrank_mono fun p hp => ?_
    have := (hS _ hp).2.2
    simpa [σ, c, sub_eq_zero, mul_assoc] using this
  have hmap : ∀ W : Submodule K L,
      finrank K W = finrank K (W.map (L.incl : L →ₗ[K] Matrix (Fin N) (Fin N) K)) := fun W =>
    (Submodule.equivMapOfInjective _ Subtype.val_injective W).finrank_eq
  have h4 : finrank K (LinearMap.range s) ≤
      finrank K (LinearMap.range (σ.domRestrict (𝔤.prod 𝔤))) := by
    rw [hmap]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨⟨(p.1, p.2), h p.1.2, h p.2.2⟩, hsL p⟩
  have h5 := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := killingForm K L)
    (LinearMap.range s)
  have h6 : finrank K ((killingForm K L).orthogonal (LinearMap.range s)) ≤
      finrank K (fixedPart L.toSubmodule X Y) := by
    rw [hmap]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨w, hw, rfl⟩
    have hcomm : ∀ Z : GL (Fin N) K, (Z⁻¹).val * w * Z.val = w → Z.val * w = w * Z.val :=
      fun Z hZ => by
        nth_rw 1 [← hZ]
        simp only [mul_assoc, Units.mul_inv_cancel_left]
    refine ⟨w.2, hcomm X ?_, hcomm Y ?_⟩
    · rw [← ha, eq_of_forall_killingForm_eq_zero a fun x => ?_]
      have := hw (s (0, -x)) ⟨_, rfl⟩
      simpa [s, neg_add_eq_sub] using this
    · rw [← hb, eq_of_forall_killingForm_eq_zero b fun x => ?_]
      have := hw (s (x, 0)) ⟨_, rfl⟩
      simpa [s] using this
  omega

end StatementNotions.SurfaceRelations
