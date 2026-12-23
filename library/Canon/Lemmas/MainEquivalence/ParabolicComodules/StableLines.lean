import Canon.Lemmas.ClassicalLanglands.Representation.ClosedSubgroup
import Canon.Lemmas.SatakeTheory.CentreAutomorphism.Points
import Canon.Lemmas.SatakeTheory.Parabolic.Attractor
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# Stable lines of closed subgroups

A closed subgroup that keeps a line in a representation acts on it by a character.  The stabiliser
of a line is a closed subgroup, cut out by the matrix coefficients that vanish at the line.

## Main results

* `MainEquivalence.exists_groupLike_of_act_mem`: the character of a stable line.
* `MainEquivalence.exists_isHopfIdeal_stabiliser`: the stabiliser of a line.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic SatakeTheory
open scoped TensorProduct

namespace MainEquivalence

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- The function by which a group multiplies a nonzero vector is a character. -/
theorem isGroupLikeElem_of_coact_eq {C : Type u} [AddCommGroup C] [Module k C] [Coalgebra k C]
    {M : FDComod k C} {v : M} (hv : v ≠ 0) {x : C} (h : M.coact v = v ⊗ₜ[k] x) :
    IsGroupLikeElem k x := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hv
  constructor
  · have h1 := congrArg (fun t => TensorProduct.lid k k (f.rTensor k t)) (M.counit_apply v)
    simpa [h, hf] using h1
  · have h1 := congrArg (fun t => TensorProduct.lid k _ (f.rTensor (C ⊗[k] C) t))
      (M.coassoc_apply v)
    simpa [h, hf] using h1.symm

/-- The tensors over the line of a vector are pure. -/
theorem exists_rTensor_subtype_eq_tmul {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (v : M) (t : (k ∙ v) ⊗[k] N) : ∃ x, (k ∙ v).subtype.rTensor N t = v ⊗ₜ[k] x := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul w a =>
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 w.2
    exact ⟨c • a, by simp [← hc, TensorProduct.smul_tmul]⟩
  | add x y hx hy =>
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hx, hy
    exact ⟨a + b, by rw [map_add, ha, hb, TensorProduct.tmul_add]⟩

/-- A closed subgroup multiplies the vectors of its stable lines by a character. -/
theorem exists_groupLike_of_act_mem {J : Ideal A} [J.IsHopfIdeal k] {M : FDComod k A} {v : M}
    (hv : v ≠ 0) (h : ∀ ψ : A →ₗ[k] k, (∀ a ∈ J, ψ a = 0) → FDComod.act ψ M v ∈ k ∙ v) :
    ∃ g : GroupLike k (A ⧸ J),
      (Ideal.Quotient.mkₐ k J).toLinearMap.lTensor M (M.coact v) = v ⊗ₜ[k] (g : A ⧸ J) := by
  obtain ⟨t, ht⟩ := FDComod.coact_mem_range_mkQ_iff.2 h
  obtain ⟨x, hx⟩ := exists_rTensor_subtype_eq_tmul v t
  let e := Submodule.Quotient.restrictScalarsEquiv k J
  have he : (Ideal.Quotient.mkₐ k J).toLinearMap = e.toLinearMap ∘ₗ (J.restrictScalars k).mkQ := rfl
  have hg : (Ideal.Quotient.mkₐ k J).toLinearMap.lTensor M (M.coact v) = v ⊗ₜ[k] e x := by
    rw [he, LinearMap.lTensor_comp_apply, ← ht, hx, LinearMap.lTensor_tmul]
    rfl
  have h : (FDComod.corestrictObj (Bialgebra.Quotient.mkBialgHom (R := k) J).toCoalgHom M).coact v =
    v ⊗ₜ[k] e x := hg
  exact ⟨⟨e x, isGroupLikeElem_of_coact_eq (M := FDComod.corestrictObj _ M) hv h⟩, hg⟩

variable {V : FDComod k A} {v : V}

/-- A point with values in an algebra that multiplies a vector, on functions. -/
theorem pointAutHom_ofAlgHom_eq_smul {R : Type u} [CommRing R] [Algebra k R] {ψ : A →ₐ[k] R} {x : R}
    (h : ψ.toLinearMap.lTensor V (V.coact v) = v ⊗ₜ[k] x) :
    pointAutHom (Points.ofAlgHom k A ψ) V (1 ⊗ₜ[k] v) = x • (1 ⊗ₜ[k] v : R ⊗[k] V) := by
  refine (pointAct_one_tmul ψ.toLinearMap V v).trans ?_
  rw [h, TensorProduct.comm_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The stabiliser of the line of a vector is a closed subgroup. -/
theorem exists_isHopfIdeal_stabiliser (hv : v ≠ 0) : ∃ J : Ideal A, J.IsHopfIdeal k ∧
    (∀ f : V →ₗ[k] k, f v = 0 → FDComod.coeffMap V f v ∈ J) ∧
    ∀ {R : Type u} [CommRing R] [Algebra k R] (p : Points k A R) (c : R),
      pointAutHom p V (1 ⊗ₜ[k] v) = c • (1 ⊗ₜ[k] v : R ⊗[k] V) → ∀ a ∈ J, pointHom p a = 0 := by
  let J : Ideal A := Ideal.span {a | ∃ f : V →ₗ[k] k, f v = 0 ∧ FDComod.coeffMap V f v = a}
  have hJ {R : Type u} [CommRing R] [Algebra k R] (p : Points k A R) (c : R)
      (h : pointAutHom p V (1 ⊗ₜ[k] v) = c • (1 ⊗ₜ[k] v : R ⊗[k] V)) :
      J ≤ RingHom.ker (pointHom p) := Ideal.span_le.2 (by
    rintro _ ⟨f, hf, rfl⟩
    refine (evalVectors_pointAct _ V f v).symm.trans ((congrArg (evalVectors V f) h).trans ?_)
    rw [map_smul, evalVectors_tmul, hf, map_zero, mul_zero, smul_zero])
  obtain ⟨c₀, hc₀⟩ := Module.Projective.exists_dual_eq_one k hv
  have hJ' {R : Type u} [CommRing R] [Algebra k R] (p : Points k A R)
      (h : ∀ a ∈ J, pointHom p a = 0) :
      ∃ c : R, pointAutHom p V (1 ⊗ₜ[k] v) = c • (1 ⊗ₜ[k] v : R ⊗[k] V) := by
    refine ⟨evalVectors V c₀ (pointAutHom p V (1 ⊗ₜ[k] v)), ext_evalScalars fun ψ =>
      sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun f => ?_)⟩
    have h0 : ∀ f : V →ₗ[k] k, f v = 0 →
        f (evalScalars V ψ (pointAutHom p V (1 ⊗ₜ[k] v))) = 0 := fun f hf => by
      rw [← apply_evalVectors]
      exact (congrArg ψ ((evalVectors_pointAct _ V f v).trans
        (h _ (Ideal.subset_span ⟨f, hf, rfl⟩)))).trans (map_zero ψ)
    have h1 := h0 (f - f v • c₀) (by simp [hc₀])
    rw [LinearMap.sub_apply, LinearMap.smul_apply, ← apply_evalVectors c₀, smul_eq_mul] at h1
    rw [map_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one, evalScalars_tmul, map_smul,
      smul_eq_mul, mul_comm, h1]
  refine ⟨J, isHopfIdeal_of_points J (fun a ha => ?_) (fun R _ _ g g' hg hg' => ?_)
    fun R _ _ g hg => ?_, fun f hf => Ideal.subset_span ⟨f, hf, rfl⟩, hJ⟩
  · have h := hJ (R := k) 1 1 (by rw [map_one, one_smul]; rfl) ha
    rwa [RingHom.mem_ker, pointHom_one] at h
  · obtain ⟨⟨c, hc⟩, c', hc'⟩ := hJ' g hg, hJ' g' hg'
    refine hJ (g * g') (c' * c) ?_
    rw [map_mul, mul_smul, ← hc, ← map_smul, ← hc']
    rfl
  · obtain ⟨c, hc⟩ := hJ' g hg
    have h1 : (1 ⊗ₜ[k] v : R ⊗[k] V) = c • pointAutHom g⁻¹ V (1 ⊗ₜ[k] v) := by
      rw [← map_smul, ← hc, map_inv]
      exact ((pointAutHom g V).symm_apply_apply _).symm
    have h2 := congrArg (evalVectors V c₀) h1
    rw [map_smul, evalVectors_tmul, hc₀, map_one, mul_one, smul_eq_mul] at h2
    refine hJ g⁻¹ (evalVectors V c₀ (pointAutHom g⁻¹ V (1 ⊗ₜ[k] v))) ?_
    nth_rewrite 3 [h1]
    rw [smul_smul, mul_comm, ← h2, one_smul]

end MainEquivalence
