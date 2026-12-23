/-
Forms on a product contracted with the standard frame of the second factor.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Lemmas.Manifold.Integral.Frame
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Contraction with the standard frame

A form on `X × ℝⁿ` with the standard frame of `ℝⁿ` in its last arguments is a form on `X`.  It
does not see shears towards `ℝⁿ`, and a linear map of `ℝⁿ` multiplies it by its determinant.  A
form pulled back by `P + s K`, with `K` of rank one, is affine in `s`.

## Main definitions

* `QuantisationTheory.BVBFV.lastSlot`: the contracted form.

## Main results

* `QuantisationTheory.BVBFV.lastSlot_shear`, `QuantisationTheory.BVBFV.lastSlot_prodMap`
* `QuantisationTheory.BVBFV.compContinuousLinearMap_add_smul_smulRight`

This file contains lemmas and auxiliary definitions only.
-/

open Module Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n r : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The standard frame of `ℝⁿ` in the second factor. -/
def lastFrame (n : ℕ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Fin n → X × EuclideanSpace ℝ (Fin n) := fun b => (0, EuclideanSpace.single b 1)

/-- A form on `X × ℝⁿ` with the standard frame in its last arguments, as a form on `X`. -/
def lastSlot :
    ((X × EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ) →L[ℝ] X [⋀^Fin r]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM
    (ContinuousLinearMap.inl ℝ X (EuclideanSpace ℝ (Fin n)))).comp
      (_root_.BVBFV.frameContraction (lastFrame n X))

theorem lastSlot_apply (ω : (X × EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ)
    (v : Fin r → X) :
    lastSlot ω v = ω (Fin.append (fun i => (v i, 0)) (lastFrame n X)) :=
  rfl

/-- The contraction is natural in the first factor. -/
theorem lastSlot_compContinuousLinearMap {X' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    (ω : (X × EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ) (M : X' →L[ℝ] X) :
    (lastSlot ω).compContinuousLinearMap M = lastSlot (ω.compContinuousLinearMap
      (M.prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, lastSlot_apply]
  refine congrArg ω (funext fun a => ?_)
  induction a using Fin.addCases <;> simp [lastFrame]

/-- **Shears towards `ℝⁿ` are not seen.** -/
theorem lastSlot_shear (ω : (X × EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ)
    (A : X →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    lastSlot (ω.compContinuousLinearMap ((ContinuousLinearMap.fst ℝ X _).prod
      (ContinuousLinearMap.snd ℝ X _ + A.comp (ContinuousLinearMap.fst ℝ X _)))) = lastSlot ω := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [lastSlot_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  set S : Submodule ℝ (X × EuclideanSpace ℝ (Fin n)) :=
    LinearMap.range (LinearMap.inr ℝ X (EuclideanSpace ℝ (Fin n)))
  have hS : finrank ℝ S ≤ n :=
    (LinearMap.finrank_range_le _).trans finrank_euclideanSpace_fin.le
  have h := _root_.BVBFV.apply_append_congr ω S hS (f := lastFrame n X)
    (fun b => ⟨_, rfl⟩) (v := fun i => (v i, A (v i))) (v' := fun i => (v i, 0))
    fun i => ⟨A (v i), by simp⟩
  refine (congrArg ω (funext fun a => ?_)).trans h
  induction a using Fin.addCases <;> simp [lastFrame]

/-- **A linear map of `ℝⁿ` gives its determinant.** -/
theorem lastSlot_prodMap (ω : (X × EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    lastSlot (ω.compContinuousLinearMap ((ContinuousLinearMap.id ℝ X).prodMap L)) =
      L.det • lastSlot ω := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [lastSlot_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let g : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→ₗ[ℝ] ℝ :=
    { toFun := fun w => ω (Fin.append (fun i => (v i, 0)) fun j => (0, w j))
      map_update_add' := fun w j x y => by
        have h : ∀ z, Fin.append (fun i => (v i, (0 : EuclideanSpace ℝ (Fin n))))
            (fun j' => ((0 : X), Function.update w j z j')) = Function.update
              (Fin.append (fun i => (v i, 0)) fun j' => (0, w j')) (Fin.natAdd r j) (0, z) := by
          intro z
          funext a
          induction a using Fin.addCases with
          | left i =>
            rw [Fin.append_left, Function.update_of_ne (by simp [Fin.ext_iff]; omega),
              Fin.append_left]
          | right i =>
            by_cases hij : i = j
            · subst hij; simp
            · simp [Function.update_of_ne hij, Function.update_of_ne
                ((Fin.natAdd_injective n r).ne hij)]
        convert ω.map_update_add (Fin.append (fun i => (v i, 0)) fun j' => (0, w j'))
          (Fin.natAdd r j) (0, x) (0, y) using 2 <;> simp [h]
      map_update_smul' := fun w j c x => by
        have h : ∀ z, Fin.append (fun i => (v i, (0 : EuclideanSpace ℝ (Fin n))))
            (fun j' => ((0 : X), Function.update w j z j')) = Function.update
              (Fin.append (fun i => (v i, 0)) fun j' => (0, w j')) (Fin.natAdd r j) (0, z) := by
          intro z
          funext a
          induction a using Fin.addCases with
          | left i =>
            rw [Fin.append_left, Function.update_of_ne (by simp [Fin.ext_iff]; omega),
              Fin.append_left]
          | right i =>
            by_cases hij : i = j
            · subst hij; simp
            · simp [Function.update_of_ne hij, Function.update_of_ne
                ((Fin.natAdd_injective n r).ne hij)]
        convert ω.map_update_smul (Fin.append (fun i => (v i, 0)) fun j' => (0, w j'))
          (Fin.natAdd r j) c (0, x) using 2 <;> simp [h]
      map_eq_zero_of_eq' := fun w i j hij hne =>
        ω.map_eq_zero_of_eq _ (i := Fin.natAdd r i) (j := Fin.natAdd r j) (by simp [hij])
          ((Fin.natAdd_injective n r).ne hne) }
  have h := Manifold.alternatingMap_apply_comp_basis b g (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)
  have hb : ⇑b = fun j => EuclideanSpace.single j (1 : ℝ) := by
    funext j; simp [b]
  simp only [g, AlternatingMap.coe_mk, MultilinearMap.coe_mk, hb, Function.comp_apply,
    smul_eq_mul] at h
  refine Eq.trans (congrArg ω (funext fun a => ?_)) h
  induction a using Fin.addCases <;> simp [lastFrame]

/-- **Pulled back by `P + s K` with `K` of rank one a form is affine in `s`.** -/
theorem compContinuousLinearMap_add_smul_smulRight {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ω : F [⋀^Fin d]→L[ℝ] ℝ) (P : X →L[ℝ] F) (ℓ : X →L[ℝ] ℝ) (e : F) (s : ℝ) :
    ω.compContinuousLinearMap (P + s • ℓ.smulRight e) = ω.compContinuousLinearMap P +
      s • (ω.compContinuousLinearMap (P + ℓ.smulRight e) - ω.compContinuousLinearMap P) := by
  classical
  refine ContinuousAlternatingMap.ext fun v => ?_
  -- terms with two vectors in the line of `e` vanish
  have h : ∀ (c : ℝ) (t : Finset (Fin d)),
      ω (t.piecewise (fun i => (c * ℓ (v i)) • e) fun i => P (v i)) =
        if t.card ≤ 1 then c ^ t.card * ω (t.piecewise (fun i => ℓ (v i) • e) fun i => P (v i))
        else 0 := by
    intro c t
    split_ifs with ht
    · have hs := ω.toMultilinearMap.map_piecewise_smul (fun _ => c)
        (t.piecewise (fun i => ℓ (v i) • e) fun i => P (v i)) t
      simp only [Finset.prod_const, smul_eq_mul] at hs
      refine Eq.trans (congrArg ω (funext fun i => ?_)) hs
      by_cases hi : i ∈ t <;> simp [hi, smul_smul]
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (not_le.1 ht)
      refine ω.toAlternatingMap.map_linearDependent _ fun hli => ?_
      have h2 : LinearIndependent ℝ ![(c * ℓ (v a)) • e, (c * ℓ (v b)) • e] := by
        have h3 := hli.comp ![a, b] fun i j h => by
          fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hab]
        rw [show ![(c * ℓ (v a)) • e, (c * ℓ (v b)) • e] =
          (t.piecewise (fun i => (c * ℓ (v i)) • e) fun i => P (v i)) ∘ ![a, b] from funext fun i =>
            by fin_cases i <;> simp [ha, hb]]
        exact h3
      rw [LinearIndependent.pair_iff] at h2
      have h4 : c * ℓ (v a) ≠ 0 := fun h0 => by simpa using h2 1 0 (by simp [h0])
      have h5 := (h2 (c * ℓ (v b)) (-(c * ℓ (v a))) (by module)).2
      exact h4 (neg_eq_zero.1 h5)
  have hexp : ∀ c : ℝ, (ω.compContinuousLinearMap (P + c • ℓ.smulRight e)) v =
      ∑ t : Finset (Fin d), ω (t.piecewise (fun i => (c * ℓ (v i)) • e) fun i => P (v i)) := by
    intro c
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, ← ω.map_add_univ]
    refine congrArg ω (funext fun i => ?_)
    simp [smul_smul, add_comm]
  have h1 := hexp 1
  have h0 := hexp 0
  rw [one_smul] at h1
  rw [zero_smul, add_zero] at h0
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sub_apply, smul_eq_mul, hexp s, h1, h0]
  simp only [h]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with ht
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ht with h0 | h0 <;> simp [h0]
  · simp

end QuantisationTheory.BVBFV

end
