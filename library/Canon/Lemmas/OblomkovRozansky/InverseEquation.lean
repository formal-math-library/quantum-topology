/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CrossingPair
import Canon.Lemmas.OblomkovRozansky.InverseStrands
import Canon.Lemmas.OblomkovRozansky.PathImages

/-!
# The equation of a crossing on the fibre over the same crossing

The fibre of the convolution of two crossings of the same strands is, in the frame of the first
copy, a coordinate space: `u`, `u u'` in the parabolic, the entries of `X̃` but two, and the section
`σ` that gives those two. The equation of the second crossing is there the product of the
coordinates `σ` and `(u u')_ji`, so it is regular and generates the functions vanishing on its
zeros, although the fibre product has two components.

## Main definitions

* `OblomkovRozansky.productSubst`, `OblomkovRozansky.productLift`: the parametrisation and a lift.

## Main results

* `OblomkovRozansky.fibreEquation_eq_mul`: the product.
* `OblomkovRozansky.isRelativePresentation_fibreEquation_crossingLocus`: the equation presents the
  graph closure in the fibre.
-/

noncomputable section

open Matrix MatrixFactorization MvPolynomial

namespace OblomkovRozansky

variable {n : ℕ}

theorem one_ne_zero_three : (1 : Fin 3) ≠ 0 := by decide

theorem two_ne_zero_three : (2 : Fin 3) ≠ 0 := by decide

/-- The variable of an entry of `u`. -/
abbrev firstVar (k l : Fin n) : FrameVar n (0 : Fin 3) :=
  frameGVar 0 one_ne_zero_three k l

/-- The variable of an entry of `u u'`. -/
abbrev outerVar (k l : Fin n) : FrameVar n (0 : Fin 3) :=
  frameGVar 0 two_ne_zero_three k l

theorem frameValues_frameXVar (z : (configurationSpace n 3).Point) (k l : Fin n) :
    frameValues 0 z (frameXVar 0 k l) = framedX ((proj12 n).toFun z) k l := by
  show (framePoint 0 z).X k l = _
  rw [framePoint_X]
  rfl

theorem frameValues_firstVar (z : (configurationSpace n 3).Point) (k l : Fin n) :
    frameValues 0 z (firstVar k l) = transition ((proj12 n).toFun z) k l := by
  show ((framePoint 0 z).g 1).val k l = _
  rw [framePoint_g]
  rfl

theorem frameValues_outerVar (z : (configurationSpace n 3).Point) (k l : Fin n) :
    frameValues 0 z (outerVar k l) = transition ((proj13 n).toMorphism.toFun z) k l := by
  show ((framePoint 0 z).g 2).val k l = _
  rw [framePoint_g]
  rfl

theorem frameValues_frameYVar (z : (configurationSpace n 3).Point) (a : Root n 3) :
    frameValues 0 z (frameYVar 0 a) = ConfigPoint.Y z a.copy a.row a.col := by
  rw [← frameHom_frameYVar, frameHom_apply, eval_X]

variable (i : Fin (n - 1))

/-- The section `σ` of the first factor. -/
def firstSection : (configurationSpace n 3).leftInvariants :=
  pullInvariant (proj12 n) (crossingSection_mem i)

/-- The coordinates that vanish on the fibre. -/
def IsKilledVar : FrameVar n (0 : Fin 3) → Prop
  | .inl p => p.2 < p.1
  | .inr (.inl p) => p.2.2 < p.2.1 ∧ p.2 ≠ (rightStrand i, leftStrand i)
  | .inr (.inr a) => a.copy = 1

open Classical in
/-- **The parametrisation of the fibre**, with `σ` in the place of `x̃_ij`. -/
def productSubst :
    MvPolynomial (FrameVar n (0 : Fin 3)) ℂ →ₐ[ℂ] MvPolynomial (FrameVar n (0 : Fin 3)) ℂ :=
  aeval fun v =>
    if IsKilledVar i v then 0
    else if v = frameXVar 0 (leftStrand i) (leftStrand i) then
      X (frameXVar 0 (rightStrand i) (rightStrand i)) -
        X (frameXVar 0 (leftStrand i) (rightStrand i)) *
          X (firstVar (rightStrand i) (leftStrand i))
    else if v = frameXVar 0 (leftStrand i) (rightStrand i) then
      X (frameXVar 0 (leftStrand i) (rightStrand i)) *
        X (firstVar (leftStrand i) (leftStrand i))
    else X v

open Classical in
/-- The parameters as functions on `𝒳_3`. -/
def productLift :
    MvPolynomial (FrameVar n (0 : Fin 3)) ℂ →ₐ[ℂ] (configurationSpace n 3).leftInvariants :=
  aeval fun v => if v = frameXVar 0 (leftStrand i) (rightStrand i) then firstSection i
    else frameHom n 0 (X v)

open Classical in
/-- The parameters of a point. -/
def productParam (z : (configurationSpace n 3).Point) (v : FrameVar n (0 : Fin 3)) : ℂ :=
  if v = frameXVar 0 (leftStrand i) (rightStrand i) then
    crossingSection i ((proj12 n).toFun z)
  else frameValues 0 z v

variable {i}

theorem productLift_apply (p : MvPolynomial (FrameVar n (0 : Fin 3)) ℂ)
    (z : (configurationSpace n 3).Point) :
    (productLift i p).1 z = eval (productParam i z) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [productLift, Pi.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rw [map_mul, eval_mul, ← hp, eval_X]
    show _ * (productLift i (X v)).1 z = _
    rw [productLift, aeval_X, productParam]
    split_ifs
    · rfl
    · rw [frameHom_apply, eval_X]

theorem eval_productSubst (x : FrameVar n (0 : Fin 3) → ℂ)
    (p : MvPolynomial (FrameVar n (0 : Fin 3)) ℂ) :
    eval x (productSubst i p) = eval (fun v => eval x (productSubst i (X v))) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [productSubst]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => rw [map_mul, map_mul, hp, map_mul, eval_X]

theorem not_isKilledVar_frameXVar {k l : Fin n} (h : k ≤ l) :
    ¬IsKilledVar i (frameXVar (0 : Fin 3) k l) :=
  not_lt.2 h

theorem not_isKilledVar_frameGVar {c : Fin 3} (hc : c ≠ 0) {k l : Fin n}
    (h : (k, l) = (rightStrand i, leftStrand i) ∨ k ≤ l) :
    ¬IsKilledVar i (frameGVar 0 hc k l) :=
  fun hk => h.elim hk.2 fun hle => not_lt.2 hle hk.1

theorem productSubst_X_of_killed {v : FrameVar n (0 : Fin 3)} (hv : IsKilledVar i v) :
    productSubst i (X v) = 0 := by
  rw [productSubst, aeval_X, if_pos hv]

theorem productSubst_X_leftLeft :
    productSubst i (X (frameXVar 0 (leftStrand i) (leftStrand i))) =
      X (frameXVar 0 (rightStrand i) (rightStrand i)) -
        X (frameXVar 0 (leftStrand i) (rightStrand i)) *
          X (firstVar (rightStrand i) (leftStrand i)) := by
  rw [productSubst, aeval_X, if_neg (not_isKilledVar_frameXVar le_rfl), if_pos rfl]

theorem productSubst_X_leftRight :
    productSubst i (X (frameXVar 0 (leftStrand i) (rightStrand i))) =
      X (frameXVar 0 (leftStrand i) (rightStrand i)) *
        X (firstVar (leftStrand i) (leftStrand i)) := by
  rw [productSubst, aeval_X,
    if_neg (not_isKilledVar_frameXVar (leftStrand_lt_rightStrand i).le),
    if_neg (by simp [(leftStrand_lt_rightStrand i).ne']), if_pos rfl]

theorem productSubst_X_of_ne {v : FrameVar n (0 : Fin 3)} (hv : ¬IsKilledVar i v)
    (h₁ : v ≠ frameXVar 0 (leftStrand i) (leftStrand i))
    (h₂ : v ≠ frameXVar 0 (leftStrand i) (rightStrand i)) : productSubst i (X v) = X v := by
  rw [productSubst, aeval_X, if_neg hv, if_neg h₁, if_neg h₂]

theorem mem_fibreLocus_crossingLocus {z : (configurationSpace n 3).Point} :
    z ∈ fibreLocus (crossingLocus i) i ↔ (proj12 n).toFun z ∈ crossingLocus i ∧
      (proj23 n).toFun z ∈ parabolicLocus i ∧ ConfigPoint.Y z 1 = 0 :=
  Iff.rfl

theorem isParabolic_proj13 {z : (configurationSpace n 3).Point}
    (hz : z ∈ fibreLocus (crossingLocus i) i) :
    (proj13 n).toMorphism.toFun z ∈ parabolicLocus i := by
  obtain ⟨h₁, h₂, -⟩ := mem_fibreLocus_crossingLocus.1 hz
  refine mem_parabolicLocus.2 (isParabolic_two_iff.1 ?_)
  rw [(transition_proj13 z).1]
  exact (isParabolic_transition (crossingLocus_le_parabolicLocus h₁)).mul
    (isParabolic_transition h₂)

/-- A killed coordinate vanishes on the fibre. -/
theorem frameValues_eq_zero_of_killed {z : (configurationSpace n 3).Point}
    (hz : z ∈ fibreLocus (crossingLocus i) i) {v : FrameVar n (0 : Fin 3)}
    (hv : IsKilledVar i v) : frameValues 0 z v = 0 := by
  obtain ⟨h₁, -, hY⟩ := mem_fibreLocus_crossingLocus.1 hz
  rcases v with ⟨k, l⟩ | ⟨⟨c, hc⟩, k, l⟩ | a
  · exact (frameValues_frameXVar z k l).trans ((forall_crossingRow_eq_zero_iff.1 h₁).1 k l hv)
  · obtain rfl | rfl : c = 1 ∨ c = 2 := by omega
    · exact (frameValues_firstVar z k l).trans
        (mem_parabolicLocus.1 (crossingLocus_le_parabolicLocus h₁) k l hv.1 hv.2)
    · exact (frameValues_outerVar z k l).trans
        (mem_parabolicLocus.1 (isParabolic_proj13 hz) k l hv.1 hv.2)
  · exact (frameValues_frameYVar z a).trans (by rw [show a.copy = 1 from hv, hY]; rfl)

theorem productParam_of_ne {z : (configurationSpace n 3).Point} {v : FrameVar n (0 : Fin 3)}
    (h : v ≠ frameXVar 0 (leftStrand i) (rightStrand i)) :
    productParam i z v = frameValues 0 z v :=
  if_neg h

theorem productParam_leftRight (z : (configurationSpace n 3).Point) :
    productParam i z (frameXVar 0 (leftStrand i) (rightStrand i)) =
      crossingSection i ((proj12 n).toFun z) :=
  if_pos rfl

/-- On the fibre the coordinates are those of the parameters. -/
theorem eval_productParam {z : (configurationSpace n 3).Point}
    (hz : z ∈ fibreLocus (crossingLocus i) i) (v : FrameVar n (0 : Fin 3)) :
    eval (productParam i z) (productSubst i (X v)) = frameValues 0 z v := by
  have hne := (leftStrand_lt_rightStrand i).ne
  obtain ⟨h₁, h₂⟩ := framedX_eq_crossingSection_mul (mem_fibreLocus_crossingLocus.1 hz).1
  by_cases hv : IsKilledVar i v
  · rw [productSubst_X_of_killed hv, map_zero, frameValues_eq_zero_of_killed hz hv]
  by_cases e₁ : v = frameXVar 0 (leftStrand i) (leftStrand i)
  · subst e₁
    rw [productSubst_X_leftLeft, map_sub, map_mul, eval_X, eval_X, eval_X, productParam_leftRight,
      productParam_of_ne (by simp [hne.symm]), productParam_of_ne (by simp),
      frameValues_frameXVar, frameValues_frameXVar, frameValues_firstVar]
    linear_combination -h₂
  by_cases e₂ : v = frameXVar 0 (leftStrand i) (rightStrand i)
  · subst e₂
    rw [productSubst_X_leftRight, map_mul, eval_X, eval_X, productParam_leftRight,
      productParam_of_ne (by simp), frameValues_frameXVar, frameValues_firstVar, h₁]
  rw [productSubst_X_of_ne hv e₁ e₂, eval_X, productParam_of_ne e₂]

theorem eval_productSubst_productParam {z : (configurationSpace n 3).Point}
    (hz : z ∈ fibreLocus (crossingLocus i) i) (p : MvPolynomial (FrameVar n (0 : Fin 3)) ℂ) :
    eval (productParam i z) (productSubst i p) = (frameHom n 0 p).1 z := by
  rw [eval_productSubst, _root_.funext (eval_productParam hz), frameHom_apply]

/-- **On the fibre the equation of the second crossing is a product**. -/
theorem fibreEquation_eq_mul {z : (configurationSpace n 3).Point}
    (hz : z ∈ fibreLocus (crossingLocus i) i) :
    (fibreEquation i).1 z = crossingSection i ((proj12 n).toFun z) *
      transition ((proj13 n).toMorphism.toFun z) (rightStrand i) (leftStrand i) := by
  obtain ⟨h₁, h₂, -⟩ := mem_fibreLocus_crossingLocus.1 hz
  have hP := crossingLocus_le_parabolicLocus h₁
  have hX : IsParabolic i 2 (framedX ((proj12 n).toFun z)) :=
    isParabolic_of_isUpperTriangular
      (fun _ _ h => (forall_crossingRow_eq_zero_iff.1 h₁).1 _ _ h) _ _
  have hx : strandBlock i (framedX ((proj12 n).toFun z)) 1 0 = 0 := by
    simpa [strandBlock_apply] using
      (forall_crossingRow_eq_zero_iff.1 h₁).1 _ _ (leftStrand_lt_rightStrand i)
  have h := crossingEq_conj (strandBlock_transitionInv_mul hP) hx (crossingEq_of_mem h₁)
    (strandBlock i (transition ((proj23 n).toFun z)))
  rw [← strandBlock_mul (isParabolic_transitionInv hP) hX,
    ← strandBlock_mul ((isParabolic_transitionInv hP).mul hX) (isParabolic_transition hP),
    ← strandBlock_mul (isParabolic_transition hP) (isParabolic_transition h₂),
    ← (transition_proj13 z).2.2.2, ← (transition_proj13 z).1,
    strandBlock_apply (transition ((proj13 n).toMorphism.toFun z))] at h
  refine Eq.trans ?_ h
  show crossingRow i (crossingRoot i) ((proj23 n).toFun z) = _
  simp [crossingRow, crossingEq, strandBlock_apply]
  ring

/-- Values of the parameters with invertible determinants are those of a point of the fibre. -/
theorem exists_mem_fibreLocus_of_eval_ne_zero {x : FrameVar n (0 : Fin 3) → ℂ}
    (hx : eval x (productSubst i (frameDet n (0 : Fin 3))) ≠ 0) :
    ∃ z ∈ fibreLocus (crossingLocus i) i,
      (∀ p, (frameHom n 0 p).1 z = eval x (productSubst i p)) ∧
      (fibreEquation i).1 z = x (frameXVar 0 (leftStrand i) (rightStrand i)) *
        x (outerVar (rightStrand i) (leftStrand i)) := by
  have hne := (leftStrand_lt_rightStrand i).ne
  rw [eval_productSubst] at hx
  obtain ⟨z, hz⟩ := exists_point_frame hx
  have hv : ∀ v, frameValues 0 z v = eval x (productSubst i (X v)) := fun v => by
    have h := hz (X v)
    rwa [frameHom_apply, eval_X, eval_X] at h
  have hp : ∀ p, (frameHom n 0 p).1 z = eval x (productSubst i p) := fun p => by
    rw [hz, ← eval_productSubst]
  have hkill : ∀ v, IsKilledVar i v → frameValues 0 z v = 0 := fun v h => by
    rw [hv, productSubst_X_of_killed h, map_zero]
  have h12 : (proj12 n).toFun z ∈ parabolicLocus i := mem_parabolicLocus.2 fun k l hlk hkl => by
    rw [← frameValues_firstVar]
    exact hkill _ ⟨hlk, hkl⟩
  have hfirst : ∀ k l, (k, l) = (rightStrand i, leftStrand i) ∨ k ≤ l →
      transition ((proj12 n).toFun z) k l = x (firstVar k l) := fun k l h => by
    rw [← frameValues_firstVar, hv,
      productSubst_X_of_ne (not_isKilledVar_frameGVar _ h) (by simp) (by simp), eval_X]
  have hB : framedX ((proj12 n).toFun z) (leftStrand i) (rightStrand i) =
      x (frameXVar 0 (leftStrand i) (rightStrand i)) *
        transition ((proj12 n).toFun z) (leftStrand i) (leftStrand i) := by
    rw [← frameValues_frameXVar, hv, productSubst_X_leftRight, map_mul, eval_X, eval_X,
      hfirst _ _ (.inr le_rfl)]
  have hδ : framedX ((proj12 n).toFun z) (leftStrand i) (leftStrand i) -
      framedX ((proj12 n).toFun z) (rightStrand i) (rightStrand i) =
        -(x (frameXVar 0 (leftStrand i) (rightStrand i)) *
          transition ((proj12 n).toFun z) (rightStrand i) (leftStrand i)) := by
    rw [← frameValues_frameXVar, ← frameValues_frameXVar, hv, hv, productSubst_X_leftLeft,
      productSubst_X_of_ne (not_isKilledVar_frameXVar le_rfl) (by simp [hne.symm])
        (by simp [hne.symm]),
      map_sub, map_mul, eval_X, eval_X, eval_X, hfirst _ _ (.inl rfl)]
    ring
  have h13 : (proj13 n).toMorphism.toFun z ∈ parabolicLocus i :=
    mem_parabolicLocus.2 fun k l hlk hkl => by
      rw [← frameValues_outerVar]
      exact hkill _ ⟨hlk, hkl⟩
  have hmem : z ∈ fibreLocus (crossingLocus i) i := by
    refine mem_fibreLocus_crossingLocus.2 ⟨forall_crossingRow_eq_zero_iff.2
      ⟨fun k l hlk => ?_, mem_parabolicLocus.1 h12, ?_⟩, ?_, ?_⟩
    · rw [← frameValues_frameXVar]
      exact hkill _ hlk
    · rw [hB, hδ]
      ring
    · refine mem_parabolicLocus.2 (isParabolic_two_iff.1 ?_)
      rw [← Matrix.one_mul (transition ((proj23 n).toFun z)),
        ← transitionInv_mul_transition ((proj12 n).toFun z), Matrix.mul_assoc,
        ← (transition_proj13 z).1]
      exact (isParabolic_transitionInv h12).mul (isParabolic_transition h13)
    · ext k l
      by_cases hkl : k < l
      · exact (frameValues_frameYVar z ⟨1, k, l, hkl⟩).symm.trans (hkill _ rfl)
      · exact ConfigPoint.Y_strict z 1 k l (not_lt.1 hkl)
  refine ⟨z, hmem, hp, ?_⟩
  rw [fibreEquation_eq_mul hmem, crossingSection_unique h12 hB hδ, ← frameValues_outerVar, hv,
    productSubst_X_of_ne (not_isKilledVar_frameGVar _ (.inl rfl)) (by simp) (by simp), eval_X]

/-- An invariant function is a polynomial in the coordinates over a power of the determinants. -/
theorem exists_mul_frameDet_pow (a : (configurationSpace n 3).leftInvariants) :
    ∃ (k : ℕ) (p : MvPolynomial (FrameVar n (0 : Fin 3)) ℂ),
      a * frameHom n 0 (frameDet n (0 : Fin 3)) ^ k = frameHom n 0 p := by
  let := (frameHom n (0 : Fin 3)).toRingHom.toAlgebra
  have := (isInvariantCoordinates_frameHom n (0 : Fin 3)).localization
  obtain ⟨k, p, hp⟩ := IsLocalization.Away.surj (frameDet n (0 : Fin 3)) a
  exact ⟨k, p, hp⟩

/-- A point of the fibre in the frame of the first copy, with given `σ` and trivial `u`, `u'`. -/
theorem exists_mem_fibreLocus_param (t : ℂ) :
    ∃ z ∈ fibreLocus (crossingLocus i) i,
      productParam i z (frameXVar 0 (leftStrand i) (rightStrand i)) = t ∧
        productParam i z (outerVar (rightStrand i) (leftStrand i)) = 0 := by
  have hne := (leftStrand_lt_rightStrand i).ne
  obtain ⟨z, hzX, hzg, hzY⟩ : ∃ z : (configurationSpace n 3).Point,
      z.X = Matrix.single (leftStrand i) (rightStrand i) t ∧ z.g = 1 ∧ z.Y = 0 :=
    ⟨(⟨Matrix.single (leftStrand i) (rightStrand i) t, 1, 0, fun _ _ _ _ => rfl⟩ :
      ConfigPoint n 3), rfl, rfl, rfl⟩
  have hX : framedX ((proj12 n).toFun z) = Matrix.single (leftStrand i) (rightStrand i) t := by
    show ((z.g 0)⁻¹).val * z.X * (z.g 0).val = _
    simp [hzX, hzg]
  have hu : ∀ φ : BorelSpace.Morphism (configurationSpace n 3) (configurationSpace n 2),
      (∀ k, (φ.toFun z).g k = 1) →
        transition (φ.toFun z) = 1 := fun φ h => by
    simp [transition, h]
  have hg : ∀ k, z.g k = 1 := fun k => congrFun hzg k
  have h12 := hu (proj12 n) fun _ => hg _
  have hP : ∀ φ : BorelSpace.Morphism (configurationSpace n 3) (configurationSpace n 2),
      (∀ k, (φ.toFun z).g k = 1) →
        φ.toFun z ∈ parabolicLocus i := fun φ h =>
    mem_parabolicLocus.2 fun k l hlk _ => by rw [hu φ h, Matrix.one_apply_ne hlk.ne']
  have hcross : (proj12 n).toFun z ∈ crossingLocus i := by
    refine forall_crossingRow_eq_zero_iff.2 ⟨fun k l hlk => ?_,
      mem_parabolicLocus.1 (hP _ fun _ => hg _), ?_⟩
    · rw [hX, Matrix.single_apply_of_ne]
      rintro ⟨rfl, rfl⟩
      exact hlk.not_gt (leftStrand_lt_rightStrand i)
    · simp [h12, hX, hne, hne.symm]
  refine ⟨z, mem_fibreLocus_crossingLocus.2 ⟨hcross, hP _ fun _ => hg _, congrFun hzY 1⟩, ?_, ?_⟩
  · rw [productParam_leftRight]
    refine crossingSection_unique (crossingLocus_le_parabolicLocus hcross) ?_ ?_
    · simp [h12, hX]
    · simp [h12, hX, hne, hne.symm]
  · rw [productParam_of_ne (by simp), frameValues_outerVar, hu _ fun _ => hg _,
      Matrix.one_apply_ne hne.symm]

/-- The substituted determinants do not vanish identically where `σ` or `(u u')_ji` does. -/
theorem eval_productSubst_frameDet_ne_zero {z : (configurationSpace n 3).Point}
    (hz : z ∈ fibreLocus (crossingLocus i) i) :
    eval (productParam i z) (productSubst i (frameDet n (0 : Fin 3))) ≠ 0 := by
  rw [eval_productSubst_productParam hz]
  intro h
  obtain ⟨u, hu⟩ := (isUnit_frameHom_frameDet n (0 : Fin 3)).exists_right_inv
  simpa [h] using congrFun (congrArg Subtype.val hu) z

/-- **The parametrisation detects functions vanishing on the fibre.** -/
theorem productSubst_eq_zero {a : (configurationSpace n 3).leftInvariants}
    (ha : ∀ z ∈ fibreLocus (crossingLocus i) i, a.1 z = 0) {k : ℕ}
    {p : MvPolynomial (FrameVar n (0 : Fin 3)) ℂ}
    (hp : a * frameHom n 0 (frameDet n (0 : Fin 3)) ^ k = frameHom n 0 p) :
    productSubst i p = 0 := by
  obtain ⟨z₀, hz₀, -⟩ := exists_mem_fibreLocus_param (i := i) 0
  refine (mul_eq_zero.1 (MvPolynomial.funext fun x => ?_ :
    productSubst i p * productSubst i (frameDet n (0 : Fin 3)) = 0)).resolve_right
      fun h => eval_productSubst_frameDet_ne_zero hz₀ (by rw [h, map_zero])
  rw [map_mul, map_zero]
  by_cases hx : eval x (productSubst i (frameDet n (0 : Fin 3))) = 0
  · rw [hx, mul_zero]
  obtain ⟨z, hz, hval, -⟩ := exists_mem_fibreLocus_of_eval_ne_zero hx
  refine mul_eq_zero_of_left ?_ _
  rw [← hval, ← hp]
  show a.1 z * _ = 0
  rw [ha z hz, zero_mul]

/-- **Functions vanishing on the graph closure are multiples of the equation** on the fibre. -/
theorem exists_eq_fibreEquation_mul {a : (configurationSpace n 3).leftInvariants}
    (ha : ∀ z ∈ equationLocus (crossingLocus i) i, a.1 z = 0) :
    ∃ y : (configurationSpace n 3).leftInvariants,
      ∀ z ∈ fibreLocus (crossingLocus i) i, a.1 z = (fibreEquation i).1 z * y.1 z := by
  obtain ⟨k, p, hp⟩ := exists_mul_frameDet_pow a
  set s := frameXVar (0 : Fin 3) (leftStrand i) (rightStrand i) with hs
  set h := outerVar (n := n) (rightStrand i) (leftStrand i) with hh
  set D := productSubst i (frameDet n (0 : Fin 3))
  -- the numerator vanishes where `σ` or `(u u')_ji` does
  have hvan : ∀ x, eval x D ≠ 0 → x s * x h = 0 → eval x (productSubst i p) = 0 :=
    fun x hx h0 => by
      obtain ⟨z, hz, hval, hf⟩ := exists_mem_fibreLocus_of_eval_ne_zero hx
      rw [← hval, ← hp]
      show a.1 z * _ = 0
      rw [ha z ⟨hz, ?_⟩, zero_mul]
      refine forall_crossingRow_eq_zero_iff.2 ⟨fun r c hrc => ?_, hz.2.1, ?_⟩
      · obtain ⟨h₁, -⟩ := forall_crossingRow_eq_zero_iff.1 hz.1
        rw [(transition_proj13 z).2.2.2]
        exact crossing_conj_apply_eq_zero (leftStrand_covBy_rightStrand i) h₁
          (forall_crossingRow_eq_zero_iff.1 hz.1).2.1 (forall_crossingRow_eq_zero_iff.1 hz.1).2.2
          (transitionInv_mul_transition _) hrc
      · have hf0 : (fibreEquation i).1 z = 0 := hf.trans h0
        simpa [fibreEquation, crossingRow] using hf0
  have hmem : ∀ (v : FrameVar n (0 : Fin 3)) (q E : MvPolynomial (FrameVar n (0 : Fin 3)) ℂ),
      killVars {v} E ≠ 0 → (∀ x, x v = 0 → eval x E ≠ 0 → eval x q = 0) →
        ∃ q', q = X v * q' := fun v q E hE hq => by
    have := mem_span_of_vanishing (K := {v}) hE fun x hx => hq x (hx v rfl)
    rw [Set.image_singleton, Ideal.mem_span_singleton'] at this
    obtain ⟨q', hq'⟩ := this
    exact ⟨q', by rw [← hq', mul_comm]⟩
  have hkill : ∀ (v : FrameVar n (0 : Fin 3)) (E : MvPolynomial (FrameVar n (0 : Fin 3)) ℂ) x,
      x v = 0 → eval x E ≠ 0 → killVars {v} E ≠ 0 := fun v E x hv hE e => hE <| by
    rw [← eval_killVars_of_eq_zero (K := {v}) (x := x) (fun u hu => by rw [hu, hv]) E, e, map_zero]
  obtain ⟨z₀, hz₀, hσ₀, -⟩ := exists_mem_fibreLocus_param (i := i) 0
  obtain ⟨z₁, hz₁, hσ₁, hh₁⟩ := exists_mem_fibreLocus_param (i := i) 1
  obtain ⟨q₁, hq₁⟩ := hmem s (productSubst i p) D
    (hkill s D _ hσ₀ (eval_productSubst_frameDet_ne_zero hz₀))
    fun x hx hD => hvan x hD (by rw [hx, zero_mul])
  obtain ⟨q₂, hq₂⟩ := hmem h q₁ (D * X s)
    (hkill h _ _ hh₁ (by
      rw [map_mul, eval_X, hσ₁, mul_one]
      exact eval_productSubst_frameDet_ne_zero hz₁))
    fun x hx hD => by
      rw [map_mul, eval_X] at hD
      have h' := hvan x (left_ne_zero_of_mul hD) (by rw [hx, mul_zero])
      rw [hq₁, map_mul, eval_X] at h'
      exact (mul_eq_zero.1 h').resolve_left (right_ne_zero_of_mul hD)
  obtain ⟨u, hu⟩ := (isUnit_frameHom_frameDet n (0 : Fin 3)).exists_right_inv
  refine ⟨productLift i q₂ * u ^ k, fun z hz => ?_⟩
  have hz' := eval_productSubst_productParam hz p
  rw [hq₁, hq₂, map_mul, map_mul, eval_X, eval_X, hs, productParam_leftRight, hh,
    productParam_of_ne (by simp), frameValues_outerVar, ← mul_assoc, ← fibreEquation_eq_mul hz,
    ← productLift_apply, ← hp] at hz'
  have hu' : (frameHom n 0 (frameDet n (0 : Fin 3))).1 z * u.1 z = 1 :=
    congrFun (congrArg Subtype.val hu) z
  show a.1 z = _ * ((productLift i q₂).1 z * (u.1 z) ^ k)
  rw [← mul_assoc, hz']
  show a.1 z = a.1 z * (frameHom n 0 (frameDet n (0 : Fin 3))).1 z ^ k * _
  rw [mul_assoc, ← mul_pow, hu', one_pow, mul_one]

/-- The equation is not a zero divisor on the fibre. -/
theorem eq_zero_of_fibreEquation_mul {a : (configurationSpace n 3).leftInvariants}
    (ha : ∀ z ∈ fibreLocus (crossingLocus i) i, (fibreEquation i).1 z * a.1 z = 0)
    {z : (configurationSpace n 3).Point} (hz : z ∈ fibreLocus (crossingLocus i) i) :
    a.1 z = 0 := by
  obtain ⟨k, p, hp⟩ := exists_mul_frameDet_pow a
  have h0 : productSubst i p = 0 := by
    obtain ⟨z₁, hz₁, -⟩ := exists_mem_fibreLocus_param (i := i) 0
    refine (mul_eq_zero.1 (MvPolynomial.funext fun x => ?_ :
      productSubst i p * (productSubst i (frameDet n (0 : Fin 3)) *
        (X (frameXVar 0 (leftStrand i) (rightStrand i)) *
          X (outerVar (rightStrand i) (leftStrand i)))) = 0)).resolve_right
        (mul_ne_zero (fun h => eval_productSubst_frameDet_ne_zero hz₁ (by rw [h, map_zero]))
          (mul_ne_zero (X_ne_zero _) (X_ne_zero _)))
    simp only [map_mul, map_zero, eval_X]
    by_cases hx : eval x (productSubst i (frameDet n (0 : Fin 3))) = 0
    · rw [hx, zero_mul, mul_zero]
    obtain ⟨w, hw, hval, hf⟩ := exists_mem_fibreLocus_of_eval_ne_zero hx
    rw [← hval, ← hf, ← hp]
    show a.1 w * (frameHom n 0 (frameDet n (0 : Fin 3))).1 w ^ k * _ = 0
    linear_combination ((frameHom n 0 (frameDet n (0 : Fin 3))).1 w ^ k *
      eval x (productSubst i (frameDet n (0 : Fin 3)))) * ha w hw
  have h := eval_productSubst_productParam hz p
  rw [h0, map_zero, ← hp] at h
  exact (mul_eq_zero.1 h.symm).resolve_right
    (pow_ne_zero _ (eval_productSubst_productParam hz _ ▸ eval_productSubst_frameDet_ne_zero hz))

variable (i) in
/-- **The equation of the crossing presents its graph closure in the fibre** over the same
crossing. -/
theorem isRelativePresentation_fibreEquation_crossingLocus :
    IsRelativePresentation (configurationSpace n 3) (fibreLocus (crossingLocus i) i)
      (equationLocus (crossingLocus i) i) fun _ : Fin 1 => fibreEquation i where
  le _ hz := hz.1
  vanishes _ z hz := hz.2 (crossingRoot i)
  exact j c hc hzero hcyc := by
    have hone : ∀ (z : (configurationSpace n 3).Point) (y : Finset (Fin 1) → ℂ),
        KoszulForms.contraction (fun _ : Fin 1 => (fibreEquation i).1 z) Finset.univ y ∅ =
          (fibreEquation i).1 z * y {0} := fun z y => by
      simp [KoszulForms.contraction_apply, KoszulForms.insertSign]
    have hcard : ∀ A : Finset (Fin 1), A.card ≤ 1 := fun A => A.card_le_univ
    rcases j with _ | j
    · obtain ⟨y, hy⟩ := exists_eq_fibreEquation_mul (hzero rfl)
      refine ⟨fun A => if A = {0} then y else 0, fun A hA => if_neg ?_, fun z hz A' hA' => ?_⟩
      · rintro rfl
        simp at hA
      · rw [Finset.card_eq_zero.1 hA', hone, hy z hz]
        simp
    · refine ⟨0, fun _ _ => rfl, fun z hz A' hA' => ?_⟩
      have hz0 : ∀ z ∈ fibreLocus (crossingLocus i) i, (c A').1 z = 0 := by
        obtain rfl : j = 0 := by have := hcard A'; omega
        obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hA'
        obtain rfl : b = 0 := Subsingleton.elim _ _
        exact fun z hz => eq_zero_of_fibreEquation_mul (fun w hw => by
          rw [← hone w fun A => (c A).1 w]
          exact hcyc one_ne_zero w hw ∅ (by simp)) hz
      rw [hz0 z hz]
      simp [KoszulForms.contraction_apply]

end OblomkovRozansky
