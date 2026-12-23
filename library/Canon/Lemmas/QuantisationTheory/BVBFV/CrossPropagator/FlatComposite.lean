/-
The cone form of a half-space and its products over a seam.
-/
import Canon.Lemmas.Manifold.WedgeAlgebra.ProductDetection
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.KernelComposition
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.Contraction
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The flat cross propagator

In a half-space the cone form at `v` is the determinant `det (v, ·)`.  For two vectors with heights
of one sign and a point of the seam the product of the cone forms at the differences, contracted
with the frame of the seam, is affine in that point, so it can be integrated over the seam against
two seam kernels.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.coneForm`: the cone form.
* `QuantisationTheory.BVBFV.CrossPropagator.coneProduct`: the contracted product of two of them.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.exists_affine_coneProduct`: the product along the seam is affine.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Function Manifold Manifold.WedgeAlgebra

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n : ℕ}

/-! ### Vectors of the half-space -/

/-- The horizontal part of a vector. -/
def horizontal : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i => v i.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- A vector of the seam as a horizontal vector. -/
def seamInclusion : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (Fin.cons 0 fun i => z i)
      map_add' := fun _ _ => by ext i; cases i using Fin.cases <;> simp
      map_smul' := fun _ _ => by ext i; cases i using Fin.cases <;> simp }

/-- The vertical unit vector. -/
def normalVector : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single 0 1

/-- The mirror at the seam. -/
def mirror : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (Fin.cons (-v 0) fun i => v i.succ)
      map_add' := fun _ _ => by
        ext i; cases i using Fin.cases <;> simp [add_comm]
      map_smul' := fun _ _ => by ext i; cases i using Fin.cases <;> simp }

/-- The components of a horizontal part. -/
@[simp] theorem horizontal_apply (v : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    horizontal v i = v i.succ :=
  rfl

/-- A seam vector has height zero. -/
@[simp] theorem seamInclusion_zero (z : EuclideanSpace ℝ (Fin n)) : seamInclusion z 0 = 0 :=
  rfl

/-- The components of a seam vector. -/
@[simp] theorem seamInclusion_succ (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    seamInclusion z i.succ = z i :=
  rfl

/-- The height of a mirrored vector. -/
@[simp] theorem mirror_zero (v : EuclideanSpace ℝ (Fin (n + 1))) : mirror v 0 = -v 0 :=
  rfl

/-- The other components of a mirrored vector. -/
@[simp] theorem mirror_succ (v : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    mirror v i.succ = v i.succ :=
  rfl

/-- The vertical vector has height one. -/
@[simp] theorem normalVector_zero : (normalVector : EuclideanSpace ℝ (Fin (n + 1))) 0 = 1 := by
  simp [normalVector]

/-- The vertical vector has no other component. -/
@[simp] theorem normalVector_succ (i : Fin n) :
    (normalVector : EuclideanSpace ℝ (Fin (n + 1))) i.succ = 0 := by
  simp [normalVector, Fin.succ_ne_zero]

/-! ### The round form -/

/-- The form `η ↦ det (v, η)`, linear in `v`. -/
def coneForm : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin n]→L[ℝ] ℝ :=
  (AngularForm.detForm (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis).curryLeft

/-- The value as a determinant. -/
theorem coneForm_apply (v : EuclideanSpace ℝ (Fin (n + 1)))
    (η : Fin n → EuclideanSpace ℝ (Fin (n + 1))) :
    coneForm v η = Matrix.det (Matrix.of fun i j =>
      (Fin.cons v η : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) j i) :=
  rfl

/-- At a vertical vector the form is the height times the determinant of the horizontal parts. -/
theorem coneForm_smul_normalVector (h : ℝ) :
    coneForm (h • normalVector : EuclideanSpace ℝ (Fin (n + 1))) =
      h • (AngularForm.detForm (Pi.basisFun ℝ (Fin n))).compContinuousLinearMap
        ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp horizontal) := by
  refine ContinuousAlternatingMap.ext fun η => ?_
  rw [coneForm_apply, Matrix.det_succ_column_zero, Fin.sum_univ_succ,
    Finset.sum_eq_zero (fun i _ => by simp), add_zero]
  simp only [ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, AngularForm.detForm_apply,
    Basis.det_apply, smul_eq_mul]
  congr 1
  simp

/-- The form at `v` vanishes when one argument is a multiple of `v`. -/
theorem coneForm_eq_zero_of_eq {v : EuclideanSpace ℝ (Fin (n + 1))}
    {η : Fin n → EuclideanSpace ℝ (Fin (n + 1))} (i : Fin n) (c : ℝ) (h : η i = c • v) :
    coneForm v η = 0 := by
  set δ := (AngularForm.detForm (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis).toAlternatingMap
  show δ (Fin.cons v η) = 0
  set u : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := Fin.cons v η with hu
  have hu' : Function.update u i.succ (c • v) = u := by
    have hi : u i.succ = c • v := by simp [u, h]
    rw [← hi, update_eq_self]
  rw [← hu', AlternatingMap.map_update_smul,
    δ.map_eq_zero_of_eq _ (i := 0) (j := i.succ)
      (by simp [u, update_of_ne (Fin.succ_ne_zero i).symm])
      (Fin.succ_ne_zero i).symm, smul_zero]

/-- The forms at vectors with a common horizontal part add their heights. -/
theorem coneForm_add_heights (t s : ℝ) (c : EuclideanSpace ℝ (Fin n))
    (a b : Fin n → EuclideanSpace ℝ (Fin (n + 1))) (h : ∀ i, horizontal (a i) = horizontal (b i)) :
    coneForm (t • normalVector + seamInclusion c) a +
        coneForm (s • normalVector + seamInclusion c) b
      = coneForm ((t + s) • normalVector + seamInclusion c)
          fun i => a i + b i 0 • normalVector := by
  simp only [coneForm_apply]
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j =>
    (Fin.cons (t • normalVector + seamInclusion c) a :
      Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) j i
  set u : Fin (n + 1) → ℝ := fun j =>
    (Fin.cons (s • normalVector + seamInclusion c) b :
      Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) j 0
  have h1 : ∀ i j, a j (Fin.succ i) = b j i.succ := fun i j => by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) (h j)
    simpa using this
  have hN : (Matrix.of fun i j => (Fin.cons (s • normalVector + seamInclusion c) b :
      Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) j i) = M.updateRow 0 u := by
    ext i j
    induction i using Fin.cases with
    | zero => simp [u]
    | succ i =>
      rw [Matrix.updateRow_ne (Fin.succ_ne_zero i)]
      induction j using Fin.cases with
      | zero => simp [M]
      | succ j => simp [M, h1]
  rw [hN, ← Matrix.updateRow_eq_self M 0, Matrix.updateRow_idem, ← Matrix.det_updateRow_add]
  congr 1
  ext i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp [M, u]
    | succ j => simp [M, u]
  | succ i =>
    rw [Matrix.updateRow_ne (Fin.succ_ne_zero i)]
    induction j using Fin.cases with
    | zero => simp [M]
    | succ j => simp [M]

/-! ### The contracted product -/

/-- Pulling back commutes with sums. -/
theorem add_precomp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {q : ℕ} (a b : F [⋀^Fin q]→L[ℝ] ℝ) (A : E →L[ℝ] F) :
    (a + b).compContinuousLinearMap A =
      a.compContinuousLinearMap A + b.compContinuousLinearMap A :=
  ContinuousAlternatingMap.ext fun _ => rfl

/-- Pulling back commutes with multiples. -/
theorem smul_precomp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {q : ℕ} (r : ℝ) (a : F [⋀^Fin q]→L[ℝ] ℝ) (A : E →L[ℝ] F) :
    (r • a).compContinuousLinearMap A = r • a.compContinuousLinearMap A :=
  ContinuousAlternatingMap.ext fun _ => rfl

/-- The standard frame of the seam. -/
def seamFrame (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i 1

/-- The motion of the pair of the first point and the seam point, of the seam point less that. -/
def firstVelocity : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ×
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  seamInclusion.comp (ContinuousLinearMap.snd ℝ _ _) -
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)

/-- The motion of the second point less the seam point. -/
def secondVelocity : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ×
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _) -
    seamInclusion.comp (ContinuousLinearMap.snd ℝ _ _)

/-- The product of the forms at two vectors, contracted with the frame of the seam. -/
def coneProduct (v w : EuclideanSpace ℝ (Fin (n + 1))) :
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ :=
  secondSlot (wedgeAt ((coneForm v).compContinuousLinearMap firstVelocity)
    ((coneForm w).compContinuousLinearMap secondVelocity)) seamFrame

/-- Vectors of a family may be moved along the others. -/
theorem map_add_span {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q r : ℕ}
    (ω : E [⋀^Fin (q + r)]→L[ℝ] ℝ) (v : Fin q → E) (w : Fin r → E) (x : Fin q → E)
    (hx : ∀ i, x i ∈ Submodule.span ℝ (Set.range w)) :
    ω (Fin.append (v + x) w) = ω (Fin.append v w) := by
  classical
  suffices h : ∀ s : Finset (Fin q),
      ω (Fin.append (fun i => if i ∈ s then v i + x i else v i) w) = ω (Fin.append v w) by
    simpa [Pi.add_def] using h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    set u : Fin (q + r) → E := Fin.append (fun i => if i ∈ s then v i + x i else v i) w with hu
    have hnew : Fin.append (fun i => if i ∈ insert a s then v i + x i else v i) w =
        update u (Fin.castAdd r a) (u (Fin.castAdd r a) + x a) := by
      funext k
      induction k using Fin.addCases with
      | left i =>
        by_cases hi : i = a
        · subst hi; simp [u, ha]
        · simp [u, hi]
      | right j =>
        have : Fin.natAdd q j ≠ Fin.castAdd r a := fun h => by
          have := congrArg Fin.val h
          simp at this; omega
        simp [u, update_of_ne this]
    rw [hnew, ω.map_update_add, update_eq_self, ih]
    refine add_eq_left.2 (Submodule.span_induction
      (p := fun y _ => ω (update u (Fin.castAdd r a) y) = 0)
      ?_ ?_ ?_ ?_ (hx a))
    · rintro _ ⟨j, rfl⟩
      have hne : Fin.castAdd r a ≠ Fin.natAdd q j := fun h => by
        have := congrArg Fin.val h
        simp at this; omega
      exact ω.toAlternatingMap.map_eq_zero_of_eq _ (i := Fin.castAdd r a) (j := Fin.natAdd q j)
        (by simp [u, update_of_ne hne.symm]) hne
    · exact ω.map_coord_zero (i := Fin.castAdd r a) (by simp)
    · exact fun y z _ _ hy hz => by rw [ω.map_update_add, hy, hz, add_zero]
    · exact fun c y _ hy => by rw [ω.map_update_smul, hy, smul_zero]

/-- Every vector of the seam is a combination of the frame. -/
theorem mem_span_seamFrame (z : EuclideanSpace ℝ (Fin n)) :
    ((0 : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))), z) ∈
      Submodule.span ℝ (Set.range fun j => ((0 : EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1))), seamFrame (n := n) j)) := by
  have h : ((0 : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))), z) =
      ∑ j, z j • ((0 : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))),
        seamFrame j) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · ext i
      simp [seamFrame, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- A product of forms vanishing on a common argument vanishes on it. -/
theorem wedgeAt_eq_zero_of_common {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    {a : E [⋀^Fin p]→L[ℝ] ℝ} {b : E [⋀^Fin q]→L[ℝ] ℝ} {u : E}
    (ha : ∀ v i, v i = u → a v = 0) (hb : ∀ v i, v i = u → b v = 0) {v : Fin (p + q) → E}
    {k : Fin (p + q)} (hk : v k = u) : wedgeAt a b v = 0 := by
  rw [wedgeAt_apply]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_)
  obtain ⟨j, hj⟩ := σ.surjective k
  induction j using Fin.addCases with
  | left i => exact mul_eq_zero_of_left (ha _ i (by simp [hj, hk])) _
  | right i => exact mul_eq_zero_of_right _ (hb _ i (by simp [hj, hk]))

/-- The product at one horizontal vector and its negative vanishes. -/
theorem coneProduct_seamInclusion_self (a : EuclideanSpace ℝ (Fin n)) :
    coneProduct (seamInclusion a) (seamInclusion a) = 0 := by
  refine ContinuousAlternatingMap.ext fun ξ => ?_
  rw [coneProduct, secondSlot_apply]
  show _ = (0 : ℝ)
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero, wedgeAt_apply]
    simp [altSum]
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (PiLp.ext fun i => h i)
  set Ω := wedgeAt ((coneForm (seamInclusion a)).compContinuousLinearMap firstVelocity)
    ((coneForm (seamInclusion a)).compContinuousLinearMap secondVelocity)
  set u := pairFrame ξ (seamFrame (n := n))
  set u₀ : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ×
    EuclideanSpace ℝ (Fin n) := (0, a)
  have hzero : Ω (update u (Fin.natAdd n j) u₀) = 0 := wedgeAt_eq_zero_of_common (u := u₀)
    (k := Fin.natAdd n j)
    (fun v i hv => by
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      exact coneForm_eq_zero_of_eq i 1 (by simp [hv, u₀, firstVelocity]))
    (fun v i hv => by
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      exact coneForm_eq_zero_of_eq i (-1) (by simp [hv, u₀, secondVelocity]))
    (update_self _ _ _)
  have hf : ∀ i, u (Fin.natAdd n i) = (0, seamFrame i) := fun i => by
    simp only [u, pairFrame, Fin.append_right]
  have hsum : u₀ = ∑ i, a i • u (Fin.natAdd n i) := by
    simp only [hf]
    refine Prod.ext ?_ ?_
    · simp [u₀, Prod.fst_sum]
    · ext i
      simp [u₀, seamFrame, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have hexpand : Ω (update u (Fin.natAdd n j) (∑ i, a i • u (Fin.natAdd n i))) =
      ∑ i, a i * Ω (update u (Fin.natAdd n j) (u (Fin.natAdd n i))) := by
    simp only [← ContinuousAlternatingMap.coe_toAlternatingMap, AlternatingMap.map_update_sum,
      AlternatingMap.map_update_smul, smul_eq_mul]
  rw [hsum, hexpand, Finset.sum_eq_single j] at hzero
  · rw [update_eq_self] at hzero
    exact (mul_eq_zero.1 hzero).resolve_left hj
  · intro i _ hij
    refine mul_eq_zero_of_right _ (Ω.toAlternatingMap.map_eq_zero_of_eq _
      (i := Fin.natAdd n j) (j := Fin.natAdd n i) ?_ fun h => hij (Fin.natAdd_injective n n h).symm)
    rw [update_self, update_of_ne fun h => hij (Fin.natAdd_injective n n h)]
  · simp

/-- The determinant of the horizontal parts times any form, on sheared vectors and the frame. -/
theorem wedgeAt_det_horizontal
    (π : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ×
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hπ : ∀ z, π (0, z) = z)
    (b : ((EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ×
      EuclideanSpace ℝ (Fin n)) [⋀^Fin n]→L[ℝ] ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    wedgeAt b ((AngularForm.detForm (Pi.basisFun ℝ (Fin n))).compContinuousLinearMap
        ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp π))
        (pairFrame ξ seamFrame) =
      b fun i => (ξ i, -π (ξ i, 0)) := by
  have hπx : ∀ x z, π (x, z) = π (x, 0) + z := fun x z => by
    conv_rhs => rw [← hπ z, ← map_add]
    simp
  have h := map_add_span (wedgeAt b ((AngularForm.detForm (Pi.basisFun ℝ
      (Fin n))).compContinuousLinearMap ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp
        π))) (fun i => (ξ i, (0 : EuclideanSpace ℝ (Fin n))))
    (fun j => ((0 : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))), seamFrame j))
    (fun i => (0, -π (ξ i, 0))) fun i => mem_span_seamFrame _
  refine h.symm.trans ?_
  refine (wedgeAt_det_right _ b _ _ (fun i => ?_) fun i => ?_).trans
    (congrArg b (funext fun i => by simp))
  · rw [ContinuousLinearMap.comp_apply, hπ]
    exact (funext fun k => by simp [seamFrame, Pi.single_apply])
  · rw [ContinuousLinearMap.comp_apply, Pi.add_apply, Prod.mk_add_mk, add_zero, zero_add, hπx,
      add_neg_cancel, map_zero]

/-- A sign written out in both orders of a product of two forms of degree `n`. -/
theorem wedgeAt_comm_frame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E [⋀^Fin n]→L[ℝ] ℝ) (v : Fin (n + n) → E) :
    wedgeAt a b v = (-1) ^ n * wedgeAt b a v := by
  rw [wedgeAt_comm, smul_eq_mul, finCongr_refl]
  refine congrArg₂ (· * ·) ?_ rfl
  rcases Nat.even_or_odd n with h | h
  · rw [(h.mul_right n).neg_one_pow, h.neg_one_pow]
  · rw [(h.mul h).neg_one_pow, h.neg_one_pow]

/-- **The product with the first vector vertical.** -/
theorem coneProduct_normalVector_left (h : ℝ) (w : EuclideanSpace ℝ (Fin (n + 1)))
    (ξ : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    coneProduct (h • normalVector) w ξ =
      (-1) ^ n * h * coneForm w fun i => (ξ i).2 - seamInclusion (horizontal (ξ i).1) := by
  rw [coneProduct, secondSlot_apply, wedgeAt_comm_frame, coneForm_smul_normalVector,
    smul_precomp, wedgeAt_smul_right,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← mul_assoc]
  refine congrArg ((-1 : ℝ) ^ n * h * ·) ?_
  refine (wedgeAt_det_horizontal (horizontal.comp firstVelocity) (fun z => ?_) _ ξ).trans ?_
  · ext i; simp [firstVelocity]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine congrArg (coneForm w) (funext fun i => ?_)
  simp [secondVelocity, firstVelocity]

/-- **The product with the second vector vertical.** -/
theorem coneProduct_normalVector_right (h : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1)))
    (ξ : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    coneProduct v (h • normalVector) ξ =
      (-1) ^ n * h * coneForm v fun i => seamInclusion (horizontal (ξ i).2) - (ξ i).1 := by
  have hneg : (coneForm (h • normalVector : EuclideanSpace ℝ (Fin (n + 1)))).compContinuousLinearMap
        secondVelocity = (-1 : ℝ) ^ n •
      (coneForm (h • normalVector)).compContinuousLinearMap (-secondVelocity) := by
    refine ContinuousAlternatingMap.ext fun η => ?_
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have h1 := ((coneForm (h • normalVector :
      EuclideanSpace ℝ (Fin (n + 1))))).toMultilinearMap.map_smul_univ
        (fun _ : Fin n => (-1 : ℝ)) fun i => secondVelocity (η i)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, neg_one_smul,
      smul_eq_mul] at h1
    rw [show ⇑(-secondVelocity) ∘ η = fun i => -secondVelocity (η i) from rfl]
    erw [h1]
    rw [← mul_assoc, ← pow_add, Even.neg_one_pow ⟨n, rfl⟩, one_mul]
    rfl
  rw [coneProduct, secondSlot_apply, hneg, coneForm_smul_normalVector,
    smul_precomp, wedgeAt_smul_right, wedgeAt_smul_right,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    smul_eq_mul, ← mul_assoc]
  refine congrArg ((-1 : ℝ) ^ n * h * ·) ?_
  refine (wedgeAt_det_horizontal (horizontal.comp (-secondVelocity)) (fun z => ?_) _ ξ).trans ?_
  · ext i; simp [secondVelocity]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine congrArg (coneForm v) (funext fun i => ?_)
  simp [secondVelocity, firstVelocity]

/-! ### The integral -/

/-- A vector is its height and its horizontal part. -/
theorem eq_height_add_horizontal (v : EuclideanSpace ℝ (Fin (n + 1))) :
    v = v 0 • normalVector + seamInclusion (horizontal v) := by
  ext i
  induction i using Fin.cases <;> simp

/-- The product is additive and homogeneous in both vectors. -/
theorem coneProduct_linear :
    (∀ u v w : EuclideanSpace ℝ (Fin (n + 1)),
      coneProduct (u + v) w = coneProduct u w + coneProduct v w) ∧
    (∀ u v w : EuclideanSpace ℝ (Fin (n + 1)),
      coneProduct u (v + w) = coneProduct u v + coneProduct u w) ∧
    (∀ (r : ℝ) (u v : EuclideanSpace ℝ (Fin (n + 1))),
      coneProduct (r • u) v = r • coneProduct u v ∧
        coneProduct u (r • v) = r • coneProduct u v) := by
  refine ⟨fun u v w => ?_, fun u v w => ?_, fun r u v => ⟨?_, ?_⟩⟩ <;>
  · ext ξ
    simp only [coneProduct, map_add, map_smul, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, secondSlot_apply,
      add_precomp,
      smul_precomp, wedgeAt_add_left, wedgeAt_add_right,
      wedgeAt_smul_left, wedgeAt_smul_right]

/-- The product along the seam is affine. -/
theorem exists_affine_coneProduct (t s : ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    ∃ Φ : EuclideanSpace ℝ (Fin n) →ᴬ[ℝ]
        (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ,
      ∀ a, Φ a = coneProduct ((-t) • normalVector + seamInclusion a)
        (s • normalVector + seamInclusion (c - a)) := by
  obtain ⟨hl, hr, hs⟩ := coneProduct_linear (n := n)
  set w₀ := s • (normalVector : EuclideanSpace ℝ (Fin (n + 1))) + seamInclusion c
  set v₀ := (-t) • (normalVector : EuclideanSpace ℝ (Fin (n + 1)))
  set L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ :=
    { toFun := fun a => coneProduct (seamInclusion a) w₀ - coneProduct v₀ (seamInclusion a)
      map_add' := fun a b => by simp only [map_add, hl, hr]; abel
      map_smul' := fun r a => by
        simp only [map_smul, (hs _ _ _).1, (hs _ _ _).2, RingHom.id_apply, smul_sub] }
  refine ⟨(LinearMap.toContinuousLinearMap L).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ _ (coneProduct v₀ w₀), fun a => ?_⟩
  show coneProduct (seamInclusion a) w₀ - coneProduct v₀ (seamInclusion a) + coneProduct v₀ w₀ =
    coneProduct (v₀ + seamInclusion a) _
  have hkey : ∀ v w z : EuclideanSpace ℝ (Fin (n + 1)), coneProduct z z = 0 →
      coneProduct (v + z) (w + (-1 : ℝ) • z) =
        coneProduct z w - coneProduct v z + coneProduct v w := fun v w z hzz => by
    rw [hl, hr, hr, (hs _ _ _).2, (hs _ _ _).2, hzz]
    module
  rw [show s • (normalVector : EuclideanSpace ℝ (Fin (n + 1))) + seamInclusion (c - a) =
      w₀ + (-1 : ℝ) • seamInclusion a by simp only [w₀, map_sub]; module,
    hkey v₀ w₀ _ (coneProduct_seamInclusion_self a)]

end QuantisationTheory.BVBFV.CrossPropagator
