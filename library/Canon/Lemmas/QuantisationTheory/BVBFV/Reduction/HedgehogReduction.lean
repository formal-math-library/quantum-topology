/-
Smaller spaces of residual fields are the bases of hedgehog fibrations.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Composition
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.DualClasses
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Hedgehog
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.Exponential

/-!
# Smaller spaces of residual fields and hedgehog fibrations

A matrix exhibits a smaller space of residual fields inside a larger one exactly if it is the
section, orthogonal to the fibres, of a hedgehog fibration of the odd symplectic spaces of residual
fields along which the action is a sum and closed fields keep their classes.

## Main definitions

* `QuantisationTheory.BVBFV.residualPart`, `QuantisationTheory.BVBFV.residualForm`: residual fields and
  their odd symplectic form.

## Main results

* `QuantisationTheory.BVBFV.isResidualReduction_iff_isHedgehog`: reductions and hedgehog fibrations.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P) (ι : Type)

/-- The residual fields of degree `g` with `|ι|` components: the coefficients of their `A`-fields
(`true`) and of their `B`-fields (`false`) in the forms of the space `W`. -/
def residualPart (g : ℤ) : Submodule ℝ (Bool × ι × W.Res → ℝ) where
  carrier := {v | ∀ y, coordinateDegree W.deg y ≠ g → v y = 0}
  add_mem' hv hw y hy := by simp [hv y hy, hw y hy]
  zero_mem' _ _ := rfl
  smul_mem' c v hv y hy := by simp [hv y hy]

/-- A unit vector is homogeneous. -/
theorem single_mem_residualPart (y : Bool × ι × W.Res) (c : ℝ) :
    Pi.single y c ∈ residualPart W ι (coordinateDegree W.deg y) :=
  fun _ hz => Pi.single_eq_of_ne (fun e => hz (congrArg _ e)) _

variable [Fintype ι]

/-- The odd symplectic form on residual fields. -/
def residualForm (g h : ℤ) : residualPart W ι g →ₗ[ℝ] residualPart W ι h →ₗ[ℝ] ℝ :=
  (pairingForm W.deg n).domRestrict₁₂ _ _

variable {W ι}

/-- A vector that is orthogonal to all homogeneous vectors is zero. -/
theorem eq_zero_of_forall_residualPart {v : Bool × ι × W.Res → ℝ}
    (h : ∀ g, ∀ w ∈ residualPart W ι g, coordinatePairing n W.deg v w = 0) : v = 0 := by
  refine eq_zero_of_coordinatePairing_eq_zero (n := n) W.deg fun w => ?_
  rw [← pairingForm_apply, pi_eq_sum_univ' w, map_sum]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [map_smul, pairingForm_apply]
  exact mul_eq_zero_of_right _ (h _ _ (single_mem_residualPart W ι y 1))

theorem isOddSymplectic_residualForm : IsOddSymplectic (residualForm W ι) := by
  refine ⟨fun g => inferInstance, (Set.finite_range (coordinateDegree (ι := ι) W.deg)).subset
    fun g ⟨v, w, hvw⟩ => ?_, fun g h hgh => LinearMap.ext₂ fun v w =>
      coordinatePairing_eq_zero n W.deg hgh v.2 w.2,
    fun g h v w => coordinatePairing_symm W.deg _ _,
    fun g v hv => Subtype.ext (eq_zero_of_forall_residualPart fun h w hw => hv h ⟨w, hw⟩)⟩
  by_contra hg
  exact hvw (Subtype.ext (funext fun y => (v.2 y fun e => hg ⟨y, e⟩).trans
    (w.2 y fun e => hg ⟨y, e⟩).symm))

variable {W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ}

/-- The image of a vector in coordinates. -/
theorem vecMul_reductionMatrix_apply (x : Bool × ι × W'.Res → ℝ) (k : Bool) (i : ι) (r : W.Res) :
    (x ᵥ* reductionMatrix W W' ι M) (k, i, r) = ∑ t, x (k, i, t) * M k t r := by
  simp only [Matrix.vecMul, dotProduct, reductionMatrix, Matrix.of_apply, componentMatrix,
    Fintype.sum_prod_type, mul_ite, mul_zero]
  rw [Finset.sum_eq_single k (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero
      fun _ _ => if_neg fun h => hb h.1) fun h => absurd (Finset.mem_univ _) h,
    Finset.sum_eq_single i (fun b _ hb => Finset.sum_eq_zero fun _ _ => if_neg fun h => hb h.2)
      fun h => absurd (Finset.mem_univ _) h]
  simp

/-- The dual of a matrix between spaces of residual fields in coordinates. -/
theorem mulVec_reductionMatrix_apply (v : Bool × ι × W.Res → ℝ) (k : Bool) (i : ι) (t : W'.Res) :
    (reductionMatrix W W' ι M *ᵥ v) (k, i, t) = ∑ r, M k t r * v (k, i, r) := by
  simp only [Matrix.mulVec, dotProduct, reductionMatrix, Matrix.of_apply, componentMatrix,
    Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single k (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero
      fun _ _ => if_neg fun h => hb h.1.symm) fun h => absurd (Finset.mem_univ _) h,
    Finset.sum_eq_single i (fun b _ hb => Finset.sum_eq_zero fun _ _ =>
      if_neg fun h => hb h.2.symm) fun h => absurd (Finset.mem_univ _) h]
  simp

/-- The adjoint of the zero section. -/
theorem coordinatePairing_vecMul_left (hM : ∀ k t r, W.deg r ≠ W'.deg t → M k t r = 0)
    (x : Bool × ι × W'.Res → ℝ) (v : Bool × ι × W.Res → ℝ) :
    coordinatePairing n W.deg (x ᵥ* reductionMatrix W W' ι M) v =
      coordinatePairing n W'.deg x (reductionMatrix W W' ι (fun k => M (!k)) *ᵥ v) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [vecMul_reductionMatrix_apply, mulVec_reductionMatrix_apply, Bool.not_false,
    Bool.not_true, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  refine congrArg₂ (· + ·) ?_ ?_ <;> rw [Finset.sum_comm] <;>
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_ <;>
    by_cases hr : W.deg r = W'.deg t <;> first | (rw [hr]; ring) | simp [hM _ t r hr]

/-- The map of residual fields with a given zero section, in one degree. -/
def fibration (hM : ∀ k t r, W.deg r ≠ W'.deg t → M k t r = 0) (g : ℤ) :
    residualPart W ι g →ₗ[ℝ] residualPart W' ι g :=
  (reductionMatrix W W' ι fun k => M (!k)).mulVecLin.restrict fun v hv x hx => by
    obtain ⟨k, i, t⟩ := x
    rw [Matrix.mulVecLin_apply, mulVec_reductionMatrix_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : W.deg r = W'.deg t
    · rw [hv _ fun e => hx (e ▸ by simp [coordinateDegree, hr]), mul_zero]
    · rw [hM _ t r hr, zero_mul]

/-- The zero section, in one degree. -/
def zeroSection (hM : ∀ k t r, W.deg r ≠ W'.deg t → M k t r = 0) (g : ℤ) :
    residualPart W' ι g →ₗ[ℝ] residualPart W ι g :=
  (reductionMatrix W W' ι M).vecMulLinear.restrict fun v hv x hx => by
    obtain ⟨k, i, r⟩ := x
    rw [Matrix.vecMulLinear_apply, vecMul_reductionMatrix_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases hr : W.deg r = W'.deg t
    · rw [hv _ fun e => hx (e ▸ by simp [coordinateDegree, hr]), zero_mul]
    · rw [hM _ t r hr, mul_zero]

/-- The two maps are adjoint. -/
theorem residualForm_zeroSection (hM : ∀ k t r, W.deg r ≠ W'.deg t → M k t r = 0) {g h : ℤ}
    (x : residualPart W' ι g) (v : residualPart W ι h) :
    residualForm W ι g h (zeroSection hM g x) v = residualForm W' ι g h x (fibration hM h v) :=
  coordinatePairing_vecMul_left hM x.1 v.1

section Reduction

variable (hM : IsResidualReduction W W' M)
include hM

/-- A closed `A`-field and its image have the same class. -/
theorem classA_eq_of_projection {q : ℕ} {a : W.Res → ℝ} (ha : IsHomogeneous W q a)
    {α α' : P.closedA q} (hα : α.1 = formA W q a) (hα' : α'.1 = formA W' q (projection M a)) :
    P.classA q α = P.classA q α' := by
  have hcyc : a ∈ cycles W q :=
    ⟨ha, differentialA_eq_zero_of_closed ha α fun x w => by rw [hα]; exact formA_apply W q a x w⟩
  have hp : projection M a ∈ cycles W' q :=
    ⟨isHomogeneous_projection hM ha, by rw [← projection_differentialA hM, hcyc.2, map_zero]⟩
  obtain ⟨hmem, heq⟩ := classA_embedding hM ⟨_, hp⟩
  obtain ⟨c, hc, -, hcd⟩ := exists_primitive_of_projection_eq_zero hM (sub_mem hcyc hmem)
    (by rw [map_sub, projection_embedding hM, sub_self])
  have h0 : P.classA q (cycleForm W q ((⟨a, hcyc⟩ : cycles W q) - ⟨_, hmem⟩)) = 0 := by
    cases q with
    | zero =>
      rw [show (⟨a, hcyc⟩ : cycles W 0) - ⟨_, hmem⟩ = 0 from Subtype.ext (hcd.symm.trans (by
        rw [show c = 0 from funext fun r => hc r (Nat.succ_ne_zero _), map_zero]; rfl)),
        map_zero, map_zero]
    | succ q =>
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨formA W q c,
        (extDeriv_formA W q c fun r hr => hc r (by omega)).trans ?_⟩
      rw [hcd]
      rfl
  rw [map_sub, map_sub, sub_eq_zero, heq] at h0
  rw [show α = cycleForm W q ⟨a, hcyc⟩ from Subtype.ext hα, h0]
  exact congrArg _ (Subtype.ext hα'.symm)

/-- A closed `B`-field and its image have the same class. -/
theorem classB_eq_of_projection {q : ℕ} {b : W.Res → ℝ} {β β' : P.closedB q}
    (hβ : β.1 = formB W q b) (hβ' : β'.1 = formB W' q fun t => ∑ r, M true t r * b r) :
    P.classB q β = P.classB q β' := by
  by_cases hq : n + 1 < q
  · exact (P.cohomologyB_eq_zero hq _).trans (P.cohomologyB_eq_zero hq _).symm
  obtain ⟨p, hp, rfl⟩ : ∃ p, p ≤ n + 1 ∧ q = n + 1 - p := ⟨n + 1 - q, by omega, by omega⟩
  refine sub_eq_zero.1 (eq_zero_of_classPairing_right P (p := p) (by omega) _ fun y => ?_)
  obtain ⟨a, rfl⟩ := surjective_classA_cycleForm W' p y
  obtain ⟨hmem, heq⟩ := classA_embedding hM a
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  show classPairing P p _ (P.classB _ β) (P.classA p (cycleForm W' p a)) =
    classPairing P p _ (P.classB _ β') (P.classA p (cycleForm W' p a))
  conv_lhs => rw [← heq]
  rw [classPairing_apply, classPairing_apply, hβ, hβ']
  refine (wedgeIntegral_form W hp _ b hmem.1).trans
    (Eq.trans ?_ (wedgeIntegral_form W' hp a.1 _ a.2.1).symm)
  simp only [embedding_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Reductions are hedgehog fibrations.** -/
theorem isHedgehog_fibration :
    IsHedgehog (residualForm W ι) (residualForm W' ι) (fibration (ι := ι) hM.1) :=
  (isHedgehog_iff_exists_adjoint isOddSymplectic_residualForm isOddSymplectic_residualForm).2
    ⟨zeroSection hM.1, fun _ _ x y => (coordinatePairing_vecMul hM x.1 y.1).1,
      fun _ _ => residualForm_zeroSection hM.1⟩

/-- The action does not couple the zero section and the fibre. -/
theorem actionForm_vecMul_eq_zero {g : ℤ} {u : residualPart W ι g} (hu : fibration hM.1 g u = 0)
    (x : Bool × ι × W'.Res → ℝ) :
    actionForm W (x ᵥ* reductionMatrix W W' ι M) u.1 = 0 ∧
      actionForm W u.1 (x ᵥ* reductionMatrix W W' ι M) = 0 := by
  have horth : ∀ y, coordinatePairing n W.deg u.1 (componentMatrix ι M y) = 0 := fun y => by
    have h : Pi.single y 1 ᵥ* reductionMatrix W W' ι M = componentMatrix ι M y :=
      Matrix.single_one_vecMul _ _
    rw [← h, coordinatePairing_symm W.deg, coordinatePairing_vecMul_left hM.1]
    exact (congrArg (coordinatePairing n W'.deg _) (congrArg Subtype.val hu)).trans
      (map_zero (pairingForm W'.deg n _))
  have h := actionValue_image_eq_zero (m := 1) (de := fun _ => g) (e := fun _ => u.1) hM
    (fun _ => u.2) (fun _ => horth) 0
  exact ⟨(bilin_vecMul _ _ _).2.trans (Finset.sum_eq_zero fun y _ => by
      rw [actionForm_apply, (h y).1, mul_zero]),
    (bilin_vecMul _ _ _).1.trans (Finset.sum_eq_zero fun y _ => by
      rw [actionForm_apply, (h y).2, mul_zero])⟩

end Reduction

/-- The image of a vector of one kind and component. -/
theorem componentVector_vecMul (k : Bool) (i : ι) (a : W'.Res → ℝ) :
    componentVector k i a ᵥ* reductionMatrix W W' ι M =
      componentVector k i fun r => ∑ t, a t * M k t r := by
  funext ⟨k', j, r⟩
  rw [vecMul_reductionMatrix_apply]
  simp only [componentVector_apply]
  by_cases h : k' = k ∧ j = i
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [h]

/-- The dual image of a vector of one kind and component. -/
theorem mulVec_componentVector (k : Bool) (i : ι) (a : W.Res → ℝ) :
    reductionMatrix W W' ι (fun k => M (!k)) *ᵥ componentVector k i a =
      componentVector k i fun t => ∑ r, M (!k) t r * a r := by
  funext ⟨k', j, r⟩
  rw [mulVec_reductionMatrix_apply]
  simp only [componentVector_apply]
  by_cases h : k' = k ∧ j = i
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [h]

/-- A section of a hedgehog fibration that is orthogonal to the fibres is its adjoint. -/
theorem apply_eq_of_orthogonal_fibres {V V' : ℤ → Type} [∀ g, AddCommGroup (V g)]
    [∀ g, Module ℝ (V g)] [∀ g, AddCommGroup (V' g)] [∀ g, Module ℝ (V' g)]
    {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b' : ∀ g h, V' g →ₗ[ℝ] V' h →ₗ[ℝ] ℝ}
    {π : ∀ g, V g →ₗ[ℝ] V' g} (hπ : IsHedgehog b b' π) (hb : IsOddSymplectic b)
    (hb' : IsOddSymplectic b') {g : ℤ} {v : V g} (hv : ∀ h u, π h u = 0 → b g h v u = 0) {h : ℤ}
    (w : V h) : b g h v w = b' g h (π g v) (π h w) := by
  obtain ⟨Φ, hΦ, hΦπ⟩ := (isHedgehog_iff_exists_adjoint hb hb').1 hπ
  have h0 := hv h (w - Φ h (π h w)) (by rw [map_sub, apply_adjoint hb' hΦ hΦπ, sub_self])
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, hb.2.2.2.1, hΦπ, hb'.2.2.2.1]

/-- A hedgehog fibration with a section that is orthogonal to the fibres and given by a matrix is
given by the dual matrix. -/
theorem exists_fibration_eq_of_section [Nonempty ι]
    {π : ∀ g, residualPart W ι g →ₗ[ℝ] residualPart W' ι g}
    (hπ : IsHedgehog (residualForm W ι) (residualForm W' ι) π)
    (hs : ∀ g x, ∃ v, v.1 = x.1 ᵥ* reductionMatrix W W' ι M ∧ π g v = x ∧
      ∀ h u, π h u = 0 → residualForm W ι g h v u = 0) :
    ∃ hdeg : ∀ k t r, W.deg r ≠ W'.deg t → M k t r = 0,
      (∀ h w, π h w = fibration hdeg h w) ∧
        ∀ g x, fibration (ι := ι) hdeg g (zeroSection hdeg g x) = x := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hdeg : ∀ k t r, W.deg r ≠ W'.deg t → M k t r = 0 := fun k t r hr => by
    obtain ⟨v, hv, -⟩ := hs _ ⟨_, single_mem_residualPart W' ι (k, i, t) 1⟩
    have h := v.2 (k, i, r) fun e => hr (by cases k <;> simp [coordinateDegree] at e <;> omega)
    rw [hv, vecMul_reductionMatrix_apply] at h
    simpa [Pi.single_apply] using h
  have hπs : ∀ g x, π g (zeroSection hdeg g x) = x := fun g x => by
    obtain ⟨v, hv, hx, -⟩ := hs g x
    rwa [show zeroSection hdeg g x = v from Subtype.ext hv.symm]
  have hfib : ∀ h w, π h w = fibration hdeg h w := fun h w => by
    refine sub_eq_zero.1 (isOddSymplectic_residualForm.2.2.2.2 h _ fun g x => ?_)
    obtain ⟨v, hv, hx, h0⟩ := hs g x
    have h1 := apply_eq_of_orthogonal_fibres hπ isOddSymplectic_residualForm
      isOddSymplectic_residualForm h0 w
    rw [show v = zeroSection hdeg g x from Subtype.ext hv, residualForm_zeroSection, hπs] at h1
    rw [isOddSymplectic_residualForm.2.2.2.1, map_sub, ← h1, sub_self]
  exact ⟨hdeg, hfib, fun g x => (hfib _ _).symm.trans (hπs g x)⟩

/-- Matrices whose dual is a fibration along which the action is adjoint to that of the smaller
space, and which keep the classes of `A`-fields, exhibit a smaller space. -/
theorem isResidualReduction_of_fibration [Nonempty ι]
    (hdeg : ∀ k t r, W.deg r ≠ W'.deg t → M k t r = 0)
    (hs : ∀ g x, fibration (ι := ι) hdeg g (zeroSection hdeg g x) = x)
    (hact : ∀ g h (x : residualPart W' ι g) (w : residualPart W ι h),
      actionValue W (x.1 ᵥ* reductionMatrix W W' ι M) w.1 =
        actionValue W' x.1 (fibration hdeg h w).1)
    (hA : ∀ (q : ℕ) (a : W'.Res → ℝ) (α α' : P.closedA q), IsHomogeneous W' q a →
      α.1 = formA W q (fun r => ∑ t, a t * M true t r) → α'.1 = formA W' q a →
        P.classA q α = P.classA q α') :
    IsResidualReduction W W' M := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hact' : ∀ g h (x : residualPart W' ι g) (w : residualPart W ι h),
      actionValue W w.1 (x.1 ᵥ* reductionMatrix W W' ι M) =
        actionValue W' (fibration hdeg h w).1 x.1 := fun g h x w =>
    (actionValue_symm W _ _ w.2 (zeroSection hdeg g x).2).trans ((congrArg _ (hact g h x w)).trans
      (actionValue_symm W' _ _ (fibration hdeg h w).2 x.2).symm)
  have hcomp : ∀ {R : ResidualSpace P} k (a : R.Res → ℝ) {q : ℕ}, IsHomogeneous R q a →
      componentVector k i a ∈ residualPart R ι (if k then 1 - q else q - 2) :=
    fun k a _ ha y hy => componentVector_eq_zero k i ha y hy
  have hsingle : ∀ {R : ResidualSpace P} (r : R.Res), IsHomogeneous R (R.deg r) (Pi.single r 1) :=
    fun r s hs => Pi.single_eq_of_ne (fun e : s = r => hs (e ▸ rfl)) _
  have hrow : ∀ k t, (fun r => ∑ t', (Pi.single t (1 : ℝ) : W'.Res → ℝ) t' * M k t' r) = M k t :=
    fun k t => funext fun r => by simp [Pi.single_apply]
  have hcol : ∀ k s, (fun t => ∑ r, M k t r * (Pi.single s (1 : ℝ) : W.Res → ℝ) r) =
      fun t => M k t s := fun k s => funext fun t => by simp [Pi.single_apply]
  have hneg : ∀ p, actionSign n p ≠ 0 := fun p h => by simpa [h] using actionSign_mul_self n p
  have hpair : ∀ t t', ∑ r, M true t r * M false t' r = if t = t' then 1 else 0 := fun t t' => by
    have h : (reductionMatrix W W' ι (fun k => M (!k)) *ᵥ (componentVector true i
        (Pi.single t 1) ᵥ* reductionMatrix W W' ι M)) (true, i, t') =
      componentVector true i (Pi.single t 1) (true, i, t') :=
      congrArg (fun v => v.1 (true, i, t')) (hs _ ⟨_, hcomp true _ (hsingle t)⟩)
    rw [componentVector_vecMul, hrow, mulVec_componentVector] at h
    simpa [componentVector_apply, Pi.single_apply, mul_comm, eq_comm] using h
  have hD : ∀ t s, ∑ r, M true t r * W.differential r s =
      ∑ u, W'.differential t u * M true u s := fun t s => by
    have h : actionValue W (componentVector false i (Pi.single s 1))
        (componentVector true i (Pi.single t 1) ᵥ* reductionMatrix W W' ι M) =
      actionValue W' (reductionMatrix W W' ι (fun k => M (!k)) *ᵥ
        componentVector false i (Pi.single s 1)) (componentVector true i (Pi.single t 1)) :=
      hact' _ _ ⟨_, hcomp true _ (hsingle t)⟩ ⟨_, hcomp false _ (hsingle s)⟩
    rw [componentVector_vecMul, hrow, mulVec_componentVector, hcol,
      actionValue_false_true W i i fun r hr => hdeg true t r hr,
      actionValue_false_true W' i i (hsingle t), if_pos rfl, if_pos rfl] at h
    have h' := mul_left_cancel₀ (hneg _) h
    simpa [differentialA_apply, Pi.single_apply, mul_comm] using h'
  have hclass : ∀ (q : ℕ) (a : W'.Res → ℝ) (β' β : P.closedA q), (∀ t, W'.deg t ≠ q → a t = 0) →
      (∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        β'.1.1 x w = ∑ t, a t * wedgeValue [⟨W'.deg t, (W'.chi t).1 x⟩] w ∧
        β.1.1 x w = ∑ r, (∑ t, a t * M true t r) * wedgeValue [⟨W.deg r, (W.chi r).1 x⟩] w) →
      P.classA q β = P.classA q β' := fun q a β' β ha h =>
    hA q a β β' ha (relativeForms_ext fun x w => (h x w).2.trans (formA_apply W q _ x w).symm)
      (relativeForms_ext fun x w => (h x w).1.trans (formA_apply W' q a x w).symm)
  refine ⟨hdeg, hpair, hD, fun u s => ?_, hclass, fun q b β' β _ h =>
    classB_eq_of_classA_eq M (hdeg true) hpair hD hclass q b β' β h⟩
  have h : actionValue W (componentVector false i (Pi.single u 1) ᵥ* reductionMatrix W W' ι M)
      (componentVector true i (Pi.single s 1)) =
    actionValue W' (componentVector false i (Pi.single u 1)) (reductionMatrix W W' ι
      (fun k => M (!k)) *ᵥ componentVector true i (Pi.single s 1)) :=
    hact _ _ ⟨_, hcomp false _ (hsingle u)⟩ ⟨_, hcomp true _ (hsingle s)⟩
  rw [componentVector_vecMul, hrow, mulVec_componentVector, hcol, Bool.not_true,
    actionValue_false_true W i i (hsingle s), actionValue_false_true W' i i
      fun t ht => hdeg false t s (Ne.symm ht), if_pos rfl, if_pos rfl] at h
  have h' := mul_left_cancel₀ (hneg _) h
  simpa [differentialA_apply, Pi.single_apply, mul_comm] using h'

/-- **A smaller space of residual fields is the base of a hedgehog fibration**: `M` exhibits `W'`
inside `W` if and only if it is the section, orthogonal to the fibres, of a hedgehog fibration `π`
of the odd symplectic spaces of residual fields, such that the action is the sum of that of `W'` and
one on the fibre, and closed residual fields and their images under `π` have the same classes. -/
theorem isResidualReduction_iff_isHedgehog [Nonempty ι] :
    IsResidualReduction W W' M ↔ ∃ π : ∀ g, residualPart W ι g →ₗ[ℝ] residualPart W' ι g,
      IsHedgehog (residualForm W ι) (residualForm W' ι) π ∧
      (∀ g x, ∃ v, v.1 = x.1 ᵥ* reductionMatrix W W' ι M ∧ π g v = x ∧
        ∀ h u, π h u = 0 → residualForm W ι g h v u = 0) ∧
      (∀ g h (x : residualPart W' ι g) (y : residualPart W' ι h) u w, π g u = 0 → π h w = 0 →
        actionValue W (x.1 ᵥ* reductionMatrix W W' ι M + u.1)
            (y.1 ᵥ* reductionMatrix W W' ι M + w.1) =
          actionValue W' x.1 y.1 + actionValue W u.1 w.1) ∧
      ∀ (q : ℕ) (i : ι),
        (∀ (v : residualPart W ι (1 - q)) (α α' : P.closedA q),
          α.1 = formA W q (fun r => v.1 (true, i, r)) →
          α'.1 = formA W' q (fun t => (π _ v).1 (true, i, t)) → P.classA q α = P.classA q α') ∧
        ∀ (v : residualPart W ι (n - 1 - q)) (β β' : P.closedB q),
          β.1 = formB W q (fun r => v.1 (false, i, r)) →
          β'.1 = formB W' q (fun t => (π _ v).1 (false, i, t)) →
            P.classB q β = P.classB q β' := by
  constructor
  · intro hM
    have hdual : ∀ {g} (v : residualPart W ι g) k i, (fun t => (fibration hM.1 g v).1 (k, i, t)) =
        fun t => ∑ r, M (!k) t r * v.1 (k, i, r) :=
      fun v k i => funext fun t => mulVec_reductionMatrix_apply v.1 k i t
    refine ⟨fibration hM.1, isHedgehog_fibration hM, fun g x => ⟨zeroSection hM.1 g x, rfl,
      apply_adjoint isOddSymplectic_residualForm (b := residualForm W ι) (Φ := zeroSection hM.1)
        (fun _ _ x y => (coordinatePairing_vecMul hM x.1 y.1).1)
        (fun _ _ => residualForm_zeroSection hM.1) g x,
        fun h u hu => by rw [residualForm_zeroSection, hu, map_zero]⟩,
      fun g h x y u w hu hw => ?_, fun q i => ⟨fun v α α' hα hα' => ?_, fun v β β' hβ hβ' => ?_⟩⟩
    · have h1 := (actionForm_vecMul_eq_zero hM hu y.1).2
      have h2 := (actionForm_vecMul_eq_zero hM hw x.1).1
      have h3 := (coordinatePairing_vecMul (ι := ι) hM x.1 y.1).2
      rw [← actionForm_apply, LinearMap.map_add₂, map_add, map_add, h1, h2, zero_add, add_zero]
      exact congrArg (· + _) h3
    · refine classA_eq_of_projection hM (fun r hr => v.2 _ fun e => hr ?_) hα (hα'.trans ?_)
      · simp only [coordinateDegree, if_true] at e
        omega
      · rw [hdual]
        exact congrArg _ (funext fun t => ((projection_apply _ t).trans
          (Finset.sum_congr rfl fun r _ => mul_comm _ _)).symm)
    · exact classB_eq_of_projection hM hβ (hβ'.trans (by rw [hdual]; rfl))
  · rintro ⟨π, hπ, hs, hA, hC⟩
    obtain ⟨hdeg, hfib, hπs⟩ := exists_fibration_eq_of_section hπ hs
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine isResidualReduction_of_fibration hdeg hπs (fun g h x w => ?_)
      fun q a α α' ha hα hα' => ?_
    · have hw : π h (w - zeroSection hdeg h (fibration hdeg h w)) = 0 := by
        rw [hfib, map_sub, hπs, sub_self]
      have e : (fibration hdeg h w).1 ᵥ* reductionMatrix W W' ι M +
          (w - zeroSection hdeg h (fibration hdeg h w)).1 = w.1 := add_sub_cancel _ _
      have h1 := hA g h x (fibration hdeg h w) 0 _ (map_zero _) hw
      have h0 : ∀ v : Bool × ι × W.Res → ℝ, actionValue W 0 v = 0 := fun v => by
        simp [actionValue]
      rwa [e, Submodule.coe_zero, add_zero, h0, add_zero] at h1
    · have hx : componentVector true i a ∈ residualPart W' ι (1 - q) := fun y hy =>
        componentVector_eq_zero true i ha y hy
      refine (hC q i).1 (zeroSection hdeg _ ⟨_, hx⟩) α α'
        (hα.trans (congrArg _ (funext fun r => ?_))) (hα'.trans (congrArg _ (funext fun t => ?_)))
      · show _ = (componentVector true i a ᵥ* reductionMatrix W W' ι M) (true, i, r)
        rw [componentVector_vecMul, componentVector_apply, if_pos ⟨rfl, rfl⟩]
      · rw [hfib, hπs]
        exact ((componentVector_apply true i a (true, i, t)).trans (if_pos ⟨rfl, rfl⟩)).symm

end QuantisationTheory.BVBFV
