/-
The angular form at radius zero through a universal form, and its law under a reflection.
-/
import Canon.Lemmas.Manifold.AngularForm.AngularLocal

/-!
# The universal form of a flat edge

For data without translation the Thom form depends on the derivative of the projection only
through the motions `B ζ = leftInv A ∘ P' ζ` of the normal vectors, and is the pull-back along
them of a universal form on pairs of such a motion and a vertical one.  So is the polar form at
radius zero.  An isometry of a reflected tangent space which fixes the normal vectors and the bump
multiplies the universal forms by the determinant: this is the sign of a reflection of one
horizontal axis in a flat cluster, curvature included.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.universalThom`, `universalEdge`: the universal forms.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.radialValue_thomValue_eq`: the flat edge.
* `QuantisationTheory.BVBFV.ClusterLimit.universalEdge_reflect`: the sign of a reflection.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function Filter AngularForm
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n N : ℕ}

/-- Coordinate space. -/
abbrev Coord (m : ℕ) : Type :=
  EuclideanSpace ℝ (Fin m)


/-- The tangential coordinates of a motion `(B, β)` of normal vectors and of the point. -/
def universalSlot (A : Coord (n + 1) →L[ℝ] Coord N) (x : Coord N) :
    (Coord N →L[ℝ] Coord (n + 1)) × Coord N →L[ℝ] Coord (n + 1) :=
  leftInv A ∘L ContinuousLinearMap.snd ℝ _ (Coord N) -
    ContinuousLinearMap.apply ℝ (Coord (n + 1)) (x - rangeProj A x) ∘L
      ContinuousLinearMap.fst ℝ (Coord N →L[ℝ] Coord (n + 1)) (Coord N)

theorem universalSlot_apply (A : Coord (n + 1) →L[ℝ] Coord N) (x : Coord N)
    (p : (Coord N →L[ℝ] Coord (n + 1)) × Coord N) :
    universalSlot A x p = leftInv A p.2 - p.1 (x - rangeProj A x) :=
  rfl

/-- The integrand of the universal Thom form. -/
def universalIntegrand (g : (Coord N) → ℝ) (A : Coord (n + 1) →L[ℝ] Coord N) (u x : Coord N) :
    ((Coord N →L[ℝ] Coord (n + 1)) × Coord N) [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  (fibreBump (n + 1) (leftInv A x) * g (u + (x - rangeProj A x))) •
    (detForm (stdBasis (n + 1))).compContinuousLinearMap (universalSlot A x)

/-- The universal Thom form. -/
def universalThom (g : (Coord N) → ℝ) (A : Coord (n + 1) →L[ℝ] Coord N) (u : Coord N) :
    ((Coord N →L[ℝ] Coord (n + 1)) × Coord N) [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  ∫ x, universalIntegrand g A u x

/-- The universal form of a flat edge: the universal Thom form along the ray. -/
def universalEdge (g : (Coord N) → ℝ) (A : Coord (n + 1) →L[ℝ] Coord N) (u : Coord N) :
    ((Coord N →L[ℝ] Coord (n + 1)) × Coord N) [⋀^Fin n]→L[ℝ] ℝ :=
  radialValue (universalThom g A) 0 u

variable {g : (Coord N) → ℝ} {ε : ℝ} {A : Coord (n + 1) →L[ℝ] Coord N}

theorem norm_le_of_universalIntegrand_ne_zero (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε) {u x : (Coord N)}
    (h : universalIntegrand g A u x ≠ 0) : ‖x‖ ≤ 2 * ‖A‖ + ε + ‖u‖ := by
  have hw : weight g ((A, 0, 0, 0) : Jet (n + 1) N) u x ≠ 0 := fun h0 => h (by
    simp only [weight, normalPart, sub_zero] at h0
    simp [universalIntegrand, h0])
  simpa using norm_le_of_weight_ne_zero hε hw

theorem contDiff_universalIntegrand (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ ↿(universalIntegrand g A) := by
  have hn : ContDiff ℝ ∞ fun z : (Coord N) × Coord N => z.2 - rangeProj A z.2 := by fun_prop
  have hfb := contDiff_fibreBump (d := n + 1)
  refine ((hfb.comp (by fun_prop)).mul (hg.comp (contDiff_fst.add hn))).smul
    (Manifold.contDiff_alternating_compContinuousLinearMap.comp
      (contDiff_const.prodMk ?_))
  exact contDiff_const.sub (((ContinuousLinearMap.apply ℝ
    (Coord (n + 1))).contDiff.comp hn).clm_comp
    contDiff_const)

theorem integrable_universalIntegrand (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
    (u : Coord N) :
    Integrable (universalIntegrand g A u) :=
  ((contDiff_universalIntegrand hg).continuous.comp (continuous_const.prodMk continuous_id))
    |>.integrable_of_hasCompactSupport (HasCompactSupport.intro
      (isCompact_closedBall 0 (2 * ‖A‖ + ε + ‖u‖)) fun _ hx => by_contra fun h => hx
        (mem_closedBall_zero_iff.2 (norm_le_of_universalIntegrand_ne_zero hε h)))

theorem continuous_universalThom (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε) :
    Continuous (universalThom g A) := by
  have h := contDiffOn_integral (μ := (volume : Measure (Coord N))) (U := (univ : Set (Coord N)))
    (f := universalIntegrand g A) (R := fun u => 2 * ‖A‖ + ε + ‖u‖) isOpen_univ
    (contDiff_universalIntegrand hg).contDiffOn (by fun_prop)
    fun u _ x hx => norm_le_of_universalIntegrand_ne_zero hε hx
  exact continuousOn_univ.1 h.continuousOn

/-- Without translation the Thom form is the pull-back of the universal one. -/
theorem thomValue_eq_universalThom (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
    {δ : Jet (n + 1) N} (hδ : δ.1 ∈ immersive) (h0 : δ.2.2 = 0) (u : Coord N)
    (v : Fin (n + 1) → (Coord (n + 1)) × Coord N) :
    thomValue g δ u v =
      universalThom g δ.1 u fun i => (leftInv δ.1 ∘L δ.2.1 (v i).1, (v i).2) := by
  rw [thomValue, universalThom, apply_integral (integrable_integrand hg hε hδ u)]
  refine Eq.trans ?_ ((ContinuousAlternatingMap.apply ℝ ((Coord N →L[ℝ] Coord (n + 1)) × Coord N) ℝ
    _).integral_comp_comm (integrable_universalIntegrand hg hε u))
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  obtain ⟨h1, h2⟩ : δ.2.2.1 = 0 ∧ δ.2.2.2 = 0 := Prod.mk_eq_zero.1 (by rw [← h0])
  show integrand g δ u x v = universalIntegrand g δ.1 u x _
  simp only [integrand, universalIntegrand, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, weight, normalPart, h1, sub_zero]
  congr 2
  funext i
  simp [slot, universalSlot_apply, normalPart, h2]

/-- A form continuous along a ray and zero far out can be evaluated under the radial integral. -/
theorem radialValue_apply_eq_integral {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : Coord N → (X × Coord N) [⋀^Fin (n + 1)]→L[ℝ] ℝ} {u : Coord N}
    (hc : Continuous fun ρ : ℝ => a (ρ • u)) {B : ℝ} (hB : ∀ ρ, B < |ρ| → a (ρ • u) = 0)
    (ξ : Fin n → X × Coord N) :
    radialValue a 0 u ξ = ∫ ρ in Ioi (0 : ℝ), radialKernel a u ρ ξ := by
  have hk : Continuous (radialKernel a u) :=
    (Manifold.contDiff_alternating_compContinuousLinearMap (V := ℝ) (E := X × Coord N)
        (E' := X × Coord N) (k := n)).continuous.comp
      ((((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := X × (Coord N)) (F := ℝ)
        (n := n)).continuous.comp hc).clm_apply continuous_const).prodMk
        ((ContinuousLinearMap.prodMapL ℝ X X (Coord N) (Coord N)).continuous.comp
          (continuous_const.prodMk (continuous_id.smul continuous_const))))
  exact ((ContinuousAlternatingMap.apply ℝ (X × (Coord N)) ℝ ξ).integral_comp_comm
    (integrable_radialKernel hk hB).integrableOn).symm

/-- Far out on a ray off the normal space the universal Thom form vanishes. -/
theorem universalThom_smul_eq_zero (hA : A ∈ immersive) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
    {u : Coord N} {ρ : ℝ} (hρ : ε < |ρ| * ‖rangeProj A u‖) : universalThom g A (ρ • u) = 0 := by
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => by_contra fun h => ?_)
  have hg0 : g (ρ • u + (x - rangeProj A x)) ≠ 0 := fun h1 => h (by
    simp [universalIntegrand, h1])
  have h2 := (norm_rangeProj_le hA _).trans (hε _ hg0)
  rw [map_add, map_smul, map_sub, rangeProj_idem hA, sub_self, add_zero, norm_smul,
    Real.norm_eq_abs] at h2
  linarith

/-- The universal form of a flat edge as an integral of values. -/
theorem universalEdge_apply (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
    (hA : A ∈ immersive) {u : Coord N} (hu : rangeProj A u ≠ 0)
    (ξ : Fin n → (Coord N →L[ℝ] Coord (n + 1)) × Coord N) :
    universalEdge g A u ξ =
      ∫ ρ in Ioi (0 : ℝ), universalThom g A (ρ • u)
        (Fin.cons ((0 : Coord N →L[ℝ] Coord (n + 1)), u) fun i => ((ξ i).1, ρ • (ξ i).2)) := by
  rw [universalEdge, radialValue_apply_eq_integral (a := universalThom g A)
    ((continuous_universalThom hg hε).comp (continuous_id.smul continuous_const))
    (B := ε / ‖rangeProj A u‖) fun ρ hρ => universalThom_smul_eq_zero hA hε
      ((div_lt_iff₀ (norm_pos_iff.2 hu)).1 hρ)]
  exact setIntegral_congr_fun measurableSet_Ioi fun ρ _ => radialKernel_apply _ u ρ ξ

/-- **The flat edge**: the integral from radius zero is the pull-back of the universal one. -/
theorem radialValue_thomValue_eq (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
    {δ : Jet (n + 1) N} (hδ : δ.1 ∈ immersive) (h0 : δ.2.2 = 0) {u : (Coord N)}
    (hu : rangeProj δ.1 u ≠ 0) (v : Fin n → (Coord (n + 1)) × Coord N) :
    radialValue (thomValue g δ) 0 u v =
      universalEdge g δ.1 u fun i => (leftInv δ.1 ∘L δ.2.1 (v i).1, (v i).2) := by
  have hline : Continuous fun ρ : ℝ => thomValue g δ (ρ • u) := by
    have h : ContinuousOn (fun p : Jet (n + 1) N × (Coord N) => thomValue g p.1 p.2)
        (thomDomain (n + 1) N) := (contDiffOn_thomValue hg hε).continuousOn
    exact h.comp_continuous (f := fun ρ : ℝ => (δ, ρ • u))
      (continuous_const.prodMk (continuous_id.smul continuous_const)) fun _ => hδ
  have hfar : ∀ ρ, rayBound ε (δ, u) < |ρ| → thomValue g δ (ρ • u) = 0 := fun ρ hρ =>
    thomValue_smul_eq_zero hε ⟨hδ, hu⟩ hρ
  rw [universalEdge_apply hg hε hδ hu,
    radialValue_apply_eq_integral hline hfar]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
  simp only [radialKernel_apply, thomValue_eq_universalThom hg hε hδ h0]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- A continuous linear involution of the vectors, acting on alternating maps. -/
def pullInvolution {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ} (T : X →L[ℝ] X)
    (hT : ∀ x, T (T x) = x) : (X [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ] (X [⋀^Fin k]→L[ℝ] ℝ) :=
  ContinuousLinearEquiv.equivOfInverse (ContinuousAlternatingMap.compContinuousLinearMapCLM T)
    (ContinuousAlternatingMap.compContinuousLinearMapCLM T)
    (fun f => ContinuousAlternatingMap.ext fun v => congrArg f (funext fun i => hT (v i)))
    (fun f => ContinuousAlternatingMap.ext fun v => congrArg f (funext fun i => hT (v i)))

variable {O : Coord N →L[ℝ] Coord N} {R : Coord (n + 1) →L[ℝ] Coord (n + 1)} 
  (hO : ∀ v, O (O v) = v) (hR : ∀ v, R (R v) = v)
  (hleft : ∀ v, leftInv A (O v) = R (leftInv A v))
  (hnormal : ∀ v, O (v - rangeProj A v) = v - rangeProj A v) (hgO : ∀ v, g (O v) = g v)

include hO hR in
theorem postReflect_involutive (p : (Coord N →L[ℝ] Coord (n + 1)) × Coord N) :
    (ContinuousLinearMap.compL ℝ (Coord N) (Coord (n + 1)) (Coord (n + 1)) R).prodMap O
      ((ContinuousLinearMap.compL ℝ (Coord N) (Coord (n + 1)) (Coord (n + 1)) R).prodMap O p) = p :=
  Prod.ext (ContinuousLinearMap.ext fun v => hR (p.1 v)) (hO p.2)

include hO hR hleft hnormal hgO in
/-- A reflection multiplies the universal Thom form by its determinant. -/
theorem universalThom_reflect (u : Coord N) :
    (universalThom g A (O u)).compContinuousLinearMap
        ((ContinuousLinearMap.compL ℝ (Coord N) (Coord (n + 1)) (Coord (n + 1)) R).prodMap O) =
      LinearMap.det R.toLinearMap • universalThom g A u := by
  refine Eq.trans ((pullInvolution _ (postReflect_involutive hO hR)).integral_comp_comm
    (universalIntegrand g A (O u))).symm ?_
  rw [universalThom, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ContinuousAlternatingMap.ext fun v => ?_)
  have hw : g (O u + (x - rangeProj A x)) = g (u + (x - rangeProj A x)) := by
    rw [← hgO (u + _), map_add, hnormal]
  show universalIntegrand g A (O u) x _ = _
  simp only [universalIntegrand, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, hw, smul_eq_mul]
  rw [mul_left_comm (LinearMap.det R.toLinearMap), ← det_comp_stdBasis R]
  congr 2
  funext i
  simp [universalSlot_apply, hleft]

include hO hR hleft hnormal hgO in
/-- **The sign of a reflection** on a flat edge. -/
theorem universalEdge_reflect (u : Coord N) :
    (universalEdge g A (O u)).compContinuousLinearMap
        ((ContinuousLinearMap.compL ℝ (Coord N) (Coord (n + 1)) (Coord (n + 1)) R).prodMap O) =
      LinearMap.det R.toLinearMap • universalEdge g A u := by
  refine Eq.trans ((pullInvolution _ (postReflect_involutive hO hR)).integral_comp_comm
    (radialKernel (universalThom g A) (O u))).symm ?_
  rw [universalEdge, radialValue, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ρ => ContinuousAlternatingMap.ext fun v => ?_)
  show radialKernel (universalThom g A) (O u) ρ _ = _
  rw [ContinuousAlternatingMap.smul_apply, radialKernel_apply, radialKernel_apply, ← map_smul O,
    ← ContinuousAlternatingMap.smul_apply,
    ← universalThom_reflect hO hR hleft hnormal hgO (ρ • u),
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

end QuantisationTheory.BVBFV.ClusterLimit
