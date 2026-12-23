import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleExtension

/-!
# The basin of a linear zero of index zero as space with the radial flow

In any dimension the linear chart at a zero of index zero, carried along the flow, identifies space
with the set of points coming from the zero, dilation by `exp t` with the time `t` map.

## Main definitions

* `IsBasinMap φ p E`: such an identification.

## Main results

* `IsLinearChart.exists_isBasinMap`: it exists and is the inverse chart near the origin.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M} {p : M}

/-- An orbit and a point moved along it have the same limit in the past. -/
theorem IsFlowOf.tendsto_atBot_iff_flow [IsManifold (𝓡 n) ∞ M] (hF : IsFlowOf φ X) (s : ℝ)
    {x : M} : Tendsto (fun t => φ t (φ s x)) atBot (𝓝 p) ↔
      Tendsto (fun t => φ t x) atBot (𝓝 p) := by
  simp only [← hF.map_add]
  exact ⟨fun h => (h.comp (tendsto_atBot_add_const_right atBot (-s) tendsto_id)).congr
    fun t => by simp, fun h => h.comp (tendsto_atBot_add_const_right atBot s tendsto_id)⟩

/-- An orbit and a point moved along it have the same limit in the future. -/
theorem IsFlowOf.tendsto_atTop_iff_flow [IsManifold (𝓡 n) ∞ M] (hF : IsFlowOf φ X) (s : ℝ)
    {x : M} : Tendsto (fun t => φ t (φ s x)) atTop (𝓝 p) ↔
      Tendsto (fun t => φ t x) atTop (𝓝 p) := by
  simp only [← hF.map_add]
  exact ⟨fun h => (h.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)).congr
    fun t => by simp, fun h => h.comp (tendsto_atTop_add_const_right atTop s tendsto_id)⟩

/-- An identification of space with the basin of `p` which turns dilations into the flow. -/
structure IsBasinMap (φ : ℝ → M → M) (p : M) (E : EuclideanSpace ℝ (Fin n) → M) : Prop where
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ E
  /-- It is injective. -/
  injective : Injective E
  /-- The origin goes to the point. -/
  map_zero : E 0 = p
  /-- The image is the basin. -/
  range_eq : range E = {x | Tendsto (fun t => φ t x) atBot (𝓝 p)}
  /-- Dilations become the flow. -/
  map_exp_smul : ∀ t y, E (exp t • y) = φ t (E y)

namespace IsBasinMap

variable {E : EuclideanSpace ℝ (Fin n) → M} (hE : IsBasinMap φ p E)
include hE

/-- A point comes from the zero exactly when it is in the range. -/
theorem mem_range_iff {x : M} : x ∈ range E ↔ Tendsto (fun t => φ t x) atBot (𝓝 p) := by
  rw [hE.range_eq, mem_ofPred_eq]

/-- The basin is open. -/
theorem isOpen_range : IsOpen (range E) :=
  hE.isLocalDiffeomorph.isOpen_range

/-- Reading back in space. -/
theorem invFun_apply (y : EuclideanSpace ℝ (Fin n)) : invFun E (E y) = y :=
  leftInverse_invFun hE.injective y

/-- The inverse is a local diffeomorphism on the basin. -/
theorem isLocalDiffeomorphAt_invFun {x : M} (hx : x ∈ range E) :
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (invFun E) x :=
  ⟨(hE.isLocalDiffeomorph.toPartialDiffeomorphOfInjective hE.injective).symm, hx,
    fun _ _ => rfl⟩

/-- The basin is invariant. -/
theorem flow_mem_range {x : M} (hx : x ∈ range E) (t : ℝ) : φ t x ∈ range E := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨_, hE.map_exp_smul t y⟩

/-- The inverse turns the flow into dilations. -/
theorem invFun_flow {x : M} (hx : x ∈ range E) (t : ℝ) :
    invFun E (φ t x) = exp t • invFun E x := by
  obtain ⟨y, rfl⟩ := hx
  rw [← hE.map_exp_smul, hE.invFun_apply, hE.invFun_apply]

/-- A linear change of coordinates gives another identification. -/
theorem comp_linearEquiv (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsBasinMap φ p (E ∘ L) where
  isLocalDiffeomorph y := (L.toDiffeomorph.isLocalDiffeomorph y).comp (K := 𝓡 n) (P := M)
    (g := E) (hg := hE.isLocalDiffeomorph _)
  injective := hE.injective.comp L.injective
  map_zero := by rw [comp_apply, _root_.map_zero L, hE.map_zero]
  range_eq := by rw [L.surjective.range_comp, hE.range_eq]
  map_exp_smul t y := by rw [comp_apply, map_smul, hE.map_exp_smul, comp_apply]

end IsBasinMap

variable [IsManifold (𝓡 n) ∞ M] [T2Space M]
  {χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- The basin of a linear zero of index zero is space with the radial flow, by a map which near
the origin is the inverse chart. -/
theorem IsLinearChart.exists_isBasinMap (hχ : IsLinearChart X p 0 χ) (hF : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) :
    ∃ E, IsBasinMap φ p E ∧ E =ᶠ[𝓝 0] χ.symm := by
  obtain ⟨r, hr, hsub⟩ := exists_coordBox_subset
    (χ.open_target.mem_nhds (hχ.map_center ▸ χ.map_source hχ.mem_source))
  have hlin : ∀ (t : ℝ) (y : EuclideanSpace ℝ (Fin n)), linFlow 0 t y = exp t • y := fun t y => by
    ext l
    rw [linFlow_apply, morseSign, if_neg (Nat.not_lt_zero _), one_mul, PiLp.smul_apply,
      smul_eq_mul]
  set a : EuclideanSpace ℝ (Fin n) → ℝ := fun y => log ((1 + ‖y‖ ^ 2) / r) with ha
  set E : EuclideanSpace ℝ (Fin n) → M := fun y => φ (a y) (χ.symm (exp (-a y) • y)) with hE
  have habs : ∀ y l, |(exp (-a y) • y : EuclideanSpace ℝ (Fin n)) l| < r := fun y l => by
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_exp, exp_neg,
      exp_log (div_pos (by positivity) hr), inv_div, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    refine mul_lt_mul_of_pos_left ?_ hr
    have := PiLp.norm_apply_le y l
    rw [Real.norm_eq_abs] at this
    nlinarith [sq_nonneg (‖y‖ - 1)]
  have hbox : ∀ y, exp (-a y) • y ∈ coordBox r := fun y l => (habs y l).le
  have key : ∀ y s, exp (-s) • y ∈ coordBox r → E y = φ s (χ.symm (exp (-s) • y)) :=
    fun y s hs => by
      have e : linFlow 0 (s - a y) (exp (-s) • y) = exp (-a y) • y := by
        rw [hlin, smul_smul, ← exp_add]
        ring_nf
      have h := hχ.flow_symm hF hX hsub hs (e.symm ▸ hbox y)
      rw [e] at h
      simp only [hE]
      rw [← h, ← hF.map_add, add_sub_cancel]
  have hloc : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ E := fun y => by
    set s := a y
    have hop : IsOpen {z : EuclideanSpace ℝ (Fin n) | ∀ l, |exp (-s) * z l| < r} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun l => isOpen_lt
        ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) l).continuous).abs) continuous_const
    refine (((ContinuousLinearEquiv.smulLeft (Units.mk0 (exp (-s)) (exp_pos _).ne') :
      EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)).toDiffeomorph.isLocalDiffeomorph
        y).comp (K := 𝓡 n) (P := M) (g := χ.symm) (hg :=
          isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hχ.mem_atlas
            (show exp (-s) • y ∈ χ.target from hsub (hbox y)))).comp (K := 𝓡 n) (P := M)
      (g := φ s) (hg := hF.isLocalDiffeomorph_time s _)
      |>.congr_of_eventuallyEq ?_
    filter_upwards [hop.mem_nhds (show ∀ l, |exp (-s) * y l| < r from fun l => by
      simpa [s] using habs y l)] with z hz
    exact key z s fun l => by simpa using (hz l).le
  have hnear : E =ᶠ[𝓝 0] χ.symm := by
    filter_upwards [coordBox_mem_nhds hr] with z hz
    rw [key z 0 (by simpa using hz), hF.map_zero, neg_zero, exp_zero, one_smul]
  refine ⟨E, ⟨hloc, fun y y' e => ?_, ?_, ?_, fun t y => ?_⟩, hnear⟩
  · set s := max (a y) (a y')
    have hb : ∀ z, a z ≤ s → exp (-s) • z ∈ coordBox r := fun z hz l => by
      refine le_trans ?_ (hbox z l)
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_exp]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith)) (abs_nonneg _)
    have hy := hb y (le_max_left _ _)
    have hy' := hb y' (le_max_right _ _)
    rw [key y s hy, key y' s hy'] at e
    exact smul_right_injective _ (exp_pos (-s)).ne'
      (χ.symm.injOn (hsub hy) (hsub hy') ((hF.timeDiffeo s).injective e))
  · rw [hnear.eq_of_nhds, ← hχ.map_center, χ.left_inv hχ.mem_source]
  · ext x
    rw [mem_range, mem_ofPred_eq, hχ.tendsto_atBot_iff hF hX hr hsub]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨-a y, ?_⟩
      simp only [hE, hF.neg_apply, χ.right_inv (hsub (hbox y))]
      exact ⟨χ.map_target (hsub (hbox y)), hbox y, fun l hl => by norm_num [morseSign] at hl⟩
    · rintro ⟨t, h1, h2, -⟩
      refine ⟨exp (-t) • χ (φ t x), ?_⟩
      have e : exp (- -t) • exp (-t) • χ (φ t x) = χ (φ t x) := by
        rw [smul_smul, ← exp_add]; simp
      rw [key _ (-t) (by rwa [e]), e, χ.left_inv h1, hF.neg_apply]
  · have hb : exp (-(t + a y)) • exp t • y = exp (-a y) • y := by
      rw [smul_smul, ← exp_add]; ring_nf
    rw [key _ (t + a y) (hb.symm ▸ hbox y), hb, hF.map_add]

end Canon
