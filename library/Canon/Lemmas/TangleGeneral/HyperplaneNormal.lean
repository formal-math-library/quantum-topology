import Canon.Topology.Grassmannian
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Homotopy.Lifting

/-!
# Unit normals of paths of hyperplanes

In a Euclidean space of dimension `c + 1` the unit sphere covers the Grassmannian of `c`-planes
twice, a unit vector going to the hyperplane orthogonal to it. So a homotopy of hyperplanes that
ends at a constant hyperplane with a chosen unit normal has one continuous unit normal that ends
at the chosen one.

## Main definitions

* `TangleGeneral.orthHyperplane`: the hyperplane orthogonal to a unit vector.
* `TangleGeneral.normalLift`: the unit normal of a homotopy of hyperplanes ending at a given one.

## Main results

* `TangleGeneral.isCoveringMap_orthHyperplane`: the sphere covers the hyperplanes.
* `TangleGeneral.eq_normalLift`: the unit normal is unique.
-/

open Metric Module unitInterval
open scoped RealInnerProductSpace

noncomputable section

namespace TangleGeneral

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {c : ℕ} (hc : finrank ℝ V = c + 1)

/-- The hyperplane orthogonal to a unit vector. -/
def orthHyperplane (v : sphere (0 : V) 1) : RealGrassmannian c V :=
  ⟨(ℝ ∙ (v : V))ᗮ.starProjection, isStarProjection_starProjection, by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (v : V))
    rw [finrank_span_singleton (ne_of_mem_sphere v.2 one_ne_zero), hc] at h
    rw [Submodule.range_starProjection]
    omega⟩

/-- The plane of the hyperplane orthogonal to `v` is the orthogonal complement of `v`. -/
theorem toSubmodule_orthHyperplane (v : sphere (0 : V) 1) :
    (orthHyperplane hc v).toSubmodule = (ℝ ∙ (v : V))ᗮ :=
  Submodule.range_starProjection _

/-- The projection onto the hyperplane orthogonal to `v`, in formulas. -/
theorem orthHyperplane_apply (v : sphere (0 : V) 1) (w : V) :
    (orthHyperplane hc v).1 w = w - ⟪(v : V), w⟫ • (v : V) := by
  show (ℝ ∙ (v : V))ᗮ.starProjection w = _
  rw [Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_unit_singleton ℝ (norm_eq_of_mem_sphere v)]

/-- The orthogonal hyperplane depends continuously on the vector. -/
theorem continuous_orthHyperplane : Continuous (orthHyperplane hc) := by
  refine continuous_induced_rng.2 ?_
  have e : (Subtype.val ∘ orthHyperplane hc) = fun v : sphere (0 : V) 1 =>
      ContinuousLinearMap.id ℝ V - (innerSL ℝ (v : V)).smulRight (v : V) :=
    funext fun v => ContinuousLinearMap.ext fun w => orthHyperplane_apply hc v w
  rw [e]
  exact continuous_const.sub (((ContinuousLinearMap.smulRightL ℝ V V).continuous₂).comp
    (((innerSL ℝ).continuous.comp continuous_subtype_val).prodMk continuous_subtype_val))

/-- Two unit vectors have the same hyperplane exactly when they agree up to sign. -/
theorem orthHyperplane_eq_iff {v w : sphere (0 : V) 1} :
    orthHyperplane hc v = orthHyperplane hc w ↔ v = w ∨ v = -w := by
  refine ⟨fun h => ?_, ?_⟩
  · have hw := congrArg (fun P : RealGrassmannian c V => P.1 (v : V)) h
    simp only [orthHyperplane_apply, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v,
      one_pow, one_smul, sub_self] at hw
    have hv : (v : V) = ⟪(w : V), (v : V)⟫ • (w : V) := (sub_eq_zero.1 hw.symm)
    have ha : |⟪(w : V), (v : V)⟫| = 1 := by
      have := congrArg norm hv
      rw [norm_smul, norm_eq_of_mem_sphere v, norm_eq_of_mem_sphere w, mul_one,
        Real.norm_eq_abs] at this
      exact this.symm
    rcases (abs_eq zero_le_one).1 ha with ha | ha
    · exact Or.inl (Subtype.ext (by rw [hv, ha, one_smul]))
    · exact Or.inr (Subtype.ext (by rw [hv, ha, neg_smul, one_smul]; rfl))
  · rintro (rfl | rfl)
    · rfl
    · refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
      rw [orthHyperplane_apply, orthHyperplane_apply, coe_neg_sphere, inner_neg_left,
        neg_smul_neg]

/-- Every hyperplane is orthogonal to some unit vector. -/
theorem surjective_orthHyperplane : Function.Surjective (orthHyperplane hc) := by
  intro P
  have h := Submodule.finrank_add_finrank_orthogonal (P.toSubmodule)
  rw [RealGrassmannian.toSubmodule, P.2.2, hc] at h
  obtain ⟨u, hu, hspan⟩ := finrank_eq_one_iff'.1
    (show finrank ℝ (P.1.rangeᗮ : Submodule ℝ V) = 1 by omega)
  have hu' : (u : V) ≠ 0 := fun e => hu (Subtype.ext e)
  have hv : ((‖(u : V)‖⁻¹ • (u : V)) : V) ∈ sphere (0 : V) 1 :=
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hu')
  refine ⟨⟨_, hv⟩, Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff
    (orthHyperplane hc ⟨_, hv⟩).2.1 P.2.1).2 ?_)⟩
  refine (toSubmodule_orthHyperplane hc ⟨_, hv⟩).trans ?_
  rw [Submodule.span_singleton_smul_eq (Ne.isUnit (inv_ne_zero (norm_ne_zero_iff.2 hu')))]
  conv_rhs => rw [← Submodule.orthogonal_orthogonal P.1.range]
  congr 1
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 u.2) fun x hx => ?_
  obtain ⟨a, ha⟩ := hspan ⟨x, hx⟩
  exact Submodule.mem_span_singleton.2 ⟨a, congrArg Subtype.val ha⟩

/-- Near each unit vector the map to the hyperplanes is a homeomorphism onto an open set. -/
theorem isLocalHomeomorph_orthHyperplane : IsLocalHomeomorph (orthHyperplane hc) := by
  classical
  intro e
  let res : RealGrassmannian c V → V := fun P => (e : V) - P.1 e
  have hres : Continuous res :=
    continuous_const.sub (continuous_subtype_val.clm_apply continuous_const)
  have hres' : ∀ v, res (orthHyperplane hc v) = ⟪(v : V), (e : V)⟫ • (v : V) := fun v => by
    simp only [res, orthHyperplane_apply, sub_sub_cancel]
  let inv : RealGrassmannian c V → sphere (0 : V) 1 := fun P =>
    if h : res P = 0 then e else
      ⟨‖res P‖⁻¹ • res P, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm h)⟩
  have hinv : ∀ v : sphere (0 : V) 1, ⟪(v : V), (e : V)⟫ ≠ 0 →
      (inv (orthHyperplane hc v) : V) =
        (|⟪(v : V), (e : V)⟫|⁻¹ * ⟪(v : V), (e : V)⟫) • (v : V) := fun v hv => by
    have h : res (orthHyperplane hc v) ≠ 0 := by
      rw [hres']; exact smul_ne_zero hv (ne_of_mem_sphere v.2 one_ne_zero)
    simp only [inv, dif_neg h, hres', norm_smul, norm_eq_of_mem_sphere v, mul_one,
      Real.norm_eq_abs, smul_smul]
  refine ⟨{
    toFun := orthHyperplane hc
    invFun := inv
    source := {v | 0 < ⟪(v : V), (e : V)⟫}
    target := {P | res P ≠ 0}
    map_source' := fun v hv => ?_
    map_target' := fun P hP => ?_
    left_inv' := fun v hv => ?_
    right_inv' := fun P hP => ?_
    open_source := isOpen_lt continuous_const
      (continuous_subtype_val.inner continuous_const)
    open_target := isOpen_ne_fun hres continuous_const
    continuousOn_toFun := (continuous_orthHyperplane hc).continuousOn
    continuousOn_invFun := ?_ }, ?_, rfl⟩
  · show res (orthHyperplane hc v) ≠ 0
    rw [hres']
    exact smul_ne_zero (ne_of_gt hv) (ne_of_mem_sphere v.2 one_ne_zero)
  · obtain ⟨v, rfl⟩ := surjective_orthHyperplane hc P
    have hv : ⟪(v : V), (e : V)⟫ ≠ 0 := fun h0 => hP (by rw [hres', h0, zero_smul])
    show 0 < ⟪(inv (orthHyperplane hc v) : V), (e : V)⟫
    rw [hinv v hv, real_inner_smul_left, mul_assoc, ← abs_mul_abs_self ⟪(v : V), (e : V)⟫,
      ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hv), one_mul]
    exact abs_pos.2 hv
  · exact Subtype.ext (by
      rw [hinv v (ne_of_gt hv), abs_of_pos hv, inv_mul_cancel₀ (ne_of_gt hv), one_smul])
  · obtain ⟨v, rfl⟩ := surjective_orthHyperplane hc P
    have hv : ⟪(v : V), (e : V)⟫ ≠ 0 := fun h0 => hP (by rw [hres', h0, zero_smul])
    refine (orthHyperplane_eq_iff hc).2 ?_
    rcases lt_or_gt_of_ne hv with h | h
    · refine Or.inr (Subtype.ext ?_)
      rw [hinv v hv, abs_of_neg h, inv_neg, neg_mul, inv_mul_cancel₀ hv, neg_smul, one_smul,
        coe_neg_sphere]
    · refine Or.inl (Subtype.ext ?_)
      rw [hinv v hv, abs_of_pos h, inv_mul_cancel₀ hv, one_smul]
  · refine continuousOn_iff_continuous_domRestrict.2 (continuous_induced_rng.2 ?_)
    have h' : Continuous fun P : {P : RealGrassmannian c V // res P ≠ 0} => res P.1 :=
      hres.comp continuous_subtype_val
    refine ((h'.norm.inv₀ fun P => norm_ne_zero_iff.2 P.2).smul h').congr fun P => ?_
    simp only [Set.domRestrict_apply, Function.comp_apply, inv, dif_neg P.2, Pi.smul_apply',
      Pi.inv_apply]
  · show 0 < ⟪(e : V), (e : V)⟫
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e]
    norm_num

/-- **The sphere covers the hyperplanes.** -/
theorem isCoveringMap_orthHyperplane : IsCoveringMap (orthHyperplane hc) :=
  isLocalHomeomorph_iff_isCoveringMap.1 (isLocalHomeomorph_orthHyperplane hc)

variable {A : Type*} [TopologicalSpace A]

variable (A) in
/-- The coordinates of a homotopy in the order and direction of path lifting. -/
def lastTimeFirst : C(A × I, I × A) :=
  ⟨fun p => (σ p.2, p.1), (continuous_symm.comp continuous_snd).prodMk continuous_fst⟩

variable (A) in
/-- The inverse of `lastTimeFirst`. -/
def firstTimeLast : C(I × A, A × I) :=
  ⟨fun p => (p.2, σ p.1), continuous_snd.prodMk (continuous_symm.comp continuous_fst)⟩

variable {e : sphere (0 : V) 1}
  (F : C(A × I, RealGrassmannian c V)) (hF : ∀ a, F (a, 1) = orthHyperplane hc e)

include hF in
/-- In the order of path lifting the homotopy starts at the hyperplane orthogonal to `e`. -/
theorem firstTimeLast_start (a : A) :
    F.comp (firstTimeLast A) (0, a) = orthHyperplane hc (ContinuousMap.const A e a) := by
  show F (a, σ 0) = _
  rw [symm_zero, hF a]
  rfl

/-- **The unit normal** of a homotopy of hyperplanes ending at the one orthogonal to `e`: the
one that ends at `e`. -/
def normalLift : C(A × I, sphere (0 : V) 1) :=
  ((isCoveringMap_orthHyperplane hc).liftHomotopy (F.comp (firstTimeLast A))
    (ContinuousMap.const A e) (firstTimeLast_start hc F hF)).comp (lastTimeFirst A)

/-- The unit normal is normal to the hyperplane. -/
theorem orthHyperplane_normalLift (p : A × I) :
    orthHyperplane hc (normalLift hc F hF p) = F p :=
  (congrFun ((isCoveringMap_orthHyperplane hc).liftHomotopy_lifts (F.comp (firstTimeLast A))
    (ContinuousMap.const A e) (firstTimeLast_start hc F hF)) (lastTimeFirst A p)).trans
      (congrArg F (Prod.ext rfl (symm_symm p.2)))

/-- The unit normal ends at `e`. -/
theorem normalLift_one (a : A) : normalLift hc F hF (a, 1) = e := by
  have h : lastTimeFirst A (a, (1 : I)) = ((0 : I), a) := Prod.ext symm_one rfl
  rw [normalLift, ContinuousMap.comp_apply, h]
  exact IsCoveringMap.liftHomotopy_zero _ _ _ _ a

/-- **The unit normal is unique.** -/
theorem eq_normalLift (L : C(A × I, sphere (0 : V) 1))
    (hL : ∀ p, orthHyperplane hc (L p) = F p) (hL₁ : ∀ a, L (a, 1) = e) :
    L = normalLift hc F hF := by
  have h := ((isCoveringMap_orthHyperplane hc).eq_liftHomotopy_iff'
    (firstTimeLast_start hc F hF) (L.comp (firstTimeLast A))).2
    ⟨funext fun p => hL _, fun a => by
      show L (a, σ 0) = e
      rw [symm_zero, hL₁]⟩
  refine ContinuousMap.ext fun p => ?_
  have hp : firstTimeLast A (lastTimeFirst A p) = p := Prod.ext rfl (symm_symm p.2)
  have h' := DFunLike.congr_fun h (lastTimeFirst A p)
  rw [ContinuousMap.comp_apply, hp] at h'
  exact h'

end TangleGeneral
