/-
The velocities of smooth curves in the stable and the unstable manifolds.
-/
import Canon.Lemmas.MonopoleFloer.StableManifold.Join

/-!
# Velocities of curves of half-line trajectories

The velocity of a smooth curve of half-line trajectories solves the linearised equation along the
half-line, and it is bounded there.  So the obstructions along a trajectory are orthogonal to the
tangent spaces of the stable and of the unstable manifold at its points.

## Main results

* `MonopoleFloer.IsHalfTrajectoryCurve.linearisedFlow_curveVelocity`: the linearised equation.
* `MonopoleFloer.IsHalfTrajectory.radius_eq_zero`: stable and unstable manifolds in the boundary.
* `MonopoleFloer.isTangent_of_mem_sup`, `MonopoleFloer.radius_eq_zero_of_mem_sup`: the two tangent
  spaces lie in that of the blow-up, and of its boundary in the boundary obstructed case.
* `MonopoleFloer.IsObstructionWithin.tangentInner_eq_zero_of_mem_sup`: the orthogonality.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- A solution of the radial equation on a half-line vanishes if it tends to zero at the end of the
half-line and the rates do not allow it to decay there. -/
theorem radial_eq_zero_of_tendsto {Λ r : ℝ → ℝ} (hΛ : Continuous Λ) {I : Set ℝ} {l : Filter ℝ}
    (hr : ∀ t ∈ I, HasDerivAt r (-Λ t * r t) t) (hrl : Tendsto r l (𝓝 0))
    (h : I = Iic 0 ∧ l = atBot ∧ (∃ L, 0 < L ∧ Tendsto Λ l (𝓝 L)) ∨
      I = Ici 0 ∧ l = atTop ∧ ∃ L, L < 0 ∧ Tendsto Λ l (𝓝 L)) {t : ℝ} (ht : t ∈ I) : r t = 0 := by
  have hI : Convex ℝ I ∧ 0 ∈ I ∧ I ∈ l := by
    rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    exacts [⟨convex_Iic 0, mem_Iic.2 le_rfl, Iic_mem_atBot 0⟩,
      ⟨convex_Ici 0, mem_Ici.2 le_rfl, Ici_mem_atTop 0⟩]
  -- it is a multiple of a solution for all times
  have h1 (t : ℝ) (ht : t ∈ I) := eq_mul_radialSolution_of_mem hΛ hI.1 hI.2.1 hr ht
  have hR (t : ℝ) : HasDerivAt (fun t => r 0 * radialSolution Λ t)
      (-Λ t * (r 0 * radialSolution Λ t)) t :=
    ((hasDerivAt_radialSolution hΛ t).const_mul _).congr_deriv (by ring)
  have h2 := hrl.congr' (by filter_upwards [hI.2.2] with t ht using h1 t ht)
  rw [h1 t ht]
  rcases h with ⟨-, rfl, L, hL, hl⟩ | ⟨-, rfl, L, hL, hl⟩
  exacts [radial_eq_zero_of_tendsto_atBot hΛ hl hL hR h2 t,
    radial_eq_zero_of_tendsto_atTop hΛ hl hL hR h2 t]

section Families

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {G : ℝ → ℝ → BlownUp Y}
  (hG : IsSmoothFamily fun p : ℝ × ℝ => ((G p.1 p.2).form, (G p.1 p.2).spinor))
  (hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => (G p.1 p.2).radius)
include hG hr

/-- The velocities of a smooth family of paths at one time depend smoothly on the parameter. -/
private theorem isSmoothTangentPath_tangentTimeDeriv [IsManifold (𝓡 3) ∞ Y] (t : ℝ) :
    IsSmoothTangentPath fun s => tangentTimeDeriv (coordinates (G s)) t := by
  have hs : ContDiff ℝ ∞ fun s : ℝ => (s, t) := contDiff_id.prodMk contDiff_const
  have h := isSmoothFamily_comp (isSmoothFamily_timeDeriv_family
    (Z := fun s t => ((G s t).form, (G s t).spinor)) hG 1) hs
  simp only [timeDeriv_one] at h
  refine ⟨⟨h.1.congr fun p => ?_, h.2⟩, ?_⟩
  · refine (deriv_pi fun k => ?_).symm
    exact ((contDiff_pi.1 (contDiff_of_isSmoothFamily hG p.2).1 k).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t
  · have h1 : (fun s => deriv (fun t => (G s t).radius) t) =
        fun s => fderiv ℝ (fun p : ℝ × ℝ => (G p.1 p.2).radius) (s, t) (0, 1) := funext fun s =>
      ((hr.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv
    exact h1 ▸ ((hr.fderiv_right (m := ∞) (by simp)).comp hs).clm_apply contDiff_const

/-- The derivatives in the time and in the parameter commute. -/
private theorem tangentTimeDeriv_comm (s t : ℝ) :
    tangentTimeDeriv (fun s => tangentTimeDeriv (coordinates (G s)) t) s =
      tangentTimeDeriv (fun t => tangentTimeDeriv (coordinates fun s => G s t) s) t := by
  have h (y : Y) := contDiff_of_isSmoothFamily hG y
  exact Prod.ext (funext fun y => funext fun k => deriv_deriv_comm (contDiff_pi.1 (h y).1 k) s t)
    (Prod.ext (deriv_deriv_comm hr s t) (funext fun y => deriv_deriv_comm (h y).2 s t))

end Families

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  {a b c : CriticalClass he u q} {γ : ℝ → BlownUp Y} {I : Set ℝ} {l : Filter ℝ}
  {Γ : ℝ → ℝ → BlownUp Y}

namespace IsHalfTrajectoryCurve

variable (hΓ : IsHalfTrajectoryCurve he u q I l c Γ)
include hΓ

omit [CompactSpace Y] [T2Space Y] in
/-- The points of the curve at one time form a smooth path. -/
private theorem isSmoothTangentPath_slice (t : ℝ) :
    IsSmoothTangentPath (coordinates fun s => Γ s t) :=
  ⟨isSmoothFamily_comp hΓ.isSmoothFamily (contDiff_id.prodMk contDiff_const),
    hΓ.contDiff_radius.comp (contDiff_id.prodMk contDiff_const)⟩

omit [CompactSpace Y] [T2Space Y] in
/-- The velocity of the curve is smooth. -/
theorem isSmoothTangentPath_curveVelocity : IsSmoothTangentPath (curveVelocity Γ) :=
  isSmoothTangentPath_tangentTimeDeriv (G := fun t s => Γ s t)
    (isSmoothFamily_comp hΓ.isSmoothFamily (contDiff_snd.prodMk contDiff_fst))
    (hΓ.contDiff_radius.comp (contDiff_snd.prodMk contDiff_fst)) 0

omit [T2Space Y] in
/-- The velocity of the curve is tangent to the blow-up. -/
theorem isTangentAlong_curveVelocity : IsTangentAlong e (Γ 0) (curveVelocity Γ) := by
  refine ⟨hΓ.isSmoothTangentPath_curveVelocity, fun t =>
    ⟨isSmoothField_slice hΓ.isSmoothTangentPath_curveVelocity.1 t, ?_⟩⟩
  have hw : IsSmoothFamily fun s => ((0, (Γ s t).spinor) : Field Y) :=
    ⟨contMDiff_const, (hΓ.isSmoothTangentPath_slice t).1.2⟩
  have h1 := (hasDerivAt_fieldInner_path he hw hw 0).hasDerivWithinAt (s := Ici 0)
  have h2 : HasDerivWithinAt (fun s => fieldInner e ((0, (Γ s t).spinor) : Field Y)
      (0, (Γ s t).spinor)) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (1 : ℝ)).congr_of_mem (fun s hs => by
      simpa [fieldInner] using ((hΓ.isHalfTrajectory s hs).isConfiguration t).2.2)
      (mem_Ici.2 le_rfl)
  have h3 := (uniqueDiffOn_Ici (0 : ℝ) 0 (mem_Ici.2 le_rfl)).eq_deriv _ h1 h2
  simp only [timeDeriv_one, fieldInner, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
    add_zero, real_inner_comm] at h3
  simp only [curveVelocity, tangentTimeDeriv, coordinates]
  linarith

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
include hu hu0 hq

/-- **The velocity of the curve** solves the linearised equation along the half-line. -/
theorem linearisedFlow_curveVelocity {t : ℝ} (ht : t ∈ I) :
    linearisedFlow he u q (Γ 0) (curveVelocity Γ) t = 0 := by
  have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.2 le_rfl
  have hs := hΓ.isSmoothTangentPath_slice t
  have hX := isSmoothFamily_blownGradient hu hu0 hq hs.1 hs.2
  have h1 : tangentTimeDeriv (curveVelocity Γ) t =
      -tangentTimeDeriv (fun s => blownGradient he u q (Γ s t)) 0 := by
    refine (tangentTimeDeriv_comm hΓ.isSmoothFamily hΓ.contDiff_radius 0 t).symm.trans ?_
    refine (tangentTimeDeriv_eq_of_eqOn (isSmoothTangentPath_tangentTimeDeriv hΓ.isSmoothFamily
      hΓ.contDiff_radius t) (w := fun s => -blownGradient he u q (Γ s t))
        ⟨⟨hX.1.1.neg, hX.1.2.neg⟩, hX.2.neg⟩ (uniqueDiffOn_Ici 0)
          (fun s hs => (hΓ.isHalfTrajectory s hs).tangentTimeDeriv_eq t ht) h0).trans ?_
    exact Prod.ext (funext fun y => funext fun k => deriv.fun_neg)
      (Prod.ext deriv.fun_neg (funext fun y => deriv.fun_neg))
  rw [linearisedFlow, h1, tangentTimeDeriv_blownGradient hu hu0 hq hs]
  exact neg_add_cancel _

end IsHalfTrajectoryCurve

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
include hu hu0 hq

/-- **Obstructions are orthogonal to the velocities** of the curves of half-line trajectories which
start at a half of the trajectory. -/
theorem IsObstructionWithin.tangentInner_curveVelocity (hγ : IsTrajectory he u q a b γ)
    {T : Set (ℝ → Tangent Y)} (hT : T = univ ∨ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
    {κ : ℝ → Tangent Y} (hκ : IsObstructionWithin he u q T γ κ)
    (hΓ : IsHalfTrajectoryCurve he u q I l c Γ) (hI : Convex ℝ I) (hI' : UniqueDiffOn ℝ I)
    [l.NeBot] (hl : l ≤ cocompact ℝ) (hIl : I ∈ l) (h : EqOn (Γ 0) γ I) {t : ℝ} (ht : t ∈ I) :
    tangentInner e (κ t) (curveVelocity Γ t) = 0 := by
  set v : ℝ → Tangent Y := fun t => tangentPart e (γ t) (curveVelocity Γ t)
  have hs := hΓ.isSmoothTangentPath_curveVelocity
  have hv : IsTangentAlong e γ v := isTangentAlong_tangentPart he hγ.1 hγ.2.1 hs
  have h1 : EqOn v (curveVelocity Γ) I := fun t ht =>
    tangentPart_of_isTangent (h ht ▸ hΓ.isTangentAlong_curveVelocity.2 t)
  obtain ⟨B, hB⟩ := hΓ.exists_tangentInner_le
  rw [← h1 ht]
  refine hκ.tangentInner_eq_zero_of_tendsto hu hu0 hq hγ.1 hT hv hI hIl (fun t ht => ?_)
    (hκ.tendsto_tangentInner_of_le hl (fun t => (hv.2 t).1) (B := B) ?_) ht
  · have h2 := hΓ.linearisedFlow_curveVelocity hu hu0 hq ht
    rwa [linearisedFlow, h ht, ← tangentTimeDeriv_eq_of_eqOn hv.1 hs hI' h1 ht, ← h1 ht] at h2
  · filter_upwards [hIl] with t ht
    exact h1 ht ▸ hB t ht

/-- **The unstable manifold of a boundary stable class** and the stable manifold of a boundary
unstable class lie in the boundary. -/
theorem IsHalfTrajectory.radius_eq_zero (hγ : IsHalfTrajectory he u q I l c γ)
    (h : I = Iic 0 ∧ l = atBot ∧ c ∈ stableClasses he u q ∨
      I = Ici 0 ∧ l = atTop ∧ c ∈ unstableClasses he u q) {t : ℝ} (ht : t ∈ I) :
    (γ t).radius = 0 := by
  have hl := exists_tendsto_rate hu hu0 hq hγ.isConfiguration hγ.exists_tendsToPoint
  obtain ⟨c', hc, hγc⟩ := hγ.exists_tendsToPoint
  refine radial_eq_zero_of_tendsto (r := fun t => (γ t).radius)
    (contDiff_rate_path hu hu0 hq hγ.isSmoothTangentPath).continuous (fun t ht =>
      (hγ.isSmoothTangentPath.2.differentiable (by simp) t).hasDerivAt.congr_deriv
        ((congrArg (fun v : Tangent Y => v.2.1) (hγ.tangentTimeDeriv_eq t ht)).trans
          (neg_mul _ _).symm)) ?_
    (h.imp (And.imp_right <| And.imp_right hl.1) (And.imp_right <| And.imp_right hl.2)) ht
  have h0 : c'.radius = 0 := by
    rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩
    exacts [((mem_stableClasses_iff hu hu0 hq hc).1 h).1,
      ((mem_unstableClasses_iff hu hu0 hq hc).1 h).1]
  exact h0 ▸ hγc.2.1

/-- The velocities of curves in a stable or unstable manifold which lies in the boundary are tangent
to the boundary. -/
theorem IsHalfTrajectoryCurve.curveVelocity_radius_eq_zero
    (hΓ : IsHalfTrajectoryCurve he u q I l c Γ)
    (h : I = Iic 0 ∧ l = atBot ∧ c ∈ stableClasses he u q ∨
      I = Ici 0 ∧ l = atTop ∧ c ∈ unstableClasses he u q) {t : ℝ} (ht : t ∈ I) :
    (curveVelocity Γ t).2.1 = 0 := by
  have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.2 le_rfl
  have h1 := (hΓ.isSmoothTangentPath_slice t).2.differentiable (by simp) 0
  exact (uniqueDiffOn_Ici (0 : ℝ) 0 h0).eq_deriv _ h1.hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const (0 : ℝ) _ (0 : ℝ)).congr_of_mem
      (fun s hs => (hΓ.isHalfTrajectory s hs).radius_eq_zero hu hu0 hq h ht) h0)

omit hu hu0 hq [T2Space Y] in
/-- A property of smooth variations which sums and multiples keep holds for the sums of a tangent
vector to the unstable manifold of `a` and one to the stable manifold of `b`, if it holds for the
velocities of curves. -/
private theorem of_mem_sup {p : BlownUp Y} {P : Tangent Y → Prop} (h0 : P 0)
    (hP : ∀ v w, IsSmoothField (v.1, v.2.2) → IsSmoothField (w.1, w.2.2) → P v → P w → ∀ r : ℝ,
      P (v + r • w))
    (h : ∀ Γ, (IsHalfTrajectoryCurve he u q (Iic 0) atBot a Γ ∨
      IsHalfTrajectoryCurve he u q (Ici 0) atTop b Γ) → Γ 0 0 = p → P (curveVelocity Γ 0))
    {w : Tangent Y} (hw : w ∈ unstableTangentSpace he u q a p ⊔ stableTangentSpace he u q b p) :
    P w := by
  rw [unstableTangentSpace, stableTangentSpace, ← Submodule.span_union] at hw
  suffices h1 : IsSmoothField (w.1, w.2.2) ∧ P w from h1.2
  have hs : IsSmoothField (((0 : Tangent Y).1, (0 : Tangent Y).2.2) : Field Y) :=
    ⟨contMDiff_const, contMDiff_const⟩
  induction hw using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨Γ, hΓ, hp, rfl⟩ | ⟨Γ, hΓ, hp, rfl⟩
    exacts [⟨(hΓ.isTangentAlong_curveVelocity.2 0).1, h Γ (.inl hΓ) hp⟩,
      ⟨(hΓ.isTangentAlong_curveVelocity.2 0).1, h Γ (.inr hΓ) hp⟩]
  | zero => exact ⟨hs, h0⟩
  | add v w _ _ hv hw =>
    exact ⟨⟨hv.1.1.add hw.1.1, hv.1.2.add hw.1.2⟩, by simpa using hP v w hv.1 hw.1 hv.2 hw.2 1⟩
  | smul r w _ hw =>
    exact ⟨isSmoothField_smul hw.1 r, by simpa using hP 0 w hs hw.1 h0 hw.2 r⟩

omit hu hu0 hq [T2Space Y] in
/-- The tangent spaces of the unstable and the stable manifold at a point of the blow-up lie in the
tangent space of the blow-up. -/
theorem isTangent_of_mem_sup {p : BlownUp Y} (hp : IsConfiguration e p) {w : Tangent Y}
    (hw : w ∈ unstableTangentSpace he u q a p ⊔ stableTangentSpace he u q b p) :
    IsTangent e p w := by
  have hk : IsSmoothField ((0, p.spinor) : Field Y) := ⟨contMDiff_const, hp.1.2⟩
  have hs {w : Tangent Y} : ∫ y, ⟪p.spinor y, w.2.2 y⟫ ∂frameVolume e =
      tangentInner e (0, 0, p.spinor) w := by simp [tangentInner, fieldInner]
  refine of_mem_sup (P := IsTangent e p) ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩
    (fun v w hv hw hv' hw' r => ⟨isSmoothField_add_smul hv hw r, ?_⟩) (fun Γ hΓ h0 => ?_) hw
  · have h := tangentInner_smul_add_smul he (k := (0, 0, p.spinor)) hk hv hw 1 r
    rw [one_smul, ← hs, ← hs, ← hs, hv'.2, hw'.2, mul_zero, mul_zero, add_zero] at h
    exact h
  · rcases hΓ with hΓ | hΓ
    exacts [h0 ▸ hΓ.isTangentAlong_curveVelocity.2 0, h0 ▸ hΓ.isTangentAlong_curveVelocity.2 0]

/-- **In the boundary obstructed case** they lie in the tangent space of the boundary. -/
theorem radius_eq_zero_of_mem_sup {p : BlownUp Y} (ha : a ∈ stableClasses he u q)
    (hb : b ∈ unstableClasses he u q) {w : Tangent Y}
    (hw : w ∈ unstableTangentSpace he u q a p ⊔ stableTangentSpace he u q b p) : w.2.1 = 0 := by
  refine of_mem_sup (P := fun w => w.2.1 = 0) rfl (fun v w _ _ hv hw r => by simp [hv, hw])
    (fun Γ hΓ _ => ?_) hw
  rcases hΓ with hΓ | hΓ
  · exact hΓ.curveVelocity_radius_eq_zero hu hu0 hq (.inl ⟨rfl, rfl, ha⟩) (mem_Iic.2 le_rfl)
  · exact hΓ.curveVelocity_radius_eq_zero hu hu0 hq (.inr ⟨rfl, rfl, hb⟩) (mem_Ici.2 le_rfl)

/-- **Obstructions along a trajectory are orthogonal** to the tangent spaces of the unstable and the
stable manifold at its points. -/
theorem IsObstructionWithin.tangentInner_eq_zero_of_mem_sup (hγ : IsTrajectory he u q a b γ)
    {T : Set (ℝ → Tangent Y)} (hT : T = univ ∨ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
    {κ : ℝ → Tangent Y} (hκ : IsObstructionWithin he u q T γ κ) {w : Tangent Y}
    (hw : w ∈ unstableTangentSpace he u q a (γ 0) ⊔ stableTangentSpace he u q b (γ 0)) :
    tangentInner e (κ 0) w = 0 := by
  refine of_mem_sup (P := fun w => tangentInner e (κ 0) w = 0) (by simp [tangentInner, fieldInner])
    (fun v w hv hw hv' hw' r => ?_) (fun Γ hΓ h0 => ?_) hw
  · have h := tangentInner_smul_add_smul he (hκ.isTangentAlong.2 0).1 hv hw 1 r
    rwa [one_smul, hv', hw', mul_zero, mul_zero, add_zero] at h
  · rcases hΓ with hΓ | hΓ
    · exact hκ.tangentInner_curveVelocity hu hu0 hq hγ hT hΓ (convex_Iic 0) (uniqueDiffOn_Iic 0)
        atBot_le_cocompact (Iic_mem_atBot 0)
        ((hΓ.isHalfTrajectory 0 le_rfl).eqOn_Iic hu hu0 hq hγ h0) (mem_Iic.2 le_rfl)
    · exact hκ.tangentInner_curveVelocity hu hu0 hq hγ hT hΓ (convex_Ici 0) (uniqueDiffOn_Ici 0)
        atTop_le_cocompact (Ici_mem_atTop 0)
        ((hΓ.isHalfTrajectory 0 le_rfl).eqOn_Ici hu hu0 hq hγ h0) (mem_Ici.2 le_rfl)

end MonopoleFloer
