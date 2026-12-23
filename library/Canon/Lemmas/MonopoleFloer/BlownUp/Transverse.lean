/-
Regular moduli spaces of monopole trajectories are transverse intersections.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Detection
import Canon.Lemmas.MonopoleFloer.BlownUp.FormalSolutions
import Canon.Lemmas.MonopoleFloer.BlownUp.RegularIff
import Canon.Lemmas.MonopoleFloer.BlownUp.Translates
import Canon.Lemmas.MonopoleFloer.Push.UniqueLimits
import Canon.Lemmas.MonopoleFloer.Reducible.Ends

/-!
# Regular moduli spaces are transverse intersections

The trajectories from `a` to `b` are the points in which the unstable manifold of `a` meets the
stable manifold of `b`.  The tangent space of the unstable manifold at a point of a trajectory
consists of the values of the solutions of the linearised equation at earlier times which decay
modulo gauge, and that of the stable manifold of the values of those at later times.  The moduli
space is regular exactly if these two spaces span the tangent space of the blow-up, or that of its
boundary in the boundary obstructed case.

## Main result

* `MonopoleFloer.isRegular_iff_transverse`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- The part at positive times of a path of variations which vanishes at time zero with all
derivatives. -/
theorem isSmoothTangentPath_positive {v : ℝ → Tangent Y}
    (hv : ∀ n : ℕ, ∃ S, IsSmoothTangentPath S ∧ ∀ t, v t = t ^ n • S t) :
    IsSmoothTangentPath fun t => if 0 < t then v t else 0 := by
  have h1 := contMDiff_positive_part (f := fun p : ℝ × Y => (v p.1).1 p.2) fun n => by
    obtain ⟨S, hS, h⟩ := hv n
    exact ⟨fun p => (S p.1).1 p.2, hS.1.1, fun t y => by rw [h]; rfl⟩
  have h2 := contMDiff_positive_part (f := fun p : ℝ × Y => (v p.1).2.2 p.2) fun n => by
    obtain ⟨S, hS, h⟩ := hv n
    exact ⟨fun p => (S p.1).2.2 p.2, hS.1.2, fun t y => by rw [h]; rfl⟩
  have h3 := contMDiff_positive_part (I := 𝓘(ℝ)) (M := ℝ) (f := fun p : ℝ × ℝ => (v p.1).2.1)
      fun n => by
    obtain ⟨S, hS, h⟩ := hv n
    exact ⟨fun p => (S p.1).2.1, hS.2.contMDiff.comp contMDiff_fst, fun t y => by rw [h]; rfl⟩
  refine ⟨⟨h1.congr fun p => ?_, h2.congr fun p => ?_⟩, ?_⟩
  · dsimp only
    split_ifs <;> rfl
  · dsimp only
    split_ifs <;> rfl
  · refine ((h3.comp (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ))))).congr
      fun t => ?_).contDiff
    simp only [Function.comp_apply, id]
    split_ifs <;> rfl

include hu hu0 hq

/-- **Solutions on the two half-lines**: if the linearised equation is onto, each tangent vector at
time zero is the sum of values of a solution for the negative times and one for the positive times,
which decay modulo gauge. -/
private theorem exists_halfSolutions (hγ : IsTrajectory he u q a b γ) {T : Set (ℝ → Tangent Y)}
    (hT : T = univ ∨ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
    (hreg : IsRegularWithin he u q T γ) {w : Tangent Y} (hw : IsTangent e (γ 0) w)
    (hwT : (fun _ => w) ∈ T) :
    ∃ v v' : ℝ → Tangent Y, v 0 + v' 0 = w ∧ IsTangentAlong e γ v ∧ IsTangentAlong e γ v' ∧
      (∀ t ≤ 0, linearisedFlow he u q γ v t = 0) ∧ (∀ t ≥ 0, linearisedFlow he u q γ v' t = 0) ∧
      (∃ c z, TendsToPoint e atBot γ c ∧ IsOrbitTangent he u c z ∧ TendsToTangent e atBot v z) ∧
      ∃ c z, TendsToPoint e atTop γ c ∧ IsOrbitTangent he u c z ∧ TendsToTangent e atTop v' z := by
  obtain ⟨h, hhT, hh, hh0, hhS⟩ := exists_formalSolution hu hu0 hq hγ.1 hγ.2.1 hγ.2.2.1 hT hw hwT
  have hL := IsTangentAlong.linearisedFlow hu hu0 hq hγ.1 hγ.2.1 hγ.2.2.1 hh
  set L := linearisedFlow he u q γ h with hLdef
  let p : ℝ → Tangent Y := fun t => if 0 < t then L t else 0
  have hp : IsSmoothTangentPath p := isSmoothTangentPath_positive fun n => by
    obtain ⟨S, -, hS, hSt⟩ := hhS n
    exact ⟨S, hS.1, hSt⟩
  let ψ : ℝ → ℝ := fun t => Real.smoothTransition (2 - t)
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hψ0 {t : ℝ} (ht : 2 ≤ t) : ψ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hψ1 {t : ℝ} (ht : t ≤ 1) : ψ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hψ0' {t : ℝ} (ht : 2 ≤ t) : deriv ψ t = 0 := IsLocalMin.deriv_eq_zero <|
    .of_forall fun s => (hψ0 ht).trans_le (Real.smoothTransition.nonneg _)
  have hψ1' {t : ℝ} (ht : t ≤ 1) : deriv ψ t = 0 := IsLocalMax.deriv_eq_zero <|
    .of_forall fun s => (Real.smoothTransition.le_one _).trans_eq (hψ1 ht).symm
  have hpT : IsTangentAlong e γ p := ⟨hp, fun t => by
    by_cases ht : 0 < t
    · simpa only [p, if_pos ht] using hL.2 t
    · simpa only [p, if_neg ht, zero_smul] using
        (hL.smul (contDiff_const (c := (0 : ℝ)))).2 t⟩
  obtain ⟨S₀, hS₀T, -, hS₀⟩ := hhS 0
  obtain ⟨S₁, -, -, hS₁⟩ := hhS 1
  have hL0 : L 0 = 0 := by simpa using hS₁ 0
  obtain ⟨v, hvT, hv, hvW⟩ := hreg (fun t => deriv ψ t • h t + ψ t • p t) (by
      rcases hT with rfl | ⟨-, rfl⟩
      · trivial
      · intro t
        have h1 : (h t).2.1 = 0 := hhT t
        have h2 : (S₀ t).2.1 = 0 := hS₀T t
        by_cases ht : 0 < t <;> simp [p, ht, hS₀, h1, h2])
    (IsTangentAlong.add he hγ.2.1 (hh.smul (contDiff_infty_iff_deriv.1 hψ).2) (hpT.smul hψ))
    ⟨2, fun t ht => by
      rcases le_abs.1 ht with ht | ht
      · rw [hψ0 ht, hψ0' ht, zero_smul, zero_smul, add_zero]
      · rw [hψ1' (by linarith), show p t = 0 from if_neg (by linarith), zero_smul, smul_zero,
          add_zero]⟩
  have hv1 : IsTangentAlong e γ fun t => (-1 : ℝ) • v t := hv.1.smul contDiff_const
  refine ⟨v, fun t => ψ t • h t + (-1 : ℝ) • v t, ?_, hv.1,
    IsTangentAlong.add he hγ.2.1 (hh.smul hψ) hv1, fun t ht => ?_, fun t ht => ?_, hv.2.1, ?_⟩
  · simp only [hψ1 zero_le_one, hh0]
    module
  · rw [hvW]
    simp [hψ1' (ht.trans zero_le_one), p, ht.not_gt]
  · rw [linearisedFlow_add hu hu0 hq (fun t => (hγ.2.1 t).1) (hh.smul hψ).1 hv1.1, Pi.add_apply,
      linearisedFlow_smul γ hψ hh.1, linearisedFlow_smul γ contDiff_const hv.1.1, hvW, ← hLdef]
    rcases ht.eq_or_lt with rfl | ht
    · simp [p, hL0]
    · simp only [p, if_pos ht, deriv_const, zero_smul, zero_add]
      module
  · obtain ⟨c, z, hc, ⟨f, hf, rfl⟩, hz⟩ := hv.2.2
    have hcc : IsConfiguration e c := by
      obtain ⟨c', hc', h'⟩ := hγ.2.2.2.2
      rw [hc.unique h']
      exact hc'.1.1
    have hs := isSmoothField_gaugeDirection he (contMDiff_direction he u hu hu0) hcc.1 hf
    refine ⟨c, _, hc, ⟨(-1 : ℝ) • f,
      ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp hf, rfl⟩, ?_⟩
    rw [gaugeDirection_smul c (-1) hf]
    have h2 : ∀ᶠ t in atTop, ψ t • h t + (-1 : ℝ) • v t = (-1 : ℝ) • v t := by
      filter_upwards [eventually_ge_atTop 2] with t ht
      rw [hψ0 ht, zero_smul, zero_add]
    refine ⟨fun w ε hε => ?_, ?_, fun w ε hε => ?_⟩
    · filter_upwards [h2, tendsSmoothly_smul he (fun t => (hv.1.2 t).1.1) hs.1
        (tendsto_const_nhds (x := (-1 : ℝ))) hz.1 w ε hε] with t h3 h4
      rw [h3]
      exact h4
    · exact (hz.2.1.const_mul (-1)).congr' (h2.mono fun t h3 =>
        (congrArg (fun v : Tangent Y => v.2.1) h3).symm)
    · filter_upwards [h2, tendsSmoothly_smul he (fun t => (hv.1.2 t).1.2) hs.2
        (tendsto_const_nhds (x := (-1 : ℝ))) hz.2.2 w ε hε] with t h3 h4
      rw [h3]
      exact h4

omit [T2Space Y] hu hu0 hq in
/-- The scalar product of an obstruction with a solution on a half-line is constant. -/
private theorem tangentInner_eq_zero_halfLine {T : Set (ℝ → Tangent Y)} {κ v : ℝ → Tangent Y}
    (hκ : IsObstructionWithin he u q T γ κ) (hv : IsTangentAlong e γ v)
    (hT : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → (fun t => χ t • v t) ∈ T)
    (hL : IsSmoothTangentPath (linearisedFlow he u q γ v)) {S : Set ℝ} (hS : Convex ℝ S)
    {l : Filter ℝ} [l.NeBot] (hSl : S ∈ l) (hvS : ∀ t ∈ S, linearisedFlow he u q γ v t = 0)
    (hvl : Tendsto (fun t => tangentInner e (κ t) (v t)) l (𝓝 0)) {t : ℝ} (ht : t ∈ S) :
    tangentInner e (κ t) (v t) = 0 := by
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hvl
  filter_upwards [hSl] with s hs
  have h1 := hS.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun s _ => (hκ.hasDerivAt_tangentInner hv hT hL s).hasDerivWithinAt) (fun s hs => by
      rw [hvS s hs]
      simp [tangentInner, fieldInner]) hs ht
  rw [zero_mul, norm_le_zero_iff] at h1
  exact sub_eq_zero.1 h1

/-- **Obstructions are orthogonal to the solutions on a half-line** of the linearised equation with
which their scalar product tends to zero.  The solution need not lie in the boundary if the
obstruction does. -/
theorem IsObstructionWithin.tangentInner_eq_zero_of_tendsto
    (hγ : IsSmoothTangentPath (coordinates γ)) {T : Set (ℝ → Tangent Y)}
    (hT : T = univ ∨ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
    {κ v : ℝ → Tangent Y} (hκ : IsObstructionWithin he u q T γ κ) (hv : IsTangentAlong e γ v)
    {S : Set ℝ} (hS : Convex ℝ S) {l : Filter ℝ} [l.NeBot] (hSl : S ∈ l)
    (hvS : ∀ t ∈ S, linearisedFlow he u q γ v t = 0)
    (hvl : Tendsto (fun t => tangentInner e (κ t) (v t)) l (𝓝 0)) {t : ℝ} (ht : t ∈ S) :
    tangentInner e (κ t) (v t) = 0 := by
  have hL {v : ℝ → Tangent Y} (hv : IsTangentAlong e γ v) :=
    isSmoothTangentPath_linearisedFlow (he := he) hu hu0 hq hγ hv.1
  rcases hT with rfl | ⟨h0, rfl⟩
  · exact tangentInner_eq_zero_halfLine hκ hv (fun _ _ => trivial) (hL hv) hS hSl hvS hvl ht
  have hb : IsTangentAlong e γ (boundaryPart v) := ⟨⟨hv.1.1, contDiff_const⟩, hv.2⟩
  have h1 (t : ℝ) : tangentInner e (κ t) (boundaryPart v t) = tangentInner e (κ t) (v t) := by
    have h2 : (κ t).2.1 = 0 := hκ.mem t
    simp [tangentInner, boundaryPart, h2]
  rw [← h1]
  refine tangentInner_eq_zero_halfLine hκ hb (fun χ _ t => mul_zero (χ t)) (hL hb) hS hSl
    (fun t ht => ?_) (by simpa only [h1] using hvl) ht
  have h2 := (isSplitAlong_of_isTame hu hu0 hq hγ h0).linearisedFlow_eq hv.2 t
  rw [hvS t ht] at h2
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa using (congrArg (fun v : Tangent Y => v.1) h2).symm
  · simp [linearisedFlow, tangentTimeDeriv, boundaryPart, hessian, blownGradient, BlownUp.move, h0]
  · simpa using (congrArg (fun v : Tangent Y => v.2.2) h2).symm

/-- An obstruction is orthogonal to a solution on a half-line which decays modulo gauge. -/
private theorem tangentInner_eq_zero_of_isOrbitTangent (hγ : IsTrajectory he u q a b γ)
    {T : Set (ℝ → Tangent Y)} (hT : T = univ ∨ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
    {κ v : ℝ → Tangent Y} (hκ : IsObstructionWithin he u q T γ κ) (hv : IsTangentAlong e γ v)
    {S : Set ℝ} (hS : Convex ℝ S) {l : Filter ℝ} [l.NeBot] (hl : l ≤ cocompact ℝ) (hSl : S ∈ l)
    (hvS : ∀ t ∈ S, linearisedFlow he u q γ v t = 0)
    (hl' : ∃ c, IsConfiguration e c ∧ TendsToPoint e l γ c)
    (hvl : ∃ c z, TendsToPoint e l γ c ∧ IsOrbitTangent he u c z ∧ TendsToTangent e l v z) {t : ℝ}
    (ht : t ∈ S) : tangentInner e (κ t) (v t) = 0 := by
  obtain ⟨c', hc', h'⟩ := hl'
  obtain ⟨c, z, hc, ⟨f, hf, rfl⟩, hz⟩ := hvl
  rw [← hc.unique h'] at hc'
  exact hκ.tangentInner_eq_zero_of_tendsto hu hu0 hq hγ.1 hT hv hS hSl hvS
    (hκ.tendsto_tangentInner hl (fun t => (hv.2 t).1)
      (isSmoothField_gaugeDirection he (contMDiff_direction he u hu hu0) hc'.1 hf) hz) ht

omit hu hu0 hq [CompactSpace Y] [T2Space Y] in
/-- Obstructions along the translate of a path. -/
private theorem isObstructionWithin_comp_add_const {T : Set (ℝ → Tangent Y)}
    (hT : T = univ ∨ T = boundaryVariations) {κ : ℝ → Tangent Y}
    (hκ : IsObstructionWithin he u q T γ κ) (s : ℝ) :
    IsObstructionWithin he u q T (fun t => γ (t + s)) fun t => κ (t + s) where
  mem := by
    rcases hT with rfl | rfl
    exacts [trivial, fun t => hκ.mem (t + s)]
  isTangentAlong := by
    have hs : ContDiff ℝ ∞ fun t : ℝ => t + s := contDiff_id.add contDiff_const
    exact ⟨⟨isSmoothFamily_comp hκ.isTangentAlong.1.1 hs, hκ.isTangentAlong.1.2.comp hs⟩,
      fun t => hκ.isTangentAlong.2 (t + s)⟩
  exists_tangentInner_le := by
    obtain ⟨C, δ, hδ, h⟩ := hκ.exists_tangentInner_le
    have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
      ((add_nonneg (fieldInner_self_nonneg _ _) (mul_self_nonneg _)).trans (h 0)) (Real.exp_pos _)
    refine ⟨C * Real.exp (δ * |s|), δ, hδ, fun t => (h (t + s)).trans ?_⟩
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    have h1 := abs_add_le (t + s) (-s)
    rw [add_neg_cancel_right, abs_neg] at h1
    nlinarith
  integral_eq_zero v hvT hv := fun ⟨R, hR⟩ => by
    have hs : ContDiff ℝ ∞ fun t : ℝ => t + -s := contDiff_id.add contDiff_const
    have h1 := hκ.integral_eq_zero (fun t => v (t + -s)) (by
      rcases hT with rfl | rfl
      exacts [trivial, fun t => hvT _]) ⟨⟨isSmoothFamily_comp hv.1.1 hs, hv.1.2.comp hs⟩,
        fun t => by simpa using hv.2 (t + -s)⟩ ⟨R + |s|, fun t ht => hR _ (by
          have h1 := abs_add_le (t + -s) s
          rw [neg_add_cancel_right] at h1
          linarith)⟩
    rw [← integral_add_right_eq_self _ s] at h1
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_)) h1
    have h2 := linearisedFlow_comp_add_const (he := he) (u := u) (q := q) (γ := γ)
      (v := fun t => v (t + -s)) s t
    simp only [add_neg_cancel_right] at h2
    exact congrArg _ h2

/-- The moduli space is regular if the obstructions along its trajectories vanish at time zero. -/
theorem isRegular_of_forall_isObstructionWithin [ConnectedSpace Y]
    (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)
    (h : ∀ γ, IsTrajectory he u q a b γ → ∀ T κ,
      (T = univ ∨ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations) →
      (a ∈ stableClasses he u q → b ∈ unstableClasses he u q → T = boundaryVariations) →
      IsObstructionWithin he u q T γ κ → κ 0 = 0) : IsRegular he u q a b := by
  intro γ hγ
  have key {T : Set (ℝ → Tangent Y)}
      (hT : T = univ ∨ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
      (hT' : a ∈ stableClasses he u q → b ∈ unstableClasses he u q → T = boundaryVariations) :
      IsRegularWithin he u q T γ := by
    refine (isRegularWithin_iff_forall_isObstructionWithin hu hu0 hq hc hγ hT).2 fun κ hκ =>
      funext fun s => ?_
    simpa using h _ (hγ.comp_add_const s) T _ (hT.imp_right fun h => ⟨fun t => h.1 _, h.2⟩) hT'
      (isObstructionWithin_comp_add_const (hT.imp_right And.right) hκ s)
  exact ⟨fun hab => key (.inr ⟨radius_eq_zero_of_isTrajectory hu hu0 hq (.inl hab.1) hγ, rfl⟩)
    fun _ _ => rfl, fun hab => key (.inl rfl) fun ha hb => absurd ⟨ha, hb⟩ hab⟩

/-- **Regular moduli spaces are transverse intersections** of the unstable manifold of `a` and the
stable manifold of `b`.  The tangent spaces of the two manifolds at the point `γ 0` of a trajectory
consist of the values at time zero of the solutions `v` and `v'` of the linearised equation at
negative and at positive times which decay modulo gauge.  The moduli space is regular exactly if
they span the tangent space of the blow-up at `γ 0`, or that of its boundary in the boundary
obstructed case. -/
theorem isRegular_iff_transverse [ConnectedSpace Y]
    (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) :
    IsRegular he u q a b ↔ ∀ γ, IsTrajectory he u q a b γ → ∀ w, IsTangent e (γ 0) w →
      (a ∈ stableClasses he u q → b ∈ unstableClasses he u q → w.2.1 = 0) →
      ∃ v v' : ℝ → Tangent Y, v 0 + v' 0 = w ∧ IsTangentAlong e γ v ∧ IsTangentAlong e γ v' ∧
        (∀ t ≤ 0, linearisedFlow he u q γ v t = 0) ∧ (∀ t ≥ 0, linearisedFlow he u q γ v' t = 0) ∧
        (∃ c z, TendsToPoint e atBot γ c ∧ IsOrbitTangent he u c z ∧ TendsToTangent e atBot v z) ∧
        ∃ c z, TendsToPoint e atTop γ c ∧ IsOrbitTangent he u c z ∧
          TendsToTangent e atTop v' z := by
  have h0 {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ) (h : a ∈ stableClasses he u q) :=
    radius_eq_zero_of_isTrajectory hu hu0 hq (.inl h) hγ
  constructor
  · intro h γ hγ w hw hwab
    by_cases hab : a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q
    · exact exists_halfSolutions hu hu0 hq hγ (.inr ⟨h0 hγ hab.1, rfl⟩) ((h γ hγ).1 hab) hw
        fun _ => hwab hab.1 hab.2
    · exact exists_halfSolutions hu hu0 hq hγ (.inl rfl) ((h γ hγ).2 hab) hw trivial
  · refine fun h => isRegular_of_forall_isObstructionWithin hu hu0 hq hc
      fun γ hγ T κ hT hab hκ => ?_
    obtain ⟨v, v', hsum, hv, hv', h1, h2, h3, h4⟩ := h _ hγ (κ 0) (hκ.isTangentAlong.2 0)
      fun ha hb => by
        obtain rfl := hab ha hb
        exact hκ.mem 0
    have h5 := tangentInner_eq_zero_of_isOrbitTangent hu hu0 hq hγ hT hκ hv (convex_Iic 0)
      atBot_le_cocompact (Iic_mem_atBot 0) h1 (by
        obtain ⟨c, hc, h⟩ := hγ.2.2.2.1
        exact ⟨c, hc.1.1, h⟩) h3 (mem_Iic.2 le_rfl)
    have h6 := tangentInner_eq_zero_of_isOrbitTangent hu hu0 hq hγ hT hκ hv' (convex_Ici 0)
      atTop_le_cocompact (Ici_mem_atTop 0) h2 (by
        obtain ⟨c, hc, h⟩ := hγ.2.2.2.2
        exact ⟨c, hc.1.1, h⟩) h4 (mem_Ici.2 le_rfl)
    have h7 := tangentInner_smul_add_smul he (hκ.isTangentAlong.2 0).1 (hv.2 0).1 (hv'.2 0).1 1 1
    rw [one_smul, one_smul, hsum, h5, h6, mul_zero, add_zero] at h7
    exact eq_zero_of_tangentInner_self he (hκ.isTangentAlong.2 0).1 h7

end MonopoleFloer
