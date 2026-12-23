/-
A Heegaard surface round two disjoint closed tubes.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotDiagramPlaced
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageVertex
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LinkFrames
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TubeSteps
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TunnelHeight
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.WideTubes
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.Side

/-!
# A Heegaard surface round two disjoint closed tubes

Two disjoint closed tubes lie below one side of a based three-manifold: the exterior of slightly
wider tubes with tunnels, the basepoint being on the side of a tunnel.

## Main results

* `RefinedNotions.exists_linkSide`: the side, with a height above the tubes.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace RefinedNotions

open Canon HandleCalculus FloerAnalysis FloerAnalysis.Link GaugeAnalysis.KnotExterior Knot
  FurtherTheory.FloerNaturality FurtherProofs.ContactClass FurtherProofs.FloerNaturality
open FloerAnalysis.Surgery (sidePoint tunnelSide_eq)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {K C : Knot.Link (𝓡 3) X.carrier 1}

/-- A side of the based manifold above which lie two closed tubes: it is the exterior of slightly
wider tubes with tunnels, and the basepoint is on the side of a tunnel. -/
structure LinkSide (T : Knot.Tube K) (S : Knot.Tube C) where
  /-- The level of the wider tubes. -/
  level : ℝ
  level_pos : 0 < level
  level_lt_one : level < 1
  /-- The link of the two cores. -/
  link : Knot.Link (𝓡 3) X.carrier 2
  /-- The wider tubes. -/
  tube : Knot.Tube link
  mem_closedTube_iff (x : X.carrier) :
    x ∈ tube.closedTube ↔ levelFn T x ≤ level ∨ levelFn S x ≤ level
  lt_or_lt (x : X.carrier) : level < levelFn T x ∨ level < levelFn S x
  tube_zero (t : ℝ) (w : ℂ) (hw : ‖w‖ = 1) : tube 0 (t, w) = T 0 (t, √(1 + level) • w)
  tube_one (t : ℝ) (w : ℂ) (hw : ‖w‖ = 1) : tube 1 (t, w) = S 0 (t, √(1 + level) • w)
  /-- The number of tunnels, less one. -/
  count : ℕ
  /-- The tunnels. -/
  tunnel : Fin (count + 1) → E3 → X.carrier
  /-- The places of the meridians. -/
  meridian : Fin 2 → ℝ
  /-- The angles of the parallels. -/
  parallel : Fin 2 → ℝ
  isLinkFrame : IsLinkFrame (M := X.toClosed) tube tunnel meridian parallel
  exists_basepoint : ∃ j, tunnel j (sidePoint (1 / 2) 1) = X.basepoint
  /-- The side. -/
  side : BasedSide X
  side_eq : side.carrier = (linkBody (M := X.toClosed) tube tunnel)ᶜ

/-- Functions of two disjoint tubes as one function. -/
theorem exists_jointFunction {T : Knot.Tube K} {S : Knot.Tube C}
    (hTS : Disjoint T.closedTube S.closedTube) {k q r : X.carrier → ℝ}
    (hk : ∀ x, k x ≤ 0 ↔ x ∈ T.closedTube ∪ S.closedTube)
    (hkT : ∀ x ∈ T.closedTube, k =ᶠ[𝓝 x] levelFn T) (hkS : ∀ x ∈ S.closedTube, k =ᶠ[𝓝 x] levelFn S)
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q)
    (hq0 : ∀ x, levelFn T x = 0 → q =ᶠ[𝓝 x] fun y => levelFn T y - 1)
    (hqT : ∀ x, levelFn T x ≤ 0 → q x < 0 ∧ (IsCriticalPoint (𝓡 3) q x →
      IsNondegenerateCriticalPoint (𝓡 3) q x ∧ IsLowCritical q x))
    (hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r)
    (hr0 : ∀ x, levelFn S x = 0 → r =ᶠ[𝓝 x] fun y => levelFn S y - 1)
    (hrS : ∀ x, levelFn S x ≤ 0 → r x < 0 ∧ (IsCriticalPoint (𝓡 3) r x →
      IsNondegenerateCriticalPoint (𝓡 3) r x ∧ IsLowCritical r x)) :
    ∃ p : X.carrier → ℝ, (∀ x ∈ T.closedTube, p =ᶠ[𝓝 x] q) ∧ (∀ x ∈ S.closedTube, p =ᶠ[𝓝 x] r) ∧
      (∀ x, k x ≤ 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ p x) ∧
      (∀ x, k x = 0 → p =ᶠ[𝓝 x] fun y => k y - 1) ∧
      ∀ x, k x ≤ 0 → p x < 0 ∧ (IsCriticalPoint (𝓡 3) p x →
        IsNondegenerateCriticalPoint (𝓡 3) p x ∧ IsLowCritical p x) := by
  classical
  let p : X.carrier → ℝ := fun x => if levelFn T x < levelFn S x then q x else r x
  have hpT : ∀ x ∈ T.closedTube, p =ᶠ[𝓝 x] q := fun x hx => by
    have h0 := not_le.1 fun h => disjoint_left.1 hTS hx ((mem_closedTube_iff_levelFn x).2 h)
    filter_upwards [(contMDiff_levelFn T).continuous.continuousAt.eventually_lt
      (contMDiff_levelFn S).continuous.continuousAt
      (((mem_closedTube_iff_levelFn x).1 hx).trans_lt h0)] with y hy
    exact if_pos hy
  have hpS : ∀ x ∈ S.closedTube, p =ᶠ[𝓝 x] r := fun x hx => by
    have h0 := not_le.1 fun h => disjoint_right.1 hTS hx ((mem_closedTube_iff_levelFn x).2 h)
    filter_upwards [(contMDiff_levelFn S).continuous.continuousAt.eventually_lt
      (contMDiff_levelFn T).continuous.continuousAt
      (((mem_closedTube_iff_levelFn x).1 hx).trans_lt h0)] with y hy
    exact if_neg hy.not_gt
  refine ⟨p, hpT, hpS, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact ((hk x).1 hx).elim (fun h => (hq x).congr_of_eventuallyEq (hpT x h))
      fun h => (hr x).congr_of_eventuallyEq (hpS x h)
  · exact ((hk x).1 hx.le).elim
      (fun h => (hpT x h).trans <| (hq0 x ((hkT x h).eq_of_nhds ▸ hx)).trans <|
        (hkT x h).mono fun y hy => congrArg (· - 1) hy.symm)
      fun h => (hpS x h).trans <| (hr0 x ((hkS x h).eq_of_nhds ▸ hx)).trans <|
        (hkS x h).mono fun y hy => congrArg (· - 1) hy.symm
  · obtain ⟨e, hpe, he, hec⟩ : ∃ e : X.carrier → ℝ, p =ᶠ[𝓝 x] e ∧ e x < 0 ∧
        (IsCriticalPoint (𝓡 3) e x → IsNondegenerateCriticalPoint (𝓡 3) e x ∧ IsLowCritical e x) :=
      ((hk x).1 hx).elim
        (fun h => ⟨q, hpT x h, hqT x ((mem_closedTube_iff_levelFn x).1 h)⟩)
        fun h => ⟨r, hpS x h, hrS x ((mem_closedTube_iff_levelFn x).1 h)⟩
    rw [hpe.eq_of_nhds, isLowCritical_iff_of_eventuallyEq hpe]
    refine ⟨he, fun hc => ?_⟩
    obtain ⟨h3, h4⟩ := hec ((isCriticalPoint_iff_of_eventuallyEq hpe).1 hc)
    exact ⟨h3.congr_of_eventuallyEq hpe, h4⟩

/-- **The function of tunnels.** A function of the tubes with low critical points is the negative of
an ordered function whose side is the exterior of the tubes with their tunnels. -/
theorem IsLinkFrame.exists_isOrdered {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    {n t : ℕ} {L : Knot.Link (𝓡 3) M.carrier n} {U : Knot.Tube L} {φ : Fin t → E3 → M.carrier}
    {a θ : Fin n → ℝ} (hφ : IsLinkFrame U φ a θ) {k p : M.carrier → ℝ} {c : ℝ} (hc : 0 < c)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hkreg : ∀ x, 0 ≤ k x → k x ≤ c → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0)
    (hUk : U.closedTube = {x | k x ≤ c}) (hp : ∀ x, k x ≤ 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ p x)
    (hp0 : ∀ x, k x = 0 → p =ᶠ[𝓝 x] fun y => k y - 1)
    (hpc : ∀ x, k x ≤ 0 → p x < 0 ∧ (IsCriticalPoint (𝓡 3) p x →
      IsNondegenerateCriticalPoint (𝓡 3) p x ∧ IsLowCritical p x)) :
    ∃ f Y, IsOrdered f Y ∧ {x | f x < 0} = (linkBody U φ)ᶜ ∧
      (∀ x ∈ frontier (linkBody U φ), f x = 0) ∧ ∀ x, k x ≤ 0 → f =ᶠ[𝓝 x] fun y => -p y := by
  obtain ⟨h, w, hh, hw, hh1, hh2, hwh, hwc⟩ :=
    exists_side_of_isSmoothHeegaardSplitting hφ.isSplitting
  have hsp := Bridge.isHeegaardSplitting_of_smooth hφ.isSplitting
  have hint := MOV.interior_fst_eq hsp
  obtain ⟨f, hf⟩ := exists_isLowHeight_of_isTunnelCharts hk hc hkreg (hUk ▸ hφ.isTunnelCharts) hh
    (fun x hx h0 => by
      obtain ⟨v, hv, -⟩ := hwh x hx
      rw [differential, h0] at hv
      exact lt_irrefl _ hv)
    fun x => by
      rw [← hh1, linkBody, hUk]
      simp
  have hkh : ∀ x, k x ≤ 0 → 0 < h x := fun x hx => by
    have hx' : x ∈ interior (linkBody U φ) := mem_interior.2 ⟨{y | k y < c},
      fun y (hy : k y < c) => Or.inl (hUk.symm.subset hy.le),
      isOpen_lt hk.continuous continuous_const, hx.trans_lt hc⟩
    rw [hint] at hx'
    exact not_le.1 fun h0 => hx' ((hh2 x).2 h0)
  obtain ⟨F, hF, hFh⟩ := hf.exists_isSideHeight hk hh hkh hw hwh hwc
  obtain ⟨G, Y, h1, h2, hGp, hGF⟩ := exists_isOrdered_of_isSideHeight hk hF hp hp0 hpc
  have hlow : {x | G x < 0} = (closure (linkBody U φ)ᶜ)ᶜ := by
    ext x
    rw [mem_ofPred_eq, mem_compl_iff, hh2, not_le]
    rcases le_or_gt (k x) 0 with h0 | h0
    · exact iff_of_true ((hGp x h0).eq_of_nhds ▸ (hpc x h0).1) (hkh x h0)
    · rw [hGF x h0]
      exact hFh x h0
  have hup : {x | -G x < 0} = (linkBody U φ)ᶜ := by
    rw [← compl_closure_of_isSplitting h1.splitting, hlow, ← hint,
      (MOV.closure_interior_fst hsp).1]
  refine ⟨_, _, h2, hup, fun x hx => ?_, fun x hx => (hGp x hx).mono fun y hy => congrArg (-·) hy⟩
  have hx1 : x ∈ linkBody U φ ∩ closure (linkBody U φ)ᶜ :=
    hφ.isSplitting.inter_eq_frontier_fst.symm.subset hx
  have h3 : ¬-G x < 0 := fun h0 => hup.subset h0 hx1.1
  have h4 : ¬G x < 0 := fun h0 => hlow.subset h0 hx1.2
  linarith [not_lt.1 h3, not_lt.1 h4]

/-- **Sides below two tubes.** -/
theorem exists_linkSide {T : Knot.Tube K} {S : Knot.Tube C}
    (hTS : Disjoint T.closedTube S.closedTube) (hT : X.basepoint ∉ T.closedTube)
    (hS : X.basepoint ∉ S.closedTube) {q r : X.carrier → ℝ} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q)
    (hq0 : ∀ x, levelFn T x = 0 → q =ᶠ[𝓝 x] fun y => levelFn T y - 1)
    (hqT : ∀ x, levelFn T x ≤ 0 → q x < 0 ∧ (IsCriticalPoint (𝓡 3) q x →
      IsNondegenerateCriticalPoint (𝓡 3) q x ∧ IsLowCritical q x))
    (hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r)
    (hr0 : ∀ x, levelFn S x = 0 → r =ᶠ[𝓝 x] fun y => levelFn S y - 1)
    (hrS : ∀ x, levelFn S x ≤ 0 → r x < 0 ∧ (IsCriticalPoint (𝓡 3) r x →
      IsNondegenerateCriticalPoint (𝓡 3) r x ∧ IsLowCritical r x)) :
    ∃ (D : LinkSide T S) (f : X.carrier → ℝ), D.side.IsBelow f (T.closedTube ∪ S.closedTube) ∧
      (∀ x ∈ T.closedTube, f =ᶠ[𝓝 x] fun y => -q y) ∧
      ∀ x ∈ S.closedTube, f =ᶠ[𝓝 x] fun y => -r y := by
  obtain ⟨c, hc, L, U, k, hk, hkreg, hUk, hkc, hlt, hk0, hkT, hkS, hxU, hU0, hU1⟩ :=
    exists_wideLink T S hTS hT hS
  obtain ⟨_ | t, φ, a, θ, j, hφ, hj⟩ :=
    exists_isLinkFrame_apply_eq (M := X.toClosed) U one_lt_two hxU
  · exact j.elim0
  obtain ⟨p, hpT, hpS, hp, hp0, hpc⟩ :=
    exists_jointFunction hTS hk0 hkT hkS hq hq0 hqT hr hr0 hrS
  obtain ⟨f, Y, hf, hfN, hf0, hfp⟩ := hφ.exists_isOrdered hc.1 hk hkreg hUk hp hp0 hpc
  obtain ⟨V, hV⟩ := exists_basedSide_of_isOrdered hf <| hf0 _ <| by
    rw [frontier_linkBody (M := X.toClosed) hφ.isTunnelCharts, tunnelSide_eq]
    exact Or.inr (mem_iUnion.2 ⟨j, sidePoint (1 / 2) 1,
      ⟨(1 / 2, 1), ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩, rfl⟩, hj⟩)
  have hfT : ∀ x ∈ T.closedTube, f =ᶠ[𝓝 x] fun y => -q y := fun x hx =>
    (hfp x ((hk0 x).2 (Or.inl hx))).trans ((hpT x hx).mono fun y hy => congrArg (-·) hy)
  have hfS : ∀ x ∈ S.closedTube, f =ᶠ[𝓝 x] fun y => -r y := fun x hx =>
    (hfp x ((hk0 x).2 (Or.inr hx))).trans ((hpS x hx).mono fun y hy => congrArg (-·) hy)
  have hVf : V.IsBelow f (T.closedTube ∪ S.closedTube) :=
    isBelow_of_isOrdered hf hV (fun x _ => .rfl) fun x hx => by
      rw [(hfp x ((hk0 x).2 hx)).eq_of_nhds]
      exact neg_pos.2 (hpc x ((hk0 x).2 hx)).1
  let D : LinkSide T S :=
    { level := c
      level_pos := hc.1
      level_lt_one := hc.2
      link := L
      tube := U
      mem_closedTube_iff := fun x => by rw [hUk, mem_ofPred_eq, hkc]
      lt_or_lt := hlt
      tube_zero := hU0
      tube_one := hU1
      count := t
      tunnel := φ
      meridian := a
      parallel := θ
      isLinkFrame := hφ
      exists_basepoint := ⟨j, hj⟩
      side := V
      side_eq := hV.trans hfN }
  exact ⟨D, f, hVf, hfT, hfS⟩

end RefinedNotions

end
