/-
Morse functions of the sides of a turned two-handle triple with one germ about the tube.
-/
import Canon.Bridge.Proofs.Heegaard.Tunnel.TubeHeight
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Ordered
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.TubeBends
import Canon.Lemmas.FurtherProofs.FloerNaturality.OtherSide.Proofs.Side

/-!
# Functions with one germ about the tube

The closed tube of a knot carries a function which rises to its edge and has only low critical
points.  The height of a turned two-handle triple continues it.  So the part of the manifold below
the common surface is the sublevel of a Morse function whose germ about the tube, in the part above,
does not depend on the triple.

## Main results

* `RefinedNotions.exists_tubeFunction`: the function on the tube.
* `RefinedNotions.exists_isOrdered_of_isSideHeight`: the tube filled.
* `RefinedNotions.exists_isOrdered_of_turnedTwoHandleTriple`: the function of a triple.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace RefinedNotions

open Canon Bridge HandleCalculus HeegaardFloer FloerAnalysis GaugeAnalysis.KnotExterior
  FurtherTheory.FloerNaturality FurtherProofs.ContactClass FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K}

/-- A function rises to the edge of the closed tube as the level function does, and within it is
negative. Its critical points there are a minimum and a saddle of index one, both on the core. -/
theorem exists_tubeFunction_axis (T : Knot.Tube K) :
    ∃ q : X.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q ∧
      (∀ x, -1 / 3 < levelFn T x → q =ᶠ[𝓝 x] fun y => levelFn T y - 1) ∧
      (∀ x, levelFn T x ≤ 0 → q x < 0 ∧ (IsCriticalPoint (𝓡 3) q x →
        ∃ i : ℕ, i ≤ 1 ∧ x = tubeParam T (axisPoint (i * Real.pi)))) ∧
      ∀ i : ℕ, i ≤ 1 →
        ∃ ψ, IsMorseChart (n := 3) q (tubeParam T (axisPoint (i * Real.pi))) i ψ := by
  let N : Canon.ClosedOrientedManifold 3 :=
    { carrier := X.carrier, orientation := X.orientation.toOther }
  let p : E3 → X.carrier := tubeParam T
  obtain ⟨g, hg, hgI, hgm⟩ : ∃ g : X.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧
      (∀ x, g x ∈ Ioo (0 : ℝ) 1) ∧ ∀ y, radialSq y ≤ 9 / 4 → g (p y) = modelHeight y :=
    exists_height (M := N) T
  have hk := contMDiff_levelFn T
  obtain ⟨q, hq, hq1, hq2, hq3⟩ := exists_join hk (f := fun x => -3 + g x)
    (g := fun x => levelFn T x - 1) (contMDiff_const.add hg) (hk.sub contMDiff_const)
    (α := -2 / 3) (β := -1 / 3) (by norm_num) fun x h1 _ => by linarith [(hgI x).2]
  have hrad : Continuous fun y : E3 => radialSq y := by unfold radialSq; fun_prop
  have hnear : ∀ x, -1 / 3 < levelFn T x → q =ᶠ[𝓝 x] fun y => levelFn T y - 1 := fun x hx =>
    (hk.continuous.continuousAt.eventually_const_lt hx).mono fun y hy => hq2 y hy.le
  have hlev : ∀ z, radialSq z < 2 → levelFn T (p z) = radialSq z - 1 := fun z hz => by
    refine (levelFn_apply T (tubeCoords z).1 (tubeCoords z).2).trans ?_
    rw [norm_sq_tubeCoords, profile_of_le (by linarith)]
  refine ⟨q, hq, hnear, fun x hx => ⟨?_, fun hc => ?_⟩, fun i hi => ?_⟩
  rotate_left 2
  · obtain ⟨ψ, ⟨h1, h2, h3, h4⟩, -⟩ := exists_isMorseChart_axis (M := N) T hi fun z hz =>
      hgm z (hz.le.trans (by norm_num))
    have hψ : IsMorseChart (n := 3) (fun x => -3 + g x) (p (axisPoint (i * Real.pi))) i ψ :=
      ⟨h1, h2, h3, fun x hx => (congrArg (-3 + ·) (h4 x hx)).trans (add_assoc _ _ _).symm⟩
    have h0 : radialSq (axisPoint (i * Real.pi)) = 0 := by simp [radialSq, axisPoint_apply]
    exact ⟨_, hψ.restr (isOpen_lt hk.continuous continuous_const)
      (show levelFn T _ < -2 / 3 by rw [hlev _ (by rw [h0]; norm_num), h0]; norm_num)
      fun x hx => hq1 x (le_of_lt hx)⟩
  · rcases le_total (levelFn T x) (-2 / 3) with h1 | h1
    · rw [hq1 x h1]
      linarith [(hgI x).2]
    · rcases le_total (levelFn T x) (-1 / 3) with h2 | h2
      · linarith [(hq3 x h1 h2).2.1]
      · rw [hq2 x h2]
        linarith
  obtain ⟨y, hy, rfl⟩ : ∃ y, radialSq y ≤ 1 ∧ p y = x :=
    exists_of_mem_closedTube T ((mem_closedTube_iff_levelFn x).2 hx)
  rw [hlev y (by linarith)] at hx
  rcases lt_or_ge (radialSq y) (1 / 3) with h1 | h1
  · -- near the core the function is that of the model
    have h2 : q =ᶠ[𝓝 (p y)] fun x => -3 + g x :=
      (hk.continuous.continuousAt.eventually_lt_const
        (by rw [hlev y (by linarith)]; linarith)).mono fun x hx => hq1 x hx.le
    obtain ⟨-, h3, -⟩ := isCritical_congr_const_add hg h2
    obtain ⟨hs, hr⟩ := (isCriticalPoint_iff_of_eventually_height (M := N) (T := T)
      (hg.mdifferentiableAt (by simp)) (eventually_of_mem
        ((isOpen_lt hrad continuous_const).mem_nhds h1) fun z (hz : radialSq z < 1 / 3) =>
          hgm z (by linarith))).1 (h3.1 hc)
    obtain ⟨i, k, hi, rfl⟩ := exists_periodShift_axisPoint hs hr
    exact ⟨i, hi, tubeParam_periodShift T k _⟩
  -- away from it the function rises with the distance
  exfalso
  have hrise : 0 < fderiv ℝ (fun z : E3 => radialSq z - 1) y (modelField y) := by
    have hl : ∀ l : Fin 3, HasFDerivAt (fun z : E3 => z l) (EuclideanSpace.proj l : E3 →L[ℝ] ℝ) y :=
      fun l => (EuclideanSpace.proj l : E3 →L[ℝ] ℝ).hasFDerivAt
    have h : HasFDerivAt (fun z : E3 => radialSq z - 1) _ y :=
      (((hl 1).pow 2).add ((hl 2).pow 2)).sub_const 1
    rw [h.fderiv]
    have e : radialSq y = y 1 ^ 2 + y 2 ^ 2 := rfl
    simp [modelField_apply]
    nlinarith
  have hkv : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (levelFn T) (p y)
      (differential (𝓡 3) (𝓡 3) p y (modelField y)) := by
    rw [differential_apply_image (M := N) (T := T) (hk.mdifferentiableAt (by simp))
      (eventually_of_mem ((isOpen_lt hrad continuous_const).mem_nhds (by linarith : radialSq y < 2))
        hlev)]
    exact hrise
  have hgv : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) g (p y)
      (differential (𝓡 3) (𝓡 3) p y (modelField y)) := by
    rw [differential_apply_image (M := N) (T := T) (hg.mdifferentiableAt (by simp))
      (eventually_of_mem ((isOpen_lt hrad continuous_const).mem_nhds (by linarith : radialSq y < 2))
        fun z (hz : radialSq z < 2) => hgm z (by linarith))]
    exact modelField_pos (.inr (by linarith))
  have hk1 : ∀ x, differential (𝓡 3) 𝓘(ℝ, ℝ) (fun x => levelFn T x - 1) x =
      differential (𝓡 3) 𝓘(ℝ, ℝ) (levelFn T) x := fun x =>
    (isCritical_congr_const_add (c := -1) hk (.of_forall fun y => by ring)).1
  refine (show 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) q (p y)
    (differential (𝓡 3) (𝓡 3) p y (modelField y)) from ?_).ne' (DFunLike.congr_fun hc.2 _)
  rcases lt_or_ge (-1 / 3) (levelFn T (p y)) with h2 | h2
  · rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) q (p y) = _ from (hnear _ h2).mfderiv_eq]
    rwa [← hk1] at hkv
  · refine (hq3 _ (by rw [hlev y (by linarith)]; linarith) h2).2.2 _ hkv ?_ (by rwa [hk1])
    rwa [(isCritical_congr_const_add (c := -3) hg (.of_forall fun y => rfl)).1]

/-- **The function of a tube.** A function rises to the edge of the closed tube as the level
function does, and within it is negative with low critical points. -/
theorem exists_tubeFunction (T : Knot.Tube K) :
    ∃ q : X.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q ∧
      (∀ x, levelFn T x = 0 → q =ᶠ[𝓝 x] fun y => levelFn T y - 1) ∧
      ∀ x, levelFn T x ≤ 0 → q x < 0 ∧ (IsCriticalPoint (𝓡 3) q x →
        IsNondegenerateCriticalPoint (𝓡 3) q x ∧ IsLowCritical q x) := by
  obtain ⟨q, hq, hq0, hqT, hψ⟩ := exists_tubeFunction_axis T
  refine ⟨q, hq, fun x hx => hq0 x (by rw [hx]; norm_num), fun x hx =>
    ⟨(hqT x hx).1, fun hc => ?_⟩⟩
  obtain ⟨i, hi, rfl⟩ := (hqT x hx).2 hc
  obtain ⟨ψ, hψ⟩ := hψ i hi
  have hq2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 2 q (tubeParam T (axisPoint (i * Real.pi))) :=
    (hq _).of_le (WithTop.coe_le_coe.2 le_top)
  exact ⟨hψ.isNondegenerateCriticalPoint hq2, (hψ.isLowCritical_iff hq2).2 hi⟩

/-- A Morse function whose low critical points are those where it is negative is ordered, and so is
its negative. -/
theorem isOrdered_of_forall {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] {f : M → ℝ} {Y : M → E3} (hf : IsMorseFunction (𝓡 3) f)
    (hY : IsPseudoGradient f Y)
    (h : ∀ p, IsCriticalPoint (𝓡 3) f p → f p ≠ 0 ∧ (f p < 0 ↔ IsLowCritical f p)) :
    IsOrdered f Y ∧ IsOrdered (fun x => -f x) fun x => -Y x := by
  have hs : IsSplitting f Y f := ⟨hY, ⟨hf.1, fun x hx => hY.pos x fun hc => (h x hc).1 hx⟩,
    fun p hp => (h p hp).2⟩
  exact ⟨⟨hf, hs⟩, hf.neg, isSplitting_neg hf hs⟩

/-- **A tube filled.** A height of the complement of the tube `k ≤ 0` is continued by a function of
the tube with low critical points to an ordered function. -/
theorem exists_isOrdered_of_isSideHeight {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {k F q : M → ℝ}
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hF : IsSideHeight k (fun x => k x - 1) F)
    (hq : ∀ x, k x ≤ 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ q x)
    (hq0 : ∀ x, k x = 0 → q =ᶠ[𝓝 x] fun y => k y - 1)
    (hqT : ∀ x, k x ≤ 0 → q x < 0 ∧ (IsCriticalPoint (𝓡 3) q x →
      IsNondegenerateCriticalPoint (𝓡 3) q x ∧ IsLowCritical q x)) :
    ∃ G Y, IsOrdered G Y ∧ IsOrdered (fun x => -G x) (fun x => -Y x) ∧
      (∀ x, k x ≤ 0 → G =ᶠ[𝓝 x] q) ∧ ∀ x, 0 < k x → G x = F x := by
  classical
  set G : M → ℝ := {x | k x ≤ 0}.piecewise q F
  have hGq : ∀ x, k x ≤ 0 → G =ᶠ[𝓝 x] q := fun x hx => by
    rcases hx.lt_or_eq with hx | hx
    · exact (hk.continuous.continuousAt.eventually_lt_const hx).mono fun y hy =>
        piecewise_eq_of_mem _ _ _ (le_of_lt hy)
    · filter_upwards [hq0 x hx, eventually_nhdsSet_iff_forall.1 hF.eventuallyEq x hx] with y h1 h2
      by_cases hy : y ∈ {x | k x ≤ 0}
      · exact piecewise_eq_of_mem _ _ _ hy
      · exact (piecewise_eq_of_notMem _ _ _ hy).trans (h2.trans h1.symm)
  have hGF : ∀ x, 0 < k x → G =ᶠ[𝓝 x] F := fun x hx =>
    (hk.continuous.continuousAt.eventually_const_lt hx).mono fun y hy =>
      piecewise_eq_of_notMem _ _ _ (not_le.2 hy)
  have hcrit : ∀ p, IsCriticalPoint (𝓡 3) G p →
      IsNondegenerateCriticalPoint (𝓡 3) G p ∧ G p ≠ 0 ∧ (G p < 0 ↔ IsLowCritical G p) :=
    fun p hp => by
      rcases le_or_gt (k p) 0 with h1 | h1
      · have h2 := hGq p h1
        obtain ⟨h3, h4⟩ := hqT p h1
        obtain ⟨h5, h6⟩ := h4 ((isCriticalPoint_iff_of_eventuallyEq h2).1 hp)
        rw [h2.eq_of_nhds, isLowCritical_iff_of_eventuallyEq h2]
        exact ⟨h5.congr_of_eventuallyEq h2, h3.ne, iff_of_true h3 h6⟩
      · have h2 := hGF p h1
        have h3 := (isCriticalPoint_iff_of_eventuallyEq h2).1 hp
        rw [h2.eq_of_nhds, isLowCritical_iff_of_eventuallyEq h2]
        exact ⟨(hF.nondegenerate p h1 h3).congr_of_eventuallyEq h2, hF.ne_zero p h1 h3,
          hF.neg_iff p h1 h3⟩
  have hG : IsMorseFunction (𝓡 3) G := ⟨fun x => by
    rcases le_or_gt (k x) 0 with h1 | h1
    · exact (hq x h1).congr_of_eventuallyEq (hGq x h1)
    · exact hF.contMDiff.contMDiffAt.congr_of_eventuallyEq (hGF x h1), fun p hp => (hcrit p hp).1⟩
  obtain ⟨Y, hY⟩ := hG.exists_isPseudoGradient
  obtain ⟨h1, h2⟩ := isOrdered_of_forall hG hY fun p hp => (hcrit p hp).2
  exact ⟨G, Y, h1, h2, hGq, fun x hx => (hGF x hx).eq_of_nhds⟩

variable {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}

/-- **The function of a triple.** The complement of the upper body of a turned two-handle triple is
the sublevel of an ordered function which about the tube is the negative of the given one. -/
theorem exists_isOrdered_of_turnedTwoHandleTriple (σ : TurnedTwoHandleTriple h D₀ J₀ D J)
    {q : X.carrier → ℝ} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q)
    (hq0 : ∀ x, levelFn T x = 0 → q =ᶠ[𝓝 x] fun y => levelFn T y - 1)
    (hqT : ∀ x, levelFn T x ≤ 0 → q x < 0 ∧ (IsCriticalPoint (𝓡 3) q x →
      IsNondegenerateCriticalPoint (𝓡 3) q x ∧ IsLowCritical q x)) :
    ∃ f Y, IsOrdered f Y ∧ {x | f x < 0} = D.upperBodyᶜ ∧
      ∀ x ∈ T.closedTube, f =ᶠ[𝓝 x] fun y => -q y := by
  obtain ⟨F, hF, hFD⟩ := exists_isSideHeight_of_turnedTwoHandleTriple σ
  obtain ⟨G, Y, h1, h2, hGq, hGF⟩ := exists_isOrdered_of_isSideHeight (contMDiff_levelFn T) hF
    (fun x _ => hq x) hq0 hqT
  refine ⟨_, _, h2, ?_, fun x hx => (hGq x ((mem_closedTube_iff_levelFn x).1 hx)).mono fun y hy =>
    congrArg (-·) hy⟩
  have h3 : {x | G x < 0} = D.lowerBodyᶜ := by
    rw [← interior_upperBody]
    ext x
    rcases le_or_gt (levelFn T x) 0 with h4 | h4
    · refine iff_of_true ?_ ?_
      · rw [mem_ofPred_eq, (hGq x h4).eq_of_nhds]
        exact (hqT x h4).1
      · rw [interior_upperBody]
        exact (σ.surfaceEquiv.2.2.1 ((mem_closedTube_iff_levelFn x).2 h4)).2
    · rw [mem_ofPred_eq, hGF x h4]
      exact (hFD x h4).symm
  rw [← compl_closure_of_isSplitting h1.splitting, h3, closure_compl, compl_compl]
  exact FloerAnalysis.MOV.interior_fst_eq D.isDiagram.isPointed.isHeegaardSplitting

end RefinedNotions

end
