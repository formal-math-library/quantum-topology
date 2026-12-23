import Canon.Lemmas.Skein.SLnCut.SweepMoves

/-!
# Good parameters level by level

Where a push by `(w, ε)` puts points over the wall and whether it crosses the wall transversally
there depends only on `w`.  So at a level without events the good parameters are those at which
the crossings of the level have different heights `h + ε y`.

## Main definitions

* `Skein.SLnCut.windowPoints ψ χ d F`: the points of `F` at the levels `|x| ≤ d` of a window.

## Main results

* `Skein.SLnCut.IsSweepWindow.isSweepGood_of_injOn`: changing `ε` at a level.
* `Skein.SLnCut.IsSweepWindow.injOn_levelHeight`: heights at a good parameter.
* `Skein.SLnCut.IsSweepWindow.isSweepGood_of_notMem_sweepEvents`: levels without events.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.SLnCut

open KRel Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n nC nE : ℕ}

/-- The coordinates of the points of the framed points `F` over the support of the damping at the
levels `|x| ≤ d`. -/
def windowPoints (ψ : Coords → S × ℝ) (χ : Coords → ℝ) (d : ℝ)
    (F : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))) : Set Coords :=
  {q | q ∈ tsupport χ ∧ ψ q ∈ Sigma.fst '' F ∧ |q 0| ≤ d}

variable [IsManifold I ∞ S] {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {ed : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- The points of the circles and edges of a web form a compact set. -/
theorem isCompact_fst_webFrames (h : IsWebParam n c ed) :
    IsCompact (Sigma.fst '' webFrames c ed) := by
  have heq : Sigma.fst '' webFrames c ed = (⋃ i, (fun t => (c i t).proj) '' Icc (0 : ℝ) 1) ∪
      ⋃ j, (fun t => (ed j t).proj) '' Icc (0 : ℝ) 1 := by
    ext p
    rw [mem_fst_webFrames_iff]
    constructor
    · rintro (⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩)
      · refine .inl (mem_iUnion.2 ⟨i, Int.fract t,
          ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩)
        have hper : Function.Periodic (fun t => (c i t).proj) 1 := fun t =>
          congrArg Bundle.TotalSpace.proj ((h.1 i).2.1 t)
        simpa [Int.self_sub_floor] using hper.sub_int_mul_eq (x := t) ⌊t⌋
      · exact .inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩)
    · rintro (hp | hp) <;> obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      exacts [.inl ⟨i, t, rfl⟩, .inr ⟨i, t, ht, rfl⟩]
  rw [heq]
  exact (isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn
    ((h.1 i).1.1.continuousOn.mono (subset_univ _))).union
      (isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn (h.2.1 j).1.1.continuousOn)

variable [FiniteDimensional ℝ E] [T2Space S] {o : Manifold.Orientation I S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {K : Set (S × ℝ)}

namespace IsSweepWindow

variable (hw : IsSweepWindow o A ch ψ χ U K)
include hw

/-- The points of a web at the levels of a window form a compact set. -/
theorem isCompact_windowPoints (h : IsWebParam n c ed) (d : ℝ) :
    _root_.IsCompact (windowPoints ψ χ d (webFrames c ed)) :=
  hw.hasCompactSupport.isCompact.inter_right
    (((isCompact_fst_webFrames h).isClosed.preimage
      hw.isWallChart.isFibreChart.contMDiff.continuous).inter
        (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).abs continuous_const))

omit [T2Space S] in
/-- The crossings at a level are window points. -/
theorem levelPoints_subset {d w : ℝ} (hd : |w| ≤ d)
    (F : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))) :
    levelPoints ψ U F w ⊆ windowPoints ψ χ d F := fun q hq => by
  refine ⟨subset_tsupport χ (by rw [Function.mem_support, hw.eq_one q hq.1]; exact one_ne_zero),
    hq.2.1, ?_⟩
  rwa [show q 0 = -w by linarith [hq.2.2], abs_neg]

omit [T2Space S] in
/-- Over which point of the surface a push moves a point does not depend on `ε`. -/
theorem fst_wallPush_eq (w ε ε' : ℝ) (p : S × ℝ) :
    (wallPush ψ χ (w, ε) p).1 = (wallPush ψ χ (w, ε') p).1 := by
  have hF := hw.isWallChart.isFibreChart
  by_cases hr : p ∈ range ψ
  · obtain ⟨q, rfl⟩ := hr
    rw [wallPush, wallPush, hF.implant_apply, hF.implant_apply]
    refine ch.injOn (hF.proj_mem_source _) (hF.proj_mem_source _) ?_
    rw [hF.chart_proj, hF.chart_proj]
    ext k
    fin_cases k <;> simp [pushDisp]
  · simp [wallPush, implant, hr]

omit [T2Space S] in
/-- The points of the chart over the wall are over one component of the wall. -/
theorem connectedComponentIn_eq {q q' : Coords} (h : (ψ q).1 ∈ A) (h' : (ψ q').1 ∈ A) :
    connectedComponentIn A (ψ q).1 = connectedComponentIn A (ψ q').1 := by
  have hF := hw.isWallChart.isFibreChart
  have hline : ∀ q, (ψ q).1 ∈ A ↔ q 0 = 0 := fun q => by
    rw [hw.isWallChart.mem_wall_iff _ (hF.proj_mem_source q), hF.chart_proj]
    simp
  have hconv : Convex ℝ {q : Coords | q 0 = 0} := fun x hx y hy a b _ _ _ => by
    simp only [mem_ofPred_eq] at hx hy ⊢
    simp [hx, hy]
  refine _root_.connectedComponentIn_eq ((hconv.isPreconnected.image _
    (continuous_fst.comp hF.contMDiff.continuous).continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ ((hline q).1 h)) ?_ (mem_image_of_mem _ ((hline q').1 h')))
  rintro _ ⟨z, hz, rfl⟩
  exact (hline z).2 hz

variable {w ε₁ ε₂ : ℝ}
  (hiff : ∀ p ∈ K, (wallPush ψ χ (w, ε₂) p).1 ∈ A ↔ ∃ q ∈ U, ψ q = p ∧ q 0 + w = 0)
include hiff

omit [T2Space S] in
/-- If the heights at `ε₂` of the crossings of the level are different, then the pushed crossings
have different heights. -/
theorem height_unique_of_injOn (hK : Sigma.fst '' webFrames c ed ⊆ K)
    (hinj : InjOn (levelHeight ε₂) (levelPoints ψ U (webFrames c ed) w)) {p q : S × ℝ}
    (hp : p ∈ Sigma.fst '' webFrames (moved (wallPush ψ χ (w, ε₂)) c)
      (moved (wallPush ψ χ (w, ε₂)) ed))
    (hq : q ∈ Sigma.fst '' webFrames (moved (wallPush ψ χ (w, ε₂)) c)
      (moved (wallPush ψ χ (w, ε₂)) ed))
    (hpA : p.1 ∈ A) (hqA : q.1 ∈ A) (hpq : p.2 = q.2) : p = q := by
  have hsrc : ∀ p ∈ Sigma.fst '' webFrames (moved (wallPush ψ χ (w, ε₂)) c)
      (moved (wallPush ψ χ (w, ε₂)) ed), p.1 ∈ A →
      ∃ q ∈ levelPoints ψ U (webFrames c ed) w, p = wallPush ψ χ (w, ε₂) (ψ q) := by
    intro p hp' hpA
    obtain ⟨p₀, hp₀, rfl⟩ : ∃ p₀ ∈ Sigma.fst '' webFrames c ed,
        wallPush ψ χ (w, ε₂) p₀ = p := by
      rcases mem_fst_webFrames_iff.1 hp' with ⟨i, t, ht⟩ | ⟨j, t, ht, htp⟩
      · exact ⟨_, mem_fst_webFrames_iff.2 (.inl ⟨i, t, rfl⟩), ht⟩
      · exact ⟨_, mem_fst_webFrames_iff.2 (.inr ⟨j, t, ht, rfl⟩), htp⟩
    obtain ⟨q, hqU, rfl, hq0⟩ := (hiff _ (hK hp₀)).1 hpA
    exact ⟨q, ⟨hqU, hp₀, hq0⟩, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hsrc p hp hpA
  obtain ⟨z', hz', rfl⟩ := hsrc q hq hqA
  rw [hw.wallPush_apply _ hz.1, hw.wallPush_apply _ hz'.1, hw.isWallChart.height,
    hw.isWallChart.height] at hpq
  rw [hinj hz hz' (by simpa [levelHeight] using hpq)]

omit [T2Space S] in
/-- **Changing `ε` at a level.**  If `(w, ε₁)` is good and the heights at `ε₂` of the crossings of
the level are different, then `(w, ε₂)` is good. -/
theorem isSweepGood_of_injOn (hg : IsSweepGood n A ψ χ K {(w, ε₁)} c ed)
    (hinj : InjOn (levelHeight ε₂) (levelPoints ψ U (webFrames c ed) w)) :
    IsSweepGood n A ψ χ K {(w, ε₂)} c ed := by
  obtain ⟨hp, hK, hT⟩ := hg
  obtain ⟨hend, hcirc, hedge, -⟩ := hT _ rfl
  refine ⟨hp, hK, fun a ha => ?_⟩
  rw [mem_singleton_iff.1 ha]
  have heq : ∀ p, (wallPush ψ χ (w, ε₂) p).1 = (wallPush ψ χ (w, ε₁) p).1 := fun p =>
    hw.fst_wallPush_eq w ε₂ ε₁ p
  refine ⟨fun x hx => hend x ?_, fun i t ht => ?_, fun j t ht htA => ?_, ?_⟩
  · show (wallPush ψ χ (w, ε₁) (endFrame ed x).proj).1 ∈ A
    rw [← heq]
    exact hx
  · have h1 : (fun s => (moved (wallPush ψ χ (w, ε₂)) c i s).proj.1) =
        fun s => (moved (wallPush ψ χ (w, ε₁)) c i s).proj.1 := funext fun s => heq _
    rw [h1]
    exact hcirc i t ((heq _).symm ▸ ht)
  · have h1 : (fun s => (moved (wallPush ψ χ (w, ε₂)) ed j s).proj.1) =
        fun s => (moved (wallPush ψ χ (w, ε₁)) ed j s).proj.1 := funext fun s => heq _
    rw [h1]
    exact hedge j t ht ((heq _).symm ▸ htA)
  · exact fun p hp' q hq hpA hqA _ => hw.height_unique_of_injOn hiff (hK.trans interior_subset)
      hinj hp' hq hpA hqA

omit [T2Space S] in
/-- At a good parameter the crossings of the level have different heights. -/
theorem injOn_levelHeight (hg : IsSweepGood n A ψ χ K {(w, ε₂)} c ed) :
    InjOn (levelHeight ε₂) (levelPoints ψ U (webFrames c ed) w) := by
  intro z hz z' hz' hzz
  have hF := hw.isWallChart.isFibreChart
  have hmem : ∀ q ∈ levelPoints ψ U (webFrames c ed) w,
      wallPush ψ χ (w, ε₂) (ψ q) ∈ Sigma.fst '' webFrames (moved (wallPush ψ χ (w, ε₂)) c)
        (moved (wallPush ψ χ (w, ε₂)) ed) ∧ (wallPush ψ χ (w, ε₂) (ψ q)).1 ∈ A := fun q hq => by
    refine ⟨?_, (hiff _ (interior_subset (hg.2.1 hq.2.1))).2 ⟨q, hq.1, rfl, hq.2.2⟩⟩
    rcases mem_fst_webFrames_iff.1 hq.2.1 with ⟨i, t, ht⟩ | ⟨j, t, ht, htq⟩
    · exact mem_fst_webFrames_iff.2 (.inl ⟨i, t, congrArg (wallPush ψ χ (w, ε₂)) ht⟩)
    · exact mem_fst_webFrames_iff.2 (.inr ⟨j, t, ht, congrArg (wallPush ψ χ (w, ε₂)) htq⟩)
  obtain ⟨h1, h1A⟩ := hmem z hz
  obtain ⟨h2, h2A⟩ := hmem z' hz'
  rw [hw.wallPush_apply _ hz.1] at h1 h1A
  rw [hw.wallPush_apply _ hz'.1] at h2 h2A
  have h := hF.injective ((hg.2.2 _ rfl).heights _ h1 _ h2 h1A h2A
    (hw.connectedComponentIn_eq h1A h2A)
    (by rw [hw.isWallChart.height, hw.isWallChart.height]; simpa [levelHeight] using hzz))
  have h0 : z 1 = z' 1 := by simpa using congrArg (fun v : Coords => v 1) h
  simp only [h0] at h
  exact add_right_cancel h

omit [T2Space S] in
/-- **Levels without events.**  If the level `x = -w` of a generic web has no events and the
heights at `ε` of its crossings are different, then `(w, ε)` is good. -/
theorem isSweepGood_of_notMem_sweepEvents (hp : IsWebParam n c ed)
    (hK : Sigma.fst '' webFrames c ed ⊆ interior K) {δ : ℝ} (hδ : |w| ≤ δ)
    (hev : ∀ q ∈ sweepEvents ψ U δ c ed, q 0 + w ≠ 0)
    (hinj : InjOn (levelHeight ε₂) (levelPoints ψ U (webFrames c ed) w)) :
    IsSweepGood n A ψ χ K {(w, ε₂)} c ed := by
  have hF := hw.isWallChart.isFibreChart
  have hcross : ∀ p ∈ Sigma.fst '' webFrames c ed, (wallPush ψ χ (w, ε₂) p).1 ∈ A →
      ∃ q ∈ U, ψ q = p ∧ |q 0| ≤ δ ∧ q 0 + w = 0 := fun p hp' hpA => by
    obtain ⟨q, hqU, hqp, hq0⟩ := (hiff _ (interior_subset (hK hp'))).1 hpA
    exact ⟨q, hqU, hqp, by rw [show q 0 = -w by linarith, abs_neg]; exact hδ, hq0⟩
  have htr : ∀ (γ : ℝ → S × ℝ) (t : ℝ), ContinuousAt γ t →
      γ t ∈ ψ '' U → deriv (fun s => fibreInv ψ (γ s) 0) t ≠ 0 →
      IsTransverseAtB I A (fun s => (wallPush ψ χ (w, ε₂) (γ s)).1) t := fun γ t hγ hU hd =>
    hw.isTransverseAtB_wallPush hγ hU (by rwa [deriv_add_const])
  refine ⟨hp, hK, fun a ha => ?_⟩
  rw [mem_singleton_iff.1 ha]
  refine ⟨fun x hx => ?_, fun i t ht => ?_, fun j t ht htA => ?_, ?_⟩
  · have hb : endTime x.2 ∈ Icc (0 : ℝ) 1 := by cases x.2 <;> simp [endTime]
    obtain ⟨q, hqU, hqp, hqd, hq0⟩ :=
      hcross _ (mem_fst_webFrames_iff.2 (.inr ⟨x.1, endTime x.2, hb, rfl⟩)) hx
    exact hev q ⟨hqU, hqd, .inr (.inr ⟨x, hqp.symm⟩)⟩ hq0
  · obtain ⟨q, hqU, hqp, hqd, hq0⟩ := hcross _ (mem_fst_webFrames_iff.2 (.inl ⟨i, t, rfl⟩)) ht
    exact htr (fun s => (c i s).proj) t
      (((contMDiffOn_univ.1 (hp.1 i).1.1) t).continuousAt) ⟨q, hqU, hqp⟩
      fun hd => hev q ⟨hqU, hqd, .inl ⟨i, t, hqp.symm, hd⟩⟩ hq0
  · obtain ⟨q, hqU, hqp, hqd, hq0⟩ :=
      hcross _ (mem_fst_webFrames_iff.2 (.inr ⟨j, t, Ioo_subset_Icc_self ht, rfl⟩)) htA
    exact htr (fun s => (ed j s).proj) t
      (((hp.2.1 j).1.1.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).continuousAt) ⟨q, hqU, hqp⟩
      fun hd => hev q ⟨hqU, hqd, .inr (.inl ⟨j, t, ht, hqp.symm, hd⟩)⟩ hq0
  · exact fun p hp' q hq hpA hqA _ => hw.height_unique_of_injOn hiff (hK.trans interior_subset)
      hinj hp' hq hpA hqA

end IsSweepWindow

end Skein.SLnCut
