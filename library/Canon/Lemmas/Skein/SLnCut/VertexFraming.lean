import Canon.Lemmas.Skein.SLnCut.SweepBend

/-!
# Tilting the framing at a vertex

Near a vertex in a window a fixed vector is added to the framings, with a fraction which is `1` at
the vertex.  If the tilted framings keep the velocities there in general position this is a step
of a sweep, since positions do not change.

## Main definitions

* `Skein.SLnCut.tiltFraming ψ η Z x`: the framed point `x` with `η` times `Z` added to the framing.

## Main results

* `Skein.SLnCut.IsSweepWindow.exists_sweepStep_tilt`: the step.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

noncomputable section

namespace Skein.SLnCut

open KRel Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- The framed point `x` with `η` times the vector with coordinates `Z` added to the framing. -/
def tiltFraming (ψ : Coords → S × ℝ) (η : S × ℝ → ℝ) (Z : Coords)
    (x : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  ⟨x.proj, x.2 + η x.proj • (show TangentSpace (I.prod 𝓘(ℝ, ℝ)) x.proj from
    (fibreVec (I.prod 𝓘(ℝ, ℝ)) ψ (fibreInv ψ x.proj) Z : E × ℝ))⟩

omit [IsManifold I ∞ S] in
/-- Where the fraction vanishes the framing is kept. -/
theorem tiltFraming_of_eq_zero {ψ : Coords → S × ℝ} {η : S × ℝ → ℝ} {Z : Coords}
    {x : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hx : η x.proj = 0) :
    tiltFraming ψ η Z x = x := by
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  show x.2 + η x.proj • _ = x.2
  rw [hx]
  exact (congrArg (x.2 + ·) (zero_smul ℝ _)).trans (add_zero _)

variable [FiniteDimensional ℝ E] {o : Manifold.Orientation I S} {A : Set S}
  {ech : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : Coords → S × ℝ} {χ : Coords → ℝ} {U : Set Coords} {K : Set (S × ℝ)} {T : Set (ℝ × ℝ)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Moving the framings keeps a position transverse to `A`, as the points stay. -/
theorem _root_.Skein.IsTransversePosition.congr_proj
    {c' : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e' : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (h : IsTransversePosition A c e) (hc : ∀ i t, (c' i t).proj = (c i t).proj)
    (he : ∀ j t, (e' j t).proj = (e j t).proj) : IsTransversePosition A c' e' := by
  have hfst : Sigma.fst '' webFrames c' e' = Sigma.fst '' webFrames c e := by
    ext p
    simp only [mem_fst_webFrames_iff, hc, he]
  refine ⟨fun x => ?_, fun i t => ?_, fun j t => ?_, hfst ▸ h.heights⟩
  · have := h.end_notMem x
    simpa only [endFrame, he] using this
  · simpa only [hc] using h.circle i t
  · simpa only [he] using h.edge j t

variable (hw : IsSweepWindow o A ech ψ χ U K)
include hw

/-- In the chart, tilting adds a multiple of the vector to the coordinates of the framing. -/
theorem IsSweepWindow.fibreCoord_tiltFraming (η : S × ℝ → ℝ) (Z : Coords)
    {x : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hx : x.proj ∈ range ψ) :
    fibreCoord ψ (tiltFraming ψ η Z x).proj (tiltFraming ψ η Z x).2 =
      fibreCoord ψ x.proj x.2 + η x.proj • Z := by
  obtain ⟨p, f⟩ := x
  obtain ⟨q, rfl⟩ := hx
  have hF := hw.isWallChart.isFibreChart
  have h1 := fibreCoord_mfderiv hF q Z
  unfold tiltFraming fibreCoord
  unfold fibreCoord at h1
  rw [hF.fibreInv_apply]
  refine (map_add _ _ _).trans (congrArg₂ (· + ·) rfl ((map_smul _ _ _).trans ?_))
  exact congrArg (η (ψ q) • ·) h1

/-- Tilting by continuous fractions keeps continuity. -/
theorem IsSweepWindow.continuousOn_tiltFraming {α : Type*} [TopologicalSpace α] {r : α → ℝ}
    {F : α → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set α} {η : S × ℝ → ℝ}
    (hη : Continuous η) (hsupp : tsupport η ⊆ range ψ) (hr : Continuous r)
    (hF : ContinuousOn F s) (Z : Coords) :
    ContinuousOn (fun q => tiltFraming ψ (fun p => r q * η p) Z (F q)) s := by
  intro q hq
  have hpq : ContinuousWithinAt (fun q => (F q).proj) s q :=
    ((FiberBundle.continuous_proj (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ)))).continuousAt
      ).comp_continuousWithinAt (hF q hq)
  have hη' : ContinuousWithinAt (fun q => r q * η (F q).proj) s q :=
    hr.continuousWithinAt.mul (hη.continuousAt.comp_continuousWithinAt hpq)
  by_cases hx : (F q).proj ∈ range ψ
  · have hFc := hw.isWallChart.isFibreChart
    have hinv : ContinuousWithinAt (fun q => fibreInv ψ (F q).proj) s q :=
      (hFc.contMDiffAt_fibreInv hx).continuousAt.comp_continuousWithinAt
        (f := fun q => (F q).proj) hpq
    have hnear : ∀ᶠ z in 𝓝[s] q, (F z).proj ∈ range ψ :=
      hpq.preimage_mem_nhdsWithin (hFc.isOpen_range.mem_nhds hx)
    have hpair : ContinuousWithinAt
        (fun z => (⟨fibreInv ψ (F z).proj, Z⟩ : TangentBundle 𝓘(ℝ, Coords) Coords)) s q :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Coords)).symm.continuous.continuousAt
        |>.comp_continuousWithinAt (hinv.prodMk continuousWithinAt_const)
    have hZ : ContinuousWithinAt (fun z => TotalSpace.mk' (E × ℝ) (F z).proj
        (show TangentSpace (I.prod 𝓘(ℝ, ℝ)) (F z).proj from
          (fibreVec (I.prod 𝓘(ℝ, ℝ)) ψ (fibreInv ψ (F z).proj) Z : E × ℝ))) s q := by
      refine ((hFc.contMDiff.continuous_tangentMap (by simp)).continuousAt.comp_continuousWithinAt
        hpair).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hnear] with z hz
        exact TotalSpace.ext (hFc.apply_fibreInv hz).symm HEq.rfl
      · exact TotalSpace.ext (hFc.apply_fibreInv hx).symm HEq.rfl
    exact (continuousWithinAt_fibre_combination (hF q hq) hZ
      (continuousWithinAt_const (b := (1 : ℝ))) hη').congr
        (fun z _ => by simp [tiltFraming]) (by simp [tiltFraming])
  · have hout : (F q).proj ∈ (tsupport η)ᶜ := fun hx' => hx (hsupp hx')
    have hz : ∀ (a : ℝ) {p}, p ∈ (tsupport η)ᶜ → a * η p = 0 := fun a p hp => by
      rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
    refine (hF q hq).congr_of_eventuallyEq ?_ (tiltFraming_of_eq_zero (hz _ hout))
    filter_upwards [hpq.preimage_mem_nhdsWithin
      ((isClosed_tsupport _).isOpen_compl.mem_nhds hout)] with x hx'
    exact tiltFraming_of_eq_zero (hz _ hx')

/-- A neighbourhood of a point of the chart carries a continuous fraction equal to `1` there. -/
theorem IsSweepWindow.exists_bump [T2Space S] {N : Set (S × ℝ)} (hN : IsOpen N) {q₀ : Coords}
    (hq₀ : ψ q₀ ∈ N) : ∃ η : S × ℝ → ℝ, Continuous η ∧ tsupport η ⊆ range ψ ∧ η (ψ q₀) = 1 ∧
      (∀ p, η p ∈ Icc (0 : ℝ) 1) ∧ ∀ p, η p ≠ 0 → p ∈ N := by
  classical
  have hF := hw.isWallChart.isFibreChart
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((hN.preimage hF.contMDiff.continuous).mem_nhds hq₀)
  let β : ContDiffBump q₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  set η : S × ℝ → ℝ := (range ψ).indicator (β ∘ fibreInv ψ)
  have hC : IsClosed (ψ '' tsupport β) :=
    (β.hasCompactSupport.isCompact.image hF.contMDiff.continuous).isClosed
  have hsub : Function.support η ⊆ ψ '' tsupport β := fun p hp => by
    have h0 : p ∈ range ψ ∩ Function.support (β ∘ fibreInv ψ) := by
      rw [← Set.support_indicator]
      exact hp
    obtain ⟨h1, h2⟩ := h0
    exact ⟨fibreInv ψ p, subset_tsupport _ h2, hF.apply_fibreInv h1⟩
  refine ⟨η, continuous_iff_continuousAt.2 fun p => ?_,
    (closure_minimal hsub hC).trans (image_subset_range _ _), ?_, fun p => ?_, fun p hp => ?_⟩
  · by_cases hp : p ∈ range ψ
    · refine (β.continuous.continuousAt.comp
        (hF.contMDiffAt_fibreInv hp).continuousAt).congr_of_eventuallyEq ?_
      filter_upwards [hF.isOpen_range.mem_nhds hp] with z hz using indicator_of_mem hz _
    · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isOpen_compl.mem_nhds fun h => hp (image_subset_range _ _ h)] with z hz
      exact Function.notMem_support.1 fun h => hz (hsub h)
  · simp only [η, indicator_of_mem (mem_range_self q₀), Function.comp_apply, hF.fibreInv_apply]
    exact β.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  · by_cases h : p ∈ range ψ
    · simp only [η, indicator_of_mem h]
      exact ⟨β.nonneg, β.le_one⟩
    · simp [η, indicator_of_notMem h]
  · have h0 : p ∈ range ψ ∩ Function.support (β ∘ fibreInv ψ) := by
      rw [← Set.support_indicator]
      exact hp
    obtain ⟨h1, h2⟩ := h0
    have h3 : fibreInv ψ p ∈ Metric.ball q₀ (r / 2) := β.support_eq ▸ h2
    rw [← hF.apply_fibreInv h1]
    exact hball (Metric.ball_subset_ball (by linarith) h3)

/-- **Tilting.**  The framing at a vertex in the window can be changed to `F'` by a step of a
sweep which keeps all points, all velocities and all other framings at ends, if the framings
between keep general position. -/
theorem IsSweepWindow.exists_sweepStep_tilt [T2Space S] (hT : T.Finite)
    (hgood : IsSweepGood n A ψ χ K T c e) (x : Fin nE × Bool) {q₀ : Coords} (hq₀ : q₀ ∈ U)
    (hx : (endFrame e x).proj = ψ q₀) (F' : Coords)
    (hconf : ∀ u ∈ Icc (0 : ℝ) 1, IsVertexConfig (endsAt e (ψ q₀))
      ((1 - u) • fibreCoord ψ (endFrame e x).proj (endFrame e x).2 + u • F') (endCoord ψ e)) :
    ∃ c' e', SweepStep n A ψ χ K T (c, e) (c', e') ∧
      (∀ y, (endFrame e' y).proj = (endFrame e y).proj) ∧
      (∀ y ∉ endsAt e (ψ q₀), endFrame e' y = endFrame e y) ∧
      fibreCoord ψ (endFrame e' x).proj (endFrame e' x).2 = F' ∧
      endCoord ψ e' = endCoord ψ e := by
  obtain ⟨hp, hK, hpos⟩ := id hgood
  have hFc := hw.isWallChart.isFibreChart
  have heq := fun y hy => hw.eq_of_mem_endsAt hp hx (y := y) hy
  set F := fibreCoord ψ (endFrame e x).proj (endFrame e x).2
  set b := endTime x.2
  have hbs : b ∈ Icc (0 : ℝ) 1 := by
    show endTime x.2 ∈ _
    cases x.2 <;> simp [endTime]
  have hend : ∀ y ∈ endsAt e (ψ q₀), endFrame e y = e y.1 b := fun y hy => by
    rw [endFrame, (heq y hy).1]
  -- times near the vertex at which all tilted framings are independent of the velocities
  have hind : ∀ᶠ t in 𝓝[Icc 0 1] b, ∀ y ∈ endsAt e (ψ q₀), ∀ u ∈ Icc (0 : ℝ) 1,
      (e y.1 t).proj ∈ range ψ → LinearIndependent ℝ
        ![fibreCoord ψ (e y.1 t).proj (curveVelocity (e y.1) (Icc 0 1) t),
          fibreCoord ψ (e y.1 t).proj (e y.1 t).2 + u • (F' - F)] := by
    refine eventually_all.2 fun y => eventually_imp_distrib_left.2 fun hy => ?_
    have hr : (e y.1 b).proj ∈ range ψ := by
      rw [← hend y hy]
      exact ⟨q₀, Eq.symm hy⟩
    rw [eventually_nhdsWithin_iff]
    suffices h1 : ∀ᶠ t in 𝓝 b, ∀ u ∈ Icc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 → LinearIndependent ℝ
        ![fibreCoord ψ (e y.1 t).proj (curveVelocity (e y.1) (Icc 0 1) t),
          fibreCoord ψ (e y.1 t).proj (e y.1 t).2 + u • (F' - F)] from
      h1.mono fun t ht hts u hu _ => ht u hu hts
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
    have hmaps : MapsTo Prod.fst (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (Icc 0 1) := fun z hz => hz.1
    have hc : ContinuousWithinAt (fun z : ℝ × ℝ =>
        ![fibreCoord ψ (e y.1 z.1).proj (curveVelocity (e y.1) (Icc 0 1) z.1),
          fibreCoord ψ (e y.1 z.1).proj (e y.1 z.1).2 + z.2 • (F' - F)])
        (Icc 0 1 ×ˢ univ) (b, u) := by
      refine continuousWithinAt_pi.2 fun i => ?_
      fin_cases i
      · exact (continuousWithinAt_fibreCoord hFc (P := fun t => (e y.1 t).proj)
          (g := fun t => curveVelocity (e y.1) (Icc 0 1) t)
          (((continuousOn_curveVelocity_family (F := fun _ => e y.1)
            (uniqueDiffOn_Icc zero_lt_one) ((hp.2.1 y.1).1.1.comp
              contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2)).comp
            (continuous_const.prodMk continuous_id).continuousOn fun t ht =>
              ⟨mem_univ (0 : ℝ), ht⟩) b hbs) hr).comp
          (f := Prod.fst) (x := (b, u)) continuousWithinAt_fst hmaps
      · exact ((continuousWithinAt_fibreCoord hFc (P := fun t => (e y.1 t).proj)
          (g := fun t => (e y.1 t).2) ((hp.2.1 y.1).1.2.1 b hbs) hr).comp
            (f := Prod.fst) (x := (b, u)) continuousWithinAt_fst hmaps).add
          (continuousWithinAt_snd.smul continuousWithinAt_const)
    have h0 : LinearIndependent ℝ
        ![fibreCoord ψ (e y.1 b).proj (curveVelocity (e y.1) (Icc 0 1) b),
          fibreCoord ψ (e y.1 b).proj (e y.1 b).2 + u • (F' - F)] := by
      have h1 := (hconf u hu y hy).1
      have h2 : fibreCoord ψ (e y.1 b).proj (e y.1 b).2 + u • (F' - F) =
          (1 - u) • F + u • F' := by
        rw [show e y.1 b = endFrame e x from (hend y hy).symm.trans (heq y hy).2]
        module
      rw [h2]
      unfold endCoord endVelocity at h1
      rw [hend y hy, (heq y hy).1] at h1
      exact h1
    filter_upwards [eventually_nhdsWithin_iff.1 (hc.preimage_mem_nhdsWithin
      ((isOpen_setOfPred_linearIndependent (ι := Fin 2)).mem_nhds h0))] with z hz hzs
    exact hz ⟨hzs, trivial⟩
  obtain ⟨η₁, hη₁, hball⟩ := Metric.mem_nhdsWithin_iff.1 hind
  obtain ⟨N, hN, hpN, hNU, -, -, -, hNe⟩ := hw.exists_nhds_vertex hT hgood x hq₀ hx
    (lt_min hη₁ one_half_pos)
  obtain ⟨β, hβc, hβs, hβ1, hβI, hβN⟩ := hw.exists_bump hN hpN
  set Z := F' - F
  set D : ℝ → Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun u j t =>
    tiltFraming ψ (fun p => u * β p) Z (e j t)
  set C : ℝ → Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun _ => c
  have hzero : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj ∉ N → ∀ u, D u j t = e j t :=
    fun j t _ hnot u => tiltFraming_of_eq_zero (by
      rw [show β (e j t).proj = 0 from by_contra fun h => hnot (hβN _ h), mul_zero])
  have hframed : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, IsFramedCurve (D u j) (Icc 0 1) := by
    intro u hu j
    refine ⟨(hp.2.1 j).1.1, hw.continuousOn_tiltFraming (r := fun _ : ℝ => u) hβc hβs
      continuous_const (hp.2.1 j).1.2.1 Z, fun t ht => ?_⟩
    by_cases hN' : (e j t).proj ∈ N
    · obtain ⟨y, hy, rfl, hyt⟩ := hNe j t ht hN'
      have hr := image_subset_range _ _ (hNU hN')
      refine (linearIndependent_fibreCoord_iff hFc (x := (D u y.1 t).proj) hr).1 ?_
      rw [hw.fibreCoord_tiltFraming _ _ hr]
      exact hball ⟨by rw [Metric.mem_ball, Real.dist_eq]; exact hyt.trans_le (min_le_left _ _), ht⟩
        y hy _
        ⟨mul_nonneg hu.1 (hβI _).1, mul_le_one₀ hu.2 (hβI _).1 (hβI _).2⟩ hr
    · show LinearIndependent ℝ ![curveVelocity (e j) (Icc 0 1) t, (D u j t).2]
      rw [hzero j t ht hN']
      exact (hp.2.1 j).1.2.2 t ht
  have hendY : ∀ u, ∀ y ∈ endsAt e (ψ q₀),
      endFrame (D u) y = tiltFraming ψ (fun p => u * β p) Z (endFrame e x) := fun u y hy => by
    show tiltFraming ψ (fun p => u * β p) Z (endFrame e y) = _
    rw [(heq y hy).2]
  have hendN : ∀ u y, y ∉ endsAt e (ψ q₀) → endFrame (D u) y = endFrame e y := fun u y hy => by
    refine hzero y.1 _ (by cases y.2 <;> simp [endTime]) (fun h => ?_) u
    obtain ⟨z, hz, hz1, hzt⟩ := hNe y.1 _ (by cases y.2 <;> simp [endTime]) h
    refine hy (Prod.ext hz1 ((heq z hz).1.trans ?_) ▸ hz : y ∈ _)
    have h2 := hzt.trans_le (min_le_right _ _)
    revert h2
    show |endTime y.2 - endTime x.2| < 1 / 2 → _
    cases y.2 <;> cases x.2 <;> simp [endTime] <;> norm_num
  have hFu : ∀ u, fibreCoord ψ (endFrame (D u) x).proj (endFrame (D u) x).2 =
      (1 - u) • F + u • F' := fun u => by
    rw [hendY u x hx, hw.fibreCoord_tiltFraming _ _ ⟨q₀, hx.symm⟩]
    show F + (u * β (endFrame e x).proj) • (F' - F) = _
    rw [hx, hβ1]
    module
  have hparam : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n c (D u) := by
    intro u hu
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hp
    have hbd : ∀ y, (endFrame e y).proj.1 ∈ I.boundary S → y ∉ endsAt e (ψ q₀) := fun y hy hyY =>
      Set.disjoint_left.1 (I.disjoint_interior_boundary (M := S))
        (fst_mem_interior hw.isWallChart q₀) ((show (endFrame e y).proj = ψ q₀ from hyY) ▸ hy)
    refine ⟨h1, fun j => ⟨hframed u hu j, (h2 j).2⟩, h3, h4, h5, fun y hy => ?_, h7,
      fun y hy => ?_⟩
    · show ∃ r : ℝ, 0 < r ∧ endFraming (D u) y = (0, r)
      unfold endFraming
      rw [hendN u y (hbd y hy)]
      exact h6 y hy
    · obtain ⟨k1, k2⟩ := h8 y hy
      refine ⟨k1, fun z hz => ?_⟩
      obtain ⟨m1, m2, m3⟩ := k2 z hz
      refine ⟨m1, ?_, ?_⟩
      · show tiltFraming ψ (fun p => u * β p) Z (endFrame e z) =
          tiltFraming ψ (fun p => u * β p) Z (endFrame e y)
        rw [m2]
      rcases eq_or_ne z y with rfl | hzy
      · exact .inl rfl
      refine .inr fun a r ha h => ?_
      by_cases hyY : y ∈ endsAt e (ψ q₀)
      · have hzY : z ∈ endsAt e (ψ q₀) := Eq.trans hz hyY
        have h' := congrArg (fun w : E × ℝ =>
          fibreCoord (I := I.prod 𝓘(ℝ, ℝ)) ψ (endFrame e y).proj w) h
        refine (hconf u hu).ne_smul_add hyY hzY hzy ha (r := r) (Eq.trans ?_ (h'.trans ?_))
        · unfold endCoord
          rw [show (endFrame e z).proj = (endFrame e y).proj from hz]
          rfl
        · refine ((map_add (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coords) (fibreInv ψ)
            (endFrame e y).proj) _ _).trans
            (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))).trans ?_
          refine congrArg₂ (fun a' b' : Coords => a • a' + r • b') rfl ?_
          rw [← hFu u, hendY u x hx, ← hendY u y hyY]
          rfl
      · refine m3.resolve_left hzy a r ha ?_
        rw [show endFraming e y = endFraming (D u) y from
          congrArg (fun w : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (w.2 : E × ℝ))
            (hendN u y hyY).symm]
        exact h
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsSweepGood n A ψ χ K T (C u) (D u) := fun u hu => by
    refine ⟨hparam u hu, ?_, fun a ha => (hpos a ha).congr_proj (fun _ _ => rfl) fun _ _ => rfl⟩
    intro p hp'
    refine hK ?_
    rw [mem_fst_webFrames_iff] at hp' ⊢
    exact hp'
  refine ⟨c, D 1, ⟨C, D, fun i => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩, hfam, Prod.ext rfl ?_, rfl⟩,
    fun y => rfl, hendN 1, ?_, rfl⟩
  · exact (contMDiffOn_univ.1 (hp.1 i).1.1).comp contDiff_snd.contMDiff
  · exact (continuousOn_univ.1 (hp.1 i).1.2.1).comp continuous_snd
  · exact (hp.2.1 j).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2
  · exact hw.continuousOn_tiltFraming hβc hβs continuous_fst
      ((hp.2.1 j).1.2.1.comp continuous_snd.continuousOn fun z hz => hz.2) Z
  · funext j t
    exact tiltFraming_of_eq_zero (η := fun p => 0 * β p) (zero_mul _)
  · rw [hFu 1, sub_self, zero_smul, zero_add, one_smul]

end Skein.SLnCut
