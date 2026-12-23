import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Box
import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.BoundaryBand
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The end of a band along the boundary

Near one end of a band along a boundary arc, in a box at that end, the coordinate along the
boundary grows along the band. Hence a low line of the band continues to a smooth arc that reaches
the end transversely as a graph over this coordinate, and the points under it are swept out by
segments of the box, the last of which is cut out of the band by a level of the coordinate.

## Main results

* `Canon.MarkedSurface.IsEndBand.exists_endPiece`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {p : S.carrier}

/-- A band in the closed half plane along a piece of the boundary free of marked points, whose
end at minus infinity shrinks to the point `p`. -/
structure IsEndBand (b : ℝ × ℝ → S.carrier) (p : S.carrier) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ b {z | 0 ≤ z.2}
  injOn : InjOn b {z | 0 ≤ z.2}
  injective_mfderiv : ∀ z : ℝ × ℝ, 0 ≤ z.2 →
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b {z | 0 ≤ z.2} z)
  mem_boundary_iff : ∀ z : ℝ × ℝ, 0 ≤ z.2 → (b z ∈ S.boundary ↔ z.2 = 0)
  notMem_marked : ∀ z : ℝ × ℝ, 0 ≤ z.2 → b z ∉ S.marked
  tendsto : Tendsto b (atBot ×ˢ 𝓟 (Ici (0 : ℝ))) (𝓝 p)

/-- An arc which leaves `p` transversely in the box and then runs along the band at height `ε`,
with the segments of the box sweeping out the points under it up to a cut of the band. -/
structure EndPiece (B : BoundaryBox S p) (b : ℝ × ℝ → S.carrier) (σ β M ε : ℝ) where
  /-- The parameter from which on the arc runs in the band. -/
  start : ℝ
  /-- The parameter of the cut. -/
  stop : ℝ
  /-- The end of the parameters. -/
  bound : ℝ
  lt : 0 < start ∧ start < stop ∧ stop < bound ∧ bound < 1 / 3
  /-- The arc. -/
  arc : ℝ → S.carrier
  /-- The time in the band of the arc. -/
  time : ℝ → ℝ
  /-- The cut of the band. -/
  cut : ℝ → ℝ
  /-- The points under the arc, by the parameter and the relative height. -/
  piece : ℝ × ℝ → S.carrier
  contMDiffOn_arc : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ arc (Ico 0 bound)
  arc_mem : ∀ t ∈ Ico 0 bound, arc t ∈ B.nbhd ∧ σ * B.coord (arc t) 1 = t ∧
    (0 < t → 0 < B.coord (arc t) 0)
  arc_start : ∀ᶠ t in 𝓝[≥] 0, B.coord (arc t) 0 = t
  contDiffOn_time : ContDiffOn ℝ ∞ time (Ioo start bound)
  deriv_time_pos : ∀ t ∈ Ioo start bound, 0 < deriv time t
  time_lt : ∀ t ∈ Ioo start bound, time t < β
  arc_eq : ∀ t ∈ Ioo start bound, arc t = b (time t, ε)
  continuousOn_cut : ContinuousOn cut (Icc 0 ε)
  cut_mem : ∀ y ∈ Icc 0 ε, cut y ∈ Ioo (β - 2) β
  cut_last : cut ε = time stop
  continuousOn_piece : ContinuousOn piece (Icc 0 stop ×ˢ Icc 0 1)
  piece_mem : ∀ z ∈ Icc 0 stop ×ˢ Icc (0 : ℝ) 1, piece z ∈ B.nbhd ∧
    σ * B.coord (piece z) 1 = z.1
  piece_zero : ∀ θ ∈ Icc (0 : ℝ) 1, piece (0, θ) = p
  injOn_piece : InjOn piece (Ioc 0 stop ×ˢ Icc 0 1)
  piece_top : ∀ t ∈ Icc 0 stop, piece (t, 1) = arc t
  piece_edge : ∀ t ∈ Ioc 0 stop, ∃ s, piece (t, 0) = b (s, 0)
  piece_cut : ∀ θ ∈ Icc (0 : ℝ) 1, piece (stop, θ) = b (cut (θ * ε), θ * ε)
  eq_cut : ∀ z ∈ Icc 0 stop ×ˢ Icc (0 : ℝ) 1, ∀ y ∈ Icc 0 ε, ∀ s ∈ Icc (cut y) M,
    piece z = b (s, y) → s = cut y

namespace IsEndBand

variable {b : ℝ × ℝ → S.carrier}

/-- In a box at the end of a band the coordinates of the band are smooth and the one along the
boundary has, up to one sign, a positive derivative on the edge. -/
private lemma exists_tail (hband : IsEndBand b p) (B : BoundaryBox S p) :
    ∃ σ R : ℝ, σ * σ = 1 ∧ ∃ G' : ℝ × ℝ → ℝ, ContinuousOn G' (Iio R ×ˢ Ici 0) ∧
      (∀ z ∈ Iio R ×ˢ Ici (0 : ℝ), b z ∈ B.nbhd ∧ B.coord (b z) 0 < 1) ∧
      ContDiffOn ℝ ∞ (fun z => B.coord (b z)) (Iio R ×ˢ Ici 0) ∧
      (∀ z ∈ Iio R ×ˢ Ici (0 : ℝ),
        HasDerivAt (fun s => σ * B.coord (b (s, z.2)) 1) (G' z) z.1) ∧
      (∀ s < R, 0 < G' (s, 0)) ∧
      Tendsto (fun s => σ * B.coord (b (s, 0)) 1) atBot (𝓝 0) := by
  have hc : ContinuousAt B.coord p :=
    B.contMDiffOn_coord.continuousOn.continuousAt (B.isOpen_nbhd.mem_nhds B.mem_nbhd)
  have hV : {x | x ∈ B.nbhd ∧ B.coord x 0 < 1} ∈ 𝓝 p := by
    refine inter_mem (B.isOpen_nbhd.mem_nhds B.mem_nbhd) ?_
    refine (((EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt.comp hc).preimage_mem_nhds
      (Iio_mem_nhds ?_))
    simp [B.coord_self]
  have hev : ∀ᶠ s in atBot, ∀ y ∈ Ici (0 : ℝ), b (s, y) ∈ B.nbhd ∧ B.coord (b (s, y)) 0 < 1 :=
    eventually_prod_principal_iff.1 (hband.tendsto.eventually hV)
  obtain ⟨R, hR⟩ := eventually_atBot.1 hev
  set D : Set (ℝ × ℝ) := Iio R ×ˢ Ici 0
  set H : Set (ℝ × ℝ) := {z | 0 ≤ z.2}
  set I : Set (EuclideanSpace ℝ (Fin 2)) := B.coord '' B.nbhd
  have hD : ∀ z ∈ D, b z ∈ B.nbhd ∧ B.coord (b z) 0 < 1 := fun z hz => hR _ hz.1.le z.2 hz.2
  have hDH : D ⊆ H := fun z hz => hz.2
  have hu : UniqueDiffOn ℝ D := isOpen_Iio.uniqueDiffOn.prod (uniqueDiffOn_Ici 0)
  set C : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun z => B.coord (b z) with hC
  have hCs : ContDiffOn ℝ ∞ C D :=
    (B.contMDiffOn_coord.comp (hband.contMDiffOn.mono hDH) fun z hz => (hD z hz).1).contDiffOn
  set L : ℝ × ℝ → ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := fderivWithin ℝ C D
  have hLc : ContinuousOn L D := hCs.continuousOn_fderivWithin hu (by simp)
  have hd : ∀ z ∈ D, HasFDerivWithinAt C (L z) D z := fun z hz =>
    ((hCs z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hinj : ∀ z ∈ D, Injective (L z) := by
    intro z hz
    have hP : MDifferentiableWithinAt (𝓡 2) (𝓡∂ 2) B.point I (C z) :=
      (B.contMDiffOn_point (C z) (mem_image_of_mem _ (hD z hz).1)).mdifferentiableWithinAt (by simp)
    have h1 := HasMFDerivWithinAt.congr_of_eventuallyEq (f₁ := b)
      (hP.hasMFDerivWithinAt.comp z (hd z hz).hasMFDerivWithinAt
        fun w hw => mem_image_of_mem _ (hD w hw).1)
      (eventually_nhdsWithin_of_forall fun w hw => (B.point_coord _ (hD w hw).1).symm)
      (B.point_coord _ (hD z hz).1).symm
    have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b D z
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b H z) :=
      ((hband.contMDiffOn z (hDH hz)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.mono
        hDH
    have hum : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) D z :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hu z hz)
    have e := (h2.mfderivWithin hum).symm.trans (h1.mfderivWithin hum)
    have hb := hband.injective_mfderiv z (hDH hz)
    rw [e] at hb
    exact fun v w h => hb (congrArg (mfderivWithin (𝓡 2) (𝓡∂ 2) B.point I (C z)) h)
  have hline : ∀ z ∈ D, HasDerivAt (fun s => C (s, z.2)) (L z (1, 0)) z.1 := fun z hz =>
    ((hd z hz).comp_hasDerivWithinAt (f := fun s : ℝ => ((s, z.2) : ℝ × ℝ)) z.1
      ((hasDerivWithinAt_id z.1 (Iio R)).prodMk (hasDerivWithinAt_const z.1 (Iio R) z.2))
      fun s hs => ⟨hs, hz.2⟩).hasDerivAt (Iio_mem_nhds hz.1)
  have hzero : ∀ s < R, L (s, 0) (1, 0) 0 = 0 := fun s hs => by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt s
      (hline (s, 0) ⟨hs, self_mem_Ici⟩)
    refine h.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [Iio_mem_nhds hs] with t ht
    exact (B.coord_zero_iff _ (hD (t, 0) ⟨ht, self_mem_Ici⟩).1).2
      ((hband.mem_boundary_iff (t, 0) le_rfl).2 rfl)
  have hne : ∀ s < R, L (s, 0) (1, 0) 1 ≠ 0 := fun s hs h => by
    have : ((1, 0) : ℝ × ℝ) = 0 := hinj (s, 0) ⟨hs, self_mem_Ici⟩ (by
      rw [map_zero]
      exact PiLp.ext (Fin.forall_fin_two.2 ⟨hzero s hs, h⟩))
    simp at this
  have hYc : ContinuousOn (fun s => L (s, 0) (1, 0) 1) (Iio R) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
      ((hLc.comp (by fun_prop : Continuous fun s : ℝ => ((s, 0) : ℝ × ℝ)).continuousOn
        fun s hs => ⟨hs, self_mem_Ici⟩).clm_apply continuousOn_const)
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ ∀ s < R, 0 < σ * L (s, 0) (1, 0) 1 := by
    by_cases h : ∀ s < R, 0 < L (s, 0) (1, 0) 1
    · exact ⟨1, by norm_num, fun s hs => by simpa using h s hs⟩
    refine ⟨-1, by norm_num, fun s hs => ?_⟩
    push Not at h
    obtain ⟨s₁, hs₁, h₁⟩ := h
    by_contra h₂
    obtain ⟨t, ht, h0⟩ := isPreconnected_Iio.intermediate_value hs₁ hs hYc
      (show (0 : ℝ) ∈ Icc _ _ from ⟨h₁, by linarith⟩)
    exact hne t ht h0
  refine ⟨σ, R, hσ, fun z => σ * L z (1, 0) 1, ?_, hD, hCs, fun z hz => ?_, hpos, ?_⟩
  · exact continuousOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      |>.comp_continuousOn (hLc.clm_apply continuousOn_const))
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt z.1
      (hline z hz)).const_mul σ
  · have h : Tendsto (fun s : ℝ => b (s, 0)) atBot (𝓝 p) :=
      hband.tendsto.comp
        (tendsto_id.prodMk (tendsto_principal.2 (.of_forall fun _ => self_mem_Ici)))
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.comp hc).tendsto
      |>.comp h
    simpa [Function.comp_def, B.coord_self] using h1.const_mul σ

/-- A band has end pieces at all small heights, clear of the band up to any time. -/
theorem exists_endPiece (hband : IsEndBand b p) (B : BoundaryBox S p) (hp : p ∈ S.marked) :
    ∃ σ β : ℝ, σ * σ = 1 ∧ β < 0 ∧
      (∀ᶠ t in 𝓝[>] 0, ∃ s < β, b (s, 0) ∈ B.nbhd ∧ σ * B.coord (b (s, 0)) 1 = t) ∧
      ∀ M, ∀ᶠ ε in 𝓝[>] 0, Nonempty (EndPiece B b σ β M ε) := by
  obtain ⟨σ, R, hσ, G', hG'c, hD, hCs, hG', hpos, hlim⟩ := hband.exists_tail B
  set D : Set (ℝ × ℝ) := Iio R ×ˢ Ici 0
  set G : ℝ → ℝ → ℝ := fun s y => σ * B.coord (b (s, y)) 1
  set X : ℝ × ℝ → ℝ := fun z => B.coord (b z) 0
  have hXc : ContinuousOn X D :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hCs.continuousOn
  have hGc : ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2) D :=
    continuousOn_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hCs.continuousOn)
  have hmono : StrictMonoOn (fun s => G s 0) (Iio R) := by
    refine strictMonoOn_of_deriv_pos (convex_Iio R) (fun s hs =>
      (hG' (s, 0) ⟨hs, self_mem_Ici⟩).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Iio] at hs
    rw [show deriv (fun s => G s 0) s = G' (s, 0) from (hG' (s, 0) ⟨hs, self_mem_Ici⟩).deriv]
    exact hpos s hs
  have hG0 : ∀ s < R, 0 < G s 0 := fun s hs => by
    have h : ∀ t < R, 0 ≤ G t 0 := fun t ht => le_of_tendsto hlim
      ((eventually_le_atBot t).mono fun u hu =>
        hmono.monotoneOn (show u < R from hu.trans_lt ht) ht hu)
    exact (h (s - 1) (by linarith)).trans_lt (hmono (show s - 1 < R by linarith) hs (by linarith))
  obtain ⟨β, hβ0, hβR, hβ3⟩ : ∃ β : ℝ, β < 0 ∧ β < R ∧ G β 0 < 1 / 3 :=
    ((eventually_lt_atBot 0).and ((eventually_lt_atBot R).and
      (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))))).exists
  have hIR : ∀ s ≤ β, s < R := fun s hs => hs.trans_lt hβR
  set a := G (β - 3 / 2) 0
  set c := G (β - 1) 0
  set d := G (β - 1 / 2) 0
  have ha : 0 < a := hG0 _ (hIR _ (by linarith))
  have hac : a < c := hmono (hIR _ (by linarith)) (hIR _ (by linarith)) (by linarith)
  have hcd : c < d := hmono (hIR _ (by linarith)) (hIR _ (by linarith)) (by linarith)
  have hd3 : d < 1 / 3 :=
    (hmono (hIR _ (by linarith)) (hIR _ le_rfl) (show β - 1 / 2 < β by linarith)).trans hβ3
  have htail : ∀ t ∈ Ioc 0 c, ∃ s ≤ β - 1, G s 0 = t := by
    intro t ht
    obtain ⟨s₁, hs₁, hs₂⟩ :=
      ((eventually_le_atBot (β - 1)).and (hlim.eventually (Iio_mem_nhds ht.1))).exists
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc hs₁ (fun u hu =>
      (hG' (u, 0) ⟨hIR u (hu.2.trans (by linarith)), self_mem_Ici⟩).continuousAt.continuousWithinAt)
      ⟨hs₂.le, ht.2⟩
    exact ⟨s, hs.2, e⟩
  refine ⟨σ, β, hσ, hβ0, ?_, fun M => ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT (ha.trans hac)] with t ht
    obtain ⟨s, hs, e⟩ := htail t ht
    exact ⟨s, by linarith, (hD (s, 0) ⟨hIR s (by linarith), self_mem_Ici⟩).1, e⟩
  set vec : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun x t => !₂[x, σ * t]
  have hσσ : ∀ t : ℝ, σ * (σ * t) = t := fun t => by rw [← mul_assoc, hσ, one_mul]
  have hσabs : |σ| = 1 := by
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> norm_num
  have hvec : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) d, vec x t ∈ B.coord '' B.nbhd :=
    fun x hx t ht => B.mem_image _ (by simpa [vec] using hx.1) fun i => by
      fin_cases i
      · simpa [vec, abs_of_nonneg hx.1] using hx.2.trans one_le_two
      · simpa [vec, abs_mul, hσabs, abs_of_nonneg ht.1] using ht.2.trans (by linarith)
  have hvecc : Continuous fun q : ℝ × ℝ => vec q.1 q.2 := by fun_prop
  set E : Set S.carrier := (fun q : ℝ × ℝ => B.point (vec q.1 q.2)) '' (Icc 0 1 ×ˢ Icc 0 c)
  have hE : IsClosed E := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (B.contMDiffOn_point.continuousOn.comp hvecc.continuousOn fun q hq =>
      hvec _ hq.1 _ (Icc_subset_Icc_right hcd.le hq.2))).isClosed
  have hbE : ∀ s ∈ Icc β M, b (s, 0) ∉ E := by
    rintro s hs ⟨⟨x, t⟩, ⟨hx, ht⟩, e⟩
    dsimp only at hx ht e
    obtain ⟨hN, hco⟩ := B.point_mem (hvec x hx t (Icc_subset_Icc_right hcd.le ht))
    have hb0 := (B.coord_zero_iff _ hN).2 (e ▸ (hband.mem_boundary_iff (s, 0) le_rfl).2 rfl)
    rw [hco] at hb0
    obtain rfl : x = 0 := by simpa [vec] using hb0
    rcases ht.1.eq_or_lt with rfl | ht0
    · refine hband.notMem_marked (s, 0) le_rfl (e ▸ ?_)
      rw [show vec 0 0 = B.coord p by rw [B.coord_self]; ext i; fin_cases i <;> simp [vec],
        B.point_coord p B.mem_nbhd]
      exact hp
    · obtain ⟨s', hs', es'⟩ := htail t ⟨ht0, ht.2⟩
      have hs'D : ((s', 0) : ℝ × ℝ) ∈ D := ⟨hIR s' (by linarith), self_mem_Ici⟩
      have : vec 0 t = B.coord (b (s', 0)) := by
        refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
        · simpa [vec] using ((B.coord_zero_iff _ (hD _ hs'D).1).2
            ((hband.mem_boundary_iff (s', 0) le_rfl).2 rfl)).symm
        · simpa [vec, G] using (congrArg (σ * ·) es').symm.trans (hσσ _)
      rw [this, B.point_coord _ (hD _ hs'D).1] at e
      have := congrArg Prod.fst
        (hband.injOn (show (0 : ℝ) ≤ 0 from le_rfl) (show (0 : ℝ) ≤ 0 from le_rfl) e)
      simp only at this
      linarith [hs.1]
  have hw : ∀ {P : ℝ × ℝ → Prop} (s : ℝ), (∀ᶠ z in 𝓝[{z | 0 ≤ z.2}] (s, 0), P z) →
      ∀ᶠ z : ℝ × ℝ in 𝓝 (0, s), 0 ≤ z.1 → P (z.2, z.1) := fun s h =>
    (continuous_swap.tendsto (0, s)).eventually (eventually_nhdsWithin_iff.1 h)
  have hDn : ∀ s < R, D ∈ 𝓝[{z : ℝ × ℝ | 0 ≤ z.2}] (s, 0) := fun s hs =>
    mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (continuous_fst.tendsto (s, 0) (Iio_mem_nhds hs))))
      fun z hz => ⟨hz.2, hz.1⟩
  have hI : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ s ∈ Icc (β - 2) β, 0 ≤ y → 0 < G' (s, y) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => hw s <| by
      have hsR := hIR s hs.2
      exact ((hG'c (s, 0) ⟨hsR, self_mem_Ici⟩).mono_of_mem_nhdsWithin (hDn s hsR)).eventually
        (Ioi_mem_nhds (hpos s hsR))
  have hO : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ s ∈ Icc β M, 0 ≤ y → b (s, y) ∉ E :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => hw s <|
      (hband.contMDiffOn.continuousOn (s, 0) (show (0 : ℝ) ≤ 0 from le_rfl)).eventually
        (hE.isOpen_compl.mem_nhds (hbE s hs))
  have hG0c : ∀ s ≤ β, ContinuousWithinAt (fun y => G s y) (Ici 0) 0 := fun s hs =>
    ((hGc (s, 0) ⟨hIR s hs, self_mem_Ici⟩).comp
      (f := fun y : ℝ => ((s, y) : ℝ × ℝ)) (by fun_prop) fun y hy => ⟨hIR s hs, hy⟩)
  have hEnds : ∀ᶠ y in 𝓝[≥] (0 : ℝ), G (β - 2) y < a ∧ d < G β y :=
    ((hG0c _ (by linarith)).eventually (Iio_mem_nhds
      (hmono (hIR _ (by linarith)) (hIR _ (by linarith)) (show β - 2 < β - 3 / 2 by linarith)))).and
    ((hG0c _ le_rfl).eventually (Ioi_mem_nhds
      (hmono (hIR _ (by linarith)) (hIR _ le_rfl) (show β - 1 / 2 < β by linarith))))
  obtain ⟨η, hη, hηP⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
    ((hEnds.and (hI.filter_mono nhdsWithin_le_nhds)).and (hO.filter_mono nhdsWithin_le_nhds))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < η from hη)] with ε hε
  have hP : ∀ y ∈ Icc (0 : ℝ) ε, ((G (β - 2) y < a ∧ d < G β y) ∧
      ∀ s ∈ Icc (β - 2) β, 0 < G' (s, y)) ∧ ∀ s ∈ Icc β M, b (s, y) ∉ E := fun y hy => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hηP ⟨hy.1, hy.2.trans_lt hε.2⟩
    exact ⟨⟨h1, fun s hs => h2 s hs hy.1⟩, fun s hs => h3 s hs hy.1⟩
  -- the levels of the coordinate along the boundary
  set J : Set ℝ := Icc (β - 2) β
  have hsm : ∀ y ∈ Icc (0 : ℝ) ε, StrictMonoOn (G · y) J := fun y hy =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hG' (s, y) ⟨hIR s hs.2, hy.1⟩).continuousAt.continuousWithinAt) fun s hs => by
      have hs' := interior_subset hs
      rw [show deriv (G · y) s = G' (s, y) from (hG' (s, y) ⟨hIR s hs'.2, hy.1⟩).deriv]
      exact (hP y hy).1.2 s hs'
  set g : ℝ → ℝ → ℝ := fun y Z => invFunOn (G · y) J Z
  have hg : ∀ y ∈ Icc (0 : ℝ) ε, ∀ Z ∈ Icc a d,
      g y Z ∈ Ioo (β - 2) β ∧ G (g y Z) y = Z := by
    intro y hy Z hZ
    obtain ⟨h1, h2⟩ := (hP y hy).1.1
    have hex : ∃ s ∈ J, G s y = Z := intermediate_value_Icc (by linarith) (fun s hs =>
      (hG' (s, y) ⟨hIR s hs.2, hy.1⟩).continuousAt.continuousWithinAt)
      ⟨by linarith [hZ.1], by linarith [hZ.2]⟩
    obtain ⟨hm, he⟩ : g y Z ∈ J ∧ G (g y Z) y = Z := invFunOn_pos hex
    refine ⟨⟨hm.1.lt_of_ne fun e => ?_, hm.2.lt_of_ne fun e => ?_⟩, he⟩
    · rw [← e] at he; linarith [hZ.1]
    · rw [e] at he; linarith [hZ.2]
  have hgc : ContinuousOn (fun q : ℝ × ℝ => g q.1 q.2) (Icc 0 ε ×ˢ Icc a d) := by
    intro q hq
    obtain ⟨⟨hl, hu⟩, he⟩ := hg q.1 hq.1 q.2 hq.2
    have hcont : ∀ s ∈ J, ContinuousWithinAt (fun r : ℝ × ℝ => G s r.1 - r.2)
        (Icc 0 ε ×ˢ Icc a d) q := fun s hs =>
      ((hGc (s, q.1) ⟨hIR s hs.2, hq.1.1⟩).comp (f := fun r : ℝ × ℝ => ((s, r.1) : ℝ × ℝ))
        (by fun_prop) fun r hr => ⟨hIR s hs.2, hr.1.1⟩).sub continuousWithinAt_snd
    refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
    · by_cases hxJ : x ≤ β - 2
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact hxJ.trans_lt (hg r.1 hr.1 r.2 hr.2).1.1
      have hxJ' : x ∈ J := ⟨(not_le.1 hxJ).le, hx.le.trans hu.le⟩
      have hlt : G x q.1 - q.2 < 0 := by
        linarith [hsm q.1 hq.1 hxJ' ⟨hl.le, hu.le⟩ hx]
      filter_upwards [(hcont x hxJ').eventually (Iio_mem_nhds hlt), self_mem_nhdsWithin]
        with r hr hrm
      obtain ⟨hm, he'⟩ := hg r.1 hrm.1 r.2 hrm.2
      by_contra h
      have h' := (hsm r.1 hrm.1).monotoneOn (Ioo_subset_Icc_self hm) hxJ' (not_lt.1 h)
      simp only [he'] at h'
      linarith
    · by_cases hxJ : β ≤ x
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact (hg r.1 hr.1 r.2 hr.2).1.2.trans_le hxJ
      have hxJ' : x ∈ J := ⟨hl.le.trans hx.le, (not_le.1 hxJ).le⟩
      have hlt : 0 < G x q.1 - q.2 := by
        linarith [hsm q.1 hq.1 ⟨hl.le, hu.le⟩ hxJ' hx]
      filter_upwards [(hcont x hxJ').eventually (Ioi_mem_nhds hlt), self_mem_nhdsWithin]
        with r hr hrm
      obtain ⟨hm, he'⟩ := hg r.1 hrm.1 r.2 hrm.2
      by_contra h
      have h' := (hsm r.1 hrm.1).monotoneOn hxJ' (Ioo_subset_Icc_self hm) (not_lt.1 h)
      simp only [he'] at h'
      linarith
  -- the line of height `ε` as a graph
  have hεI : ε ∈ Icc (0 : ℝ) ε := ⟨hε.1.le, le_rfl⟩
  set u : ℝ → ℝ := g ε
  have huc : ContinuousOn u (Icc a d) :=
    hgc.comp (f := fun Z : ℝ => ((ε, Z) : ℝ × ℝ)) (by fun_prop) fun Z hZ => ⟨hεI, hZ⟩
  have hu : ∀ Z ∈ Ioo a d, ContDiffAt ℝ ∞ u Z ∧ 0 < deriv u Z := by
    intro Z hZ
    obtain ⟨⟨hl, hu'⟩, he⟩ := hg ε hεI Z (Ioo_subset_Icc_self hZ)
    have hm : ((u Z, ε) : ℝ × ℝ) ∈ D := ⟨hIR _ hu'.le, hε.1.le⟩
    have hpos' : 0 < G' (u Z, ε) := (hP ε hεI).1.2 _ ⟨hl.le, hu'.le⟩
    have hF : ContDiffAt ℝ ∞ (G · ε) (u Z) := by
      have h : D ∈ 𝓝 (u Z, ε) := prod_mem_nhds (Iio_mem_nhds hm.1) (Ici_mem_nhds hε.1)
      exact contDiffAt_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp (u Z)
          ((hCs.contDiffAt h).comp (f := fun s : ℝ => ((s, ε) : ℝ × ℝ)) (u Z)
            (contDiffAt_id.prodMk contDiffAt_const)))
    have hd' : HasDerivAt (G · ε) (G' (u Z, ε)) (u Z) := hG' _ hm
    set Fi := hd'.hasFDerivAt_equiv hpos'.ne'
    have huZ : ContinuousAt u Z := huc.continuousAt (Icc_mem_nhds hZ.1 hZ.2)
    have heq : u =ᶠ[𝓝 Z] hF.localInverse Fi (by simp) := by
      filter_upwards [huZ.eventually (hF.hasStrictFDerivAt' Fi (by simp)).eventually_left_inverse,
        Ioo_mem_nhds hZ.1 hZ.2] with W hW hWI
      rw [(hg ε hεI W (Ioo_subset_Icc_self hWI)).2] at hW
      exact hW.symm
    have hs := hF.to_localInverse Fi (by simp)
    rw [he] at hs
    refine ⟨hs.congr_of_eventuallyEq heq, ?_⟩
    rw [(HasDerivAt.of_local_left_inverse huZ hd' hpos'.ne'
      (eventually_of_mem (Ioo_mem_nhds hZ.1 hZ.2) fun W hW =>
        (hg ε hεI W (Ioo_subset_Icc_self hW)).2)).deriv]
    exact inv_pos.2 hpos'
  -- the arc
  set c₁ := (a + c) / 2 with hc₁
  set a₁ := (a + c₁) / 2 with ha₁
  have ha₁' : a < a₁ ∧ a₁ < c₁ ∧ c₁ < c := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hc₁, ha₁] <;> linarith
  set χ : ℝ → ℝ := fun t => Real.smoothTransition ((t - a₁) / (c₁ - a₁))
  have hχ0 : ∀ t ≤ a₁, χ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_nonneg.2 ha₁'.2.1.le))
  have hχ1 : ∀ t, c₁ ≤ t → χ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.2 ha₁'.2.1)).2 (by linarith))
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  set φ : ℝ → ℝ := fun t => (1 - χ t) * t + χ t * X (u t, ε)
  have hX : ∀ t ∈ Icc a d, 0 < X (u t, ε) ∧ X (u t, ε) < 1 := fun t ht => by
    obtain ⟨⟨-, hu'⟩, -⟩ := hg ε hεI t ht
    obtain ⟨hN, h1⟩ := hD (u t, ε) ⟨hIR _ hu'.le, hε.1.le⟩
    refine ⟨(B.coord_nonneg _ hN).lt_of_ne fun e => ?_, h1⟩
    exact hε.1.ne' ((hband.mem_boundary_iff (u t, ε) hε.1.le).1
      ((B.coord_zero_iff _ hN).1 e.symm))
  have hφ : ∀ t ∈ Icc 0 d, 0 ≤ φ t ∧ φ t ≤ 1 ∧ (0 < t → 0 < φ t) := by
    intro t ht
    by_cases hta : t ≤ a₁
    · simp only [φ, hχ0 t hta]
      refine ⟨by linarith [ht.1], by linarith [ht.2], fun h => by linarith⟩
    · obtain ⟨h0, h1⟩ := hX t ⟨by linarith [not_le.1 hta, ha₁'.1], ht.2⟩
      have k0 : 0 ≤ χ t := Real.smoothTransition.nonneg _
      have k1 : χ t ≤ 1 := Real.smoothTransition.le_one _
      have hpos : 0 < φ t := by
        rcases k0.eq_or_lt with e | e
        · simp only [φ, ← e]; linarith [not_le.1 hta, ha₁'.1]
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) ht.1) (mul_pos e h0)
      refine ⟨hpos.le, ?_, fun _ => hpos⟩
      simp only [φ]
      nlinarith [ht.2]
  have hφs : ∀ t < d, ContDiffAt ℝ ∞ φ t := by
    intro t ht
    by_cases hta : t < a₁
    · exact contDiffAt_id.congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds hta] with r hr
        simp [φ, hχ0 r (le_of_lt hr)])
    have htI : t ∈ Ioo a d := ⟨by linarith [not_lt.1 hta, ha₁'.1], ht⟩
    have hm : D ∈ 𝓝 (u t, ε) := prod_mem_nhds
      (Iio_mem_nhds (hIR _ (hg ε hεI t (Ioo_subset_Icc_self htI)).1.2.le)) (Ici_mem_nhds hε.1)
    exact ((contDiffAt_const.sub hχs.contDiffAt).mul contDiffAt_id).add (hχs.contDiffAt.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp _
        (hCs.contDiffAt hm)).comp (f := fun r : ℝ => ((u r, ε) : ℝ × ℝ)) t
          ((hu t htI).1.prodMk contDiffAt_const)))
  set arc : ℝ → S.carrier := fun t => B.point (vec (φ t) t)
  have harc : ∀ t ∈ Icc 0 d, vec (φ t) t ∈ B.coord '' B.nbhd := fun t ht =>
    hvec _ ⟨(hφ t ht).1, (hφ t ht).2.1⟩ _ ht
  -- the profile of the last segment
  set k : ℝ → ℝ := fun θ => X (g (θ * ε) c, θ * ε) / X (u c, ε)
  have hcI : c ∈ Icc a d := ⟨hac.le, hcd.le⟩
  have hθ : ∀ θ ∈ Icc (0 : ℝ) 1, θ * ε ∈ Icc 0 ε := fun θ h =>
    ⟨mul_nonneg h.1 hε.1.le, mul_le_of_le_one_left hε.1.le h.2⟩
  have hkD : ∀ θ ∈ Icc (0 : ℝ) 1, ((g (θ * ε) c, θ * ε) : ℝ × ℝ) ∈ D := fun θ h =>
    ⟨hIR _ (hg _ (hθ θ h) c hcI).1.2.le, (hθ θ h).1⟩
  have hgcut : ContinuousOn (fun y => g y c) (Icc 0 ε) :=
    hgc.comp (f := fun y : ℝ => ((y, c) : ℝ × ℝ)) (by fun_prop) fun y hy => ⟨hy, hcI⟩
  have hkc : ContinuousOn k (Icc 0 1) :=
    (hXc.comp ((hgcut.comp (by fun_prop) hθ).prodMk (by fun_prop)) hkD).div_const _
  have hk0 : k 0 = 0 := by
    simp only [k, zero_mul]
    refine div_eq_zero_iff.2 (.inl ?_)
    have hm := hkD 0 ⟨le_rfl, zero_le_one⟩
    rw [zero_mul] at hm
    exact (B.coord_zero_iff _ (hD _ hm).1).2 ((hband.mem_boundary_iff _ le_rfl).2 rfl)
  have hk1 : k 1 = 1 := by
    simp only [k, one_mul]
    exact div_self (hX c hcI).1.ne'
  have hcutvec : ∀ θ ∈ Icc (0 : ℝ) 1,
      vec (k θ * φ c) c = B.coord (b (g (θ * ε) c, θ * ε)) := by
    intro θ h
    have hφc : φ c = X (u c, ε) := by simp [φ, hχ1 c ha₁'.2.2.le]
    refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simp only [vec, k, hφc, div_mul_cancel₀ _ (hX c hcI).1.ne']
      simp [X]
    · have e : σ * B.coord (b (g (θ * ε) c, θ * ε)) 1 = c := (hg _ (hθ θ h) c hcI).2
      simpa [vec] using (congrArg (σ * ·) e).symm.trans (hσσ _)
  have hkinj : InjOn k (Icc 0 1) := fun θ h θ' h' e => by
    have h1 := hcutvec θ h
    rw [e, hcutvec θ' h'] at h1
    have h2 : b (g (θ' * ε) c, θ' * ε) = b (g (θ * ε) c, θ * ε) := by
      rw [← B.point_coord _ (hD _ (hkD θ' h')).1, h1, B.point_coord _ (hD _ (hkD θ h)).1]
    have h3 := congrArg Prod.snd (hband.injOn (hθ θ' h').1 (hθ θ h).1 h2)
    exact (mul_right_cancel₀ hε.1.ne' h3).symm
  have hkm : StrictMonoOn k (Icc 0 1) :=
    ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one (by rw [hk0, hk1]; exact zero_le_one)
      hkc hkinj
  set w : ℝ → ℝ → ℝ := fun t θ => (1 - t / c) * θ + t / c * k θ
  have hc0 : 0 < c := ha.trans hac
  have hwI : ∀ t ∈ Icc 0 c, ∀ θ ∈ Icc (0 : ℝ) 1, w t θ ∈ Icc (0 : ℝ) 1 := by
    intro t ht θ h
    have h0 : 0 ≤ t / c := div_nonneg ht.1 hc0.le
    have h1 : t / c ≤ 1 := (div_le_one hc0).2 ht.2
    have k0 : 0 ≤ k θ := hk0 ▸ hkm.monotoneOn ⟨le_rfl, zero_le_one⟩ h h.1
    have k1 : k θ ≤ 1 := hk1 ▸ hkm.monotoneOn h ⟨zero_le_one, le_rfl⟩ h.2
    constructor <;> simp only [w] <;> nlinarith [h.1, h.2]
  have hwm : ∀ t ∈ Icc 0 c, StrictMonoOn (w t) (Icc 0 1) := by
    intro t ht θ h θ' h' hlt
    have h0 : 0 ≤ t / c := div_nonneg ht.1 hc0.le
    have h1 : t / c ≤ 1 := (div_le_one hc0).2 ht.2
    have hk' := hkm h h' hlt
    simp only [w]
    rcases h1.eq_or_lt with e | e
    · rw [e]; linarith
    · nlinarith
  set piece : ℝ × ℝ → S.carrier := fun z => B.point (vec (w z.1 z.2 * φ z.1) z.1)
  have hpiece : ∀ z ∈ Icc 0 c ×ˢ Icc (0 : ℝ) 1,
      vec (w z.1 z.2 * φ z.1) z.1 ∈ B.coord '' B.nbhd := fun z hz => by
    have ht : z.1 ∈ Icc 0 d := Icc_subset_Icc_right hcd.le hz.1
    obtain ⟨h0, h1⟩ := hwI _ hz.1 _ hz.2
    exact hvec _ ⟨mul_nonneg h0 (hφ _ ht).1, mul_le_one₀ h1 (hφ _ ht).1 (hφ _ ht).2.1⟩ _ ht
  refine ⟨⟨c₁, c, d, ⟨by linarith, ha₁'.2.2, hcd, hd3⟩, arc, u, fun y => g y c, piece,
    ?_, fun t ht => ?_, ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    hgcut, fun y hy => (hg y hy c hcI).1, rfl, ?_, fun z hz => ?_, fun θ h => ?_,
    fun z hz z' hz' e => ?_, fun t ht => ?_, fun t ht => ?_, fun θ h => ?_,
    fun z hz y hy s hs e => ?_⟩⟩
  · refine B.contMDiffOn_point.comp (f := fun t => vec (φ t) t) ?_ fun t ht =>
      harc t (Ico_subset_Icc_self ht)
    refine ContDiffOn.contMDiffOn fun t ht => ?_
    refine (contDiffAt_euclidean.2 fun i => ?_).contDiffWithinAt
    fin_cases i
    · simpa [vec] using hφs t ht.2
    · simpa [vec] using contDiffAt_const.mul contDiffAt_id
  · obtain ⟨hN, hco⟩ := B.point_mem (harc t (Ico_subset_Icc_self ht))
    refine ⟨hN, ?_, fun h => ?_⟩ <;> simp only [arc, hco]
    · simp [vec, hσσ]
    · simpa [vec] using (hφ t (Ico_subset_Icc_self ht)).2.2 h
  · filter_upwards [Ico_mem_nhdsGE (show (0 : ℝ) < a₁ by linarith)] with t ht
    simp only [arc, (B.point_mem (harc t ⟨ht.1, by linarith [ht.2]⟩)).2]
    simp [vec, φ, hχ0 t ht.2.le]
  · exact ((hu t ⟨by linarith [ht.1], ht.2⟩).1).contDiffWithinAt
  · exact (hu t ⟨by linarith [ht.1], ht.2⟩).2
  · exact (hg ε hεI t ⟨by linarith [ht.1], ht.2.le⟩).1.2
  · obtain ⟨⟨-, hu'⟩, he⟩ := hg ε hεI t ⟨by linarith [ht.1], ht.2.le⟩
    have hm : ((u t, ε) : ℝ × ℝ) ∈ D := ⟨hIR _ hu'.le, hε.1.le⟩
    simp only [arc]
    refine Eq.trans (congrArg B.point ?_) (B.point_coord _ (hD _ hm).1)
    refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simp [vec, φ, hχ1 t ht.1.le, X]
    · have e : σ * B.coord (b (u t, ε)) 1 = t := he
      simpa [vec] using (congrArg (σ * ·) e).symm.trans (hσσ _)
  · refine B.contMDiffOn_point.continuousOn.comp ?_ hpiece
    refine hvecc.comp_continuousOn (ContinuousOn.prodMk (ContinuousOn.mul ?_ ?_) continuousOn_fst)
    · simp only [w]
      exact (ContinuousOn.mul (by fun_prop) continuousOn_snd).add (ContinuousOn.mul (by fun_prop)
        (hkc.comp continuousOn_snd fun z hz => hz.2))
    · exact ContinuousOn.comp
        (fun t ht => (hφs t (ht.2.trans_lt hcd)).continuousAt.continuousWithinAt)
        continuousOn_fst fun z hz => hz.1
  · obtain ⟨hN, hco⟩ := B.point_mem (hpiece z hz)
    exact ⟨hN, by simp only [piece, hco]; simp [vec, hσσ]⟩
  · simp only [piece, w, φ, hχ0 0 (by linarith)]
    rw [show vec (((1 - 0 / c) * θ + 0 / c * k θ) * ((1 - 0) * 0 + 0 * X (u 0, ε))) 0 = B.coord p by
      rw [B.coord_self]; ext i; fin_cases i <;> simp [vec]]
    exact B.point_coord p B.mem_nbhd
  · have h1 := hpiece z ⟨Ioc_subset_Icc_self hz.1, hz.2⟩
    have h2 := hpiece z' ⟨Ioc_subset_Icc_self hz'.1, hz'.2⟩
    have e' : vec (w z.1 z.2 * φ z.1) z.1 = vec (w z'.1 z'.2 * φ z'.1) z'.1 := by
      rw [← (B.point_mem h1).2, ← (B.point_mem h2).2]
      exact congrArg B.coord e
    have et : z.1 = z'.1 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => σ * v 1) e'
      simpa [vec, hσσ] using h
    have ex := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e'
    simp only [vec, ← et] at ex
    simp at ex
    have hpos := (hφ z.1 ⟨hz.1.1.le, hz.1.2.trans hcd.le⟩).2.2 hz.1.1
    rcases ex with h | h
    · exact Prod.ext et ((hwm _ (Ioc_subset_Icc_self hz.1)).injOn hz.2 hz'.2 h)
    · exact absurd h hpos.ne'
  · simp [piece, arc, w, hk1]
  · obtain ⟨s, hs, e⟩ := htail t ht
    refine ⟨s, Eq.trans (congrArg B.point ?_)
      (B.point_coord _ (hD (s, 0) ⟨hIR s (by linarith), self_mem_Ici⟩).1)⟩
    refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simpa [vec, w, hk0] using ((B.coord_zero_iff _
        (hD (s, 0) ⟨hIR s (by linarith), self_mem_Ici⟩).1).2
        ((hband.mem_boundary_iff (s, 0) le_rfl).2 rfl)).symm
    · simpa [vec, G] using (congrArg (σ * ·) e).symm.trans (hσσ _)
  · simp only [piece, w, div_self hc0.ne', sub_self, zero_mul, zero_add, one_mul, hcutvec θ h]
    exact B.point_coord _ (hD _ (hkD θ h)).1
  · obtain ⟨⟨hl, hu'⟩, he⟩ := hg y hy c hcI
    by_cases hsb : s ≤ β
    · refine le_antisymm ?_ hs.1
      have hsJ : s ∈ J := ⟨hl.le.trans hs.1, hsb⟩
      have h2 : σ * B.coord (piece z) 1 = z.1 := by
        simp only [piece, (B.point_mem (hpiece z hz)).2]
        simp [vec, hσσ]
      rw [e] at h2
      refine ((hsm y hy).le_iff_le hsJ ⟨hl.le, hu'.le⟩).1 ?_
      simp only [he]
      exact h2.trans_le hz.1.2
    · refine absurd ?_ ((hP y hy).2 s ⟨(not_le.1 hsb).le, hs.2⟩)
      have ht : z.1 ∈ Icc 0 d := Icc_subset_Icc_right hcd.le hz.1
      obtain ⟨h0, h1⟩ := hwI _ hz.1 _ hz.2
      exact ⟨(w z.1 z.2 * φ z.1, z.1), ⟨⟨mul_nonneg h0 (hφ _ ht).1,
        mul_le_one₀ h1 (hφ _ ht).1 (hφ _ ht).2.1⟩, hz.1⟩, e⟩

end IsEndBand

end Canon.MarkedSurface
