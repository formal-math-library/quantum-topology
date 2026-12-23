/-
Exact fields on a manifold with a Heegaard plug, with handles that shrink to points.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PolarFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.ThinFrameExists
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedTubes
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Exact fields with handles that shrink to points

An ellipsoid with a plug has exact fields with smaller and smaller handles. Near each point of the
lines they do not depend on the number of the field, if it is large.

## Main results

* `SeibergWitten.HeegaardPlug.exists_realisations`: the exact fields.
-/

open Complex Filter HeegaardFloer Manifold Matrix Metric Module Set Topology
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Neighbourhoods of a closed set that shrink to it. -/
theorem exists_antitone_nhds {Y : Type*} [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y]
    {Z : Set Y} (hZ : IsClosed Z) : ∃ t : ℕ → Set Y, Antitone t ∧ (∀ n, ∀ z ∈ Z, t n ∈ 𝓝 z) ∧
      ∀ q ∉ Z, ∀ᶠ n in atTop, (t n)ᶜ ∈ 𝓝 q := by
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  refine ⟨fun n => cthickening (1 / (n + 1)) Z, fun m n hmn => cthickening_mono ?_ Z,
    fun n z hz => ?_, fun q hq => ?_⟩
  · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
  · exact mem_of_superset (isOpen_thickening.mem_nhds
      (self_subset_thickening (by positivity : (0 : ℝ) < 1 / (n + 1)) Z hz))
      (thickening_subset_cthickening _ _)
  · have h1 : 0 < infEDist q Z := by
      rw [pos_iff_ne_zero, Ne, ← mem_closure_iff_infEDist_zero, hZ.closure_eq]
      exact hq
    have h2 := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [ENNReal.ofReal_zero] at h2
    filter_upwards [h2.eventually_lt_const h1] with n hn
    exact isClosed_cthickening.isOpen_compl.mem_nhds fun h => (mem_cthickening_iff.1 h).not_gt hn

variable {M X S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {T s : ℝ}
  {E : Ellipsoid o' T} {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  [T2Space M] [CompactSpace M] [T2Space X] [CompactSpace X]

/-- **Exact fields on the manifold**, with handles that shrink to points. Near each point of the
lines there are no handles for large `n`, and the fields do not depend on `n`. -/
theorem exists_realisations [ConnectedSpace X] [CompactSpace S] (hT : 6 < T) (hs : 0 < s)
    (hs1 : s < 1 / 8) (hβ : E.IsBox s β) (P : Plug o ι a b c μ β) (hμ : IsAreaPrimitive a b c μ)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hct : closedBall 0 2 ⊆ c.target)
    (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
    (hcb : ∀ i, Disjoint (range (b i)) (c.symm '' closedBall 0 2))
    (ha : ∀ i, Continuous (a i)) (hb : ∀ i, Continuous (b i))
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (he : IsPositiveFrame o e)
    (hel : ∀ i, IsCoordinateFrame (P.lower i) e) (heu : ∀ i, IsCoordinateFrame (P.upper i) e) :
    ∃ (thin : ℕ → Set (S × ℝ)) (R : ∀ n, Realisation E P (s ^ 2 / (4 * π)) (thin n)),
      (∀ q ∈ pageDomain a b {c.symm 0} (3 / 4) (9 / 4), ∀ᶠ n in atTop, (thin n)ᶜ ∈ 𝓝 q) ∧
      (∀ n, (R n).short.radius = (R 0).short.radius ∧ ∀ p, (R n).short p = (R 0).short p) ∧
      (∀ x ∈ P.strip '' (P.strip.source ∩ {q | q.2 ∈ Ioo (3 / 4) (9 / 4)}) ∪
        P.outer '' (P.outer.source \ β '' cylinder (2 / 3) (2 / 3) (7 / 3)) ∪
          (R 0).short.image (R 0).short.radius,
        ∃ N, ∀ᶠ y in 𝓝 x, ∀ n ≥ N,
          y ∉ (R n).handles ∧ ∀ k, (R n).frame k y = (R N).frame k y) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ (R n).handles, |P.time x - 1| < ε ∨ |P.time x - 2| < ε) ∧
      ∀ n, JoinedFrames (range (P.lower · 0) ∪ range (P.upper · 0)) e (R n).frame := by
  obtain ⟨α, η, h⟩ := P.exists_isPlugPair hs hs1 hβ
  have hu : 0 < s ^ 2 / (4 * π) := by positivity
  -- the slits
  let Z : Set (S × ℝ) := (⋃ i, range (a i) ×ˢ Icc (3 / 4) 1) ∪ ⋃ i, range (b i) ×ˢ Icc 2 (9 / 4)
  have hZ : IsClosed Z := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (ha i)).isClosed.prod isClosed_Icc).union (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hb i)).isClosed.prod isClosed_Icc)
  have := Manifold.metrizableSpace 𝓘(ℝ, ℂ) S
  obtain ⟨thin, hthin, htZ, hZt⟩ := exists_antitone_nhds hZ
  -- the frames
  choose r H F hF hH using fun n : ℕ => h.exists_isThinFrame hT hs hs1 hβ hμ hc hct hca hcb he hel
    heu (fun i p hp t ht => htZ n _ (.inl (mem_iUnion.2 ⟨i, hp, ht⟩)))
    (fun i p hp t ht => htZ n _ (.inr (mem_iUnion.2 ⟨i, hp, ht⟩)))
    (by positivity : (0 : ℝ) < 1 / (n + 1))
  obtain ⟨Φ, hΦ⟩ := exists_polarFrame he (range (P.lower · 0) ∪ range (P.upper · 0))
  have hΦF (n) := hΦ (F n) (hF n).isPositiveFrame
  have hΦ' (n) := (hF n).congr (hΦF n).1 fun x => ((hΦF n).2.1 x).symm
  obtain ⟨K, hK, hK1, hK0, hKc, short, long, hS, hL, hη⟩ := h.exists_turnedTubes hu hs hs1 hβ
    (hΦF 0).1 fun x hx hx' => (hΦ' 0).hasSameLengths_outer x hx fun h => hx' (image_mono
      (Set.prod_mono (closedBall_subset_closedBall (by norm_num))
        (Icc_subset_Icc (by norm_num) (by norm_num))) h)
  let G (n : ℕ) (k : Fin 3) (x : M) : TangentSpace (𝓡 3) x := ∑ j, K (1, x) k j • Φ (F n) j x
  have hGr (n) := (hΦF n).1.rotate (R := fun x => K (1, x))
    (fun i j => (hK i j).comp (contMDiff_const.prodMk contMDiff_id)) fun x => hK1 _
  have hG (n) : IsThinFrame E P (s ^ 2 / (4 * π)) α η e (thin n) (r n) (H n) (G n) :=
    (hΦ' n).congr (hGr n).1 fun x => ((hGr n).2 x).symm
  have hGG (m n) (x) (h : HasSameLengths (F m) (F n) x) (k) : G m k x = G n k x :=
    Finset.sum_congr rfl fun j _ => congrArg (K (1, x) k j • ·)
      ((hΦF m).2.2.1 (F n) (hF n).isPositiveFrame x h j)
  have hout (m n) (x) (hx : x ∈ P.outer.source) (hx' : x ∉ β '' cylinder (2 / 3) (2 / 3) (7 / 3)) :
      HasSameLengths (F m) (F n) (P.outer x) :=
    ((hF m).hasSameLengths_outer x hx hx').symm.trans
      (P.isSmoothChart_outer.isLocalFrameOn_pushedFrame
        (E.isFrame.mono (subset_univ P.outer.source)) subset_rfl) (mem_image_of_mem P.outer hx)
      ((hF n).hasSameLengths_outer x hx hx')
  have hco {y : M} (hy : y ∉ core β P.outer) :
      ∃ x ∈ P.outer.source, x ∉ β '' cylinder (2 / 3) (2 / 3) (7 / 3) ∧ P.outer x = y := by
    obtain ⟨x, hx, rfl⟩ := notMem_compl_iff.1 hy
    have h1 {r t u : ℝ} (hr : r ≤ 1) (ht : 0 ≤ t) (hu : u ≤ 3) : x ∉ β '' cylinder r t u := fun h =>
      hx (image_mono (Set.prod_mono (closedBall_subset_closedBall hr) (Icc_subset_Icc ht hu)) h)
    exact ⟨x, P.outer_source ▸ h1 (by norm_num) (by norm_num) (by norm_num),
      h1 (by norm_num) (by norm_num) (by norm_num), rfl⟩
  have hHc (n) (y) (hy : y ∈ H n) : y ∈ core β P.outer :=
    interior_subset ((hF n).handles_subset hy).1
  have key (n) : ∃ R : Realisation E P (s ^ 2 / (4 * π)) (thin n), R.frame = G n ∧
      R.handles = H n ∧ R.short.radius = short.radius ∧ ∀ p, R.short p = short p := by
    have hy (y) (hy : y ∈ short.image short.radius ∪ long.image long.radius) : (y ∉ H n ∧
        (fun k => η y fun _ => G n k y) = ![1, 0, 0]) ∧ ∀ k, G 0 k y = G n k y := by
      obtain ⟨h1, h2⟩ := hη y hy
      have h3 (k) : G 0 k y = G n k y := by
        obtain ⟨x, hx, hx', rfl⟩ := hco h1
        exact hGG 0 n _ (hout 0 n x hx hx') k
      refine ⟨⟨fun h => h1 (hHc n y h), ?_⟩, h3⟩
      simp only [← h3]
      exact h2
    obtain ⟨S', hSp, hSr, hSn, hSs, hSa⟩ := exists_tube_congr short (e' := G n)
      fun p hp => (hy _ (.inl ⟨p, hp, rfl⟩)).2
    obtain ⟨L', hLp, hLr, hLn, hLs, hLa⟩ := exists_tube_congr long (e' := G n)
      fun p hp => (hy _ (.inr ⟨p, hp, rfl⟩)).2
    have hr := (hF n).size_pos
    have hρ : 0 < √(2 * (s ^ 2 / (4 * π)) * r n ^ 3) := by positivity
    have hz (i) (f) (hf : f ∈ ({P.lower i, P.upper i} : Set (OpenPartialHomeomorph (ℂ × ℝ) M)))
        (p : ℂ × ℝ) (hp : ‖p.1‖ ^ 2 + p.2 ^ 2 < r n ^ 2) : p ∈ f.source ∧ f p ∈ H n ∧
          ∀ k, G n k (f p) = (r n / √(2 * (s ^ 2 / (4 * π)) * r n ^ 3)) •
            mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (![(1, 0), (I, 0), (0, 1)] k) := by
      obtain ⟨h1, h2, h3, h4⟩ := (hF n).ball i f hf p hp
      refine ⟨h1, h2, fun k => ?_⟩
      have h5 : G n k (f p) = Φ (F n) k (f p) := by
        simp [G, hKc 1 _ (hHc n _ h2), Matrix.one_apply]
      rw [h5, (hΦF n).2.2.2.1 _ (div_pos hr hρ) _ h4 k, h3 k]
    obtain ⟨R, h1, h2, h3, h4⟩ := h.exists_realisation (hG n).isPositiveFrame
      (hG n).isClosed_handles (hG n).handles_subset (hG n).strip_preimage_handles (hG n).isUnitAt
      (fun x hx hx' => ⟨(hG n).notMem_handles x hx hx', (hG n).hasSameLengths_outer x hx hx'⟩)
      (hG n).turnsTo_strip hr hρ (Real.sq_sqrt (by positivity)) hz (short := S') (long := L')
      ⟨hSp.trans hS.period_eq, fun t => (hSa _).trans (hS.apply_zero t),
        fun t => hSs ▸ hS.shear_eq_zero t, hSn ▸ hS.exists_rotation_eq⟩
      ⟨hLp.trans hL.period_eq, fun t => (hLa _).trans (hL.apply_zero t),
        fun t => hLs ▸ hL.shear_eq_zero t, hLn ▸ hL.exists_rotation_eq⟩
      (fun p hp => hSa p ▸ (hy _ (.inl ⟨p, hSr ▸ hp, rfl⟩)).1)
      fun p hp => hLa p ▸ (hy _ (.inr ⟨p, hLr ▸ hp, rfl⟩)).1
    exact ⟨R, h1, h2, h3.trans hSr, fun p => (h4 p).trans (hSa p)⟩
  choose R hRF hRH hRr hRs using key
  have hpage {D : Set S} {t t' : ℝ} (q) (hq : q ∈ pageDomain a b D t t') : q ∉ Z := by
    rintro (hqZ | hqZ) <;> obtain ⟨i, hi, ht⟩ := mem_iUnion.1 hqZ
    exacts [hq.2.2.1 ht.2 i hi, hq.2.2.2 ht.1 i hi]
  -- points near which the metrics do not change
  have hsame (x) (hx : x ∈ P.outer '' (P.outer.source \ β '' cylinder (2 / 3) (2 / 3) (7 / 3))) :
      ∃ N, ∀ᶠ y in 𝓝 x, ∀ n ≥ N, y ∉ H n ∧ HasSameLengths (F n) (F N) y := by
    have h1 : IsClosed (β '' cylinder (2 / 3) (2 / 3) (7 / 3)) :=
      ((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn (β.continuousOn.mono
        ((Set.prod_mono (closedBall_subset_closedBall (by norm_num)) (Icc_subset_Icc (by norm_num)
          (by norm_num))).trans (hβ.cylinder_subset hs hs1))) |>.isClosed
    refine ⟨0, ?_⟩
    filter_upwards [(P.outer.isOpen_image_of_subset_source (P.outer.open_source.sdiff h1)
      sdiff_subset).mem_nhds hx]
    rintro _ ⟨y, hy, rfl⟩ n -
    exact ⟨(hF n).notMem_handles y hy.1 hy.2, hout n 0 y hy.1 hy.2⟩
  have hsame' (q) (hq : q ∈ P.strip.source) (ht : q.2 ∈ Ioo (3 / 4 : ℝ) (9 / 4)) :
      ∃ N, ∀ᶠ y in 𝓝 (P.strip q), ∀ n ≥ N, y ∉ H n ∧ HasSameLengths (F n) (F N) y := by
    obtain ⟨N, hN⟩ := (hZt q (hpage q (P.strip_source ▸ hq))).exists
    refine ⟨N, ?_⟩
    rw [← P.strip.map_nhds_eq hq, eventually_map]
    filter_upwards [hN, P.strip.open_source.mem_nhds hq,
      (isOpen_Ioo.preimage continuous_snd).mem_nhds ht] with q' h1 h2 h3 n hn
    have h4 (n) (hn : n ≥ N) : q' ∉ thin n := fun h => h1 (hthin hn h)
    have h5 (n) (hn : n ≥ N) : P.strip q' ∉ H n := fun h =>
      h4 n hn ((hF n).strip_preimage_handles ⟨h2, h⟩)
    exact ⟨h5 n hn, h.hasSameLengths_strip h2 ((hF n).isUnitAt _ (h5 n hn))
      ((hF N).isUnitAt _ (h5 N le_rfl)) ((hF n).turnsTo_strip q' h2 h3 (h4 n hn))
      ((hF N).turnsTo_strip q' h2 h3 (h4 N le_rfl))⟩
  refine ⟨thin, R, fun q hq => hZt q (hpage q hq), fun n => ⟨(hRr n).trans (hRr 0).symm, fun p =>
    (hRs n p).trans (hRs 0 p).symm⟩, fun x hx => ?_, fun ε hε => ?_, fun n => ?_⟩
  · obtain ⟨N, hN⟩ : ∃ N, ∀ᶠ y in 𝓝 x, ∀ n ≥ N, y ∉ H n ∧ HasSameLengths (F n) (F N) y := by
      obtain (⟨q, hq, rfl⟩ | hx) | ⟨p, hp, rfl⟩ := hx
      · exact hsame' q hq.1 hq.2
      · exact hsame x hx
      · refine hsame _ ?_
        rw [hRs]
        obtain ⟨x, hx, hx', h1⟩ := hco (hη (short p) (.inl ⟨p, hRr 0 ▸ hp, rfl⟩)).1
        exact ⟨x, ⟨hx, hx'⟩, h1⟩
    refine ⟨N, ?_⟩
    filter_upwards [hN] with y hy n hn
    rw [hRF, hRF, hRH]
    exact (hy n hn).imp_right (hGG n N y)
  · filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε]
      with n hn x hx
    exact (hH n x (hRH n ▸ hx)).imp (fun h => h.trans hn) fun h => h.trans hn
  · have hr := (hF n).size_pos
    have hz (z) (hz : z ∈ range (P.lower · 0) ∪ range (P.upper · 0)) : ∀ᶠ x in 𝓝 z, x ∈ H n ∧
        HasSameLengths (F n) (fun k x => (r n / √(2 * (s ^ 2 / (4 * π)) * r n ^ 3)) • e k x) x := by
      obtain ⟨i, f, hf, h0, rfl⟩ :
          ∃ i f, (f = P.lower i ∨ f = P.upper i) ∧ 0 ∈ f.source ∧ f 0 = z := by
        obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hz
        exacts [⟨i, _, .inl rfl, P.lower_source i, rfl⟩, ⟨i, _, .inr rfl, P.upper_source i, rfl⟩]
      rw [← f.map_nhds_eq h0, eventually_map]
      have h1 : ∀ᶠ p : ℂ × ℝ in 𝓝 0, ‖p.1‖ ^ 2 + p.2 ^ 2 < r n ^ 2 :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using pow_pos hr 2)
      filter_upwards [h1] with p hp
      exact ⟨((hF n).ball i f hf p hp).2.1, ((hF n).ball i f hf p hp).2.2.2⟩
    rw [hRF]
    refine ((hΦF n).2.2.2.2 fun z hz' =>
      ⟨_, by positivity, (hz z hz').mono fun _ => And.right⟩).trans
        ⟨K, hK, fun p => (hK1 p).2 ▸ one_pos, hK0, fun _ _ => rfl,
          fun z hz' => ⟨fun _ => 1, fun _ => one_pos, (hz z hz').mono fun x hx s => ?_⟩⟩
    rw [hKc s x (hHc n x hx.1), one_smul]

end SeibergWitten.HeegaardPlug
