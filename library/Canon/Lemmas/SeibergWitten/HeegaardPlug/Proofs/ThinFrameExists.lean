/-
Frames of a manifold with a Heegaard plug for an exact field with small handles exist.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Extension
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JoinedFrames
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.GivenLengths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SideLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ThinFrame

/-!
# Frames for small handles exist

The lengths are those of the ellipsoid outside the plug, and those of the surface and the time on
the lines of the plug off a neighbourhood of the slits at which lines begin or end. These lengths
agree where both are given. Near the zeros they are multiples of the ones of a given frame.

## Main results

* `SeibergWitten.HeegaardPlug.IsPlugPair.exists_isThinFrame`: the frames exist.
-/

open Complex Filter HeegaardFloer Manifold Matrix Metric Module Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Frames

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Frames with given lengths**, which fit to a two-form and a one-form except near some points.
There they are multiples of a given frame. -/
theorem exists_frame_of_ball [T2Space M] [CompactSpace M]
    {α η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 3) α)
    (hη : IsSmoothForm (𝓡 3) η) {κ : Type*} {U : κ → Set M} (hU : ∀ i, IsOpen (U i))
    {f : κ → Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hf : ∀ i, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f i) (U i))
    (hff : ∀ i j, ∀ x ∈ U i ∩ U j, HasSameLengths (f i) (f j) x)
    (hu : ∀ i, ∀ x ∈ U i, IsUnitAt α η (f i) x) {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsPositiveFrame o e) {K K₀ B V H : Set M} (hK : IsClosed K) (hKU : K ⊆ ⋃ i, U i)
    (hKV : Disjoint K V) (hK₀ : IsClosed K₀) (hKB : K₀ ⊆ B) (hB : IsOpen B) (hBV : B ⊆ V)
    (hV : IsClosed V) (hVH : V ⊆ interior H) {r : ℝ} (hr : 0 < r)
    (hpos : ∀ x ∉ V, ∀ v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x),
      (v.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x →
        0 < ∑ k, η x (fun _ => v k) * extDeriv (𝓡 3) α x ![v (k + 1), v (k + 2)]) :
    ∃ g, IsPositiveFrame o g ∧ (∀ i, ∀ x ∈ K ∩ U i, HasSameLengths g (f i) x) ∧
      (∀ x ∈ K₀, HasSameLengths g (fun k x => r • e k x) x) ∧ ∀ x ∉ H, IsUnitAt α η g x := by
  let U' (i : Option κ) : Set M := i.elim B fun i => U i \ V
  let f' (i : Option κ) : Fin 3 → (x : M) → TangentSpace (𝓡 3) x := i.elim (fun k x => r • e k x) f
  have hU' (i) : IsOpen (U' i) := by
    obtain _ | i := i
    exacts [hB, (hU i).sdiff hV]
  have hf' (i) : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f' i) (U' i) := by
    obtain _ | i := i
    · refine ((isLocalFrameOn_sum_smul he.isFrame (P := fun _ => r • 1) (fun _ _ => contMDiff_const)
        fun _ => ?_).congr fun k x _ => ?_).mono (subset_univ B)
      · simp [hr.ne']
      · simp [f', Matrix.one_apply]
    · exact (hf i).mono sdiff_subset
  have hff' (i j) (x) (hx : x ∈ U' i ∩ U' j) : HasSameLengths (f' i) (f' j) x := by
    obtain ⟨hx, hx'⟩ := hx
    obtain _ | i := i <;> obtain _ | j := j
    · exact hasSameLengths_refl (hf' none) hx
    · exact absurd (hBV hx) hx'.2
    · exact absurd (hBV hx') hx.2
    · exact hff i j x ⟨hx.1, hx'.1⟩
  have hKU' : K ∪ K₀ ⊆ ⋃ i, U' i := by
    rintro x (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hKU hx)
      exact mem_iUnion.2 ⟨some i, hi, fun h => hKV.le_bot ⟨hx, h⟩⟩
    · exact mem_iUnion.2 ⟨none, hKB hx⟩
  have hu' (i) (x) (hx : x ∈ U' i) (hxV : x ∉ V) : IsUnitAt α η (f' i) x := by
    obtain _ | i := i
    exacts [absurd (hBV hx) hxV, hu i x hx.1]
  obtain ⟨g, h1, h2, h3⟩ := exists_frame hα hη hU' hf' hff' (hK.union hK₀) hKU' hV hVH hu' hpos
  exact ⟨g, h1, fun i x hx => h2 (some i) x ⟨.inl hx.1, hx.2, fun h => hKV.le_bot ⟨hx.1, h⟩⟩,
    fun x hx => h2 none x ⟨.inr hx, hKB hx⟩, h3⟩

end Frames

variable {M X S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {T s : ℝ} {E : Ellipsoid o' T} {P : Plug o ι a b c μ β}
  {α η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

omit [IsManifold (𝓡 3) ∞ X] in
/-- Small balls about the zeros. -/
theorem Plug.exists_small_balls (P : Plug o ι a b c μ β)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hel : ∀ i, IsCoordinateFrame (P.lower i) e) (heu : ∀ i, IsCoordinateFrame (P.upper i) e)
    {O : Set M} (hO : ∀ z ∈ range (P.lower · 0) ∪ range (P.upper · 0), O ∈ 𝓝 z) :
    ∃ r > 0, ∀ i f, f = P.lower i ∨ f = P.upper i → ∀ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ (3 * r) ^ 2 →
      p ∈ f.source ∧ f p ∈ O ∧
        ∀ k, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (![(1, 0), (I, 0), (0, 1)] k) = e k (f p) := by
  have h1 (f : OpenPartialHomeomorph (ℂ × ℝ) M) (h0 : 0 ∈ f.source) (hf : IsCoordinateFrame f e)
      (hz : O ∈ 𝓝 (f 0)) : ∀ᶠ p in 𝓝 0, p ∈ f.source ∧ f p ∈ O ∧
        ∀ k, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (![(1, 0), (I, 0), (0, 1)] k) = e k (f p) :=
    (f.open_source.eventually_mem h0).and (((f.continuousAt h0).eventually hz).and hf)
  have h2 := (eventually_all.2 fun i => (h1 (P.lower i) (P.lower_source i) (hel i)
    (hO _ (.inl ⟨i, rfl⟩))).and (h1 (P.upper i) (P.upper_source i) (heu i) (hO _ (.inr ⟨i, rfl⟩))))
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨δ / 4, by positivity, fun i f hf p hp => ?_⟩
  have h4 : dist p 0 < δ := by
    rw [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
    constructor
    · refine lt_of_le_of_lt (abs_le_of_sq_le_sq' ?_ (by positivity)).2
        (show 3 * (δ / 4) < δ by linarith)
      nlinarith [sq_nonneg p.2]
    · refine (abs_le_of_sq_le_sq ?_ (by positivity)).trans_lt (show 3 * (δ / 4) < δ by linarith)
      nlinarith [sq_nonneg ‖p.1‖]
  obtain rfl | rfl := hf
  exacts [(h3 h4 i).1, (h3 h4 i).2]

/-- **Frames for small handles exist.** -/
theorem IsPlugPair.exists_isThinFrame [T2Space M] [CompactSpace M] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [CompactSpace S] (h : IsPlugPair E P (s ^ 2 / (4 * π)) α η) (hT : 6 < T)
    (hs : 0 < s) (hs1 : s < 1 / 8) (hβ : E.IsBox s β) (hμ : IsAreaPrimitive a b c μ)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hct : closedBall 0 2 ⊆ c.target)
    (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
    (hcb : ∀ i, Disjoint (range (b i)) (c.symm '' closedBall 0 2))
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (he : IsPositiveFrame o e)
    (hel : ∀ i, IsCoordinateFrame (P.lower i) e) (heu : ∀ i, IsCoordinateFrame (P.upper i) e)
    {thin : Set (S × ℝ)}
    (hla : ∀ i, ∀ p ∈ range (a i), ∀ t ∈ Icc (3 / 4 : ℝ) 1, thin ∈ 𝓝 (p, t))
    (hlb : ∀ i, ∀ p ∈ range (b i), ∀ t ∈ Icc (2 : ℝ) (9 / 4), thin ∈ 𝓝 (p, t)) {ε : ℝ}
    (hε : 0 < ε) : ∃ r H F, IsThinFrame E P (s ^ 2 / (4 * π)) α η e thin r H F ∧
      ∀ x ∈ H, |P.time x - 1| < ε ∨ |P.time x - 2| < ε := by
  have hβs := hβ.cylinder_subset hs hs1
  have hu : 0 < s ^ 2 / (4 * π) := by positivity
  obtain ⟨f, hf, hfs, hfP, hft, hfη⟩ := h.exists_extension hs hs1 hβ
  choose U hU hUo L hLf hL using h.exists_lineFrame hu hμ
  have hcyl {r r' t t' u u' : ℝ} (h1 : r ≤ r') (h2 : t' ≤ t) (h3 : u ≤ u') :
      cylinder r t u ⊆ cylinder r' t' u' :=
    Set.prod_mono (closedBall_subset_closedBall h1) (Icc_subset_Icc h2 h3)
  -- the outer part
  let C₀ : Set (ℂ × ℝ) := ball 0 (2 / 3) ×ˢ Ioo (17 / 24) (55 / 24)
  let C₁ : Set (ℂ × ℝ) := cylinder (3 / 5) (35 / 48) (109 / 48)
  have hC₁ : C₁ ⊆ C₀ := Set.prod_mono (closedBall_subset_ball (by norm_num))
    (Icc_subset_Ioo (by norm_num) (by norm_num))
  have hC₀ : C₀ ⊆ β.source := (Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self).trans
    ((hcyl (by norm_num) (by norm_num) (by norm_num)).trans hβs)
  have hC₁f : (β '' C₁)ᶜ ⊆ f.source := by
    rw [hfs]
    exact compl_subset_compl.2 (image_mono (hcyl (by norm_num) (by norm_num) (by norm_num)))
  have hC₁c : IsClosed (β '' C₁) :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
      (β.continuousOn.mono (hC₁.trans hC₀)) |>.isClosed
  let K₁ : Set M := f '' (β '' C₀)ᶜ
  have hK₁ : IsCompact K₁ := by
    have h1 : IsOpen (β '' C₀) := β.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo) hC₀
    exact h1.isClosed_compl.isCompact.image_of_continuousOn
      (f.continuousOn.mono ((compl_subset_compl.2 (image_mono hC₁)).trans hC₁f))
  -- the lines
  let Q : Set (S × ℝ) := ((c.symm '' ball 0 (3 / 2))ᶜ ×ˢ Icc (3 / 4) (9 / 4)) ∩ (interior thin)ᶜ
  have hQ : IsCompact Q := by
    have h1 : IsOpen (c.symm '' ball 0 (3 / 2)) := c.symm.isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_ball (by norm_num)).trans (ball_subset_closedBall.trans hct))
    exact (h1.isClosed_compl.isCompact.prod isCompact_Icc).inter_right
      isOpen_interior.isClosed_compl
  have hQs : Q ⊆ P.strip.source := by
    rintro q ⟨⟨hq1, hq2⟩, hq3⟩
    rw [mem_compl_iff, mem_interior_iff_mem_nhds] at hq3
    rw [P.strip_source]
    exact ⟨fun h => hq1 (image_mono (closedBall_subset_ball (by norm_num)) h),
      ⟨by linarith [hq2.1], by linarith [hq2.2]⟩,
      fun h i hi => hq3 (hla i q.1 hi q.2 ⟨hq2.1, h⟩),
      fun h i hi => hq3 (hlb i q.1 hi q.2 ⟨h, hq2.2⟩)⟩
  have hK₂ : IsCompact (P.strip '' Q) := hQ.image_of_continuousOn (P.strip.continuousOn.mono hQs)
  -- the balls
  have hO (z : M) (hz : z ∈ range (P.lower · 0) ∪ range (P.upper · 0)) :
      {x | x ∉ K₁ ∧ x ∉ P.strip '' Q ∧ x ∈ interior (core β P.outer) ∧
        P.time x ∈ Ioo (3 / 4) (9 / 4) ∧ (|P.time x - 1| < ε ∨ |P.time x - 2| < ε) ∧
          ∀ q ∈ P.strip.source, P.strip q = x → thin ∈ 𝓝 q} ∈ 𝓝 z := by
    have hzt : P.time z = 1 ∨ P.time z = 2 := by
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hz
      · exact .inl ((P.time_lower i 0 (P.lower_source i)).trans (by simp))
      · exact .inr ((P.time_upper i 0 (P.upper_source i)).trans (by simp))
    have hzc : z ∈ interior (core β P.outer) := by
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hz
      exacts [interior_maximal (P.lower_target i) (P.lower i).open_target
        ((P.lower i).map_source (P.lower_source i)), interior_maximal (P.upper_target i)
          (P.upper i).open_target ((P.upper i).map_source (P.upper_source i))]
    obtain ⟨hzo, hze⟩ := P.eventually_strip hT hs hs1 hβ hc hct hca hcb hla hlb hz
    have ht := P.contMDiff_time.continuous.continuousAt (x := z)
    have hz₁ : z ∉ K₁ := by
      rintro ⟨y, hy, rfl⟩
      by_cases hys : y ∈ P.outer.source
      · exact hzo (hfP y hys ▸ P.outer.map_source hys)
      · rw [P.outer_source, notMem_compl_iff] at hys
        obtain ⟨p, hp, rfl⟩ := hys
        have h1 : p.2 ∉ Ioo (17 / 24 : ℝ) (55 / 24) := fun h1 =>
          hy ⟨p, ⟨closedBall_subset_ball (by norm_num) hp.1, h1⟩, rfl⟩
        have h2 := hft p ⟨hcyl (by norm_num) (by norm_num) (by norm_num) hp, fun h2 => h1
          (Icc_subset_Ioo (by norm_num) (by norm_num) h2.2)⟩
        rw [h2] at hzt
        obtain h3 | h3 := hzt <;> exact h1 (by rw [h3]; norm_num)
    have hz₂ : z ∉ P.strip '' Q := by
      rintro ⟨q, hq, hqz⟩
      exact hq.2 (mem_interior_iff_mem_nhds.2 (hze.self_of_nhds q (hQs hq) hqz))
    have hz₃ : P.time z ∈ Ioo (3 / 4) (9 / 4) := by
      obtain h | h := hzt <;> rw [h] <;> norm_num
    filter_upwards [hK₁.isClosed.isOpen_compl.mem_nhds hz₁, hK₂.isClosed.isOpen_compl.mem_nhds hz₂,
      isOpen_interior.mem_nhds hzc, hze, ht.eventually (isOpen_Ioo.mem_nhds hz₃),
      ht.eventually (Metric.ball_mem_nhds (P.time z) hε)] with x h1 h2 h3 h4 h5 h6
    refine ⟨h1, h2, h3, h5, ?_, h4⟩
    have h6 : |P.time x - P.time z| < ε := h6
    obtain h | h := hzt <;> rw [h] at h6
    exacts [.inl h6, .inr h6]
  obtain ⟨r, hr, hb⟩ := P.exists_small_balls hel heu hO
  -- the frames
  let W (i : Option S) : Set M := i.elim (f '' (β '' C₁)ᶜ) fun p =>
    P.strip '' (P.strip.source ∩ {q | q.1 ∈ U p ∧ q.2 ∈ Ioo (35 / 48) (109 / 48)})
  let F (i : Option S) : Fin 3 → (x : M) → TangentSpace (𝓡 3) x :=
    i.elim (pushedFrame (𝓡 3) (𝓡 3) f E.frame) L
  have hW (i) : IsOpen (W i) := by
    obtain _ | p := i
    · exact f.isOpen_image_of_subset_source hC₁c.isOpen_compl hC₁f
    · exact P.strip.isOpen_image_of_subset_source (P.strip.open_source.inter
        (((hUo p).preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd)))
        inter_subset_left
  have hF (i) : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (F i) (W i) := by
    obtain _ | p := i
    · exact hf.isLocalFrameOn_pushedFrame (E.isFrame.mono (subset_univ _)) hC₁f
    · exact (hLf p).mono (image_mono fun q hq => ⟨hq.1, hq.2.1⟩)
  have hFu (i) (x) (hx : x ∈ W i) : IsUnitAt α η (F i) x := by
    obtain _ | p := i
    · obtain ⟨y, hy, rfl⟩ := hx
      exact (E.isUnitAt_pushedFrame (hC₁f hy) (hfη y (hC₁f hy)).1 (hfη y (hC₁f hy)).2).2
    · obtain ⟨q, hq, rfl⟩ := hx
      exact (hL p q hq.1 hq.2.1).1
  have hFo (y : X) (hy : y ∈ P.outer.source) (k) : pushedFrame (𝓡 3) (𝓡 3) f E.frame k (f y) =
      pushedFrame (𝓡 3) (𝓡 3) P.outer E.frame k (f y) := by
    have hyf : y ∈ f.source := by
      rw [P.outer_source] at hy
      rw [hfs]
      exact compl_subset_compl.2 (image_mono (hcyl (by norm_num) (by norm_num) (by norm_num))) hy
    have h1 : f =ᶠ[𝓝 y] P.outer := by
      filter_upwards [P.outer.open_source.mem_nhds hy] with z hz using hfP z hz
    rw [pushedFrame_apply hyf, hfP y hy, pushedFrame_apply hy, h1.mfderiv_eq]
  have hFt (i) (q : S × ℝ) (hq : q ∈ P.strip.source) (ht : q.2 ∈ Ioo (35 / 48 : ℝ) (109 / 48))
      (hqW : P.strip q ∈ W i) (w : ℂ) : TurnsTo η (F i) (P.strip q)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q (w, (0 : ℝ)))
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q (I * w, (0 : ℝ))) := by
    obtain _ | p := i
    · obtain ⟨y, hy, hyq⟩ := hqW
      have hys : y ∈ P.outer.source := by
        by_contra hys
        rw [P.outer_source, notMem_compl_iff] at hys
        obtain ⟨p, hp, rfl⟩ := hys
        have h1 := hft p ⟨hcyl (by norm_num) (by norm_num) (by norm_num) hp, fun h1 =>
          hy ⟨p, hcyl (by norm_num) (by norm_num) (by norm_num) h1, rfl⟩⟩
        rw [hyq, P.time_strip q hq] at h1
        exact hy ⟨p, ⟨closedBall_subset_closedBall (by norm_num) hp.1, h1 ▸ Ioo_subset_Icc_self ht⟩,
          rfl⟩
      have h1 := h.turnsTo_outer hs hs1 hβ hc hct hq hys (hyq.symm.trans (hfP y hys)) w
      have h2 (k) : pushedFrame (𝓡 3) (𝓡 3) f E.frame k (P.strip q) =
          pushedFrame (𝓡 3) (𝓡 3) P.outer E.frame k (P.strip q) := hyq ▸ hFo y hys k
      change TurnsTo η (pushedFrame (𝓡 3) (𝓡 3) f E.frame) _ _ _
      simpa only [TurnsTo, h2] using h1
    · obtain ⟨q', hq', h1⟩ := hqW
      obtain rfl := P.strip.injOn hq'.1 hq h1
      exact (hL p q' hq hq'.2.1).2 w
  have hFF (i j) (x) (hx : x ∈ W i ∩ W j) : HasSameLengths (F i) (F j) x := by
    by_cases hij : i = none ∧ j = none
    · obtain ⟨rfl, rfl⟩ := hij
      exact hasSameLengths_refl (hF none) hx.1
    · obtain ⟨q, hq, ht, rfl⟩ : ∃ q ∈ P.strip.source, q.2 ∈ Ioo (35 / 48 : ℝ) (109 / 48) ∧
          P.strip q = x := by
        obtain _ | p := i
        · obtain _ | p := j
          · exact absurd ⟨rfl, rfl⟩ hij
          · obtain ⟨q, hq, rfl⟩ := hx.2
            exact ⟨q, hq.1, hq.2.2, rfl⟩
        · obtain ⟨q, hq, rfl⟩ := hx.1
          exact ⟨q, hq.1, hq.2.2, rfl⟩
      exact h.hasSameLengths_strip hq (hFu i _ hx.1) (hFu j _ hx.2) (hFt i q hq ht hx.1)
        (hFt j q hq ht hx.2)
  -- the balls
  let D (t : ℝ) : Set (ℂ × ℝ) := {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ t ^ 2}
  let D' (t : ℝ) : Set (ℂ × ℝ) := {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < t ^ 2}
  let B (t : ℝ) : Set M := ⋃ i, P.lower i '' D t ∪ P.upper i '' D t
  let B' (t : ℝ) : Set M := ⋃ i, P.lower i '' D' t ∪ P.upper i '' D' t
  have hD {t t' : ℝ} (ht : 0 ≤ t) (h : t ≤ t') : D t ⊆ D t' := fun p hp =>
    (mem_ofPred.1 hp).trans (pow_le_pow_left₀ ht h 2)
  have hDD {t t' : ℝ} (ht : 0 ≤ t) (h : t < t') : D t ⊆ D' t' := fun p hp =>
    (mem_ofPred.1 hp).trans_lt (pow_lt_pow_left₀ h ht two_ne_zero)
  have hD' (t : ℝ) : D' t ⊆ D t := fun p hp => (mem_ofPred.1 hp).le
  have hBB {s t : Set (ℂ × ℝ)} (h : s ⊆ t) :
      (⋃ i, P.lower i '' s ∪ P.upper i '' s) ⊆ ⋃ i, P.lower i '' t ∪ P.upper i '' t :=
    iUnion_mono fun i => union_subset_union (image_mono h) (image_mono h)
  have hDs (t : ℝ) (h0 : 0 ≤ t) (ht : t ≤ 3 * r) (i) :
      D t ⊆ (P.lower i).source ∧ D t ⊆ (P.upper i).source :=
    ⟨fun p hp => (hb i _ (.inl rfl) p (hD h0 ht hp)).1,
      fun p hp => (hb i _ (.inr rfl) p (hD h0 ht hp)).1⟩
  have hDc (t : ℝ) : IsCompact (D t) := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const)
      (isBounded_iff_forall_norm_le.2 ⟨|t|, fun p hp => max_le ?_ ?_⟩)
    · rw [← abs_norm]
      exact sq_le_sq.1 (by nlinarith [mem_ofPred.1 hp, sq_nonneg p.2])
    · exact sq_le_sq.1 (by nlinarith [mem_ofPred.1 hp, sq_nonneg ‖p.1‖])
  have hBc (t : ℝ) (h0 : 0 ≤ t) (ht : t ≤ 3 * r) : IsClosed (B t) :=
    isClosed_iUnion_of_finite fun i =>
      ((hDc t).image_of_continuousOn
        ((P.lower i).continuousOn.mono (hDs t h0 ht i).1)).isClosed.union
          ((hDc t).image_of_continuousOn ((P.upper i).continuousOn.mono (hDs t h0 ht i).2)).isClosed
  have hBo (t : ℝ) (h0 : 0 ≤ t) (ht : t ≤ 3 * r) : IsOpen (B' t) := isOpen_iUnion fun i => by
    have h1 : IsOpen (D' t) := isOpen_lt (by fun_prop) continuous_const
    exact ((P.lower i).isOpen_image_of_subset_source h1 ((hD' t).trans (hDs t h0 ht i).1)).union
      ((P.upper i).isOpen_image_of_subset_source h1 ((hD' t).trans (hDs t h0 ht i).2))
  have hBO (x) (hx : x ∈ B (3 * r)) : x ∉ K₁ ∧ x ∉ P.strip '' Q ∧ x ∈ interior (core β P.outer) ∧
      P.time x ∈ Ioo (3 / 4) (9 / 4) ∧ (|P.time x - 1| < ε ∨ |P.time x - 2| < ε) ∧
        ∀ q ∈ P.strip.source, P.strip q = x → thin ∈ 𝓝 q := by
    obtain ⟨i, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩⟩ := mem_iUnion.1 hx
    exacts [(hb i _ (.inl rfl) p hp).2.1, (hb i _ (.inr rfl) p hp).2.1]
  have hB23 : B (2 * r) ⊆ B (3 * r) := hBB (hD (by positivity) (by linarith))
  have hpos : 0 < r / √(2 * (s ^ 2 / (4 * π)) * r ^ 3) := by positivity
  have hKW : K₁ ∪ P.strip '' Q ⊆ ⋃ i, W i := by
    rintro x (⟨y, hy, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact mem_iUnion.2 ⟨none, y, fun h => hy (image_mono hC₁ h), rfl⟩
    · exact mem_iUnion.2 ⟨some q.1, q, ⟨hQs hq, mem_of_mem_nhds (hU q.1),
        Icc_subset_Ioo (by norm_num) (by norm_num) hq.1.2⟩, rfl⟩
  have hV : B (2 * r) ⊆ interior (B (3 * r)) :=
    (hBB (hDD (by positivity) (by linarith))).trans
      (interior_maximal (hBB (hD' _)) (hBo (3 * r) (by positivity) le_rfl))
  have h0 (t : ℝ) : 0 ∈ D t := by simpa [D] using sq_nonneg t
  obtain ⟨G, hG, hGF, hGe, hGu⟩ := exists_frame_of_ball (o := o) h.isSmoothForm
    h.isSmoothForm_coform hW hF hFF hFu he (K := K₁ ∪ P.strip '' Q) (K₀ := B r) (B := B' (2 * r))
    (V := B (2 * r)) (H := B (3 * r)) (hK₁.isClosed.union hK₂.isClosed) hKW
    (disjoint_left.2 fun x hx hxV => hx.elim (hBO x (hB23 hxV)).1 (hBO x (hB23 hxV)).2.1)
    (hBc r hr.le (by linarith)) (hBB (hDD hr.le (by linarith)))
    (hBo _ (by positivity) (by linarith)) (hBB (hD' _)) (hBc _ (by positivity) (by linarith)) hV
    hpos fun x hx v hv => h.sum_pos hu hβ.isSmoothChart hβs
      (fun i hi => hx (mem_iUnion.2 ⟨i, .inl ⟨0, h0 _, hi.symm⟩⟩))
      (fun i hi => hx (mem_iUnion.2 ⟨i, .inr ⟨0, h0 _, hi.symm⟩⟩)) v hv
  have hC₂ : C₀ ⊆ cylinder (2 / 3) (2 / 3) (7 / 3) :=
    Set.prod_mono ball_subset_closedBall (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc (by norm_num) (by norm_num)))
  have hPK (x) (hx : x ∈ P.outer.source) (hx' : x ∉ β '' C₀) : P.outer x ∈ K₁ :=
    ⟨x, hx', hfP x hx⟩
  have hKW₀ : K₁ ⊆ W none := image_mono (compl_subset_compl.2 (image_mono hC₁))
  refine ⟨r, B (3 * r), G, ⟨hG, hr, hBc _ (by positivity) le_rfl,
    fun x hx => ⟨(hBO x hx).2.2.1, (hBO x hx).2.2.2.1⟩,
    fun q hq => mem_of_mem_nhds ((hBO _ hq.2).2.2.2.2.2 q hq.1 rfl), hGu,
    fun x hx hx' h => (hBO _ h).1 (hPK x hx fun h => hx' (image_mono hC₂ h)),
    fun x hx hx' => ?_, fun q hq ht hq' w => ?_, fun i φ hφ p hp => ?_⟩,
    fun x hx => (hBO x hx).2.2.2.2.1⟩
  · have hxK := hPK x hx fun h => hx' (image_mono hC₂ h)
    have h1 := (hGF none _ ⟨.inl hxK, hKW₀ hxK⟩).symm
    have h2 (k) : pushedFrame (𝓡 3) (𝓡 3) f E.frame k (P.outer x) =
        pushedFrame (𝓡 3) (𝓡 3) P.outer E.frame k (P.outer x) := hfP x hx ▸ hFo x hx k
    change HasSameLengths (pushedFrame (𝓡 3) (𝓡 3) f E.frame) _ _ at h1
    simpa only [HasSameLengths, h2] using h1
  · have ht' : q.2 ∈ Ioo (35 / 48 : ℝ) (109 / 48) :=
      Ioo_subset_Ioo (by norm_num) (by norm_num) ht
    obtain ⟨i, hi⟩ : ∃ i, P.strip q ∈ (K₁ ∪ P.strip '' Q) ∩ W i := by
      by_cases hqc : q.1 ∈ c.symm '' ball 0 (3 / 2)
      · obtain ⟨w, hw, hwq⟩ := hqc
        have hw1 : 1 < ‖w‖ := by
          rw [P.strip_source] at hq
          exact not_le.1 fun h => hq.1 ⟨w, mem_closedBall_zero_iff.2 h, hwq⟩
        have hw2 : ‖w‖ < 3 / 2 := mem_ball_zero_iff.1 hw
        have h1 := P.strip_outer w hw1 (by linarith) q.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [hwq] at h1
        have h2 : ‖w⁻¹‖ ∈ Ioo (2 / 3 : ℝ) 1 := by
          rw [norm_inv]
          exact ⟨(by norm_num : (2 / 3 : ℝ) = (3 / 2)⁻¹) ▸
            inv_strictAnti₀ (by positivity) hw2, inv_lt_one_of_one_lt₀ hw1⟩
        have h3 : (w⁻¹, q.2) ∈ β.source := hβs ⟨mem_closedBall_zero_iff.2 h2.2.le,
          by linarith [ht.1], by linarith [ht.2]⟩
        have h4 (C : Set (ℂ × ℝ)) (hC : C ⊆ cylinder (2 / 3) 0 3) : β (w⁻¹, q.2) ∉ β '' C := by
          rintro ⟨p, hp, hpq⟩
          have h5 := β.injOn (hβs (hcyl (by norm_num) le_rfl le_rfl (hC hp))) h3 hpq
          have h6 := mem_closedBall_zero_iff.1 (hC hp).1
          rw [h5] at h6
          exact h2.1.not_ge h6
        have h5 : P.strip q ∈ K₁ := h1 ▸ hPK _ (by
          rw [P.outer_source]
          exact h4 _ (hcyl (by norm_num) (by norm_num) (by norm_num)))
            (h4 _ (hC₂.trans (hcyl le_rfl (by norm_num) (by norm_num))))
        exact ⟨none, .inl h5, hKW₀ h5⟩
      · have hqQ : q ∈ Q := ⟨⟨hqc, Ioo_subset_Icc_self ht⟩, fun h => hq' (interior_subset h)⟩
        exact ⟨some q.1, .inr ⟨q, hqQ, rfl⟩, q, ⟨hq, mem_of_mem_nhds (hU q.1), ht'⟩, rfl⟩
    have hqH : P.strip q ∉ B (3 * r) := fun h =>
      hq' (mem_of_mem_nhds ((hBO _ h).2.2.2.2.2 q hq rfl))
    exact (hGF i _ hi).symm.turnsTo (hF i) hi.2 hG.isFrame (mem_univ _) (hFu i _ hi.2) (hGu _ hqH)
      (hFt i q hq ht' hi.2 w)
  · have h1 := hb i φ hφ p (hDD hr.le (by linarith) (hD' r hp)).le
    have h2 {t : ℝ} (h : p ∈ D t) : φ p ∈ B t := mem_iUnion.2 ⟨i, by
      obtain rfl | rfl := hφ
      exacts [.inl ⟨p, h, rfl⟩, .inr ⟨p, h, rfl⟩]⟩
    exact ⟨h1.1, h2 (hD hr.le (by linarith) (hD' r hp)), h1.2.2, hGe _ (h2 (hD' r hp))⟩

end SeibergWitten.HeegaardPlug
