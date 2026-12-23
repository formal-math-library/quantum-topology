/-
The zeros of solutions over the pages of a plug are near the points of a disc.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.NearTuples
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiagonalSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscNumbers

/-!
# Zeros near the points of a disc

Let sequences of solutions follow a holomorphic disc more and more closely. Their zeros over the
pages tend to holomorphic curves. Inside of the strip these curves are near the disc at all times:
their points are near those of the disc, with the right multiplicities. For members of the sequences
have a limit that consists of the points of the disc.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsFollowedAt`: sequences that follow a disc, at given points.
* `SeibergWitten.HeegaardPlug.PathSequence.TendstoOver`: the zeros tend to a curve over the pages.

## Main results

* `SeibergWitten.HeegaardPlug.HasDiagonals.exists_forall_near`: the zeros inside of the strip.
-/

open Complex EmbeddedContact Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric Set
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [RiemannSurface S] {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {D ε : ℝ} {U : Set ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {x y : SymmetricProductSpace S g × ℕ}
  {G : ℕ → ℕ → PathSequence o → Prop}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- About the times of points `ζ n` at which the points of the disc tend to a tuple `w`, the zeros
of the spinors tend to `w`, for a subsequence. -/
theorem IsNearDisc.exists_hasTupleLimit_of_tendsto {P : PathSequence o} {thin : Set (S × ℝ)}
    {F : PlugField o ι a b c thin T L} (h : IsNearDisc P F ε U u x y) {ζ : ℕ → ℂ}
    (hζ : ∀ n, (ζ n).re ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : Tendsto (fun n => (ζ n).re) atTop (𝓝 r))
    {w : SymmetricProductSpace S g}
    (hw : Tendsto (fun n => stripForm u ((ζ n).re, (ζ n).im)) atTop (𝓝 w)) :
    ∃ (χ : ℕ → ℕ) (hχ : StrictMono χ) (β : ℕ → ℝ) (σ : ℂ) (v : ℝ × ℝ → SymmetricProductSpace S g)
      (N : ℂ → S → ℕ∞) (B E : ℂ → ℂ → ℕ∞), σ.re = r ∧
      Tendsto (fun n => ζ (χ n) - β n * I) atTop (𝓝 σ) ∧
      HasTupleLimit ((P.comp hχ).shift β) F U v N B E ∧ v (σ.re, σ.im) = w := by
  obtain ⟨χ, hχ, β, σ, v, N, B, E, h1, h2, h3⟩ := h.exists_hasTupleLimit fun n => (ζ n).im
  have h4 : Tendsto (fun n => (ζ (χ n)).re) atTop (𝓝 r) := hr.comp hχ.tendsto_atTop
  have hr1 : r ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hr (.of_forall hζ)
  refine ⟨χ, hχ, β, r + σ * I, v, N, B, E, by simp, ?_, h2, ?_⟩
  · have h5 := ((continuous_ofReal.tendsto r).comp h4).add
      (((continuous_ofReal.tendsto σ).comp h1).mul_const I)
    refine h5.congr fun n => ?_
    apply Complex.ext <;> simp
  · have h5 : Tendsto (fun n => (n, (ζ (χ n)).re, (ζ (χ n)).im - β n)) atTop
        (atTop ×ˢ 𝓝[Icc 0 1 ×ˢ univ] (r, σ)) :=
      tendsto_id.prodMk (tendsto_nhdsWithin_iff.2 ⟨h4.prodMk_nhds h1, .of_forall fun n =>
        ⟨hζ _, trivial⟩⟩)
    have h6 := (h3 (r, σ) ⟨hr1, trivial⟩).comp h5
    simp only [Function.comp_def, sub_add_cancel] at h6
    have h7 := tendsto_nhds_unique h6 (hw.comp hχ.tendsto_atTop)
    simpa using h7

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [RiemannSurface S] in
/-- The coordinates on the pages at other times. -/
theorem PlugField.pageMap_sub_mul_I {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L) (ζ : ℂ)
    (t : ℝ) (p : S) :
    F.pageMap (ζ - t * I, p) = ((F.pageMap (ζ, p)).1 - t, (F.pageMap (ζ, p)).2) := by
  refine Prod.ext ?_ ?_
  · simp only [pageMap, discMap, sub_im, mul_I_im, ofReal_re]
    ring
  · simp [pageMap, discMap]

/-- The sequences `P m` follow the disc `u` more and more closely. If their times are moved by
`s m`, their zeros over the pages tend to the curves `N m`, and at the points `ζ m` inside the strip
the points of the disc tend to the tuple `w`. -/
structure IsFollowedAt (F : ∀ n, PlugField o ι a b c (thin n) T L) (A : ℕ → Set M)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) (G : ℕ → ℕ → PathSequence o → Prop)
    (φ : ℕ → ℕ) (P : ℕ → PathSequence o) (s : ℕ → ℕ → ℝ) (N : ℕ → ℂ → S → ℕ∞) (ζ : ℕ → ℂ) (r : ℝ)
    (w : SymmetricProductSpace S g) : Prop where
  strictMono : StrictMono φ
  follows (m : ℕ) : G m (φ m) (P m)
  re_mem (m : ℕ) : (ζ m).re ∈ Ioo (0 : ℝ) 1
  tendstoAt (m : ℕ) (p : S) (hp : p ≠ c.symm 0) :
    ((P m).shift (s m)).TendstoAt (F 0).pageMap (N m) (ζ m, p)
  notMem (m : ℕ) (p : S) (hp : p ≠ c.symm 0) : (F 0).page (p, 2 - (ζ m).re) ∉ A (φ m)
  tendsto_re : Tendsto (fun m => (ζ m).re) atTop (𝓝 r)
  eventually_mem (O : Set (SymmetricProductSpace S g)) (hO : O ∈ 𝓝 w) :
    ∀ᶠ m in atTop, ∀ᶠ i in atTop, stripForm u ((ζ m).re, (ζ m).im + s m i) ∈ O

namespace IsFollowedAt

variable {φ : ℕ → ℕ} {P : ℕ → PathSequence o} {s : ℕ → ℕ → ℝ} {N : ℕ → ℂ → S → ℕ∞} {ζ : ℕ → ℂ}
  {r : ℝ} {w : SymmetricProductSpace S g}

omit [CompactSpace M] [RiemannSurface S] in
/-- Subsequences. -/
theorem comp (hs : IsFollowedAt F A u G φ P s N ζ r w) (h : HasDiagonals F A D ε U u x y G)
    {η : ℕ → ℕ} (hη : StrictMono η) :
    IsFollowedAt F A u G (φ ∘ η) (P ∘ η) (s ∘ η) (N ∘ η) (ζ ∘ η) r w where
  strictMono := hs.strictMono.comp hη
  follows m := h.mono hη.le_apply (hs.follows (η m))
  re_mem _ := hs.re_mem _
  tendstoAt _ := hs.tendstoAt _
  notMem _ := hs.notMem _
  tendsto_re := hs.tendsto_re.comp hη.tendsto_atTop
  eventually_mem O hO := hη.tendsto_atTop.eventually (hs.eventually_mem O hO)

variable [CompactSpace S]

/-- Members of the sequences have a limit, which consists of the points of `w`. -/
theorem exists_hasTupleLimit (hs : IsFollowedAt F A u G φ P s N ζ r w)
    (h : HasDiagonals F A D ε U u x y G) {B : ℕ → ℕ → Prop} (hB : ∀ m, ∃ᶠ i in atTop, B m i) :
    ∃ (η k : ℕ → ℕ) (R : PathSequence o) (β : ℕ → ℝ) (σ : ℂ)
      (v : ℝ × ℝ → SymmetricProductSpace S g) (N' : ℂ → S → ℕ∞) (B' E' : ℂ → ℂ → ℕ∞),
      StrictMono η ∧ (∀ n, B (η n) (k n) ∧ (∀ z, z ∈ R.smallSet n ↔
          raise (β n) z ∈ ((P (η n)).shift (s (η n))).smallSet (k n)) ∧
        R.form n = fun z => ((P (η n)).shift (s (η n))).form (k n) (raise (β n) z)) ∧ σ.re = r ∧
      Tendsto (fun n => ζ (η n) - β n * I) atTop (𝓝 σ) ∧
      IsPlugSequence (fun n => F (φ (η n))) (fun n => A (φ (η n))) D R ∧
      HasTupleLimit R (F 0) U v N' B' E' ∧ v (σ.re, σ.im) = w := by
  have : CompactSpace (SymmetricProductSpace S g) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : Nonempty S := ⟨c.symm 0⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact (Fin g → ℂ) (SymmetricProductSpace S g)
  obtain ⟨O, hO⟩ := (𝓝 w).exists_antitone_basis
  obtain ⟨θ, hθ, h1⟩ := extraction_forall_of_eventually fun j => hs.eventually_mem _ (hO.mem j)
  obtain ⟨ψ, k, Q, hψ, hQ, h0, hQp, hQl⟩ := h.exists_isNearDisc (φ ∘ θ) (P ∘ θ) _
    (hs.strictMono.comp hθ) (fun m => h.mono hθ.le_apply (hs.follows _)) fun m =>
      (hB (θ m)).and_eventually (h1 m)
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ, ∀ m, s (θ (ψ m)) (k m) = τ m := ⟨_, fun _ => rfl⟩
  simp only [hτ] at hQ
  have h2 (m : ℕ) : (ζ (θ (ψ m)) + τ m * I).re = (ζ (θ (ψ m))).re := by simp
  have h3 (m : ℕ) : (ζ (θ (ψ m)) + τ m * I).im = (ζ (θ (ψ m))).im + τ m := by simp
  obtain ⟨χ, hχ, β, σ, v, N', B', E', h4, h5, h6, h7⟩ := hQl.exists_hasTupleLimit_of_tendsto
    (ζ := fun m => ζ (θ (ψ m)) + τ m * I) (fun n => (h2 n).symm ▸
      Ioo_subset_Icc_self (hs.re_mem _)) ((hs.tendsto_re.comp (hθ.comp hψ).tendsto_atTop).congr
        fun m => (h2 m).symm) (hO.tendsto_right_iff.2 fun j _ => by
          filter_upwards [eventually_ge_atTop j] with m hm
          rw [h2, h3]
          exact hO.antitone (hm.trans hψ.le_apply) (hQ m).1.2)
  have h8 (a b : ℝ) (z : ℝ × M) : raise b (raise (a - b) z) = raise a z :=
    Prod.ext (by simp [raise, add_assoc]) rfl
  refine ⟨θ ∘ ψ ∘ χ, k ∘ χ, (Q.comp hχ).shift β, fun n => β n - τ (χ n), σ, v, N', B', E',
    hθ.comp (hψ.comp hχ), fun n => ⟨(hQ _).1.1, fun z => ?_, ?_⟩, h4, h5.congr fun n => ?_,
      (hQp.comp hχ).shift (fun n => h0 _) β, h6, h7⟩
  · change raise (β n) z ∈ Q.smallSet (χ n) ↔ raise (s (θ (ψ (χ n))) (k (χ n)))
      (raise (β n - τ (χ n)) z) ∈ (P (θ (ψ (χ n)))).smallSet (k (χ n))
    rw [(hQ (χ n)).2.1, hτ, h8]
    rfl
  · funext z
    change Q.form (χ n) (raise (β n) z) = (P (θ (ψ (χ n)))).form (k (χ n))
      (raise (s (θ (ψ (χ n))) (k (χ n))) (raise (β n - τ (χ n)) z))
    rw [(hQ (χ n)).2.2, hτ, h8]
    rfl
  · simp only [Function.comp_apply]
    push_cast
    ring

/-- The coordinates on the pages are holomorphic, for suitable fields. -/
theorem isBoxAt_pageMap (hs : IsFollowedAt F A u G φ P s N ζ r w)
    (h : HasDiagonals F A D ε U u x y G) (hF : IsThinning F) : ∃ R : PathSequence o, ∀ q : ℂ × S,
      (q.2, 2 - q.1.re) ∈ (F 0).page.source → R.IsBoxAt (F 0).pageMap q := by
  obtain ⟨η, _, R, _, _, _, _, _, _, _, _, _, _, hR, _⟩ :=
    hs.exists_hasTupleLimit h (B := fun _ _ => True) fun _ => .of_forall fun _ => trivial
  refine ⟨R, fun q hq => ?_⟩
  rw [← hF.pageMap_eq (φ (η 0))]
  exact hR.isBoxAt_pageMap (by rwa [hF.page_eq])

variable [T2Space M]

/-- **No other zeros**: over a compact set without points of the tuple `w` the curves have no points
in the end. -/
theorem eventually_eq_zero (hs : IsFollowedAt F A u G φ P s N ζ r w)
    (h : HasDiagonals F A D ε U u x y G) (hF : IsThinning F) {K : Set S} (hK : IsCompact K)
    (hKr : ∀ p ∈ K, (p, 2 - r) ∈ (F 0).page.source) (hKw : ∀ p ∈ points w, p ∉ K) :
    ∀ᶠ m in atTop, ∀ p ∈ K, N m (ζ m) p = 0 := by
  classical
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  let _ := TopologicalSpace.metrizableSpaceMetric M
  by_contra h1
  obtain ⟨η, hη, h2⟩ := extraction_of_frequently_atTop (not_eventually.1 h1)
  push Not at h2
  choose p hp hpN using h2
  have h0 (n) : p n ≠ c.symm 0 := ((F 0).page_source ▸ hKr _ (hp n)).1
  obtain ⟨R₀, hR₀⟩ := hs.isBoxAt_pageMap h hF
  have hsrc {ζ : ℂ} (hζ : ζ.re ∈ Ioo (0 : ℝ) 1) {p : S} (hp : p ≠ c.symm 0) :
      (p, 2 - ζ.re) ∈ (F 0).page.source :=
    (F 0).mk_mem_source hp ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
  obtain ⟨η', k, R, β, σ, v, N', B', E', hη', hR, hσr, hσ, hRp, hL, hv⟩ :=
    (hs.comp h hη).exists_hasTupleLimit h (B := fun m i => ∃ z ∈
      ball ((F 0).pageMap (ζ (η m), p m)) (1 / (m + 1)),
        z ∈ ((P (η m)).shift (s (η m))).smallSet i) fun m =>
        ((hs.tendstoAt _ _ (h0 m)).eventually_exists_mem (h.isSteadyAt (hs.follows _) _
          (hs.notMem _ _ (h0 m))) (hR₀ _ (hsrc (hs.re_mem _) (h0 m))).map_nhds (hpN m)
            (ball_mem_nhds _ Nat.one_div_pos_of_nat)).frequently
  choose z hz hzR using fun n => (hR n).1
  obtain ⟨p₀, hp₀, ξ, hξ, hpξ⟩ := hK.tendsto_subseq fun n => hp (η' n)
  -- the limit has no point at `p₀`
  have h3 : (p₀, 2 - σ.re) ∈ (F 0).page.source := hσr ▸ hKr p₀ hp₀
  have h4 : N' σ p₀ = 0 := by
    by_cases hσ1 : σ ∈ verticalStrip 0 1
    · rw [hL.eq_count σ hσ1 p₀ ((F 0).page_source ▸ h3).1, hv,
        Multiset.count_eq_zero.2 fun h => hKw _ h hp₀, Nat.cast_zero]
    · exact hL.eq_zero σ hσ1 p₀ h3
  have h5 := (hR₀ (σ, p₀) h3).map_nhds
  have h6 := ((hL.page (σ, p₀) h3).eq_zero_iff (hRp.isSteadyAt (by
    rw [hF.visible_eq]
    exact .inl (.inl ((F 0).page.map_source h3)))) h5).1 h4
  -- but there are small spinors nearby
  have h7 : Tendsto (fun n => (F 0).pageMap (ζ (η (η' (ξ n))) - β (ξ n) * I, p (η' (ξ n)))) atTop
      (𝓝 ((F 0).pageMap (σ, p₀))) :=
    (show Tendsto _ _ _ from h5.le).comp ((hσ.comp hξ.tendsto_atTop).prodMk_nhds hpξ)
  have h8 : Tendsto (fun n => ((z (ξ n)).1 - β (ξ n), (z (ξ n)).2)) atTop
      (𝓝 ((F 0).pageMap (σ, p₀))) := by
    refine h7.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hη'.comp hξ).tendsto_atTop))
    rw [PlugField.pageMap_sub_mul_I, dist_comm, Prod.dist_eq, dist_sub_right, ← Prod.dist_eq]
    exact (mem_ball.1 (hz (ξ n))).le
  obtain ⟨n, hn⟩ := ((hξ.tendsto_atTop.prodMk h8).eventually h6).exists
  refine hn ((hR (ξ n)).2.1 _ |>.2 ?_)
  rw [raise, sub_add_cancel]
  exact hzR (ξ n)

open Classical in
/-- **The number of zeros** near a point of the tuple `w` is in the end its multiplicity. -/
theorem eventually_exists_multiset (hs : IsFollowedAt F A u G φ P s N ζ r w)
    (h : HasDiagonals F A D ε U u x y G) (hF : IsThinning F) (hr : r ∈ Ioo (0 : ℝ) 1) {p : S}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hpρ : closedBall (chartAt ℂ p p) ρ ⊆ (chartAt ℂ p).target)
    (h0 : ∀ v ∈ closedBall (chartAt ℂ p p) ρ, (chartAt ℂ p).symm v ≠ c.symm 0 ∧
      ((chartAt ℂ p).symm v ∈ points w → v = chartAt ℂ p p)) :
    ∀ᶠ m in atTop, ∃ Q : Multiset S, Q.card = (points w).count p ∧
      (∀ q ∈ Q, q ∈ (chartAt ℂ p).symm '' ball (chartAt ℂ p p) ρ) ∧
      ∀ q ∈ (chartAt ℂ p).symm '' ball (chartAt ℂ p p) ρ, N m (ζ m) q = Q.count q := by
  set κ := chartAt ℂ p
  have hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas p
  obtain ⟨R₀, hR₀⟩ := hs.isBoxAt_pageMap h hF
  have hsrc {ζ : ℂ} (hζ : ζ.re ∈ Ioo (0 : ℝ) 1) {p : S} (hp : p ≠ c.symm 0) :
      (p, 2 - ζ.re) ∈ (F 0).page.source :=
    (F 0).mk_mem_source hp ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
  -- no zeros on the boundary
  have hsph := hs.eventually_eq_zero h hF (K := κ.symm '' sphere (κ p) ρ)
    ((isCompact_sphere _ _).image_of_continuousOn (κ.continuousOn_symm.mono
      (sphere_subset_closedBall.trans hpρ))) (by
        rintro _ ⟨v, hv, rfl⟩
        exact hsrc (ζ := r) (by simpa using hr) (h0 v (sphere_subset_closedBall hv)).1) (by
        rintro _ hq ⟨v, hv, rfl⟩
        rw [(h0 v (sphere_subset_closedBall hv)).2 hq, mem_sphere, dist_self] at hv
        exact hρ.ne hv)
  have key (m : ℕ) (hm : ∀ q ∈ κ.symm '' sphere (κ p) ρ, N m (ζ m) q = 0) :=
    PathSequence.exists_eventually_discDensity_eq_of_contMDiffOn (P := (P m).shift (s m)) (D := D)
      (Φ := (F 0).pageMap) (N := N m) (ζ := ζ m) hκ hρ hpρ
      (fun v hv => h.isSteadyAt (hs.follows m) _ (hs.notMem m _ (h0 v hv).1))
      (fun v hv => (hR₀ (ζ m, κ.symm v) (hsrc (hs.re_mem m) (h0 v hv).1)).exists_contMDiffOn hκ
        (hpρ hv)) (fun v hv => hs.tendstoAt m _ (h0 v hv).1) fun v hv => hm _ ⟨v, hv, rfl⟩
  by_contra h1
  obtain ⟨η, hη, h2⟩ := extraction_of_frequently_atTop ((not_eventually.1 h1).and_eventually hsph)
  choose htop Q hQ hQi using fun n => key (η n) (h2 n).2
  have h3 (n : ℕ) : ∑ v ∈ Q n, (N (η n) (ζ (η n)) (κ.symm v)).toNat ≠ (points w).count p := by
    intro h3
    refine (h2 n).1 ⟨∑ v ∈ Q n, (N (η n) (ζ (η n)) (κ.symm v)).toNat • {κ.symm v}, ?_,
      fun q hq => ?_, ?_⟩
    · rw [← h3, ← Multiset.cardHom_apply, map_sum]
      simp
    · obtain ⟨v, hv, h4⟩ := Multiset.mem_sum.1 hq
      rw [Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul h4)]
      exact ⟨v, ((hQ n v).1 hv).1, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      rw [Multiset.count_sum', Finset.sum_eq_single v]
      · rw [Multiset.count_nsmul, Multiset.count_singleton_self, mul_one,
          ENat.natCast_toNat (htop n v (ball_subset_closedBall hv))]
      · intro v' hv' hne
        rw [Multiset.count_nsmul, Multiset.count_singleton, if_neg, mul_zero]
        exact fun h4 => hne (κ.symm.injOn (hpρ (ball_subset_closedBall ((hQ n v').1 hv').1))
          (hpρ (ball_subset_closedBall hv)) h4.symm)
      · intro hv'
        rw [not_not.1 fun h4 => hv' ((hQ n v).2 ⟨hv, h4⟩)]
        simp
  obtain ⟨η', k, R, β, σ, v, N', B', E', hη', hR, hσr, hσ, hRp, hL, hv⟩ :=
    (hs.comp h hη).exists_hasTupleLimit h (B := fun m i => ∫ v in ball 0 1,
      discDensity (((P (η m)).shift (s (η m))).form i)
        (fun v => (F 0).pageMap (ζ (η m), κ.symm (κ p + ρ * v))) v ≠ (points w).count p) fun m => by
          refine Eventually.frequently ((hQi m).curry.mono fun i hi => ?_)
          rw [hi.self_of_nhds]
          exact_mod_cast h3 m
  -- the limit has the right number of points
  have hσ1 : σ.re ∈ Ioo (0 : ℝ) 1 := hσr ▸ hr
  have hN' {v : ℂ} (hv' : v ∈ closedBall (κ p) ρ) : N' σ (κ.symm v) = (points w).count (κ.symm v) :=
    hv ▸ hL.eq_count σ hσ1 _ (h0 v hv').1
  obtain ⟨-, Q', hQ', h4⟩ := PathSequence.exists_eventually_discDensity_eq (P := R) (D := D)
    (Φ := (F 0).pageMap) (N := N') (ζ := σ) hκ hρ hpρ (fun v hv => hRp.isSteadyAt (by
      rw [hF.visible_eq]
      exact .inl (.inl ((F 0).page.map_source (hsrc hσ1 (h0 v hv).1))))) (fun v hv => by
        rw [← hF.pageMap_eq (φ (η (η' 0)))]
        exact hRp.isBoxAt_pageMap (by
          rw [hF.page_eq]
          exact hsrc hσ1 (h0 v hv).1)) (fun v hv => hL.page _ (hsrc hσ1 (h0 v hv).1)) fun v hv => by
            rw [hN' (sphere_subset_closedBall hv), Nat.cast_eq_zero, Multiset.count_eq_zero]
            intro h5
            rw [(h0 v (sphere_subset_closedBall hv)).2 h5, mem_sphere, dist_self] at hv
            exact hρ.ne hv
  have hpp : κ p ∈ closedBall (κ p) ρ := mem_closedBall_self hρ.le
  have h5 : ∑ v ∈ Q', ((N' σ (κ.symm v)).toNat : ℝ) = (points w).count p := by
    rw [Finset.sum_eq_single (κ p)]
    · rw [hN' hpp, ENat.toNat_natCast, κ.left_inv (mem_chart_source ℂ p)]
    · intro v hv hne
      obtain ⟨h5, h6⟩ := (hQ' v).1 hv
      rw [hN' (ball_subset_closedBall h5), Nat.cast_ne_zero, Multiset.count_ne_zero] at h6
      exact absurd ((h0 v (ball_subset_closedBall h5)).2 h6) hne
    · intro hv
      rw [not_not.1 fun h5 => hv ((hQ' _).2 ⟨mem_ball_self hρ, h5⟩)]
      simp
  obtain ⟨n, hn⟩ := ((tendsto_id.prodMk hσ).eventually h4).exists
  refine (hR n).1 (Eq.trans ?_ (hn.trans h5))
  refine setIntegral_congr_fun measurableSet_ball fun v _ => ?_
  rw [id, (hR n).2.2, discDensity_comp_raise]
  refine congrArg (discDensity (((P (η (η' n))).shift (s (η (η' n)))).form (k n)) · v)
    (funext fun v => ?_)
  change _ = raise (β n) ((F 0).pageMap (ζ (η (η' n)) - β n * I, _))
  rw [PlugField.pageMap_sub_mul_I, raise, sub_add_cancel]

open Classical in
/-- **The zeros tend to the points of the disc**, away from the basepoint. -/
theorem eventually_exists_near (hs : IsFollowedAt F A u G φ P s N ζ r w)
    (h : HasDiagonals F A D ε U u x y G) (hF : IsThinning F) (hr : r ∈ Ioo (0 : ℝ) 1) {R : ℝ}
    (hR : 0 < R) (hc : closedBall 0 R ⊆ c.target)
    {O : Set (SymmetricProductSpace S g × SymmetricProductSpace S g)} (hO : O ∈ 𝓝 (w, w)) :
    ∀ᶠ m in atTop, ∃ w', (∀ p ∉ c.symm '' closedBall 0 R, N m (ζ m) p = (points w').count p) ∧
      ∀ᶠ i in atTop, (w', stripForm u ((ζ m).re, (ζ m).im + s m i)) ∈ O := by
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := mem_nhds_prod_iff.1 hO
  obtain ⟨V, hV, hVU⟩ := exists_forall_exists_points_eq hU₁
  set z := c.symm 0
  obtain ⟨U, hU0, hUd⟩ := (insert z (points w).toFinset).finite_toSet.t2_separation
  -- discs about the points
  have hdisc (p : S) : ∃ ρ > 0, closedBall (chartAt ℂ p p) ρ ⊆
      (chartAt ℂ p).target ∩ (chartAt ℂ p).symm ⁻¹' (V p ∩ U p) :=
    nhds_basis_closedBall.mem_iff.1 (inter_mem ((chartAt ℂ p).open_target.mem_nhds
      (mem_chart_target ℂ p)) (((chartAt ℂ p).continuousAt_symm
        (mem_chart_target ℂ p)).preimage_mem_nhds (by
          rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
          exact inter_mem (hV p) ((hU0 p).2.mem_nhds (hU0 p).1))))
  choose ρ hρ hρV using hdisc
  let Δ (p : S) : Set S := (chartAt ℂ p).symm '' ball (chartAt ℂ p p) (ρ p)
  have hΔ (p : S) : IsOpen (Δ p) ∧ p ∈ Δ p ∧ Δ p ⊆ V p ∩ U p := by
    have h1 := ball_subset_closedBall.trans (hρV p)
    refine ⟨(chartAt ℂ p).symm.isOpen_image_of_subset_source isOpen_ball fun v hv => (h1 hv).1,
      ⟨_, mem_ball_self (hρ p), (chartAt ℂ p).left_inv (mem_chart_source ℂ p)⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (h1 hv).2
  have hz : IsOpen (c.symm '' ball 0 R) :=
    c.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hc)
  have hz0 : z ∈ c.symm '' ball 0 R := ⟨0, mem_ball_self hR, rfl⟩
  have hUe {p q x : S} (hp : p = z ∨ p ∈ points w) (hq : q = z ∨ q ∈ points w) (hx : x ∈ U p)
      (hx' : x ∈ U q) : p = q := hUd.elim_set (by simpa using hp) (by simpa using hq) x hx hx'
  let K : Set S := ((⋃ p ∈ (points w).toFinset.erase z, Δ p) ∪ U z ∩ c.symm '' ball 0 R)ᶜ
  have h1 := hs.eventually_eq_zero h hF (K := K) ((isOpen_biUnion fun p _ => (hΔ p).1).union
    ((hU0 z).2.inter hz)).isClosed_compl.isCompact (fun p hp => (F 0).mk_mem_source
      (by rintro rfl; exact hp (.inr ⟨(hU0 z).1, hz0⟩)) ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      fun p hp h => h (by
        obtain rfl | hpz := eq_or_ne p z
        · exact .inr ⟨(hU0 _).1, hz0⟩
        · exact .inl (mem_biUnion (Finset.mem_coe.2 (Finset.mem_erase.2
            ⟨hpz, Multiset.mem_toFinset.2 hp⟩)) (hΔ p).2.1))
  have h2 : ∀ᶠ m in atTop, ∀ p ∈ (points w).toFinset.erase z, ∃ Q : Multiset S,
      Q.card = (points w).count p ∧ (∀ q ∈ Q, q ∈ Δ p) ∧ ∀ q ∈ Δ p, N m (ζ m) q = Q.count q := by
    refine (eventually_all_finset _).2 fun p hp => hs.eventually_exists_multiset h hF hr (hρ p)
      (fun v hv => (hρV p hv).1) fun v hv => ⟨fun hv' => ?_, fun hv' => ?_⟩
    all_goals
      obtain ⟨hpz, hp⟩ := Finset.mem_erase.1 hp
      replace hp := Multiset.mem_toFinset.1 hp
      have h2 := (hρV p hv).2.2
    · rw [hv'] at h2
      exact hpz (hUe (.inr hp) (.inl rfl) h2 (hU0 z).1)
    · have h3 := hUe (.inr hv') (.inr hp) (hU0 _).1 h2
      exact ((chartAt ℂ p).right_inv (hρV p hv).1).symm.trans (congrArg _ h3)
  filter_upwards [h1, h2, hs.eventually_mem _ hU₂] with m h1 h2 h3
  choose! Q hQ hQΔ hQN using h2
  obtain ⟨w', hw', hQw⟩ := hVU (fun p => if p = z then .replicate ((points w).count z) z else Q p)
    fun p hp => by
      obtain rfl | hpz := eq_or_ne p z
      · rw [if_pos rfl]
        exact ⟨Multiset.card_replicate _ _, fun q hq =>
          Multiset.eq_of_mem_replicate hq ▸ mem_of_mem_nhds (hV _)⟩
      · rw [if_neg hpz]
        have h4 := Finset.mem_erase.2 ⟨hpz, Multiset.mem_toFinset.2 hp⟩
        exact ⟨hQ p h4, fun q hq => ((hΔ p).2.2 (hQΔ p h4 q hq)).1⟩
  refine ⟨w', fun q hq => ?_, h3.mono fun i h3 => hU ⟨hw', h3⟩⟩
  rw [hQw]
  have hqz : q ≠ z := fun h4 => hq ⟨0, mem_closedBall_self hR.le, h4.symm⟩
  -- the points near other points do not count
  have h4 {p : S} (hp : p ∈ (points w).toFinset) (hqp : p ≠ z → q ∉ Δ p) : Multiset.count q
      (if p = z then .replicate ((points w).count z) z else Q p) = 0 := by
    split_ifs with hpz
    · rw [Multiset.count_replicate, if_neg hqz.symm]
    · exact Multiset.count_eq_zero.2 fun h5 =>
        hqp hpz (hQΔ p (Finset.mem_erase.2 ⟨hpz, hp⟩) q h5)
  rw [Multiset.count_sum']
  by_cases hqΔ : ∃ p ∈ (points w).toFinset.erase z, q ∈ Δ p
  · obtain ⟨p, hp, hqp⟩ := hqΔ
    obtain ⟨hpz, hp'⟩ := Finset.mem_erase.1 hp
    rw [Finset.sum_eq_single p (fun p' hp'' hne => h4 hp'' fun _ h5 => hne (hUe (.inr
      (Multiset.mem_toFinset.1 hp'')) (.inr (Multiset.mem_toFinset.1 hp')) ((hΔ p').2.2 h5).2
        ((hΔ p).2.2 hqp).2)) (absurd hp'), if_neg hpz, hQN p hp q hqp]
  · rw [h1 q fun h5 => h5.elim (fun h5 => hqΔ (by simpa using h5)) fun h5 => hq
      (image_mono ball_subset_closedBall h5.2), Finset.sum_eq_zero fun p hp => h4 hp fun hpz h5 =>
        hqΔ ⟨p, Finset.mem_erase.2 ⟨hpz, hp⟩, h5⟩, Nat.cast_zero]

end IsFollowedAt

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [RiemannSurface S] in
/-- Subsequences tend to the same curve. -/
theorem PathSequence.TendstoAt.comp_of_strictMono {P : PathSequence o} {Φ : ℂ × S → ℝ × M}
    {N : ℂ → S → ℕ∞} {q : ℂ × S} (h : P.TendstoAt Φ N q) {θ : ℕ → ℕ} (hθ : StrictMono θ) :
    (P.comp hθ).TendstoAt Φ N q :=
  .comp (hφ := strictMono_id) h hθ hθ .rfl

/-- The zeros of the paths of `P` tend to the curve `N` on the pages between the depths `δ` and
`1 - δ`. -/
def PathSequence.TendstoOver (P : PathSequence o) {thin : Set (S × ℝ)}
    (F : PlugField o ι a b c thin T L) (δ : ℝ) (N : ℂ → S → ℕ∞) : Prop :=
  ∀ q : ℂ × S, q.2 ≠ c.symm 0 → q.1.re ∈ Ioo δ (1 - δ) → P.TendstoAt F.pageMap N q

variable [CompactSpace S] {δ : ℕ → ℝ}

omit [CompactSpace M] in
/-- **Sequences of counterexamples**: if sequences with a property `B` follow the disc as closely as
we like, at depths in the compact set `J`, then some of them have a limit. -/
theorem HasDiagonals.exists_isFollowedAt (h : HasDiagonals F A D ε U u x y G)
    (hδ : ∀ᶠ n in atTop, 0 < δ n ∧ ∀ q ∈ (F 0).page.source, q.2 ∈ Ioo (1 + δ n) (2 - δ n) →
      (F 0).page q ∉ A n) {J : Set ℝ} (hJ : IsCompact J)
    {B : (ℕ → ℝ) → (ℂ → S → ℕ∞) → ℂ → Prop} (hB : ∀ s N ζ (θ : ℕ → ℕ), B s N ζ → B (s ∘ θ) N ζ)
    (hb : ∀ m, ∃ᶠ n in atTop, ∃ P s N ζ, G m n P ∧ (P.shift s).TendstoOver (F 0) (δ n) N ∧
      ζ.re ∈ Ioo (δ n) (1 - δ n) ∩ J ∧ B s N ζ) :
    ∃ φ P s N ζ, ∃ r ∈ J, ∃ w, IsFollowedAt F A u G φ P s N ζ r w ∧
      ∀ m, (ζ m).re ∈ J ∧ B (s m) (N m) (ζ m) := by
  have : CompactSpace (SymmetricProductSpace S g) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : Nonempty S := ⟨c.symm 0⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact (Fin g → ℂ) (SymmetricProductSpace S g)
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_frequently fun m => (hb m).and_eventually hδ
  choose h2 hδφ using h2
  choose P s N ζ hP hN hζ hBs using h2
  have h3 (m : ℕ) := isCompact_univ.tendsto_subseq
    (x := fun i => stripForm u ((ζ m).re, (ζ m).im + s m i)) fun _ => mem_univ _
  choose w _ θ hθ hθw using h3
  obtain ⟨r, hr, η, hη, hrη⟩ := hJ.tendsto_subseq fun m => (hζ m).2
  obtain ⟨w₀, -, η', hη', hwη⟩ := isCompact_univ.tendsto_subseq (x := w ∘ η) fun _ => mem_univ _
  have h5 (m : ℕ) : (ζ m).re ∈ Ioo (0 : ℝ) 1 :=
    ⟨(hδφ m).1.trans (hζ m).1.1, (hζ m).1.2.trans (by linarith [(hδφ m).1])⟩
  have h6 (m : ℕ) (p : S) (hp : p ≠ c.symm 0) : (F 0).page (p, 2 - (ζ m).re) ∉ A (φ m) := by
    obtain ⟨h7, h8⟩ := h5 m
    obtain ⟨h9, h10⟩ := (hζ m).1
    exact (hδφ m).2 _ ((F 0).mk_mem_source hp ⟨by linarith, by linarith⟩)
      ⟨by dsimp only; linarith, by dsimp only; linarith⟩
  exact ⟨φ ∘ η ∘ η', fun m => (P (η (η' m))).comp (hθ (η (η' m))),
    fun m => s (η (η' m)) ∘ θ (η (η' m)), N ∘ η ∘ η', ζ ∘ η ∘ η', r, hr, w₀,
    { strictMono := hφ.comp (hη.comp hη')
      follows := fun m => h.comp (h.mono (hη.comp hη').le_apply (hP _)) (hθ _)
      re_mem := fun m => h5 _
      tendstoAt := fun m p hp => (hN _ (_, p) hp (hζ _).1).comp_of_strictMono (hθ _)
      notMem := fun m => h6 _
      tendsto_re := hrη.comp hη'.tendsto_atTop
      eventually_mem := fun O hO => (hwη.eventually (eventually_eventually_nhds.2 hO)).mono
        fun m hm => (hθw _).eventually hm }, fun m => ⟨(hζ _).2, hB _ _ _ _ (hBs _)⟩⟩

open Classical in
/-- **Inside of the strip** the zeros on the pages are near the points of the disc at the same
time. -/
theorem HasDiagonals.exists_forall_near [T2Space M] (h : HasDiagonals F A D ε U u x y G)
    (hF : IsThinning F) {ρ : ℝ} (hρ : 0 < ρ) (hc : closedBall 0 ρ ⊆ c.target)
    {O : Set (SymmetricProductSpace S g × SymmetricProductSpace S g)} (hO : ∀ w, O ∈ 𝓝 (w, w))
    (hδ : ∀ᶠ n in atTop, 0 < δ n ∧ ∀ q ∈ (F 0).page.source, q.2 ∈ Ioo (1 + δ n) (2 - δ n) →
      (F 0).page q ∉ A n) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ m, ∀ᶠ n in atTop, ∀ P, G m n P → ∀ (s : ℕ → ℝ) N, (P.shift s).TendstoOver (F 0) (δ n) N →
      ∀ ζ : ℂ, ζ.re ∈ Ioo (δ n) (1 - δ n) → ζ.re ∈ Icc s₀ (1 - s₀) → ∃ w,
        (∀ p ∉ c.symm '' closedBall 0 ρ, N ζ p = (points w).count p) ∧
        ∀ᶠ i in atTop, (w, stripForm u (ζ.re, ζ.im + s i)) ∈ O := by
  obtain ⟨R, hR, O', hO', hRO⟩ :=
    exists_forall_mem_of_count_eq hρ (hc (mem_closedBall_self hρ.le)) hO
  by_contra! h1
  obtain ⟨φ, P, s, N, ζ, r, hr, w, h2, h3⟩ := h.exists_isFollowedAt hδ isCompact_Icc
    (B := fun s N ζ => ∀ i w, (∀ p ∉ c.symm '' closedBall 0 R, N ζ p = (points w).count p) →
      (w, stripForm u (ζ.re, ζ.im + s i)) ∉ O') (fun s N ζ θ h i => h _) fun m => by
        refine (h1 m).mono fun n ⟨P, hP, s, N, hN, ζ, hζ, hζs, hw⟩ => ?_
        -- infinitely many members have no good tuple
        have h3 : ∃ᶠ i in atTop, ∀ w, (∀ p ∉ c.symm '' closedBall 0 R,
            N ζ p = (points w).count p) → (w, stripForm u (ζ.re, ζ.im + s i)) ∉ O' := by
          by_contra h3
          have h4 := not_frequently.1 h3
          push Not at h4
          obtain ⟨w, h5, -⟩ := h4.exists.choose_spec
          refine (hw w fun p hp => h5 p fun h => hp (image_mono
            (closedBall_subset_closedBall hR.2) h)) (h4.mono fun i ⟨w', h6, h7⟩ => not_not.2
              (hRO w w' _ (fun p hp => ?_) h7))
          exact_mod_cast (h5 p hp).symm.trans (h6 p hp)
        obtain ⟨θ, hθ, h4⟩ := extraction_of_frequently_atTop h3
        exact ⟨P.comp hθ, s ∘ θ, N, ζ, h.comp hP hθ, fun q hq hq' =>
          (hN q hq hq').comp_of_strictMono hθ, ⟨hζ, hζs⟩, h4⟩
  obtain ⟨m, w', hm, hm'⟩ := (h2.eventually_exists_near h hF ⟨hs₀.trans_le hr.1,
    hr.2.trans_lt (by linarith)⟩ hR.1 ((closedBall_subset_closedBall hR.2).trans hc)
      (hO' w)).exists
  obtain ⟨i, hi⟩ := hm'.exists
  exact (h3 m).2 i w' hm hi

end SeibergWitten.HeegaardPlug
