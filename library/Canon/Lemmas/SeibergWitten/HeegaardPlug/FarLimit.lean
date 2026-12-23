/-
The limit of a sequence of solutions far up and far down.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EmptyMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LimitPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovedSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.QuietLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceBounds

/-!
# Limits far up and far down

The energy of a sequence of solutions on a manifold with a plug is bounded. So far up and far down
there are times near which it is small, and there the limit does not change along the lines of the
fields. If no zeros are left at one point of each line, there are none on the whole line.

## Main results

* `SeibergWitten.HeegaardPlug.IsPlugSequence.eventually_eq_zero`: the limit in a product chart.
* `SeibergWitten.HeegaardPlug.IsPlugSequence.eventually_page_eq_zero`: the limit over the pages.
* `SeibergWitten.HeegaardPlug.IsPlugSequence.eventually_back_eq_zero`: the limit outside the plug.
-/

open Complex EmbeddedContact Filter Manifold Metric Set Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {D : ℝ} {P : PathSequence o}

/-- What holds for all numbers far up, or far down, holds for all numbers near those. -/
theorem eventually_forall_closedBall {l : Filter ℝ} (hl : l = atTop ∨ l = atBot) {p : ℝ → Prop}
    (h : ∀ᶠ s in l, p s) (R : ℝ) : ∀ᶠ s in l, ∀ t, |t - s| ≤ R → p t := by
  obtain rfl | rfl := hl
  · obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 h
    filter_upwards [eventually_ge_atTop (s₀ + R)] with s hs t ht
    exact hs₀ _ (by linarith [(abs_le.1 ht).1])
  · obtain ⟨s₀, hs₀⟩ := eventually_atBot.1 h
    filter_upwards [eventually_le_atBot (s₀ - R)] with s hs t ht
    exact hs₀ _ (by linarith [(abs_le.1 ht).2])

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [SecondCountableTopology X]

/-- **Far up and far down** the limit is empty along the lines of a product chart, if it is empty at
one point of each line. -/
theorem IsPlugSequence.eventually_eq_zero (h : IsPlugSequence F A D P) {η : X → ℝ}
    {f : OpenPartialHomeomorph (X × ℝ) M} (hf : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f)
    (hfF : f.target ⊆ (F 0).visible)
    (hfp : ∀ q ∈ f.source, ∀ᶠ n in atTop, ∀ᶠ x in 𝓝 q, (P.field n).IsProductAt η f x)
    {N : ℂ → X → ℕ∞}
    (hL : ∀ q : ℂ × X, (q.2, 2 - q.1.re) ∈ f.source → P.TendstoAt (discMap η f) N q)
    {l : Filter ℝ} (hl : l = atTop ∨ l = atBot) {W : Set (X × ℝ)} (hW : IsOpen W)
    (hWf : W ⊆ f.source) (hN : ∀ᶠ s : ℝ in l, ∀ q ∈ W, N (2 - q.2 + s * I) q.1 = 0)
    {C : Set (X × ℝ)} (hC : IsCompact C)
    (hCW : ∀ q ∈ C, ∃ t, (q.1, t) ∈ W ∧ ∀ u ∈ uIcc q.2 t, (q.1, u) ∈ f.source) :
    ∀ᶠ s : ℝ in l, ∀ q ∈ C, N (2 - q.2 + s * I) q.1 = 0 := by
  by_contra H
  have hlc : l.IsCountablyGenerated := by
    obtain rfl | rfl := hl <;> infer_instance
  have hla : Tendsto (fun s : ℝ => |s|) l atTop := by
    obtain rfl | rfl := hl
    exacts [tendsto_abs_atTop_atTop, tendsto_abs_atBot_atTop]
  have := ChartedSpace.locallyCompactSpace ℂ X
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨s, hs, hsN⟩ := exists_seq_forall_of_frequently (not_eventually.1 H)
  push Not at hsN
  choose q hqC hqN using hsN
  obtain ⟨q₀, hq₀, χ, hχ, hqq⟩ := hC.tendsto_subseq hqC
  obtain ⟨t₁, ht₁, hut⟩ := hCW q₀ hq₀
  have hq₀f := hut q₀.2 left_mem_uIcc
  let Φ : ℂ × X → ℝ × M := discMap η f
  let z (s : ℝ) (x : X × ℝ) : ℂ × X := (2 - x.2 + s * I, x.1)
  have hz (s : ℝ) (x : X × ℝ) : ((z s x).2, 2 - (z s x).1.re) = x := by simp [z]
  have hΦz (s : ℝ) (x : X × ℝ) : Φ (z s x) = (s - η x.1, f x) :=
    Prod.ext (by simp [Φ, discMap, z]) (congrArg f (hz s x))
  have hη (q : X × ℝ) (hq : q ∈ f.source) : ContinuousAt η q.1 := by
    obtain ⟨n, hn⟩ := (hfp q hq).exists
    exact hn.self_of_nhds.contMDiffAt.continuousAt
  have hst (q : X × ℝ) (hq : q ∈ f.source) : P.IsSteadyAt D (f q) :=
    h.isSteadyAt (hfF (f.map_source hq))
  have hbox (q : ℂ × X) (hq : (q.2, 2 - q.1.re) ∈ f.source) : P.IsBoxAt Φ q :=
    (hst _ hq).isBoxAt_discMap hf hq (hfp _ hq)
  have hLz (s : ℝ) (x : X × ℝ) (hx : x ∈ f.source) : P.TendstoAt Φ N (z s x) ∧
      P.IsSteadyAt D (Φ (z s x)).2 ∧ map Φ (𝓝 (z s x)) = 𝓝 (Φ (z s x)) := by
    rw [← hz s x] at hx
    exact ⟨hL _ hx, hst _ hx, (hbox _ hx).map_nhds⟩
  -- a compact set over which there are no zeros
  obtain ⟨K, hK, hKW, hKc⟩ := local_compact_nhds (inter_mem (hW.mem_nhds ht₁)
    (((hη _ (hWf ht₁)).comp continuousAt_fst).eventually
      (ball_mem_nhds (η q₀.1) one_pos)))
  let R := |η q₀.1| + 3
  let x₀ : ℝ × M := (-η q₀.1, f q₀)
  obtain ⟨V, hV⟩ := (𝓝 x₀).exists_antitone_basis
  have h1 (j : ℕ) : ∀ᶠ i in atTop, ∀ᶠ n in atTop,
      ∃ x ∈ V j, raise (s (χ i)) x ∈ P.smallSet n := by
    have h2 : Tendsto (fun i => ((-η (q (χ i)).1, f (q (χ i))) : ℝ × M)) atTop (𝓝 x₀) :=
      (((hη _ hq₀f).comp continuousAt_fst).neg.prodMk (f.continuousAt hq₀f)).tendsto.comp hqq
    filter_upwards [h2.eventually (eventually_mem_nhds_iff.2 (hV.mem j)),
      hqq.eventually (f.open_source.mem_nhds hq₀f)] with i hi hi'
    obtain ⟨h3, h4, h5⟩ := hLz (s (χ i)) _ hi'
    have h6 : raise (-s (χ i)) (Φ (z (s (χ i)) (q (χ i)))) = (-η (q (χ i)).1, f (q (χ i))) := by
      rw [hΦz]
      exact Prod.ext (by simp only [raise]; ring) rfl
    have h7 : ContinuousAt (raise (-s (χ i)) : ℝ × M → ℝ × M) (Φ (z (s (χ i)) (q (χ i)))) := by
      unfold raise
      fun_prop
    rw [← h6] at hi
    filter_upwards [h3.eventually_exists_mem h4 h5 (hqN (χ i)) (h7 hi)] with n ⟨x, hx, hxn⟩
    refine ⟨_, hx, ?_⟩
    simpa [raise] using hxn
  have h2 : ∀ᶠ i in atTop, ∀ᶠ n in atTop, ∀ y ∈ closedBall (s (χ i)) R ×ˢ (f '' K),
      y ∉ P.smallSet n := by
    filter_upwards [(hs.comp hχ.tendsto_atTop).eventually (eventually_forall_closedBall hl hN
      (R + (|η q₀.1| + 1)))] with i hi
    refine PathSequence.eventually_forall_notMem ((isCompact_closedBall _ _).prod
      (hKc.image_of_continuousOn (f.continuousOn.mono fun x hx => hWf (hKW hx).1))) ?_
    rintro ⟨τ, _⟩ ⟨hτ, x, hx, rfl⟩
    obtain ⟨h3, h4, h5⟩ := hLz (τ + η x.1) x (hWf (hKW hx).1)
    have h6 : |η x.1| ≤ |η q₀.1| + 1 := by
      have h5 : |η x.1 - η q₀.1| < 1 := (hKW hx).2
      linarith [abs_sub_abs_le_abs_sub (η x.1) (η q₀.1)]
    have h7 := (h3.eq_zero_iff h4 h5).1 (hi _ (by
      rw [Function.comp_apply, add_sub_right_comm]
      exact (abs_add_le _ _).trans (add_le_add hτ h6)) x (hKW hx).1)
    rwa [hΦz, add_sub_cancel_right] at h7
  obtain ⟨φ, hφ, k, hP', hE, hQ⟩ := h.exists_shift_tendsto_energy (s := fun i => s (χ i))
    (hla.comp (hs.comp hχ.tendsto_atTop)) (Q := fun j i n =>
      (∃ x ∈ V j, raise (s (χ i)) x ∈ P.smallSet n) ∧
        ∀ y ∈ closedBall (s (χ i)) R ×ˢ (f '' K), y ∉ P.smallSet n)
    fun j => by filter_upwards [h1 j, h2] with i hi hi' using hi.and hi'
  set P' := (P.comp hφ).shift fun n => s (χ (k n))
  have hst' (x : X × ℝ) (hx : x ∈ f.source) : P'.IsSteadyAt D (f x) :=
    hP'.isSteadyAt ((h.isThinning.visible_eq (φ 0)).symm.subset (hfF (f.map_source hx)))
  have hfp' (x : X × ℝ) (hx : x ∈ f.source) : ∀ᶠ n in atTop, ∀ᶠ y in 𝓝 x,
      (P'.field n).IsProductAt η f y := hφ.tendsto_atTop.eventually (hfp x hx)
  -- the mass is bounded over the compact set, so along the lines
  have hb (x : X × ℝ) (hx : K ∈ 𝓝 x) : P'.IsBoundedAt (f x) := by
    have hxf := hWf (hKW (mem_of_mem_nhds hx)).1
    refine (hst' x hxf).isBoundedAt_of_notMem (s := 0) (prod_mem_nhds (closedBall_mem_nhds 0
      (by positivity : 0 < |η q₀.1| + 3)) (f.map_nhds_eq hxf ▸ image_mem_map hx)) ?_
    filter_upwards [hQ 0] with n hn p hp
    exact hn.2 (raise (s (χ (k n))) p) ⟨by simpa [raise] using hp.1, hp.2⟩
  obtain ⟨U, J₁, hU, hJ₁, hqU, hJJ₁, hUJ⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_uIcc f.open_source (s := {q₀.1}) (t := uIcc q₀.2 t₁) (by
      rintro ⟨_, u⟩ ⟨rfl, hu⟩
      exact hut u hu)
  let J := connectedComponentIn J₁ t₁
  have ht₁J : t₁ ∈ J := mem_connectedComponentIn (hJJ₁ right_mem_uIcc)
  have hJ : IsPreconnected J := isPreconnected_connectedComponentIn
  have hq₀J : q₀.2 ∈ J := isPreconnected_uIcc.subset_connectedComponentIn right_mem_uIcc hJJ₁
    left_mem_uIcc
  have hJf (p : X) (hp : p ∈ U) (u : ℝ) (hu : u ∈ J) : (p, u) ∈ f.source :=
    hUJ ⟨hp, connectedComponentIn_subset _ _ hu⟩
  let Ω : Set (ℂ × X) := {x | (x.2 ∈ U ∧ (x.2, t₁) ∈ interior K) ∧ 2 - x.1.re ∈ J}
  have hΩ : IsOpen Ω := ((hU.preimage continuous_snd).inter (isOpen_interior.preimage
    (by fun_prop))).inter (hJ₁.connectedComponentIn.preimage (by fun_prop))
  have hb' (x : ℂ × X) (hx : x ∈ Ω) : P'.IsBoundedAt (Φ x).2 := by
    refine (hb _ (mem_interior_iff_mem_nhds.1 hx.1.2)).of_chart (D := D) hf fun u hu => ?_
    have h3 := hJf _ hx.1.1 u (hJ.ordConnected.uIcc_subset ht₁J hx.2 hu)
    exact ⟨h3, hst' _ h3, (hfp' _ h3).mono fun n hn => hn.mono fun y hy => hy.mfderiv_apply⟩
  have hsΩ (x : ℂ × X) (hx : x ∈ Ω) : P'.IsSteadyAt D (Φ x).2 := hst' _ (hJf _ hx.1.1 _ hx.2)
  have hbΩ (x : ℂ × X) (hx : x ∈ Ω) : P'.IsBoxAt Φ x :=
    (hsΩ x hx).isBoxAt_discMap hf (hJf _ hx.1.1 _ hx.2) (hfp' _ (hJf _ hx.1.1 _ hx.2))
  obtain ⟨ψ, hψ, N', hN'⟩ := PathSequence.exists_forall_tendstoAt hΩ hbΩ hsΩ hb'
  have hE' (S : ℝ) : Tendsto (fun n => (P'.comp hψ).energy n (-S) S (A (φ (ψ n)))ᶜ) atTop (𝓝 0) :=
    (hE S).comp hψ.tendsto_atTop
  have hΩJ (u : ℝ) (hu : u ∈ J) : z 0 (q₀.1, u) ∈ Ω :=
    ⟨⟨hqU rfl, mem_interior_iff_mem_nhds.2 hK⟩, by simpa [z] using hu⟩
  have h3 (u : ℝ) (hu : u ∈ J) : (P'.comp hψ).TendstoAt Φ N' (z 0 (q₀.1, u)) ∧
      (P'.comp hψ).IsSteadyAt D (Φ (z 0 (q₀.1, u))).2 ∧
        map Φ (𝓝 (z 0 (q₀.1, u))) = 𝓝 (Φ (z 0 (q₀.1, u))) :=
    ⟨hN' _ (hΩJ u hu), (hsΩ _ (hΩJ u hu)).comp hψ, (hbΩ _ (hΩJ u hu)).map_nhds⟩
  -- without energy the limit does not change along the line
  have h4 : N' (z 0 (q₀.1, q₀.2)).1 q₀.1 = N' (z 0 (q₀.1, t₁)).1 q₀.1 := by
    refine hJ.induction₂ (fun u v => N' (z 0 (q₀.1, u)).1 q₀.1 = N' (z 0 (q₀.1, v)).1 q₀.1)
      (fun u hu => ?_) (fun _ _ _ _ _ _ => .trans) (fun _ _ _ _ => .symm) hq₀J ht₁J
    have hx := hΩJ u hu
    obtain ⟨G, hG, hG'⟩ := (hP'.comp hψ).exists_tendsto_energy hE' (x := (Φ (z 0 (q₀.1, u))).2)
      ((h.isThinning.visible_eq (φ (ψ 0))).symm.subset
        (hfF (f.map_source (hJf _ hx.1.1 _ hx.2))))
    have h5 := (h3 u hu).1.eventually_eq_of_energy ((hbΩ _ hx).comp hψ) (fun ζ p t => by
      simp [Φ, discMap, raise]; ring) (h3 u hu).2.1 ((hb' _ hx).comp hψ) hG hG'
    have h6 : ContinuousAt (fun v : ℝ => z 0 (q₀.1, v)) u := by
      simp only [z]
      fun_prop
    exact mem_nhdsWithin_of_mem_nhds ((h6.eventually h5).mono fun v hv => hv.2.symm)
  have h5 : N' (z 0 (q₀.1, t₁)).1 q₀.1 = 0 := by
    refine ((h3 _ ht₁J).1.eq_zero_iff (h3 _ ht₁J).2.1 (h3 _ ht₁J).2.2).2 ?_
    rw [hΦz, zero_sub]
    refine eventually_prod_iff.2 ⟨_, hψ.tendsto_atTop.eventually (hQ 0),
      fun y => |y.1| ≤ R ∧ y.2 ∈ f '' K, ?_, ?_⟩
    · refine (((continuous_fst.abs).tendsto _).eventually (eventually_le_nhds ?_)).and
        (continuous_snd.continuousAt.eventually_mem (f.map_nhds_eq (hWf ht₁) ▸ image_mem_map hK))
      rw [abs_neg]
      linarith
    · exact fun {n} hn {y} hy => hn.2 (raise (s (χ (k (ψ n)))) y)
        ⟨by simpa [raise] using hy.1, hy.2⟩
  obtain ⟨pa, hpa, pb, hpb, h6⟩ := eventually_prod_iff.1
    (((h3 _ hq₀J).1.eq_zero_iff (h3 _ hq₀J).2.1 (h3 _ hq₀J).2.2).1 (h4.trans h5))
  rw [hΦz, zero_sub] at hpb
  obtain ⟨j, hj⟩ := hV.mem_iff.1 hpb
  obtain ⟨n, ⟨⟨x, hx, hxn⟩, -⟩, hn⟩ := ((hψ.tendsto_atTop.eventually (hQ j)).and hpa).exists
  exact h6 hn (hj hx) hxn

variable {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞} {l : Filter ℝ}

/-- **Far up and far down** the limit over the pages is empty away from the crossings, if it has no
points outside the strip there. -/
theorem IsPlugSequence.eventually_page_eq_zero [IsManifold 𝓘(ℂ) ω S] [CompactSpace S]
    (h : IsPlugSequence F A D P) (hL : HasLimit P (F 0) N B E) (hl : l = atTop ∨ l = atBot)
    (hN : ∀ᶠ s in l, ∀ ζ : ℂ, ζ.im = s → ∀ p, (p, 2 - ζ.re) ∈ (F 0).page.source →
      ζ.re < 0 ∨ 1 < ζ.re → N ζ p = 0) {C : Set (S × ℝ)} (hC : IsCompact C)
    (hCs : C ⊆ (F 0).page.source)
    (hab : ∀ q ∈ C, q.1 ∉ Manifold3.circleSet a ∩ Manifold3.circleSet b) :
    ∀ᶠ s : ℝ in l, ∀ q ∈ C, N (2 - q.2 + s * I) q.1 = 0 := by
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  refine h.eventually_eq_zero (F 0).isSmoothChart_page (fun _ hx => .inl (.inl hx))
    (fun q hq => h.eventually_isProductAt_page hq) hL.page hl
    (W := (F 0).page.source ∩ {q | q.2 < 1 ∨ 2 < q.2}) ((F 0).page.open_source.inter
      ((isOpen_lt continuous_snd continuous_const).union
        (isOpen_lt continuous_const continuous_snd))) inter_subset_left
    (hN.mono fun s hs q hq => hs _ (by simp) _ (by simpa using hq.1) ?_) hC fun q hq => ?_
  · have h1 : (2 - q.2 + s * I : ℂ).re = 2 - q.2 := by simp
    rw [h1]
    exact hq.2.symm.imp (fun h => by linarith) fun h => by linarith
  · obtain ⟨h1, h2, h3, h4⟩ := (F 0).page_source.subset (hCs hq)
    rw [(F 0).page_source]
    have h5 : (∀ i, q.1 ∉ range (a i)) ∨ ∀ i, q.1 ∉ range (b i) := by
      by_contra! h5
      exact hab q hq ⟨mem_iUnion.2 h5.1, mem_iUnion.2 h5.2⟩
    obtain h5 | h5 := h5
    · refine ⟨7 / 8, ⟨⟨h1, by norm_num, fun _ => h5, fun h6 => by norm_num at h6⟩,
        .inl (by norm_num)⟩, fun u hu => ⟨h1, ordConnected_Ioo.uIcc_subset h2 (by norm_num) hu,
          fun _ => h5, fun h6 => h4 (h6.trans ?_)⟩⟩
      exact (le_sup_iff.1 hu.2).resolve_right (by linarith)
    · refine ⟨17 / 8, ⟨⟨h1, by norm_num, fun h6 => by norm_num at h6, fun _ => h5⟩,
        .inr (by norm_num)⟩, fun u hu => ⟨h1, ordConnected_Ioo.uIcc_subset h2 (by norm_num) hu,
          fun h6 => h3 (le_trans ?_ h6), fun _ => h5⟩⟩
      exact (inf_le_iff.1 hu.1).resolve_right (by linarith)

/-- **Far up and far down** the limit outside the plug is empty, if it has no points on the pages
that meet the whole plane. -/
theorem IsPlugSequence.eventually_back_eq_zero (h : IsPlugSequence F A D P) (hT : 2 < T)
    (hL : HasLimit P (F 0) N B E) (hl : l = atTop ∨ l = atBot)
    (hB : ∀ᶠ s in l, ∀ ζ : ℂ, ζ.im = s → 2 - ζ.re ∈ Ioo (5 / 2) (T + 1 / 2) → ∀ w, B ζ w = 0)
    {C : Set (ℂ × ℝ)} (hC : IsCompact C) (hCs : C ⊆ (F 0).back.source) :
    ∀ᶠ s : ℝ in l, ∀ q ∈ C, B (2 - q.2 + s * I) q.1 = 0 := by
  refine h.eventually_eq_zero (F 0).isSmoothChart_back (fun _ hx => .inl (.inr hx))
    (fun q hq => h.eventually_isProductAt_back hq) hL.back hl
    (W := univ ×ˢ Ioo (5 / 2) (T + 1 / 2)) (isOpen_univ.prod isOpen_Ioo) ?_
    (hB.mono fun s hs q hq => hs _ (by simp) (by simpa using hq.2) _) hC fun q hq => ?_
  · rw [(F 0).back_source]
    exact fun q hq => ⟨Ioo_subset_Ioo_left (by norm_num) hq.2, fun h => absurd hq.2.1 h.not_gt⟩
  · obtain ⟨h1, h2⟩ := (F 0).back_source.subset (hCs hq)
    rw [(F 0).back_source]
    have h3 : (T + 3) / 2 ∈ Ioo (5 / 2) (T + 1 / 2) := by constructor <;> linarith
    refine ⟨(T + 3) / 2, ⟨mem_univ _, h3⟩, fun u hu => ⟨ordConnected_Ioo.uIcc_subset h1
      (Ioo_subset_Ioo_left (by norm_num) h3) hu, fun h4 => h2 (le_trans ?_ h4)⟩⟩
    exact (inf_le_iff.1 hu.1).resolve_right (by linarith [h3.1])

end SeibergWitten.HeegaardPlug
