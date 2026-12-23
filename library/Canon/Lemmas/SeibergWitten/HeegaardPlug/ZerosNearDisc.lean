/-
Solutions for fields of a Heegaard plug have their zeros near a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaysNear

/-!
# Zeros near a disc

For each field in a sequence of plugs with thinner and thinner handles, let sequences of solutions
be near a holomorphic disc, such that members of them form sequences that are near this disc. Then
the zeros are near the disc at all times, if the handles are thin. There are no other zeros on the
pages, and at early and late times the solutions are near the ends of the disc.

## Main results

* `SeibergWitten.HeegaardPlug.IsPlugDiagram.exists_forall_staysNear`: the zeros.
* `SeibergWitten.HeegaardPlug.HasDiagonals.exists_forall_isNearLabel`: the ends.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Metric Set
open SymmetricProductSpace Topology Uniformity
open Complex.HadamardThreeLines (verticalStrip)
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Near a point of a tuple there are points of nearby tuples. -/
theorem eventually_exists_points_mem {S : Type*} [TopologicalSpace S] {g : ℕ}
    {w : SymmetricProductSpace S g} {p : S} (hp : p ∈ points w) {U : Set S} (hU : U ∈ 𝓝 p) :
    ∀ᶠ w' in 𝓝 w, ∃ q ∈ points w', q ∈ U := by
  obtain ⟨f, rfl⟩ := mk_surjective w
  obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
  have h1 := isOpenQuotientMap_mk.isOpenMap.image_mem_nhds
    ((continuous_apply i).continuousAt.preimage_mem_nhds hU)
  filter_upwards [h1]
  rintro _ ⟨f', hf', rfl⟩
  exact ⟨f' i, mem_points_mk.2 ⟨i, rfl⟩, hf'⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] [RiemannSurface S] {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {U : Set ℝ}

/-- **Limits of zeros**: if zeros of the spinors tend to a point on the pages over the strip, then
this is a point of the limit, and there are no others. -/
theorem IsPlugSequence.exists_mem_points {P : PathSequence o} {D : ℝ} (hP : IsPlugSequence F A D P)
    {v : ℝ × ℝ → SymmetricProductSpace S g} {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞}
    (h : HasTupleLimit P (F 0) U v N B E) (hU : U ⊆ Ioo (5 / 2) (T + 1 / 2)) {σ : ℝ} {x : M}
    (hx : x ∈ (F 0).page.target ∪ (F 0).back '' {q | q.2 ∈ U})
    (hxP : ∃ᶠ z in atTop ×ˢ 𝓝 (σ, x), z.2 ∈ P.smallSet z.1) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t, ∃ p ∈ points (v (s, t)),
      p ≠ c.symm 0 ∧ (F 0).page (p, 2 - s) = x := by
  classical
  obtain hx | ⟨⟨w, t⟩, ht, rfl⟩ := hx
  · obtain ⟨⟨p, t⟩, hq, rfl⟩ : ∃ q ∈ (F 0).page.source, (F 0).page q = x :=
      ⟨_, (F 0).page.map_target hx, (F 0).page.right_inv hx⟩
    set ζ : ℂ := 2 - t + (σ + (F 0).height p : ℝ) * I
    have h1 : (F 0).pageMap (ζ, p) = (σ, (F 0).page (p, t)) := by
      simp [PlugField.pageMap, discMap, ζ]
    have h2 : 2 - ζ.re = t := by simp [ζ]
    have h3 := hP.isBoxAt_pageMap (q := (ζ, p)) (h2.symm ▸ hq)
    have h4 := (h.page (ζ, p) (h2.symm ▸ hq)).eq_zero_iff (hP.isSteadyAt (by
      rw [h1]; exact .inl (.inl hx))) h3.map_nhds
    rw [h1] at h4
    have h5 : N ζ p ≠ 0 := fun h5 => hxP (h4.1 h5)
    have h6 : ζ ∈ verticalStrip 0 1 := by_contra fun h6 => h5 (h.eq_zero ζ h6 p (h2.symm ▸ hq))
    have h7 : p ≠ c.symm 0 := by
      rw [(F 0).page_source] at hq
      exact hq.1
    rw [h.eq_count ζ h6 p h7, Nat.cast_ne_zero, Multiset.count_ne_zero] at h5
    exact ⟨ζ.re, h6, ζ.im, p, h5, h7, by rw [h2]⟩
  · replace ht : t ∈ U := ht
    set ζ : ℂ := 2 - t + (σ + (F 0).backHeight w : ℝ) * I
    have h1 : (F 0).backMap (ζ, w) = (σ, (F 0).back (w, t)) := by
      simp [PlugField.backMap, discMap, ζ]
    have h2 : 2 - ζ.re = t := by simp [ζ]
    have hq : (w, t) ∈ (F 0).back.source := by
      rw [(F 0).back_source]
      exact ⟨⟨by linarith [(hU ht).1], (hU ht).2⟩, fun h => absurd h (hU ht).1.not_ge⟩
    have h3 := hP.isBoxAt_backMap (q := (ζ, w)) (h2.symm ▸ hq)
    have h4 := (h.back (ζ, w) (h2.symm ▸ hq)).eq_zero_iff (hP.isSteadyAt (by
      rw [h1]; exact .inl (.inr ((F 0).back.map_source hq)))) h3.map_nhds
    rw [h1] at h4
    exact absurd (h4.1 (h.back_eq_zero ζ (h2.symm ▸ ht) w)) hxP

variable {D ε : ℝ} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
  {x y : SymmetricProductSpace S g × ℕ} {G : ℕ → ℕ → PathSequence o → Prop}

/-- **There are no other zeros**: over a compact set off the disc the spinors do not vanish at any
time. -/
theorem HasDiagonals.exists_forall_notMem (h : HasDiagonals F A D ε U u x y G) (hF : IsThinning F)
    (hU : U ⊆ Ioo (5 / 2) (T + 1 / 2)) {Z : Set M} (hZ : IsCompact Z)
    (hZv : Z ⊆ (F 0).page.target ∪ (F 0).back '' {q | q.2 ∈ U})
    (hZu : Disjoint Z (closure {x | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t, ∃ p ∈ points (stripForm u (s, t)),
      p ≠ c.symm 0 ∧ (F 0).page (p, 2 - s) = x})) :
    ∃ m, ∀ᶠ n in atTop, ∀ P, G m n P → ∀ᶠ i in atTop, ∀ t, ∀ x ∈ Z, (t, x) ∉ P.smallSet i := by
  by_contra! h1
  obtain ⟨φ, hφ, h1⟩ := extraction_forall_of_frequently h1
  choose P hP hB using h1
  obtain ⟨ψ, k, Q, hψ, hQ, h0, hQp, -, hQl⟩ := h.exists_isNearDisc φ P _ hφ hP hB
  choose t z hz htz using fun m => (hQ m).1
  obtain ⟨χ, hχ, β, σ, v, N, B, E', hσ, hL, hv⟩ := hQl t
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨z₀, hz₀, ξ, hξ, hzξ⟩ := hZ.tendsto_subseq fun m => hz (χ m)
  have h1 : Tendsto (fun n => (ξ n, (t (χ (ξ n)) - β (ξ n), z (χ (ξ n))))) atTop
      (atTop ×ˢ 𝓝 (σ, z₀)) :=
    hξ.tendsto_atTop.prodMk ((hσ.comp hξ.tendsto_atTop).prodMk_nhds hzξ)
  have h2 : ∃ᶠ z in atTop ×ˢ 𝓝 (σ, z₀), z.2 ∈ ((Q.comp hχ).shift β).smallSet z.1 :=
    h1.frequently (.of_forall fun n => by
      change (t (χ (ξ n)) - β (ξ n) + β (ξ n), z (χ (ξ n))) ∈ Q.smallSet (χ (ξ n))
      rw [sub_add_cancel, (hQ _).2.1]
      exact htz _)
  obtain ⟨s, hs, t', p, hp, hp0, hx⟩ := ((hQp.comp hχ).shift (fun m => h0 _) β).exists_mem_points
    ((hF.hasTupleLimit_iff _).2 hL) hU (by
      rw [hF.page_eq, hF.back_eq]
      exact hZv hz₀) h2
  refine disjoint_left.1 hZu hz₀ (mem_closure_iff_nhds.2 fun W hW => ?_)
  rw [hF.page_eq] at hx
  obtain ⟨t'', p', hp', h2⟩ : ∃ t'', ∃ p' ∈ points (stripForm u (s, t'')), p' ≠ c.symm 0 ∧
      (F 0).page (p', 2 - s) ∈ W := by
    have h2 : (p, 2 - s) ∈ (F 0).page.source :=
      (F 0).mk_mem_source hp0 ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h3 : {p' | p' ≠ c.symm 0 ∧ (F 0).page (p', 2 - s) ∈ W} ∈ 𝓝 p :=
      inter_mem (isOpen_ne.mem_nhds hp0) (((F 0).page.continuousAt h2).comp
        (f := fun p => (p, 2 - s)) (by fun_prop) (by rw [Function.comp_apply, hx]; exact hW))
    have h4 := (hv (s, t') ⟨Ioo_subset_Icc_self hs, trivial⟩).eventually
      (eventually_exists_points_mem hp h3)
    obtain ⟨n, hn⟩ := h4.curry.exists
    obtain ⟨p', hp', h5⟩ := hn.self_of_nhdsWithin ⟨Ioo_subset_Icc_self hs, trivial⟩
    exact ⟨_, p', hp', h5⟩
  exact ⟨_, h2.2, s, hs, t'', p', hp', h2.1, rfl⟩

variable [CompactSpace S] [ConnectedSpace S]

/-- **The zeros stay near a disc**, if sequences follow this disc. The distance `s₁` from the edges
of the pages depends only on the disc. -/
theorem IsPlugDiagram.exists_forall_staysNear (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x.1 y.1 u) {ρ : ℝ}
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) {O : Set (SymmetricProductSpace S g × SymmetricProductSpace S g)}
    (hO : ∀ w, O ∈ 𝓝 (w, w)) {W : Fin g ⊕ Fin g → Set S}
    (hW : ∀ j, IsOpen (W j) ∧ range (Sum.elim a b j) ⊆ W j) : ∃ s₁ > 0, ∀ s₀ ∈ Ioo 0 s₁,
      ∀ {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
        {D ε : ℝ} {U : Set ℝ} {G : ℕ → ℕ → PathSequence o → Prop},
        HasDiagonals F A D ε U u x y G → IsThinning F → U ⊆ Ioo (5 / 2) (T + 1 / 2) →
      ∀ {δ : ℕ → ℝ}, (∀ᶠ n in atTop, 0 < δ n ∧ ∀ q ∈ (F 0).page.source,
        q.2 ∈ Ioo (1 + δ n) (2 - δ n) → (F 0).page q ∉ A n) → ∀ {Z : Set M}, IsCompact Z →
      Z ⊆ (F 0).page.target ∪ (F 0).back '' {q | q.2 ∈ U} →
      Disjoint Z (closure {x | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t, ∃ p ∈ points (stripForm u (s, t)),
        p ≠ c.symm 0 ∧ (F 0).page (p, 2 - s) = x}) →
        ∃ m, ∀ᶠ n in atTop, ∀ P, G m n P → P.StaysNear (F n) u (δ n) ρ s₀ O W Z := by
  have hc2 := hD.closedBall_subset
  have hc1 := (closedBall_subset_closedBall one_le_two).trans hc2
  have hc : IsClosed (c.symm '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn (c.continuousOn_symm.mono hc1)).isClosed
  have hd {γ : Fin g → Circle → S} (h : ∀ j, Disjoint (range (γ j)) (c.symm '' closedBall 0 2))
      (j : Fin g) : Disjoint (range (γ j)) (c.symm '' closedBall 0 1) :=
    (h j).mono_right (image_mono (closedBall_subset_closedBall one_le_two))
  obtain ⟨hx, hy⟩ := mem_inter_of_isWhitneyDisk hu
  -- the two edges
  obtain ⟨V₀, C₀, hV₀, hVc₀, hVC₀, h₀⟩ := exists_edge hD.isCurveFamily_upper
    (hd hD.disjoint_upper) hc (W := fun j => W (.inr j)) (fun j => hW (.inr j)) hu hx.2 hy.2
      (left_mem_Icc.2 zero_le_one) (StripDisc.stripForm_mem_of_zero hu)
  obtain ⟨V₁, C₁, hV₁, hVc₁, hVC₁, h₁⟩ := exists_edge hD.isCurveFamily_lower
    (hd hD.disjoint_lower) hc (W := fun j => W (.inl j)) (fun j => hW (.inl j)) hu hx.1 hy.1
      (right_mem_Icc.2 zero_le_one) (StripDisc.stripForm_mem_of_one hu)
  obtain ⟨s₂, hs₂, h₀⟩ := nhdsWithin_basis_ball.eventually_iff.1 h₀
  obtain ⟨s₃, hs₃, h₁⟩ := nhdsWithin_basis_ball.eventually_iff.1 h₁
  obtain ⟨s₁, hs₁, h2, h3, h4⟩ : ∃ s₁ > 0, s₁ < s₂ ∧ s₁ < s₃ ∧ s₁ < 1 / 2 := by
    obtain ⟨s₁, h2, h3⟩ := exists_between (lt_min (lt_min hs₂ hs₃) (one_half_pos (α := ℝ)))
    simp only [lt_min_iff] at h3
    exact ⟨s₁, h2, h3.1.1, h3.1.2, h3.2⟩
  refine ⟨s₁, hs₁, fun s₀ ⟨hs₀, hs₀'⟩ thin F A D ε U G h hF hU δ hδ Z hZ hZv hZu => ?_⟩
  have hρc := (closedBall_subset_closedBall hρ.2).trans hc1
  have hρd := image_mono (f := c.symm) (closedBall_subset_closedBall (x := (0 : ℂ)) hρ.2)
  have hpage {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {p : S} (hp : p ≠ c.symm 0)
      (ha : 1 ≤ r → p ∉ Manifold3.circleSet a) (hb : r ≤ 0 → p ∉ Manifold3.circleSet b) :
      (p, 2 - r) ∈ (F 0).page.source := by
    have h5 := (F 0).mem_page_source (q := p) (ζ := r)
    rw [ofReal_re] at h5
    exact h5.2 ⟨hp, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ha, hb⟩
  obtain ⟨m₀, hm₀⟩ := h.exists_forall_notMem hF hU hZ hZv hZu
  obtain ⟨m₁, hm₁⟩ := h.exists_forall_near hF hρ.1 hρc hO hδ hs₀
  obtain ⟨m₂, hm₂⟩ := h.exists_forall_edge hF hρ.1 hρc hδ (fun j => (hVC₀ j).1) hV₀
    (hVc₀.mono_right hρd) (fun j => (hVC₀ j).2.2.1) (fun j => (hVC₀ j).2.2.2.1) (α := 0) (β := s₁)
    (fun r hr => h₀ ⟨by rw [mem_ball_zero_iff, Real.norm_of_nonneg hr.1]; linarith [hr.2],
      hr.1, by linarith [hr.2]⟩) (fun r hr p hp hp0 => hpage ⟨hr.1, by linarith [hr.2]⟩ hp0
        (fun h => by linarith [hr.2]) fun _ h => hp (iUnion_mono (fun j => (hVC₀ j).2.2.2.2) h))
    (r₁ := s₀) ⟨hs₀, hs₀'⟩ ⟨hs₀, by linarith⟩
  obtain ⟨m₃, hm₃⟩ := h.exists_forall_edge hF hρ.1 hρc hδ (fun j => (hVC₁ j).1) hV₁
    (hVc₁.mono_right hρd) (fun j => (hVC₁ j).2.2.1) (fun j => (hVC₁ j).2.2.2.1) (α := 1 - s₁)
    (β := 1) (fun r hr => h₁ ⟨by
      rw [mem_ball, dist_comm, Real.dist_eq, abs_of_nonneg (by linarith [hr.2])]
      linarith [hr.1], by linarith [hr.1], hr.2⟩)
    (fun r hr p hp hp0 => hpage ⟨by linarith [hr.1], hr.2⟩ hp0
      (fun _ h => hp (iUnion_mono (fun j => (hVC₁ j).2.2.2.2) h)) fun h => by linarith [hr.1])
    (r₁ := 1 - s₀) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  refine ⟨max (max m₀ m₁) (max m₂ m₃), ?_⟩
  filter_upwards [hm₀, hm₁, hm₂, hm₃, hδ] with n h5 h6 h7 h8 ⟨hδn, _⟩ P hP
  refine ⟨h5 P (h.mono (by simp) hP), fun φ hφ s N hN ζ hζ => ?_⟩
  replace hN : ((P.comp hφ).shift s).TendstoOver (F 0) (δ n) N := fun q h1 h2 =>
    hF.pageMap_eq n ▸ hN q h1 h2
  have hζδ := hζ.1.trans hζ.2
  obtain h9 | h9 := lt_or_ge ζ.re s₀
  · obtain ⟨w, hw, hwN⟩ := h7 _ (h.comp (h.mono (by simp) hP) hφ) s N hN
      ⟨hζ.1.trans h9, by linarith⟩ ζ hζ ⟨hδn.trans hζ.1, h9.trans hs₀'⟩
    exact ⟨w, hwN, fun h => absurd h.1 h9.not_ge, fun _ => image_mono (pi_mono fun j _ =>
      (hVC₀ j).2.1) hw, fun h => by linarith⟩
  obtain h10 | h10 := lt_or_ge (1 - s₀) ζ.re
  · obtain ⟨w, hw, hwN⟩ := h8 _ (h.comp (h.mono (by simp) hP) hφ) s N hN
      ⟨by linarith, by linarith [hζ.2]⟩ ζ hζ ⟨by linarith, by linarith [hζ.2]⟩
    exact ⟨w, hwN, fun h => absurd h.2 h10.not_ge, fun h => by linarith, fun _ => image_mono
      (pi_mono fun j _ => (hVC₁ j).2.1) hw⟩
  · obtain ⟨w, hw, hwO⟩ := h6 _ (h.comp (h.mono (by simp) hP) hφ) s N hN ζ hζ ⟨h9, h10⟩
    exact ⟨w, hw, fun _ => hwO, fun h => absurd h h9.not_gt, fun h => absurd h h10.not_gt⟩

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [RiemannSurface S]
  [CompactSpace S] [ConnectedSpace S] in
/-- Members of sequences with the same zeros are near the same generators. -/
theorem IsNearLabel.congr {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {ε s : ℝ}
    {x : SymmetricProductSpace S g} {k n m : ℕ} {P Q : PathSequence o}
    (h : IsNearLabel P F ε x k n s) (hs : Q.smallSet m = P.smallSet n) (hf : Q.form m = P.form n) :
    IsNearLabel Q F ε x k m s :=
  ⟨hs ▸ h.notMem, hf ▸ h.integral_page, hf ▸ h.integral_short⟩

omit [T2Space M] [CompactSpace M] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] in
/-- **At early and late times** sequences that follow a disc are near its ends. -/
theorem HasDiagonals.exists_forall_isNearLabel (h : HasDiagonals F A D ε U u x y G) :
    ∃ (m : ℕ) (R : ℝ), ∀ᶠ n in atTop, ∀ P, G m n P → ∀ᶠ i in atTop, ∀ t,
      (t < -R → IsNearLabel P (F 0) ε x.1 x.2 i t) ∧
        (R < t → IsNearLabel P (F 0) ε y.1 y.2 i t) := by
  by_contra! h1
  obtain ⟨φ, hφ, h1⟩ := extraction_forall_of_frequently fun m => h1 m m
  choose P hP hB using h1
  obtain ⟨ψ, k, Q, hψ, hQ, -, -, ⟨R, hR⟩, -⟩ := h.exists_isNearDisc φ P _ hφ hP hB
  obtain ⟨n, hn, hnR⟩ := (hR.and ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    hψ.tendsto_atTop |>.eventually_ge_atTop R)).exists
  obtain ⟨⟨t, ht⟩, hs, hf⟩ := hQ n
  obtain ⟨h2, h3⟩ := hn t
  simp only [Function.comp_apply] at hnR
  obtain ⟨h4, h5⟩ := ht fun h4 => (h2 (by linarith)).congr hs.symm hf.symm
  exact h5 ((h3 (by linarith)).congr hs.symm hf.symm)

end SeibergWitten.HeegaardPlug
