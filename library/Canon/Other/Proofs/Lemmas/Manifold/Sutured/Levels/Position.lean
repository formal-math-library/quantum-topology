import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Nudge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.PositionRounds
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.RadialIn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.DiscSuture

/-!
# A piece put in position at the levels of a window

Where the sheet is radial in the window, the arcs that join the circles parallel to filled sutures
to these are straight against the middle levels. So the sutures, and after a nudge of the levels
the other circles of the rim, are moved off their bigons with the levels by a diffeomorphism that
fixes the knot and is the identity near the arcs: it keeps the sheet radial.

## Main results

* `Canon.Sutured.IsRadialIn.disjoint_edge`
* `Canon.Sutured.HasLevels.exists_position`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

open ThinPosition

variable {K : Knot} {W : Window K} {Q : Piece SphereThree} {φ : SphereThree → ℂ}

/-- The points of an open part of the normal disc whose lines lie in an open set, as do the parts
in the piece of their rays, form an open set. -/
private theorem isOpen_fixed_rays {V : Set ℂ} (hV : IsOpen V) {O : Set SphereThree}
    (hO : IsOpen O) (W : Window K) (Q : Piece SphereThree) :
    IsOpen {w ∈ V | ∀ q ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1,
      W.tube (q.1, w) ∈ O ∧ W.tube (q.1, q.2 • w) ∈ Q.sideᶜ ∪ O} := by
  have hc := W.contMDiff_tube.continuous
  refine hV.inter (isOpen_iff_eventually.2 fun w hw =>
    ((isCompact_univ.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q hq => ?_))
  refine Filter.Eventually.and ?_ ?_
  · exact (hc.comp (continuous_snd.fst.prodMk continuous_fst)).continuousAt.preimage_mem_nhds
      (hO.mem_nhds (hw q hq).1)
  · exact (hc.comp (continuous_snd.fst.prodMk
      (continuous_snd.snd.smul continuous_fst))).continuousAt.preimage_mem_nhds
      ((Q.isCompact_side.isClosed.isOpen_compl.union hO).mem_nhds (hw q hq).2)

/-- The edge of a piece with a sheet radial in a window misses the knot. -/
theorem IsRadialIn.disjoint_edge (hr : IsRadialIn W Q φ) (hf : Q.filled.Nonempty) :
    Disjoint Q.edge K.1.sphereImage := by
  obtain ⟨points, V, H, S, F, -, hVt, hpV, hfilled, -, -, hray, -⟩ := hr
  obtain ⟨x, hx⟩ := hf
  rw [hfilled] at hx
  obtain ⟨⟨θp, p⟩, ⟨_, hp⟩, _⟩ := hx
  refine disjoint_right.2 fun y hy hyE => ?_
  rw [← W.seifert.1.range_core] at hy
  obtain ⟨θ, rfl⟩ := hy
  rcases hray θ p (hpV hp) 0 (by norm_num) with h | ⟨h, -⟩
  · rw [zero_smul] at h
    exact h (show Q.height _ = 0 from hyE).ge
  · exact (W.norm_tips _ (hVt h)).1 (zero_smul ℝ p)

/-- A chain of levels of a piece is one of a piece with the same height, given transversality and
the indices. -/
private theorem isLevelChain_comap {n : ℕ} {t : ℕ → ℝ} (h : IsLevelChain W Q n t)
    {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} (he : ∀ x, Q.height (e x) = Q.height x)
    (hl : ∀ i ≤ n, (Q.comap e).IsRegularLevel levelHeight (t i) ∧
      (∀ x, (Q.comap e).height x = 0 → (Q.comap e).sign x = 0 → levelHeight x = t i →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => ((Q.comap e).height y, (Q.comap e).sign y, levelHeight y)) x)) ∧
      (Q.comap e).levelIndex levelHeight (t i) = Q.levelIndex levelHeight (t i)) :
    IsLevelChain W (Q.comap e) n t where
  bottom_lt := h.bottom_lt
  lt_top := h.lt_top
  lt_succ := h.lt_succ
  regular i hi := (hl i hi).1
  sutures_transverse i hi := (hl i hi).2.1
  index_le i hi := (hl i hi).2.2 ▸ h.index_le i hi
  slab i hi := by
    rw [Piece.comap_height, show Q.height ∘ e = Q.height from funext he]; exact h.slab i hi
  slab_low := by
    rw [Piece.comap_height, show Q.height ∘ e = Q.height from funext he]; exact h.slab_low
  slab_high := by
    rw [Piece.comap_height, show Q.height ∘ e = Q.height from funext he]; exact h.slab_high

/-- The lines over finitely many arcs of a radial product that join all circles parallel to filled
sutures to these form a set straight against middle levels and clear of the other sutures and rim
circles, and a diffeomorphism that keeps the height and is the identity near it keeps the sheet
radial. -/
private theorem exists_straight (hr : IsRadialIn W Q φ) (hφ : Q.IsSheet φ) :
    ∃ (F₀ : Set SphereThree), IsClosed F₀ ∧ F₀ ⊆ Q.edge ∧ Q.filled ⊆ F₀ ∧
      Disjoint (Q.sutures \ Q.filled) F₀ ∧
      Disjoint (Q.rim φ \ {x | Q.IsParallelToFilled φ x}) F₀ ∧
      (∀ x, Q.IsParallelToFilled φ x → x ∈ F₀) ∧
      (∀ L : Set ℝ, L ⊆ Icc W.bottom W.top → ∀ x ∈ F₀, ∃ K₀ ⊆ F₀, IsPreconnected K₀ ∧ x ∈ K₀ ∧
        (K₀ ∩ Q.filled).Nonempty ∧
        (K₀ ⊆ Q.edge ∩ levelHeight ⁻¹' L ∨ Disjoint K₀ (Q.edge ∩ levelHeight ⁻¹' L))) ∧
      ∀ (Ψ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree), (∀ x, Q.height (Ψ x) = Q.height x) →
        (∀ x ∈ F₀, Ψ =ᶠ[𝓝 x] id) → IsRadialIn W (Q.comap Ψ) (φ ∘ Ψ) := by
  obtain ⟨points, V, H, S, F, hV, hVt, hpV, hfilled, hprod, hHF, hray, he, hpar⟩ := hr
  have hinj := W.seifert.1.isOpenEmbedding.injective
  have htc := W.contMDiff_tube.continuous
  obtain ⟨hrimC, -, -⟩ := Piece.isCurve_rim hφ
  choose! θ₀ g hgc hgi hgy hg1 hgV using hpar
  have hg : ∀ y, Q.IsParallelToFilled φ y → ∀ u ∈ Icc (0 : ℝ) 1, g y u ∈ V ∧
      H (g y u) = 0 ∧ (u < 1 → S (g y u) ≠ 0) := fun y hy u hu => by
    rcases hu.2.lt_or_eq with h | rfl
    · exact ⟨(hgV y hy u ⟨hu.1, h⟩).1, (hgV y hy u ⟨hu.1, h⟩).2.1,
        fun _ => (hgV y hy u ⟨hu.1, h⟩).2.2⟩
    · refine ⟨hpV (hg1 y hy), ?_, fun h => absurd h (lt_irrefl 1)⟩
      rw [← (hprod 1 _ (hpV (hg1 y hy))).1]
      exact (Q.filled_subset (hfilled ▸ mem_image_of_mem W.tube ⟨mem_univ _, hg1 y hy⟩)).1
  -- the rim circle through a line is the line
  have hline : ∀ w ∈ V, H w = 0 → F w = 1 → ∀ θ, connectedComponentIn (Q.rim φ) (W.tube (θ, w)) =
      W.tube '' (univ ×ˢ {w}) := fun w hw hH hF θ => by
    have hsub : ∀ θ', W.tube (θ', w) ∈ Q.rim φ := fun θ' =>
      ⟨(hprod θ' w hw).1.trans hH, (hprod θ' w hw).2.2.trans hF⟩
    have hcl : IsCompact (Q.rim φ) :=
      Q.isCompact_edge.of_isClosed_subset hrimC.isClosed hrimC.subset_edge
    obtain ⟨γ, hγi, hγr⟩ := exists_circle_range_eq hcl hrimC.hasArcs (hsub θ)
    have hmem : ∀ θ' : Circle, W.tube (θ', w) ∈ range γ := fun θ' => by
      rw [hγr]
      exact ((isPreconnected_univ.prod isPreconnected_singleton).image _
        htc.continuousOn).subset_connectedComponentIn ⟨(θ, w), ⟨trivial, rfl⟩, rfl⟩
        (image_subset_iff.2 fun q hq => by
          obtain ⟨-, rfl : q.2 = w⟩ := hq
          exact hsub q.1) ⟨(θ', w), ⟨trivial, rfl⟩, rfl⟩
    let e := γ.continuous.isClosedEmbedding hγi |>.isEmbedding.toHomeomorph
    let i : Circle → Circle := fun θ' => e.symm ⟨_, hmem θ'⟩
    have hi : Surjective i := surjective_of_injective_circle
      (e.symm.continuous.comp ((htc.comp (continuous_id.prodMk continuous_const)).subtype_mk _))
      fun a b h => congrArg Prod.fst (hinj (congrArg Subtype.val (e.symm.injective h)))
    rw [← hγr]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      obtain ⟨θ', hθ'⟩ := hi u
      refine ⟨(θ', w), ⟨trivial, rfl⟩, ?_⟩
      have := congrArg (fun v => (e v : SphereThree)) hθ'
      simpa [i, e] using this
    · rintro _ ⟨⟨θ', w'⟩, ⟨-, rfl : w' = w⟩, rfl⟩
      exact hmem θ'
  -- finitely many arcs reach all parallel circles
  set Pset := {x | Q.IsParallelToFilled φ x}
  have hPc : IsCompact Pset := by
    obtain ⟨hc, -⟩ := hrimC.of_components (A' := Pset) (fun x hx => hx.1) fun x hx y hy => by
      obtain ⟨-, c, h1, h2, h3, h4, h5⟩ := hx
      exact ⟨connectedComponentIn_subset _ _ hy, c, h1, h2, h3,
        h4.trans (connectedComponentIn_eq hy), h5⟩
    exact Q.isCompact_edge.of_isClosed_subset hc.isClosed hc.subset_edge
  have hline0 : ∀ y ∈ Pset, connectedComponentIn (Q.rim φ) y =
      W.tube '' (univ ×ˢ {g y 0}) := fun y hy => by
    obtain ⟨h1, h2, -⟩ := hg y hy 0 ⟨le_rfl, zero_le_one⟩
    have hF : F (g y 0) = 1 := by rw [← (hprod (θ₀ y) _ h1).2.2, ← hgy y hy]; exact hy.1.2
    conv_lhs => rw [hgy y hy]
    exact hline _ h1 h2 hF _
  choose! O hO hyO hOsub using fun y (hy : y ∈ Pset) => hrimC.exists_nhds_subset_component hy.1
  obtain ⟨s, hsP, hs⟩ := hPc.elim_nhds_subcover O fun y hy => (hO y hy).mem_nhds (hyO y hy)
  set G : Set ℂ := (points : Set ℂ) ∪ ⋃ y ∈ s, g y '' Icc 0 1
  have hGc : IsCompact G := points.finite_toSet.isCompact.union (s.finite_toSet.isCompact_biUnion
    fun y hy => isCompact_Icc.image_of_continuousOn (hgc y (hsP y hy)))
  have hGV : ∀ w ∈ G, w ∈ V ∧ H w = 0 := by
    rintro w (hw | hw)
    · refine ⟨hpV hw, ?_⟩
      rw [← (hprod 1 _ (hpV hw)).1]
      exact (Q.filled_subset (hfilled ▸ mem_image_of_mem W.tube ⟨mem_univ _, hw⟩)).1
    · obtain ⟨y, hy, u, hu, rfl⟩ := mem_iUnion₂.1 hw
      exact ⟨(hg y (hsP y hy) u hu).1, (hg y (hsP y hy) u hu).2.1⟩
  set F₀ := W.tube '' (univ ×ˢ G)
  have hcover : ∀ x ∈ Pset, ∃ y ∈ s, ∃ θ, x = W.tube (θ, g y 0) := fun x hx => by
    obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.1 (hs hx)
    obtain ⟨⟨θ, w⟩, ⟨-, rfl : w = g y 0⟩, he'⟩ :=
      (hline0 y (hsP y hys)).le (hOsub y (hsP y hys) ⟨hx.1, hxy⟩)
    exact ⟨y, hys, θ, he'.symm⟩
  have hF₀E : F₀ ⊆ Q.edge := by
    rintro _ ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩
    exact (hprod θ w (hGV w hw).1).1.trans (hGV w hw).2
  refine ⟨F₀, ((isCompact_univ.prod hGc).image htc).isClosed, hF₀E, ?_, ?_, ?_,
    fun x hx => ?_, fun L hL x hx => ?_, fun Ψ hΨh hΨF => ?_⟩
  · rw [hfilled]
    exact image_mono (prod_mono_right subset_union_left)
  · refine disjoint_right.2 ?_
    rintro _ ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩ ⟨hs0, hsf⟩
    rcases hw with hw | hw
    · exact hsf (hfilled ▸ mem_image_of_mem W.tube ⟨mem_univ _, hw⟩)
    · obtain ⟨y, hy, u, hu, rfl⟩ := mem_iUnion₂.1 hw
      rcases hu.2.lt_or_eq with h | rfl
      · exact (hg y (hsP y hy) u hu).2.2 h
          ((hprod θ _ (hg y (hsP y hy) u hu).1).2.1.symm.trans hs0.2)
      · exact hsf (hfilled ▸ mem_image_of_mem W.tube ⟨mem_univ _, hg1 y (hsP y hy)⟩)
  · refine disjoint_right.2 ?_
    rintro _ ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩ ⟨hR, hnp⟩
    rcases hw with hw | hw
    · exact hφ.ne_one_of_filled _ (hfilled ▸ mem_image_of_mem W.tube ⟨mem_univ _, hw⟩) hR.2
    · obtain ⟨y, hy, u, hu, rfl⟩ := mem_iUnion₂.1 hw
      have hy' := hsP y hy
      rcases hu.2.lt_or_eq with h | rfl
      · set a : ℝ → ℝ := fun r => u + r * (1 - u)
        have ha : MapsTo a (Icc 0 1) (Icc 0 1) := fun r hr =>
          ⟨by nlinarith [hu.1, hr.1], by nlinarith [hr.2]⟩
        refine hnp ⟨hR, fun p => W.tube (p.1, g y (a p.2)), htc.comp_continuousOn
          (continuous_fst.continuousOn.prodMk ((hgc y hy').comp (by fun_prop)
            fun p hp => ha hp.2)), ?_, fun p hp => hF₀E ⟨(p.1, _), ⟨trivial, .inr
            (mem_iUnion₂.2 ⟨y, hy, mem_image_of_mem _ (ha hp.2)⟩)⟩, rfl⟩, ?_, fun z => ?_,
            fun z r hr => ?_⟩
        · rintro ⟨z, r⟩ ⟨-, hr⟩ ⟨z', r'⟩ ⟨-, hr'⟩ he'
          obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 (hinj he')
          have := hgi y hy' (ha hr) (ha hr') h'
          exact Prod.ext rfl (mul_right_cancel₀ (sub_ne_zero.2 h.ne') (add_left_cancel this))
        · obtain ⟨hV', hH', -⟩ := hg y hy' u hu
          rw [hline _ hV' hH' ((hprod θ _ hV').2.2.symm.trans hR.2) θ]
          ext x
          constructor
          · rintro ⟨⟨z, r⟩, ⟨-, rfl : r = 0⟩, rfl⟩
            exact ⟨(z, g y u), ⟨trivial, rfl⟩, by simp [a]⟩
          · rintro ⟨⟨z, w'⟩, ⟨-, rfl : w' = g y u⟩, rfl⟩
            exact ⟨(z, 0), ⟨trivial, rfl⟩, by simp [a]⟩
        · simp only [a, one_mul, add_sub_cancel]
          exact hfilled ▸ mem_image_of_mem W.tube ⟨mem_univ _, hg1 y hy'⟩
        · have hlt : a r < 1 := by simp only [a]; nlinarith [hr.2]
          have hmem := ha ⟨hr.1, hr.2.le⟩
          rw [(hprod z _ (hg y hy' _ hmem).1).2.1]
          exact (hg y hy' _ hmem).2.2 hlt
      · exact hφ.ne_one_of_filled _
          (hfilled ▸ mem_image_of_mem W.tube ⟨mem_univ _, hg1 y hy'⟩) hR.2
  · obtain ⟨y, hy, θ, rfl⟩ := hcover x hx
    exact ⟨(θ, _), ⟨trivial, .inr (mem_iUnion₂.2 ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩)⟩, rfl⟩
  · obtain ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩ := hx
    rcases hw with hw | hw
    · refine ⟨{W.tube (θ, w)}, singleton_subset_iff.2 ⟨(θ, w), ⟨trivial, .inl hw⟩, rfl⟩,
        isPreconnected_singleton, rfl, ⟨_, rfl, hfilled ▸ mem_image_of_mem W.tube ⟨trivial, hw⟩⟩,
        ?_⟩
      rw [singleton_subset_iff, disjoint_singleton_left]
      exact em _
    · obtain ⟨y, hy, u, hu, rfl⟩ := mem_iUnion₂.1 hw
      have hy' := hsP y hy
      set k : ℝ → SphereThree := fun r => W.tube (θ, g y r)
      have hI : Icc u 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu.1 le_rfl
      have hKF : k '' Icc u 1 ⊆ F₀ := image_subset_iff.2 fun r hr =>
        ⟨(θ, _), ⟨trivial, .inr (mem_iUnion₂.2 ⟨y, hy, mem_image_of_mem _ (hI hr)⟩)⟩, rfl⟩
      refine ⟨k '' Icc u 1, hKF, isPreconnected_Icc.image _ (htc.comp_continuousOn
          (continuousOn_const.prodMk ((hgc y hy').mono hI))), ⟨u, ⟨le_rfl, hu.2⟩, rfl⟩,
        ⟨_, ⟨1, ⟨hu.2, le_rfl⟩, rfl⟩, hfilled ▸ mem_image_of_mem W.tube ⟨trivial, hg1 y hy'⟩⟩, ?_⟩
      by_cases hmeet : Disjoint (k '' Icc u 1) (Q.edge ∩ levelHeight ⁻¹' L)
      · exact .inr hmeet
      obtain ⟨_, ⟨r, hr, rfl⟩, -, hrL⟩ := not_disjoint_iff.1 hmeet
      refine .inl ?_
      rintro _ ⟨r', hr', rfl⟩
      refine ⟨hF₀E (hKF (mem_image_of_mem k hr')), ?_⟩
      -- a middle level holds the whole radial segment
      have hn : ∀ q ∈ Icc u 1, ‖g y q‖ ≤ 1 := fun q hq =>
        (W.norm_tips _ (hVt (hg y hy' q (hI hq)).1)).2.le
      have h1 := W.straight.straight θ _ (hn r hr) (.inl (hL hrL))
      have h2 := W.straight.straight θ _ (hn r' hr') (.inr (h1 ▸ hL hrL))
      show (k r').1 3 ∈ L
      rw [show (k r').1 3 = (k r).1 3 from h2.trans h1.symm]
      exact hrL
  · -- radial after the diffeomorphism
    set O' := interior {x | Ψ x = x}
    have hF₀O : F₀ ⊆ O' := fun x hx => mem_interior_iff_mem_nhds.2 (hΨF x hx)
    have hfix : ∀ {x}, Ψ x ∈ F₀ → Ψ x = x := fun {x} hx =>
      Ψ.injective ((hΨF _ hx).self_of_nhds)
    set V' := {w ∈ V | ∀ q ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1,
      W.tube (q.1, w) ∈ O' ∧ W.tube (q.1, q.2 • w) ∈ Q.sideᶜ ∪ O'}
    have hGV' : G ⊆ V' := fun w hw => by
      refine ⟨(hGV w hw).1, fun q hq => ⟨hF₀O ⟨(q.1, w), ⟨trivial, hw⟩, rfl⟩, ?_⟩⟩
      rcases hq.2.2.lt_or_eq with h | h
      · refine .inl ((hray q.1 w (hGV w hw).1 q.2 ⟨hq.2.1, h⟩).elim id fun ⟨h1, _, h2⟩ hs => ?_)
        have h3 : (0 : ℝ) ≤ Q.height (W.tube (q.1, q.2 • w)) := hs
        rw [(hprod q.1 _ h1).1] at h3
        linarith [(hGV w hw).2]
      · rw [h, one_smul]
        exact .inr (hF₀O ⟨(q.1, w), ⟨trivial, hw⟩, rfl⟩)
    have hΨ : ∀ θ, ∀ w ∈ V', Ψ (W.tube (θ, w)) = W.tube (θ, w) := fun θ w hw =>
      (interior_subset : O' ⊆ {x | Ψ x = x}) (hw.2 (θ, 1) ⟨trivial, zero_le_one, le_rfl⟩).1
    refine ⟨points, V', H, S, F, isOpen_fixed_rays hV isOpen_interior W Q,
      (sep_subset _ _).trans hVt, fun w hw => hGV' (.inl hw), ?_, fun θ w hw => ?_,
      fun w hw => hHF w hw.1, fun θ w hw r hr => ?_, ?_, fun y hy => ?_⟩
    · rw [Piece.comap_filled, ← hfilled]
      have hsub : Q.filled ⊆ F₀ := hfilled ▸ image_mono (prod_mono_right subset_union_left)
      ext x
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · rw [← hfix (hsub hx)]; exact hx
      · show Ψ x ∈ Q.filled
        rwa [(hΨF x (hsub hx)).self_of_nhds]
    · show Q.height (Ψ _) = H w ∧ Q.sign (Ψ _) = S w ∧ φ (Ψ _) = F w
      rw [hΨ θ w hw]
      exact hprod θ w hw.1
    · by_cases hside : W.tube (θ, r • w) ∈ Q.side
      · obtain ⟨h1, h2, h3⟩ := (hray θ w hw.1 r hr).resolve_left (not_not_intro hside)
        refine .inr ⟨⟨h1, fun q hq => ?_⟩, h2, h3⟩
        have hnn : 0 ≤ H (r • w) := by rw [← (hprod θ _ h1).1]; exact hside
        refine ⟨((hw.2 (q.1, r) ⟨trivial, hr.1, hr.2.le⟩).2).resolve_left fun h => h ?_, ?_⟩
        · show 0 ≤ Q.height (W.tube (q.1, r • w))
          rwa [(hprod q.1 _ h1).1]
        · rw [smul_smul]
          exact (hw.2 (q.1, q.2 * r) ⟨trivial, mul_nonneg hq.2.1 hr.1,
            mul_le_one₀ hq.2.2 hr.1 hr.2.le⟩).2
      · refine .inl fun h => hside ?_
        show 0 ≤ Q.height (W.tube (θ, r • w))
        rw [← hΨh]
        exact h
    · obtain ⟨e, he1, he2⟩ := he
      exact ⟨e, he1, fun w hw => he2 w hw.1⟩
    · have hyP : Q.IsParallelToFilled φ (Ψ y) := Piece.isParallelToFilled_comap.1 hy
      obtain ⟨y₀, hy₀, θ, hθ⟩ := hcover _ hyP
      have hyF : Ψ y ∈ F₀ := hθ ▸ ⟨(θ, _), ⟨trivial, .inr (mem_iUnion₂.2
        ⟨y₀, hy₀, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩)⟩, rfl⟩
      have hy₀' := hsP y₀ hy₀
      exact ⟨θ, g y₀, hgc y₀ hy₀', hgi y₀ hy₀', (hfix hyF).symm.trans hθ, hg1 y₀ hy₀',
        fun u hu => ⟨hGV' (.inr (mem_iUnion₂.2 ⟨y₀, hy₀, mem_image_of_mem _
          (Ico_subset_Icc_self hu)⟩)), (hg y₀ hy₀' u (Ico_subset_Icc_self hu)).2.1,
          (hgV y₀ hy₀' u hu).2.2⟩⟩

/-- **Position.** Sutures, then the other rim circles, are moved off their bigons against nudged
levels by a diffeomorphism that fixes the knot and keeps the sheet radial. -/
theorem HasLevels.exists_position (h : HasLevels W Q) (ht : Q.IsTaut) (hf : Q.filled.Nonempty)
    (hφ : Q.IsSheet φ) (hn : Q.HasNormalRim φ) (hr : IsRadialIn W Q φ) :
    ∃ (Ψ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (n : ℕ) (t : ℕ → ℝ),
      (∀ x ∈ K.1.sphereImage, Ψ x = x) ∧ IsLevelChain W (Q.comap Ψ) n t ∧
      IsRadialIn W (Q.comap Ψ) (φ ∘ Ψ) ∧
      ∀ i ≤ n, IsPositionedAt (Q.comap Ψ) (φ ∘ Ψ) (t i) := by
  classical
  obtain ⟨n, t, hchain⟩ := h.levels
  obtain ⟨F₀, hF₀c, hF₀E, hfF₀, hSF₀, hAF₀, hparF₀, hstraight, hradial⟩ := exists_straight hr hφ
  have hKo : IsOpen K.1.sphereImageᶜ := by
    rw [← W.seifert.1.range_core]
    exact (isCompact_range (W.contMDiff_tube.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  have hWU : Q.edge \ F₀ ⊆ K.1.sphereImageᶜ := fun x hx =>
    disjoint_left.1 (hr.disjoint_edge hf) hx.1
  -- first round
  set L := (Finset.range (n + 1)).image t
  have hmemL : ∀ i ≤ n, t i ∈ L := fun i hi =>
    Finset.mem_image_of_mem t (Finset.mem_range.2 (by omega))
  have hL : ∀ r ∈ L, ∃ i ≤ n, t i = r := fun r hr' => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hr'
    exact ⟨i, by simp only [Finset.mem_range] at hi; omega, rfl⟩
  have hLsub : (L : Set ℝ) ⊆ Icc W.bottom W.top := fun r hr' => by
    obtain ⟨i, hi, rfl⟩ := hL r hr'
    exact Ioo_subset_Icc_self (hchain.mem_Ioo hi)
  obtain ⟨e₁, he₁, he₁F, he₁K, hS₁, h₁⟩ := Piece.exists_sutures_position (z := levelHeight)
    PropertyR.SurgerySphere.contMDiff_sphereHeight (fun r hr' => by
      obtain ⟨i, hi, rfl⟩ := hL r hr'
      exact hchain.regular i hi)
    (fun x hx hs hxL => by
      obtain ⟨i, hi, hti⟩ := hL _ hxL
      exact hchain.sutures_transverse i hi x hx hs hti.symm)
    (⟨hF₀c, hF₀E, hfF₀, hSF₀, hstraight _ hLsub⟩ : Q.IsStraightAgainst levelHeight L F₀) hKo hWU
  set Q₁ := Q.comap e₁
  have hchain₁ : IsLevelChain W Q₁ n t := isLevelChain_comap hchain he₁ fun i hi =>
    ⟨(h₁ _ (hmemL i hi)).1, (h₁ _ (hmemL i hi)).2.1, (h₁ _ (hmemL i hi)).2.2.1⟩
  have hφ₁ : Q₁.IsSheet (φ ∘ e₁) := hφ.comap e₁
  obtain ⟨t', hchain', hnudge⟩ := hchain₁.exists_nudged hφ₁ fun i hi => (h₁ _ (hmemL i hi)).2.2.2
  -- second round
  set L' := (Finset.range (n + 1)).image t'
  have hmemL' : ∀ i ≤ n, t' i ∈ L' := fun i hi =>
    Finset.mem_image_of_mem t' (Finset.mem_range.2 (by omega))
  have hL' : ∀ r ∈ L', ∃ i ≤ n, t' i = r := fun r hr' => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hr'
    exact ⟨i, by simp only [Finset.mem_range] at hi; omega, rfl⟩
  have hLsub' : (L' : Set ℝ) ⊆ Icc W.bottom W.top := fun r hr' => by
    obtain ⟨i, hi, rfl⟩ := hL' r hr'
    exact Ioo_subset_Icc_self (hchain'.mem_Ioo hi)
  have hedge₁ : Q₁.edge = Q.edge := Set.ext fun x => by
    show Q.height (e₁ x) = 0 ↔ Q.height x = 0
    rw [he₁]
  have hfix₁ : ∀ {x}, e₁ x ∈ F₀ → e₁ x = x := fun {x} hx =>
    e₁.injective ((he₁F _ hx).self_of_nhds)
  have hfilled₁ : Q₁.filled = Q.filled := Set.ext fun x =>
    ⟨fun hx => by rw [← hfix₁ (hfF₀ hx)]; exact hx, fun hx => by
      show e₁ x ∈ Q.filled
      rwa [(he₁F x (hfF₀ hx)).self_of_nhds]⟩
  obtain ⟨e₂, he₂, he₂F, he₂K, h₂⟩ := Piece.exists_rim_position (z := levelHeight) (L := L')
    PropertyR.SurgerySphere.contMDiff_sphereHeight hφ₁ (hn.comap e₁)
    ((ht.comap e₁).noTrivialCircle_sutures isOrientableManifold_sphere (hfilled₁.symm ▸ hf))
    (fun r hr' => by
      obtain ⟨i, hi, rfl⟩ := hL' r hr'
      exact hchain'.regular i hi)
    (fun x hx hs hxL => by
      obtain ⟨i, hi, hti⟩ := hL' _ hxL
      exact hchain'.sutures_transverse i hi x hx hs hti.symm)
    (fun x hx h1 hxL => by
      obtain ⟨i, hi, hti⟩ := hL' _ hxL
      exact (hnudge i hi).1 x hx h1 hti.symm)
    (fun x hx hs h1 hxL => by
      obtain ⟨i, hi, hti⟩ := hL' _ hxL
      exact (hnudge i hi).2.1 x hx hs h1 hti.symm)
    (fun r hr' => by
      obtain ⟨i, hi, rfl⟩ := hL' r hr'
      exact (hnudge i hi).2.2)
    (⟨hF₀c, hedge₁.symm ▸ hF₀E, hfilled₁.symm ▸ hfF₀, hS₁.disjoint_sutures, by
      rw [hedge₁, hfilled₁]
      exact hstraight _ hLsub'⟩ : Q₁.IsStraightAgainst levelHeight L' F₀)
    (fun x hx => by
      have hp : e₁ x ∈ F₀ := hparF₀ _ (Piece.isParallelToFilled_comap.1 hx)
      exact hfix₁ hp ▸ hp)
    (disjoint_left.2 fun x hx hxF => by
      have hex : e₁ x = x := (he₁F x hxF).self_of_nhds
      refine disjoint_left.1 hAF₀ ⟨?_, fun hp => hx.2 ?_⟩ hxF
      · rw [← hex]; exact hx.1
      · exact Piece.isParallelToFilled_comap.2 (by rwa [hex]))
    hKo (hedge₁.symm ▸ hWU)
  have hΨh : ∀ x, Q.height ((e₂.trans e₁) x) = Q.height x := fun x =>
    (he₂ x).trans (he₁ x)
  refine ⟨e₂.trans e₁, n, t', fun x hx => ?_, ?_, hradial _ hΨh fun x hx => ?_, fun i hi => ?_⟩
  · show e₁ (e₂ x) = x
    rw [he₂K x (not_not_intro hx), he₁K x (not_not_intro hx)]
  · exact isLevelChain_comap (Q := Q₁) hchain' he₂ fun i hi =>
      ⟨(h₂ _ (hmemL' i hi)).1, (h₂ _ (hmemL' i hi)).2.1, (h₂ _ (hmemL' i hi)).2.2.1⟩
  · have h1 := he₁F x hx
    have h2 : Tendsto e₂ (𝓝 x) (𝓝 x) := by
      simpa [(he₂F x hx).self_of_nhds] using e₂.continuous.tendsto x
    filter_upwards [he₂F x hx, h2.eventually h1] with y hy hy'
    exact (hy' : e₁ (e₂ y) = e₂ y).trans hy
  · obtain ⟨-, -, -, hrim, hoff, hsb, hrb⟩ := h₂ _ (hmemL' i hi)
    exact ⟨hrim, hoff, hsb, hrb⟩

end Canon.Sutured

end
