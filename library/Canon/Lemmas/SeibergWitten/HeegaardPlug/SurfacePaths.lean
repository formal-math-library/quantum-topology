/-
Points of the surface of a holomorphic disc are joined to the axes of the handles.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.FollowedPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeWinding
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedAxis
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceParts

/-!
# The surface of a disc is joined to the axes

The points of a holomorphic disc can be followed to the edges of the strip. So each point of the
surface of the disc is joined, in the pages and along a line behind them, to the axis of a handle.
The way keeps away from the short orbit and from the zeros of the field.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_isPreconnected_surface`: the connected
  set.
-/

open Complex Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}

namespace PlugField

variable (F : PlugField o ι a b c thin T L)

/-- The points of the disc `q` in the pages between `re ζ = s` and `re ζ = t`, off a neighbourhood
of the basepoint. -/
private def pagePoints (q : ℂ → SymmetricProductSpace S g) (s t h : ℝ) : Set (ℂ × S) :=
  {x | x.1.re ∈ Icc s t ∧ x.2 ∈ points (q x.1) ∧ x.2 ≠ c.symm 0 ∧ h ≤ F.height x.2}

/-- On compact sets without the basepoint the height is bounded below. -/
private theorem exists_forall_le_height [T2Space S] (hT : 0 < T) {K : Set S} (hK : IsCompact K)
    (h0 : c.symm 0 ∉ K) : ∃ h : ℝ, ∀ p ∈ K, h ≤ F.height p := by
  have h1 : ContinuousOn F.height K := fun p hp =>
    (F.continuousAt_height hT fun h => h0 (h ▸ hp)).continuousWithinAt
  obtain ⟨h, hh⟩ := hK.bddBelow_image h1
  exact ⟨h, fun p hp => hh ⟨p, hp, rfl⟩⟩

/-- The points at which the height is at least `h` form a closed set. -/
private theorem isClosed_setOf_le_height [T2Space S] (hT : 0 < T) (h : ℝ) :
    IsClosed {p | p ≠ c.symm 0 ∧ h ≤ F.height p} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
  rw [mem_compl_iff, mem_ofPred_eq, not_and, not_le] at hp
  by_cases hp0 : p = c.symm 0
  · have h1 : ∀ᶠ x in 𝓝[≠] (c.symm 0), F.height x < h := F.tendsto_height.eventually_lt_atBot h
    rw [hp0]
    filter_upwards [eventually_nhdsWithin_iff.1 h1] with x hx hx'
    exact (hx hx'.1).not_ge hx'.2
  · filter_upwards [(F.continuousAt_height hT hp0).eventually (gt_mem_nhds (hp hp0))] with x hx hx'
    exact hx.not_ge hx'.2

/-- Where the disc does not meet the basepoint its points can be followed at a fixed time. -/
private theorem exists_isPreconnected_level [T2Space S] {s t : ℝ}
    {q : ℂ → SymmetricProductSpace S g} (hq : ContinuousOn q (re ⁻¹' Icc s t)) {σ h : ℝ}
    (hσ : ∀ ζ : ℂ, ζ.re ∈ Icc s t → ζ.im = σ →
      ∀ p ∈ points (q ζ), p ≠ c.symm 0 ∧ h ≤ F.height p) {x : ℂ × S} (hx : x.1.re ∈ Icc s t)
    (hxσ : x.1.im = σ) (hxq : x.2 ∈ points (q x.1)) :
    ∃ C ⊆ F.pagePoints q s t h, IsPreconnected C ∧ x ∈ C ∧ ∃ y ∈ C, y.1.re = s := by
  have h1 : Continuous fun r : ℝ => (⟨r, σ⟩ : ℂ) :=
    equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun r : ℝ => (r, σ))
  have h2 {ζ : ℂ} (hζ : ζ ∈ (fun r : ℝ => (⟨r, σ⟩ : ℂ)) '' Icc s t) :
      ζ.re ∈ Icc s t ∧ ζ.im = σ := by
    obtain ⟨r, hr, rfl⟩ := hζ
    exact ⟨hr, rfl⟩
  obtain ⟨C, hC, hC', hxC, p, hp⟩ := exists_isPreconnected_points (isCompact_Icc.image h1)
    (isPreconnected_Icc.image _ h1.continuousOn) (hq.mono fun ζ hζ => (h2 hζ).1) isOpen_univ
    (fun _ _ _ _ _ => trivial) (ζ₁ := ⟨s, σ⟩) ⟨x.1.re, hx, by rw [← hxσ]⟩
    ⟨s, ⟨le_rfl, hx.1.trans hx.2⟩, rfl⟩ hxq trivial
  refine ⟨C, fun y hy => ?_, hC', hxC, _, hp, rfl⟩
  obtain ⟨h3, h4, -⟩ := hC hy
  obtain ⟨h5, h6⟩ := h2 h3
  exact ⟨h5, h4, hσ _ h5 h6 _ h4⟩

/-- Each point of a disc in the pages is joined to the edge, off a neighbourhood of the
basepoint. -/
private theorem exists_isPreconnected_page [T2Space S] [CompactSpace S] (hT : 0 < T) {s t : ℝ}
    {q : ℂ → SymmetricProductSpace S g} (hq : ContinuousOn q (re ⁻¹' Icc s t))
    (hfin : {ζ | ζ.re ∈ Icc s t ∧ c.symm 0 ∈ points (q ζ)}.Finite) {R : ℝ}
    (hR : ∀ ζ : ℂ, ζ.re ∈ Icc s t → R < |ζ.im| → ∀ p ∈ points (q ζ), p ∉ c.symm '' closedBall 0 1)
    (h : ℝ) : ∃ h' : ℝ, ∀ x ∈ F.pagePoints q s t h, ∃ C ⊆ F.pagePoints q s t h',
      IsPreconnected C ∧ x ∈ C ∧ ∃ y ∈ C, y.1.re = s := by
  have hmono {h₁ h₂ : ℝ} (h12 : h₁ ≤ h₂) : F.pagePoints q s t h₂ ⊆ F.pagePoints q s t h₁ :=
    fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1, h12.trans hx.2.2.2⟩
  -- the points at bounded times
  have h1 : IsCompact (F.pagePoints q s t h ∩ {x | x.1.im ∈ Icc (-R) R}) := by
    have h2 : F.pagePoints q s t h ∩ {x | x.1.im ∈ Icc (-R) R} =
        {x | x.1 ∈ Icc s t ×ℂ Icc (-R) R ∧ x.2 ∈ points (q x.1)} ∩
          univ ×ˢ {p | p ≠ c.symm 0 ∧ h ≤ F.height p} := by
      ext x
      exact ⟨fun h => ⟨⟨⟨h.1.1, h.2⟩, h.1.2.1⟩, trivial, h.1.2.2⟩,
        fun h => ⟨⟨h.1.1.1, h.1.2, h.2.2⟩, h.1.1.2⟩⟩
    rw [h2]
    exact (isCompact_setOf_mem_points (isCompact_Icc.reProdIm isCompact_Icc)
      (hq.mono fun ζ hζ => hζ.1)).inter_right
        (isClosed_univ.prod (F.isClosed_setOf_le_height hT h))
  have h3 : ∃ h' : ℝ, ∀ x ∈ F.pagePoints q s t h ∩ {x | x.1.im ∈ Icc (-R) R},
      ∃ C ⊆ F.pagePoints q s t h', IsPreconnected C ∧ x ∈ C ∧ ∃ y ∈ C, y.1.re = s := by
    refine h1.induction_on (p := fun A => ∃ h' : ℝ, ∀ x ∈ A, ∃ C ⊆ F.pagePoints q s t h',
      IsPreconnected C ∧ x ∈ C ∧ ∃ y ∈ C, y.1.re = s) ⟨0, by simp⟩
      (fun A A' hA ⟨h', h4⟩ => ⟨h', fun x hx => h4 x (hA hx)⟩)
      (fun A A' ⟨h₁, h4⟩ ⟨h₂, h5⟩ => ⟨min h₁ h₂, fun x hx => ?_⟩) fun x hx => ?_
    · obtain hx | hx := hx
      · obtain ⟨C, hC, h6⟩ := h4 x hx
        exact ⟨C, hC.trans (hmono (min_le_left _ _)), h6⟩
      · obtain ⟨C, hC, h6⟩ := h5 x hx
        exact ⟨C, hC.trans (hmono (min_le_right _ _)), h6⟩
    obtain ⟨ζ₀, p₀⟩ := x
    obtain ⟨⟨hζ₀, hp₀, hp0, -⟩, -⟩ := hx
    -- a neighbourhood of the point without other points of the tuple
    obtain ⟨U, hU, hpU, hUz, hUq⟩ : ∃ U : Set S, IsOpen U ∧ p₀ ∈ U ∧ c.symm 0 ∉ closure U ∧
        ∀ p ∈ points (q ζ₀), p ∈ closure U → p ∈ U := by
      have h4 : ({p | p ∈ points (q ζ₀)} \ {p₀} ∪ {c.symm 0}).Finite :=
        ((Multiset.finite_toSet _).subset sdiff_subset).union (finite_singleton _)
      obtain ⟨V, hV, hV', hVp⟩ := exists_mem_nhds_isClosed_subset (h4.isClosed.isOpen_compl.mem_nhds
        fun h5 => h5.elim (fun h => h.2 rfl) hp0)
      have h5 : closure (interior V) ⊆ V := hV'.closure_subset_iff.2 interior_subset
      refine ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.2 hV,
        fun h6 => hVp (h5 h6) (.inr rfl), fun p hp hpV => ?_⟩
      by_contra h6
      refine hVp (h5 hpV) (.inl ⟨hp, fun h7 => h6 ?_⟩)
      rw [mem_singleton_iff.1 h7]
      exact mem_interior_iff_mem_nhds.2 hV
    -- near this tuple
    obtain ⟨r, hr, hrU⟩ : ∃ r > 0, ∀ ζ ∈ closedBall ζ₀ r, ζ.re ∈ Icc s t →
        ∀ p ∈ points (q ζ), p ∈ closure U → p ∈ U := by
      have h4 : IsOpen {x : SymmetricProductSpace S g | ∀ p ∈ points x, p ∈ (closure U \ U)ᶜ} :=
        isOpen_setOf_forall_mem (isClosed_closure.inter hU.isClosed_compl).isOpen_compl
      obtain ⟨r, hr, h5⟩ := Metric.mem_nhdsWithin_iff.1 ((hq ζ₀ hζ₀).preimage_mem_nhdsWithin
        (h4.mem_nhds fun p hp h6 => h6.2 (hUq p hp h6.1)))
      refine ⟨r / 2, half_pos hr, fun ζ hζ hζ' p hp hpU => ?_⟩
      by_contra h6
      exact h5 ⟨closedBall_subset_ball (half_lt_self hr) hζ, hζ'⟩ p hp ⟨hpU, h6⟩
    -- a time at which the disc does not meet the basepoint
    obtain ⟨σ, hσ, hσq⟩ : ∃ σ : ℝ, ⟨ζ₀.re, σ⟩ ∈ closedBall ζ₀ r ∧ ∀ ζ : ℂ, ζ.re ∈ Icc s t →
        ζ.im = σ → c.symm 0 ∉ points (q ζ) := by
      obtain ⟨σ, hσ, h4⟩ := (Ioo_infinite (lt_add_of_pos_right ζ₀.im hr)).exists_notMem_finite
        (hfin.image im)
      refine ⟨σ, ?_, fun ζ hζ hζσ h5 => h4 ⟨ζ, ⟨hζ, h5⟩, hζσ⟩⟩
      rw [mem_closedBall, Complex.dist_of_re_eq (by rfl : (⟨ζ₀.re, σ⟩ : ℂ).re = ζ₀.re),
        Real.dist_eq, abs_of_pos (sub_pos.2 hσ.1)]
      linarith [hσ.2]
    obtain ⟨h₁, hh₁⟩ : ∃ h₁ : ℝ, ∀ p ∈ closure U, h₁ ≤ F.height p :=
      F.exists_forall_le_height hT isClosed_closure.isCompact hUz
    obtain ⟨h₂, hh₂⟩ : ∃ h₂ : ℝ, ∀ ζ : ℂ, ζ.re ∈ Icc s t → ζ.im = σ → ∀ p ∈ points (q ζ),
        h₂ ≤ F.height p := by
      obtain ⟨h₂, h4⟩ := F.exists_forall_le_height hT ((isCompact_setOf_mem_points
        ((isCompact_Icc (a := s) (b := t)).reProdIm (isCompact_singleton (x := σ)))
        (hq.mono fun ζ hζ => hζ.1)).image continuous_snd)
        fun ⟨x, hx, hx'⟩ => hσq _ hx.1.1 hx.1.2 (hx' ▸ hx.2)
      exact ⟨h₂, fun ζ hζ hζσ p hp => h4 p ⟨(ζ, p), ⟨⟨hζ, hζσ⟩, hp⟩, rfl⟩⟩
    refine ⟨_, inter_mem_nhdsWithin _ (prod_mem_nhds (closedBall_mem_nhds ζ₀ hr)
      (hU.mem_nhds hpU)), min h₁ h₂, ?_⟩
    rintro ⟨ζ, p⟩ ⟨⟨⟨hζ, hp, -, -⟩, -⟩, hζr, hpU'⟩
    obtain ⟨C₁, hC₁, hC₁', hxC, p₁, hp₁⟩ := exists_isPreconnected_points
      (q := q) (K := closedBall ζ₀ r ∩ re ⁻¹' Icc s t)
      ((isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage continuous_re))
      (((convex_closedBall _ _).inter ((convex_Icc s t).linear_preimage reLm)).isPreconnected)
      (hq.mono inter_subset_right) hU (fun ζ hζ => hrU ζ hζ.1 hζ.2) ⟨hζr, hζ⟩
      (ζ₁ := ⟨ζ₀.re, σ⟩) ⟨hσ, hζ₀⟩ hp hpU'
    obtain ⟨⟨-, h6⟩, h7, -⟩ := hC₁ hp₁
    obtain ⟨C₂, hC₂, hC₂', hxC₂, h8⟩ := F.exists_isPreconnected_level hq (σ := σ) (h := h₂)
      (fun ζ hζ hζσ p hp => ⟨fun h0 => hσq ζ hζ hζσ (h0 ▸ hp), hh₂ ζ hζ hζσ p hp⟩)
      (x := (⟨ζ₀.re, σ⟩, p₁)) h6 rfl h7
    refine ⟨C₁ ∪ C₂, union_subset (fun y hy => ?_) (hC₂.trans (hmono (min_le_right _ _))),
      hC₁'.union _ hp₁ hxC₂ hC₂', .inl hxC, ?_⟩
    · obtain ⟨⟨-, h9⟩, h10, h11⟩ := hC₁ hy
      exact ⟨h9, h10, fun h0 => hUz (h0 ▸ subset_closure h11),
        (min_le_left _ _).trans (hh₁ _ (subset_closure h11))⟩
    · obtain ⟨y, hy, hys⟩ := h8
      exact ⟨y, .inr hy, hys⟩
  obtain ⟨h', h4⟩ := h3
  refine ⟨min 0 h', fun x hx => ?_⟩
  by_cases hxR : |x.1.im| ≤ R
  · obtain ⟨C, hC, h5⟩ := h4 x ⟨hx, abs_le.1 hxR⟩
    exact ⟨C, hC.trans (hmono (min_le_right _ _)), h5⟩
  · obtain ⟨C, hC, h5⟩ := F.exists_isPreconnected_level hq (σ := x.1.im) (h := 0)
      (fun ζ hζ hζσ p hp => by
        have h6 := hR ζ hζ (by rw [hζσ]; exact not_le.1 hxR) p hp
        exact ⟨fun h0 => h6 ⟨0, by simp, h0.symm⟩, (F.height_eq_zero p h6).ge⟩) hx.1 rfl hx.2.1
    exact ⟨C, hC.trans (hmono (min_le_left _ _)), h5⟩

end PlugField

variable {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

namespace AlignedField

/-- The surface of a disc at the time `s`, behind the edge of the pages in the collar number `j`, up
to the distance `r` from the zero. -/
private def outerLine (N : AlignedField F A H P ν ε δ μ B) (ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ)
    (j : Fin g ⊕ Fin g) (s r : ℝ) : Set (ℝ × M) :=
  Prod.mk s '' ((fun t => N.line j (ξ j (s, t), t)) '' Ico 0 (N.delay j) ∪
    (fun r : ℝ => N.handle j (spacePoint (r, 0))) '' Icc r (H.radius 0))

/-- Behind the pages the surface is connected at each time. -/
private theorem IsGuided.isPreconnected_outerLine (h : N.IsGuided K κ ℓ η q G ξ V)
    (hℓ : 0 < ℓ) (hμ : 0 < μ) (hd : 0 ≤ d) (hB : H.radius 1 < B) (j : Fin g ⊕ Fin g) (s : ℝ) {r : ℝ}
    (hr : r ∈ Icc 0 (H.radius 0)) : IsPreconnected (N.outerLine ξ j s r) := by
  have hD := N.delay_pos hμ hd j
  have hR : H.radius 0 < H.radius 1 := H.strictMono_radius one_pos
  have h1 : ContinuousOn (fun t => N.line j (ξ j (s, t), t)) (Ico 0 (N.delay j)) := by
    refine fun t ht => (((N.isLineStrip j).contMDiffAt _
      (h.curve_mem j hμ s ht).2).continuousAt.comp (f := fun t => (ξ j (s, t), t))
        ?_).continuousWithinAt
    exact ((h.contDiffAt_curve j s ⟨by linarith [ht.1], ht.2⟩).self_of_nhds.continuousAt.comp
      (f := fun t : ℝ => (s, t)) (by fun_prop)).prodMk continuousAt_id
  have h2 : ContinuousOn (fun r : ℝ => N.handle j (spacePoint (r, 0))) (Icc r (H.radius 0)) :=
    fun r' hr' => (N.continuousAt_axis j (by
      rw [abs_of_nonneg (hr.1.trans hr'.1)]; linarith [hr'.2])).continuousWithinAt
  have h3 : N.handle j (spacePoint (H.radius 0, 0)) ∈
      closure ((fun t => N.line j (ξ j (s, t), t)) '' Ico 0 (N.delay j)) := by
    have h4 : Tendsto (fun t => H.radius ((N.delay j - t) / μ)) (𝓝[<] N.delay j)
        (𝓝 (H.radius 0)) := by
      have h5 : Continuous fun t => H.radius ((N.delay j - t) / μ) :=
        H.contDiff_radius.continuous.comp (by fun_prop)
      simpa using (h5.tendsto (N.delay j)).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto (b := 𝓝[<] N.delay j) (f := fun t => N.line j (ξ j (s, t), t))
      (((N.continuousAt_axis j (by rw [abs_of_nonneg (hr.1.trans hr.2)]; linarith)).tendsto.comp
        h4).congr' ?_) ?_
    · filter_upwards [Ico_mem_nhdsLT (sub_lt_self (N.delay j) hμ)] with t ht
      rw [(h.isGuide j).curve_eq_zero s t ht, N.line_eq_axis j hμ hB ht, Function.comp_apply]
    · filter_upwards [Ico_mem_nhdsLT hD] with t ht
      exact ⟨t, ht, rfl⟩
  refine IsPreconnected.image ?_ _ (by fun_prop)
  have h4 := ((isPreconnected_Ico.image _ h1).subset_closure (subset_insert _ _)
    (insert_subset h3 subset_closure)).union _ (mem_insert _ _) (mem_image_of_mem _
      (right_mem_Icc.2 hr.2)) (isPreconnected_Icc.image _ h2)
  rwa [insert_union, insert_eq_of_mem (.inr (mem_image_of_mem _ (right_mem_Icc.2 hr.2)))] at h4

/-- **Each point of the surface of a disc is joined to an axis**, off neighbourhoods of the zeros
and of the short orbit. -/
theorem IsGuided.exists_isPreconnected_surface [T2Space M] [T2Space S] [CompactSpace S] (hT : 0 < T)
    (h : N.IsGuided K κ ℓ η q G ξ V) (hℓ : 0 < ℓ) (hμ : 0 < μ) (hε : ε ∈ Ioo 0 (1 / 2)) (hd : 0 ≤ d)
    (hB : H.radius 1 < B) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hq : ContinuousOn q (verticalStrip 0 1))
    (hfin : {ζ ∈ verticalStrip 0 1 | c.symm 0 ∈ points (q ζ)}.Finite)
    (hR : ∃ R, ∀ ζ ∈ verticalStrip 0 1, R < |ζ.im| →
      ∀ p ∈ points (q ζ), p ∉ c.symm '' closedBall 0 1)
    {r : ℝ} (hr : r ∈ Ioc 0 (H.radius 0)) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) : ∃ κ₁ > 0,
      ∀ p ∈ N.surface q ξ, κ₀ ≤ ‖F.winding p.2‖ → (∀ j, p.2 ∉ N.handle j '' ball 0 r) →
        ∃ C ⊆ {x ∈ N.surface q ξ | κ₁ ≤ ‖F.winding x.2‖ ∧ ∀ j, x.2 ∉ N.handle j '' ball 0 r},
          IsPreconnected C ∧ p ∈ C ∧ ∃ j t, ∀ r' ∈ Icc r (H.radius 0),
            (t, N.handle j (spacePoint (r', 0))) ∈ C := by
  have hl : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2]
  have hD (j : Fin g ⊕ Fin g) := N.delay_pos hμ hd j
  have hR0 : H.radius 0 < B := (H.strictMono_radius one_pos).trans hB
  have hn {r' : ℝ} (hr' : 0 ≤ r') : ‖spacePoint (r', 0)‖ = r' := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hr', norm_spacePoint_sq]
    simp
  -- the lines and the axes
  have h1 (j : Fin g ⊕ Fin g) (s : ℝ) : N.outerLine ξ j s r ⊆ {x ∈ N.surface q ξ |
      1 ≤ ‖F.winding x.2‖ ∧ ∀ j, x.2 ∉ N.handle j '' ball 0 r} := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩ | ⟨r', hr', rfl⟩, rfl⟩
    · have h2 := (h.curve_mem j hμ s ht).2
      exact ⟨.inl (.inr ⟨j, t, ht, rfl⟩), (N.norm_winding_line hμ h2).ge, fun i hi =>
        N.line_notMem_closedBall h2 hr.2 hR0 i (image_mono ball_subset_closedBall hi)⟩
    · have h2 : r' ∈ Ioo 0 B := ⟨hr.1.trans_le hr'.1, hr'.2.trans_lt hR0⟩
      have h3 := N.axis_mem_source j (abs_lt.2 ⟨by linarith [h2.1, h2.2], h2.2⟩)
      refine ⟨.inr ⟨j, r', ⟨h2.1.le, hr'.2⟩, rfl⟩, (N.norm_winding_axis
        (h.abs_im_edge_lt hμ hd j 0).1 h2).ge, ?_⟩
      rintro i ⟨y, hy, h4⟩
      replace h4 : N.handle i y = N.handle j (spacePoint (r', 0)) := h4
      have h5 : y ∈ (N.handle i).source := (N.isScaled i).source_eq ▸
        ball_subset_ball (hr.2.trans hR0.le) hy
      obtain rfl | hij := eq_or_ne i j
      · rw [(N.handle i).injOn h5 h3 h4, mem_ball_zero_iff, hn h2.1.le] at hy
        exact hy.not_ge hr'.1
      · exact disjoint_left.1 (N.disjoint hij) (.inl (h4 ▸ (N.handle i).map_source h5))
          (.inl ((N.handle j).map_source h3))
  have h2 (j : Fin g ⊕ Fin g) (s : ℝ) : ∀ r' ∈ Icc r (H.radius 0),
      (s, N.handle j (spacePoint (r', 0))) ∈ N.outerLine ξ j s r := fun r' hr' =>
    mem_image_of_mem _ (.inr (mem_image_of_mem _ hr'))
  -- the pages
  have hfin' : {ζ : ℂ | ζ.re ∈ Icc ε (1 - ε) ∧ c.symm 0 ∈ points (narrowDisc ε μ q ζ)}.Finite := by
    refine (hfin.preimage (f := fun ζ : ℂ => (ζ - (ε - μ : ℝ)) / (1 - 2 * ε + 2 * μ : ℝ))
      fun ζ _ ζ' _ h => ?_).subset fun ζ hζ => ⟨narrow_mem hε.2 hμ hζ.1, hζ.2⟩
    exact sub_left_injective ((div_left_inj' (ofReal_ne_zero.2 hl.ne')).1 h)
  obtain ⟨R, hR⟩ := hR
  obtain ⟨h', h3⟩ := F.exists_isPreconnected_page hT (s := ε) (t := 1 - ε) (q := narrowDisc ε μ q)
    (hq.comp (by fun_prop) fun ζ hζ => narrow_mem hε.2 hμ hζ) hfin'
    (R := R * (1 - 2 * ε + 2 * μ)) (fun ζ hζ hζR => hR _ (narrow_mem hε.2 hμ hζ) (by
      rwa [div_ofReal_im, sub_im, ofReal_im, sub_zero, abs_div, abs_of_pos hl, lt_div_iff₀ hl]))
    (T / (2 * π) * Real.log κ₀)
  refine ⟨min 1 (Real.exp (2 * π / T * h')), by positivity, fun p hp hκ hpr => ?_⟩
  have h4 (j : Fin g ⊕ Fin g) (s : ℝ) : N.outerLine ξ j s r ⊆ {x ∈ N.surface q ξ |
      min 1 (Real.exp (2 * π / T * h')) ≤ ‖F.winding x.2‖ ∧ ∀ j, x.2 ∉ N.handle j '' ball 0 r} :=
    fun x hx => ⟨(h1 j s hx).1, (min_le_left _ _).trans (h1 j s hx).2.1, (h1 j s hx).2.2⟩
  have h5 (j : Fin g ⊕ Fin g) (s : ℝ) : IsPreconnected (N.outerLine ξ j s r) :=
    h.isPreconnected_outerLine hℓ hμ hd hB j s (Ioc_subset_Icc_self hr)
  obtain (⟨ζ, hζ, y, hy, hyc, rfl⟩ | ⟨j, t, ht, h6⟩) | ⟨j, r', hr', h6⟩ := hp
  · have hs {x : ℂ × S} (hx : x.1.re ∈ Icc ε (1 - ε)) (hxc : x.2 ≠ c.symm 0) :
        (x.2, 2 - x.1.re) ∈ F.page.source := PlugField.mem_page_source_of_mem_Ioo hxc
      ⟨by dsimp only; linarith [hx.2, hε.1], by dsimp only; linarith [hx.1, hε.1]⟩
    have hw {x : ℂ × S} (hx : x.1.re ∈ Icc ε (1 - ε)) (hxc : x.2 ≠ c.symm 0) :
        ‖F.winding (discMap F.height F.page x).2‖ = Real.exp (2 * π / T * F.height x.2) :=
      (congrArg norm (F.winding_page _ (hs hx hxc))).trans (norm_exp_time _ _)
    obtain ⟨C, hC, hC', hyC, z, hzC, hz⟩ := h3 (ζ, y) ⟨hζ, hy, hyc, by
      rw [hw (x := (ζ, y)) hζ hyc, ← Real.log_le_iff_le_exp hκ₀, div_mul_eq_mul_div,
        le_div_iff₀ hT] at hκ
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith⟩
    obtain ⟨i, hi⟩ := h.exists_line_eq_edge hμ hℓ hd (hC hzC).2.1 (.inl hz)
    have h6 : discMap F.height F.page z ∈ N.outerLine ξ i z.1.im r := hi ▸
      mem_image_of_mem _ (.inl (mem_image_of_mem (fun t => N.line i (ξ i (z.1.im, t), t))
        (left_mem_Ico.2 (hD i))))
    refine ⟨discMap F.height F.page '' C ∪ N.outerLine ξ i z.1.im r, union_subset ?_ (h4 _ _),
      (hC'.image _ ?_).union _ (mem_image_of_mem _ hzC) h6 (h5 i _), .inl (mem_image_of_mem _ hyC),
      i, z.1.im, fun r' hr' => .inr (h2 i _ r' hr')⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨h7, h8, h9, h10⟩ := hC hx
      by_cases h11 : x.1.re = ε ∨ x.1.re = 1 - ε
      · obtain ⟨j, hj⟩ := h.exists_line_eq_edge hμ hℓ hd h8 h11
        exact h4 j x.1.im (hj ▸ mem_image_of_mem _ (.inl (mem_image_of_mem
          (fun t => N.line j (ξ j (x.1.im, t), t)) (left_mem_Ico.2 (hD j)))))
      · push Not at h11
        have h12 := lt_of_le_of_ne h7.1 h11.1.symm
        have h13 := lt_of_le_of_ne h7.2 h11.2
        refine ⟨.inl (.inl ⟨x.1, h7, x.2, h8, h9, rfl⟩), (min_le_right _ _).trans ?_,
          fun j hj => ?_⟩
        · rw [hw h7 h9]
          gcongr
        · obtain ⟨v, hv, hv'⟩ := hj
          refine hF _ (hs h7 h9) ⟨by dsimp only; linarith, by dsimp only; linarith⟩
            (N.handle_subset j (?_ : F.page (x.2, 2 - x.1.re) ∈ _))
          rw [← show N.handle j v = F.page (x.2, 2 - x.1.re) from hv']
          exact (N.handle j).map_source ((N.isScaled j).source_eq ▸
            ball_subset_ball (hr.2.trans hR0.le) hv)
    · intro x hx
      obtain ⟨h7, h8, h9, h10⟩ := hC hx
      refine (ContinuousAt.prodMk ?_ ?_).continuousWithinAt
      · exact (continuous_im.comp continuous_fst).continuousAt.sub
          ((F.continuousAt_height hT h9).comp continuousAt_snd)
      · exact (F.page.continuousAt (hs h7 h9)).comp (f := fun x : ℂ × S => (x.2, 2 - x.1.re))
          (by fun_prop)
  · exact ⟨_, h4 j p.1, h5 j p.1, ⟨p.2, .inl ⟨t, ht, h6⟩, rfl⟩, j, p.1, h2 j p.1⟩
  · refine ⟨_, h4 j p.1, h5 j p.1, ⟨p.2, .inr ⟨r', ⟨?_, hr'.2⟩, h6⟩, rfl⟩, j, p.1, h2 j p.1⟩
    by_contra! h7
    exact hpr j ⟨_, mem_ball_zero_iff.2 ((hn hr'.1).trans_lt h7), h6⟩

end AlignedField

end SeibergWitten.HeegaardPlug
