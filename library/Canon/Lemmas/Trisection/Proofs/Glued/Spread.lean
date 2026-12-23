/-
The pieces of a diagram with thickened faces.
-/
import Canon.Bridge.Proofs.Trisection.Glued.Belt
import Canon.Lemmas.Trisection.Proofs.Glued.ThickFace

/-!
# The pieces of a diagram with thickened faces

The thickened faces of a diagram without a thin collar of the surface are thickened standard
handlebodies attached to the sides of a small triangle in the tube, the curves of the colours
being the belt circles.

## Main results

* `HandleCalculus.IsDiagramTube.exists_isSpread`: the pieces of a diagram have thickened faces.
-/

open Set Filter Metric Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A scaled point of a strip. -/
theorem smul_stripPoint (c : Fin 3) (r s t : ℝ) :
    r • stripPoint c s t = stripPoint c (r * (1 + s) - 1) (r * t) := by
  rw [stripPoint, stripPoint, smul_add, smul_polar, smul_polar, add_sub_cancel, mul_left_comm]

/-- The coordinates of a point are at most its norm. -/
theorem abs_above_add_one_le (c : Fin 3) (w : E2) : |above c w + 1| ≤ ‖w‖ := by
  rw [above, sub_add_cancel]
  exact (abs_real_inner_le_norm _ _).trans (by rw [norm_polar_one, mul_one])

theorem abs_along_le (c : Fin 3) (w : E2) : |along c w| ≤ ‖w‖ := by
  have h : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  rw [along, abs_div, abs_of_pos (zero_lt_one.trans_le h)]
  exact div_le_of_le_mul₀ (by positivity) (norm_nonneg _)
    ((abs_real_inner_le_norm _ _).trans (by
      rw [norm_polar_one, mul_one]
      exact le_mul_of_one_le_right (norm_nonneg _) h))

/-- The coordinates of a point near the triangle are small. -/
theorem abs_lt_of_mem_nearTriangle (c : Fin 3) {w : E2} (hw : w ∈ nearTriangle (1 / 2)) :
    |above c w + 1| < 3 ∧ |along c w| < 3 := by
  rcases hw with hw | hw
  · rw [mem_triangle_iff_above] at hw
    have h1 := above_add_one c w
    have h2 := above_succ_add_one c w
    have h3 := above_add_two_add_one c w
    constructor <;> refine abs_lt.2 ⟨?_, ?_⟩ <;> linarith [hw c, hw (c + 1), hw (c + 2)]
  · obtain ⟨d, hd⟩ := mem_iUnion.1 hw
    have hn : ‖w‖ < 3 := by
      have h1 := norm_add_le (w - vertex d) (vertex d)
      rw [sub_add_cancel, vertex, norm_polar (by norm_num : (0 : ℝ) ≤ 2)] at h1
      have h2 : ‖w - vertex d‖ < 1 / 2 := by rwa [mem_ball_iff_norm] at hd
      rw [vertex] at h2
      linarith
    exact ⟨(abs_above_add_one_le c w).trans_lt hn, (abs_along_le c w).trans_lt hn⟩

private theorem fin_three_cases : ∀ c d : Fin 3, d = c ∨ d = c + 1 ∨ d = c + 2 := by decide

private theorem fin_three_ne : ∀ c d : Fin 3, c ≠ d → d = c + 1 ∨ c = d + 1 := by decide

/-- The half strips meet in the vertices of the triangle. -/
theorem mem_triangle_of_mem_halfStrip {c d : Fin 3} (hcd : c ≠ d) {w : E2} (hc : w ∈ halfStrip c)
    (hd : w ∈ halfStrip d) : w ∈ triangle := by
  have key : ∀ e : Fin 3, w ∈ halfStrip e → w ∈ halfStrip (e + 1) → w ∈ triangle := by
    intro e he he'
    rw [mem_halfStrip_iff_above, abs_le] at he he'
    have h1 := above_add_one e w
    have h2 := above_succ_add_one e w
    have h3 := above_add_two_add_one e w
    rw [mem_triangle_iff_above]
    intro a
    rcases fin_three_cases e a with rfl | rfl | rfl <;>
      linarith [he.1, he.2.1, he.2.2, he'.1, he'.2.1, he'.2.2]
  rcases fin_three_ne c d hcd with rfl | rfl
  exacts [key c hc hd, key d hd hc]

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × E2 → X.carrier} {piece : Fin 3 → Set X.carrier} {c d : Fin 3}
  {ε ε' : ℝ} {χ : T.surface.carrier × ℝ → (PieceSplitting.boundary (T.k c)).carrier}
  {A : Set (PieceSplitting.boundary (T.k c)).carrier}
  {η : (PieceSplitting.boundary (T.k c)).carrier × ℝ → X.carrier}
  {χ' : T.surface.carrier × ℝ → (PieceSplitting.boundary (T.k d)).carrier}
  {A' : Set (PieceSplitting.boundary (T.k d)).carrier}
  {η' : (PieceSplitting.boundary (T.k d)).carrier × ℝ → X.carrier}

/-- The thin thickenings are compact. -/
theorem IsThickFace.isCompact_image (h : IsThickFace T Φ piece c ε χ A η) {r : ℝ} (hr : r < ε) :
    IsCompact (η '' (A ×ˢ Icc (-r) r)) :=
  (h.isSmoothHandlebody.isCompact.prod isCompact_Icc).image_of_continuousOn fun z hz =>
    (h.isLocalDiffeomorphAt z.1 hz.1 z.2
      ((abs_le.2 hz.2).trans_lt hr)).contMDiffAt.continuousAt.continuousWithinAt

/-- What lies in all thin thickenings lies in the face. -/
theorem IsThickFace.mem_face (h : IsThickFace T Φ piece c ε χ A η) {p : X.carrier} {ρ : ℝ}
    (hρ : 0 < ρ) (hρε : ρ < ε) (hp : ∀ r ∈ Ioc 0 ρ, p ∈ η '' (A ×ˢ Icc (-r) r)) :
    p ∈ piece (c + 2) ∩ piece c := by
  obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hp ρ ⟨hρ, le_rfl⟩
  have ht' := abs_le.2 ht
  have hin : ∀ z ∈ A, ∀ s : ℝ, |s| < ε → (z, s) ∈ (A ∪ χ '' (univ ×ˢ Ioo (-ε) ε)) ×ˢ Ioo (-ε) ε :=
    fun z hz s hs => ⟨Or.inl hz, abs_lt.1 hs⟩
  obtain rfl : t = 0 := by
    by_contra h0
    have hpos := abs_pos.2 h0
    obtain ⟨⟨y', t'⟩, ⟨hy', ht₁⟩, e⟩ := hp (|t| / 2) ⟨half_pos hpos, by linarith⟩
    have ht₂ := abs_le.2 ht₁
    have := h.injOn (hin y' hy' t' (by linarith)) (hin y hy t (by linarith)) e
    obtain rfl : t' = t := congrArg Prod.snd this
    linarith
  exact h.image_eq.subset ⟨y, hy, rfl⟩

/-- Thin thickenings of two faces meet near the surface only. -/
theorem IsThickFace.exists_inter_subset [CompactSpace X.carrier]
    (h : IsThickFace T Φ piece c ε χ A η) (h' : IsThickFace T Φ piece d ε' χ' A' η') (hε : 0 < ε)
    (hε' : 0 < ε') (hcd : c ≠ d) {O : Set X.carrier} (hO : IsOpen O) (hcore : ⋂ b, piece b ⊆ O) :
    ∃ r > 0, η '' (A ×ˢ Icc (-r) r) ∩ η' '' (A' ×ˢ Icc (-r) r) ⊆ O := by
  set ρ := min ε ε' / 2
  have hρ : 0 < ρ := half_pos (lt_min hε hε')
  have hρε : ρ < ε := (half_lt_self (lt_min hε hε')).trans_le (min_le_left _ _)
  have hρε' : ρ < ε' := (half_lt_self (lt_min hε hε')).trans_le (min_le_right _ _)
  by_contra! hno
  have : Nonempty (Ioc 0 ρ) := ⟨⟨ρ, hρ, le_rfl⟩⟩
  have hc : ∀ r : Ioc 0 ρ,
      IsCompact ((η '' (A ×ˢ Icc (-r.1) r) ∩ η' '' (A' ×ˢ Icc (-r.1) r)) \ O) :=
    fun r => ((h.isCompact_image (r.2.2.trans_lt hρε)).inter
      (h'.isCompact_image (r.2.2.trans_lt hρε'))).diff hO
  have hmono : Monotone fun r : Ioc 0 ρ =>
      (η '' (A ×ˢ Icc (-r.1) r) ∩ η' '' (A' ×ˢ Icc (-r.1) r)) \ O := fun r s hrs =>
    sdiff_subset_sdiff_left (inter_subset_inter
      (image_mono (prod_mono_right (Icc_subset_Icc (neg_le_neg hrs) hrs)))
      (image_mono (prod_mono_right (Icc_subset_Icc (neg_le_neg hrs) hrs))))
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
    hmono.directed_ge (fun r => sdiff_nonempty.2 (hno r r.2.1)) hc fun r => (hc r).isClosed
  rw [mem_iInter] at hp
  have h1 := h.mem_face hρ hρε fun r hr => (hp ⟨r, hr⟩).1.1
  have h2 := h'.mem_face hρ hρε' fun r hr => (hp ⟨r, hr⟩).1.2
  refine (hp ⟨ρ, hρ, le_rfl⟩).2 (hcore (mem_iInter.2 fun b => ?_))
  rcases fin_three_ne c d hcd with rfl | rfl
  · rcases fin_three_cases c b with rfl | rfl | rfl
    exacts [h1.2, h2.2, h1.1]
  · rcases fin_three_cases d b with rfl | rfl | rfl
    exacts [h2.2, h1.2, h2.1]

/-- Past the surface the thickened surface leaves the side. -/
theorem IsThickFace.mem_interior_iff (h : IsThickFace T Φ piece c ε χ A η) (x : T.surface.carrier)
    (a : ℝ) : χ (x, a) ∈ interior A ↔ 0 < a := by
  refine ⟨fun ha => ((h.mem_iff x a).1 (interior_subset ha)).lt_of_ne fun h0 =>
    (h.frontier_eq.ge ⟨x, rfl⟩ : χ (x, 0) ∈ frontier A).2 (h0 ▸ ha), fun ha => ?_⟩
  refine interior_maximal ?_ (h.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _
    (isOpen_univ.prod isOpen_Ioi)) ⟨(x, a), ⟨mem_univ _, ha⟩, rfl⟩
  rintro _ ⟨⟨x', a'⟩, ⟨-, ha'⟩, rfl⟩
  exact (h.mem_iff x' a').2 (le_of_lt ha')

/-- The side is the closure of its inside. -/
theorem IsThickFace.closure_interior (h : IsThickFace T Φ piece c ε χ A η) :
    closure (interior A) = A := by
  have hc := h.isSmoothHandlebody.isCompact.isClosed
  refine subset_antisymm (closure_minimal interior_subset hc) fun y hy => ?_
  by_cases hi : y ∈ interior A
  · exact subset_closure hi
  obtain ⟨x, rfl⟩ := h.frontier_eq.subset ⟨subset_closure hy, hi⟩
  have ht : Tendsto (fun a : ℝ => χ (x, a)) (𝓝[>] 0) (𝓝 (χ (x, 0))) :=
    ((h.isLocalDiffeomorph.contMDiff.continuous.comp
      (Continuous.prodMk_right x)).tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto ht (eventually_mem_nhdsWithin.mono fun a ha =>
    (h.mem_interior_iff x a).2 ha)

/-- The reversed thickened surface is a collar of the inside of the side. -/
theorem IsThickFace.isSideCollar (h : IsThickFace T Φ piece c ε χ A η) :
    Canon.IsSideCollar (fun q => χ (q.1, -q.2)) (interior A) where
  isLocalDiffeomorph q := ((Diffeomorph.refl (𝓡 2) T.surface.carrier ∞).isLocalDiffeomorph.prodMap
    (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph q).comp _ _
      (h.isLocalDiffeomorph _)
  injective p q e := by
    have := h.injective e
    exact Prod.ext (Prod.ext_iff.1 this).1 (neg_injective (Prod.ext_iff.1 this).2)
  mem_iff x t := by rw [h.mem_interior_iff, neg_pos]
  isOpen := isOpen_interior
  frontier_eq := by
    rw [isOpen_interior.frontier_eq, h.closure_interior,
      ← h.isSmoothHandlebody.isCompact.isClosed.frontier_eq, h.frontier_eq]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(x, 0), ⟨mem_univ _, rfl⟩, by simp⟩
    · rintro ⟨⟨x, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
      exact ⟨x, by simp⟩

/-- **The pieces of a diagram have thickened faces**, and the curves are belt circles. -/
theorem IsDiagramTube.exists_isSpread (h : IsDiagramTube T X Φ piece) :
    ∃ r : ℝ, 0 < r ∧ ∃ (g : Fin 3 → E3 × ℝ → X.carrier) (κ : Fin 3 → T.surface.carrier × ℝ → E3),
      IsSpread T X (fun q => Φ (q.1, shrink 1 (r • q.2))) g κ piece (1 / 2) ∧
      ∀ c, ∃ σ : Equiv.Perm (Fin T.genus), ∀ i, range (fun u => κ c (T.curve c i u, 0)) =
        {q ∈ frontier (Manifold3.smoothHandlebody T.genus) |
          q 0 = -1 + (2 * (σ i : ℝ) + 1) / T.genus ∧ 0 < q 1} := by
  have := h.compactSpace
  choose ε hε χ A η hη using h.exists_thickFace
  set Φ₁ : T.surface.carrier × E2 → X.carrier := fun q => Φ (q.1, shrink 1 q.2)
  have ht : IsSectorTube piece Φ₁ := h.isSectorTube.comp_shrink
  choose δ hδ hB using fun c => exists_belt T c (hη c).isSideCollar
    ((hη c).closure_interior.symm ▸ (hη c).isSmoothHandlebody)
    ((hη c).closure_interior.symm ▸ by simpa using (hη c).exists_disc)
  obtain ⟨e₀, he₀ε, he₀⟩ := ((eventually_all.2 fun c => eventually_lt_nhds (hε c)).filter_mono
    nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  set O : Set X.carrier := Φ₁ '' (univ ×ˢ ball 0 e₀)
  have hO : IsOpen O := ht.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  choose! ρ hρ hρO using fun c d (hcd : c ≠ d) =>
    (hη c).exists_inter_subset (hη d) (hε c) (hε d) hcd hO (ht.iInter_eq.trans_subset
      (image_mono (prod_mono_right (singleton_subset_iff.2 (mem_ball_self he₀)))))
  obtain ⟨r, hr, hr0⟩ := ((eventually_all.2 fun c => (eventually_lt_nhds (show 0 < ε c / 3 from
    div_pos (hε c) three_pos)).and ((eventually_lt_nhds (hδ c)).and (eventually_all.2 fun d =>
      show ∀ᶠ r in 𝓝 (0 : ℝ), c ≠ d → r < ρ c d by
        by_cases hcd : c = d
        · exact .of_forall fun r h' => absurd hcd h'
        · exact (eventually_lt_nhds (hρ c d hcd)).mono fun r h' _ => h'))).filter_mono
    nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  replace hr0 : 0 < r := hr0
  choose ψ κ hψl hψi hψH hκl hκi hκH hκr hbelt hψκ using fun c => hB c r hr0 (hr c).2.1
  refine ⟨r, hr0, fun c z => η c (ψ c z.1, r * z.2), κ, ?_, fun c => ⟨1, hbelt c⟩⟩
  set H := Manifold3.smoothHandlebody T.genus
  have hψA : ∀ c, ∀ y ∈ H, ψ c y ∈ A c := fun c y hy => by
    have := (hψH c).subset (mem_image_of_mem (ψ c) hy)
    rw [(hη c).closure_interior] at this
    exact this.1
  have hψ0 : ∀ c, ∀ y ∈ H, ∀ x a, χ c (x, a) = ψ c y → r ≤ a := fun c y hy x a e => by
    by_contra! ha
    have ha0 := ((hη c).mem_iff x a).1 (e ▸ hψA c y hy)
    exact ((hψH c).subset (mem_image_of_mem (ψ c) hy)).2
      ⟨(x, -a), ⟨mem_univ _, by constructor <;> linarith⟩, by simpa using e⟩
  have hψs : ∀ c, ∀ y ∈ A c, (∀ x a, χ c (x, a) = y → r ≤ a) → ∃ q ∈ H, ψ c q = y := by
    intro c y hy hno
    refine (hψH c).ge ⟨(hη c).closure_interior.ge hy, ?_⟩
    rintro ⟨⟨x, t⟩, ⟨-, ht⟩, e⟩
    linarith [hno x (-t) e, ht.1]
  have hpt : ∀ c x w, |r * (above c w + 1)| < ε c → |r * along c w| < ε c →
      Φ (x, shrink 1 (r • w)) = η c (χ c (x, r * (above c w + 1)), r * along c w) := by
    intro c x w h1 h2
    rw [(hη c).apply_surface x _ _ h1 h2]
    show Φ₁ (x, r • w) = _
    conv_lhs => rw [← stripPoint_above_along c w, smul_stripPoint, add_comm 1]
  have hrε : ∀ c, ∀ t ∈ Icc (-1 : ℝ) 1, |r * t| < ε c := fun c t ht' => by
    rw [abs_mul, abs_of_pos hr0]
    nlinarith [(hr c).1, abs_le.2 ht', hε c, abs_nonneg t]
  have hhandle : ∀ c x w, |r * (above c w + 1)| < ε c → |r * along c w| < ε c →
      (Φ (x, shrink 1 (r • w)) ∈ (fun z : E3 × ℝ => η c (ψ c z.1, r * z.2)) '' (H ×ˢ Icc (-1) 1) ↔
        w ∈ halfStrip c) := by
    intro c x w h1 h2
    rw [hpt c x w h1 h2, mem_halfStrip_iff_above]
    constructor
    · rintro ⟨⟨y, t⟩, ⟨hy, ht'⟩, e⟩
      have e' := (hη c).injOn (show (ψ c y, r * t) ∈ _ from
        ⟨Or.inl (hψA c y hy), abs_lt.1 (hrε c t ht')⟩)
        (show (χ c (x, r * (above c w + 1)), _) ∈ _ from
          ⟨Or.inr ⟨_, ⟨mem_univ _, abs_lt.1 h1⟩, rfl⟩, abs_lt.1 h2⟩) e
      have h3 := hψ0 c y hy x _ (Prod.ext_iff.1 e').1.symm
      have h4 : t = along c w := mul_left_cancel₀ hr0.ne' (Prod.ext_iff.1 e').2
      exact ⟨by nlinarith, h4 ▸ abs_le.2 ht'⟩
    · rintro ⟨h3, h4⟩
      obtain ⟨q, hq, e⟩ := hψs c (χ c (x, r * (above c w + 1)))
        (((hη c).mem_iff x _).2 (by positivity)) fun x' a' e => by
          have h5 : a' = r * (above c w + 1) := (Prod.ext_iff.1 ((hη c).injective e)).2
          rw [h5]
          nlinarith
      exact ⟨(q, along c w), ⟨hq, abs_le.1 h4⟩, by simp only [e]⟩
  have hnear : ∀ c w, w ∈ nearTriangle (1 / 2) →
      |r * (above c w + 1)| < ε c ∧ |r * along c w| < ε c := fun c w hw => by
      have h1 := abs_lt_of_mem_nearTriangle c hw
      rw [abs_mul, abs_mul, abs_of_pos hr0]
      constructor <;> nlinarith [(hr c).1, h1.1, h1.2]
  have hdil : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E],
      IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun v : E => r • v := fun {E} _ _ =>
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E)
      (Units.mk0 r hr0.ne')).toDiffeomorph.isLocalDiffeomorph
  refine
    { rho_pos := one_half_pos
      rho_le := le_rfl
      isOpenEmbedding := ht.isOpenEmbedding.comp
        (IsOpenEmbedding.id.prodMap (Homeomorph.smulOfNeZero r hr0.ne').isOpenEmbedding)
      isLocalDiffeomorph := fun q =>
        ((Diffeomorph.refl (𝓡 2) T.surface.carrier ∞).isLocalDiffeomorph.prodMap hdil q).comp _ _
          (ht.isLocalDiffeomorph _)
      isLocalDiffeomorphOn_handle := fun c z => ?_
      injOn_handle := fun c => ?_
      isLocalDiffeomorph_collar := hκl
      injective_collar := hκi
      collar_mem_iff := hκH
      range_collar := hκr
      attach := fun c x s t hs hs1 ht' => ?_
      isClosed_piece := h.isClosed_piece
      iUnion_piece := h.iUnion_eq
      mem_piece_iff := fun c x w _ => ?_
      handle_mem_piece := fun c y hy t ht' => ?_
      mem_handle_iff := fun c x w hw => hhandle c x w (hnear c w hw).1 (hnear c w hw).2
      inter_handle := fun c d hcd => ?_
      inter_piece := fun c => ?_ }
  · exact ((hψl c ⟨z.1.1, z.2.1⟩).prodMap (hdil z.1.2)).comp _ _
      ((hη c).isLocalDiffeomorphAt (ψ c z.1.1) (hψA c _ z.2.1) (r * z.1.2) (hrε c _ z.2.2))
  · rintro ⟨y, t⟩ ⟨hy, ht₁⟩ ⟨y', t'⟩ ⟨hy', ht₂⟩ e
    have e' := (hη c).injOn
      (show (ψ c y, r * t) ∈ _ from ⟨Or.inl (hψA c y hy), abs_lt.1 (hrε c t ht₁)⟩)
      (show (ψ c y', r * t') ∈ _ from ⟨Or.inl (hψA c y' hy'), abs_lt.1 (hrε c t' ht₂)⟩) e
    exact Prod.ext (hψi c hy hy' (Prod.ext_iff.1 e').1)
      (mul_left_cancel₀ hr0.ne' (Prod.ext_iff.1 e').2)
  · have h1 := hrε c t (abs_le.1 ht')
    have h2 : |r * (s + 1)| < ε c := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [(hr c).1]
    show η c (ψ c (κ c (x, s)), r * t) = Φ (x, shrink 1 (r • stripPoint c s t))
    rw [hpt c x (stripPoint c s t) (by rwa [above_stripPoint]) (by rwa [along_stripPoint]),
      above_stripPoint, along_stripPoint, hψκ c x s hs hs1, neg_neg, add_comm 1]
  · have : (x, r • w) ∈ Φ₁ ⁻¹' piece c ↔ w ∈ Trisection.sector c := by
      rw [ht.preimage_eq, mem_prod, and_iff_right (mem_univ _), smul_mem_sector_iff hr0]
    exact this
  · have hyA := hψA c y hy
    have hrt := hrε c t ht'
    have hone : η c (ψ c y, r * t) ∉ piece (c + 1) := fun h1 => by
      obtain ⟨h2, -⟩ := (hη c).notMem_piece _ hyA _ hrt h1
      obtain ⟨x, hx⟩ := (hη c).frontier_eq.subset h2
      exact hr0.not_ge (hψ0 c y hy x 0 hx)
    have hzero : η c (ψ c y, r * t) ∈ piece c ↔ 0 ≤ t := by
      rw [(hη c).mem_piece_iff _ hyA _ hrt, mul_nonneg_iff_of_pos_left hr0]
    refine ⟨hzero, ⟨fun h2 => not_lt.1 fun hpos => ?_, fun hneg => ?_⟩, hone⟩
    · obtain ⟨y', hy', e⟩ := (hη c).image_eq.ge ⟨h2, hzero.2 hpos.le⟩
      have := (hη c).injOn
        (show (y', (0 : ℝ)) ∈ _ from ⟨Or.inl hy', by constructor <;> linarith [hε c]⟩)
        (show (ψ c y, r * t) ∈ _ from ⟨Or.inl hyA, abs_lt.1 hrt⟩) e
      exact (mul_pos hr0 hpos).ne (Prod.ext_iff.1 this).2
    · rcases hneg.eq_or_lt with rfl | hneg
      · exact ((hη c).image_eq.subset ⟨_, hyA, by simp⟩ : η c (ψ c y, r * 0) ∈ _).1
      · obtain ⟨d, hd⟩ := mem_iUnion.1 (h.iUnion_eq.ge (mem_univ (η c (ψ c y, r * t))))
        rcases fin_three_cases c d with rfl | rfl | rfl
        exacts [absurd (hzero.1 hd) hneg.not_ge, absurd hd hone, hd]
  · rintro p ⟨⟨⟨y, t⟩, ⟨hy, ht₁⟩, rfl⟩, ⟨⟨y', t'⟩, ⟨hy', ht₂⟩, e⟩⟩
    have hin : ∀ s ∈ Icc (-1 : ℝ) 1, r * s ∈ Icc (-ρ c d) (ρ c d) := fun s hs => abs_le.1 (by
      rw [abs_mul, abs_of_pos hr0]
      nlinarith [(hr c).2.2 d hcd, abs_le.2 hs])
    obtain ⟨⟨x, v⟩, ⟨-, hv⟩, hp⟩ := hρO c d hcd ⟨⟨_, ⟨hψA c y hy, hin t ht₁⟩, rfl⟩,
      ⟨_, ⟨hψA d y' hy', hin t' ht₂⟩, e⟩⟩
    obtain ⟨w, rfl⟩ : ∃ w, r • w = v := ⟨r⁻¹ • v, smul_inv_smul₀ hr0.ne' v⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le] at hv
    have hsmall : ∀ b, |r * (above b w + 1)| < ε b ∧ |r * along b w| < ε b := fun b => by
      rw [abs_mul, abs_mul, abs_of_pos hr0]
      constructor <;> nlinarith [he₀ε b, abs_above_add_one_le b w, abs_along_le b w]
    replace hp : Φ (x, shrink 1 (r • w)) = η c (ψ c y, r * t) := hp
    refine ⟨(x, w), ⟨mem_univ _, mem_triangle_of_mem_halfStrip hcd
      ((hhandle c x w (hsmall c).1 (hsmall c).2).1 ⟨(y, t), ⟨hy, ht₁⟩, hp.symm⟩)
      ((hhandle d x w (hsmall d).1 (hsmall d).2).1 ⟨(y', t'), ⟨hy', ht₂⟩, e.trans hp.symm⟩)⟩, hp⟩
  · intro p hp
    obtain ⟨y, hy, rfl⟩ := (hη c).image_eq.ge hp
    by_cases hq : ∀ x a, χ c (x, a) = y → r ≤ a
    · obtain ⟨q, hqH, rfl⟩ := hψs c y hy hq
      exact Or.inl ⟨(q, 0), ⟨hqH, by norm_num⟩, by simp⟩
    · push Not at hq
      obtain ⟨x, a, rfl, ha⟩ := hq
      have ha0 := ((hη c).mem_iff x a).1 hy
      set w := stripPoint c (a / r - 1) 0
      have hab : r * (above c w + 1) = a := by
        rw [above_stripPoint, sub_add_cancel, mul_div_cancel₀ _ hr0.ne']
      have hal : along c w = 0 := along_stripPoint c _ _
      refine Or.inr ⟨(x, w), ⟨mem_univ _, (mem_triangle_iff_above w).2 fun d => ?_⟩, ?_⟩
      · have h1 := above_add_one c w
        have h2 := above_succ_add_one c w
        have h3 := above_add_two_add_one c w
        rcases fin_three_cases c d with rfl | rfl | rfl <;> nlinarith
      · show Φ (x, shrink 1 (r • w)) = η c (χ c (x, a), 0)
        rw [hpt c x w (by rw [hab, abs_of_nonneg ha0]; linarith [(hr c).1, hε c])
          (by rw [hal, mul_zero, abs_zero]; exact hε c), hab, hal, mul_zero]

end HandleCalculus

end
