/-
The surfaces of the proofs behind Seifert's algorithm are official Seifert surfaces over pictures.
-/
import Canon.Lemmas.Diagram.PlanePictures
import Canon.Lemmas.Knot.SeifertAlgorithm.Surface
import Canon.Lemmas.Links3.Proofs.SeifertAlgorithm.BandModel
import Canon.Lemmas.Links3.Proofs.SeifertAlgorithm.CupSystem
import Canon.Lemmas.Links3.Proofs.SeifertAlgorithm.Picture
import Canon.Lemmas.Links3.SeifertAlgorithm.Crossingless
import Canon.Lemmas.Links3.SeifertAlgorithm.NestedDomes
import Canon.Published3.SeifertAlgorithm.PictureSurface

/-!
# The surfaces behind Seifert's algorithm

The proofs about Seifert's algorithm build the surface of a picture from cups under the Seifert
circles and from the bands of a model in the windows of the crossings.  The bands of the model lie
over a smaller square, so they are seen here through smaller windows.

The official surfaces are more general: their discs may lie above the plane, discs and bands are
only topological, and the bands have any shape.  The surfaces of the picture are the official ones
with smooth discs under the plane, at a right angle to it, and with the bands of the model.

## Main results

* `Published3.Links.PictureSurface.isSeifertSurfaceOver`: the surface of a valid picture is an
  official surface of Seifert's algorithm over it.
* `Published3.Links.PictureSurface.exists_isCupSystem_iff`: which official surfaces are surfaces of
  the picture.
* `Published3.Links.PictureSurface.exists_forall_ne_surface`: an official surface which is the
  surface of no picture.
* `Published3.Links.PictureSurface.exists_isSeifertSurfaceOver`: the first result applies to the
  surfaces that the proofs build over a positive diagram.
-/

open scoped Manifold
open Set Diagram Knot.SeifertAlgorithm
open Published3.Links.SeifertAlgorithm (window injective_window continuous_window)

namespace Published3.Links.PictureSurface

variable {n : ℕ} {ι κ : Type*} {S : SeifertPicture ι κ} {M : BandModel} {P : PlaneDiagram n}

/-- The images under the smaller windows, in the coordinates of the windows. -/
theorem image_win_window (c : κ) (T : Set (ℝ × ℝ)) :
    (fun q => S.win c (window q)) '' T = S.win c '' {p | (4 / 3 * p 0, 4 / 3 * p 1) ∈ T} := by
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨window q, ?_, rfl⟩
    exact mem_of_eq_of_mem (y := q) (Prod.ext (show 4 / 3 * (3 / 4 * q.1) = _ by ring)
      (show 4 / 3 * (3 / 4 * q.2) = _ by ring)) hq
  · rintro ⟨p, hp, rfl⟩
    refine ⟨_, hp, congrArg (S.win c) ?_⟩
    ext i
    fin_cases i
    · show 3 / 4 * (4 / 3 * p 0) = p 0
      ring
    · show 3 / 4 * (4 / 3 * p 1) = p 1
      ring

/-- The square of the smaller windows, in the coordinates of the windows. -/
theorem mem_square_iff {p : E2} :
    (4 / 3 * p 0, 4 / 3 * p 1) ∈ PlaneDiagram.square ↔ |p 0| ≤ 3 / 4 ∧ |p 1| ≤ 3 / 4 := by
  simp only [PlaneDiagram.square, mem_prod, mem_Icc, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The band in a window of a picture is half-twisted, and its ends lie on every set over which the
band meets the plane. -/
theorem isHalfTwistedBand_image_win3_of_mem (S : SeifertPicture ι κ) (M : BandModel) (c : κ)
    {T : Set E2} (hT : ∀ q ∈ S.win3 c '' M.X, q 2 = 0 → vertProj q ∈ T) :
    IsHalfTwistedBand (fun q => S.win c (window q)) (fun y => M.ζo (3 / 4 * y))
      (fun y => M.ζu (3 / 4 * y)) T (S.win3 c '' M.X) := by
  obtain ⟨-, -, β, cβ, iβ, hβ, hw, ht, hb, hr, hl⟩ :=
    Published3.Links.SeifertAlgorithm.isHalfTwistedBand_bandModel M
  have hc : Continuous (S.win c) := by
    unfold SeifertPicture.win
    fun_prop
  obtain ⟨ψ, hψ⟩ := S.exists_diffeomorph_win3 c
  have h3 : S.win3 c = ψ := funext fun q => (hψ q).symm
  have hl3 : ∀ (q : ℝ × ℝ) (z : ℝ), S.win3 c (PlaneDiagram.lift (window q) z) =
      PlaneDiagram.lift (S.win c (window q)) z := fun q z => S.win3_lift c _ z
  have hv : ∀ z : E2, vertProj (PlaneDiagram.lift z 0) = z := fun z => by
    ext i
    fin_cases i <;> rfl
  -- the ends lie in the plane, hence over the given set
  have hm : ∀ (R : ℝ × ℝ → Prop) (q : ℝ × ℝ), q ∈ PlaneDiagram.square →
      (∃ p ∈ PlaneDiagram.square, R p ∧
        S.win3 c (β q) = PlaneDiagram.lift (S.win c (window p)) 0) →
      ∃ p ∈ PlaneDiagram.square, R p ∧ S.win c (window p) ∈ T ∧
        S.win3 c (β q) = PlaneDiagram.lift (S.win c (window p)) 0 := by
    rintro R q hq ⟨p, hp, h0, e⟩
    have h := hT (PlaneDiagram.lift (S.win c (window p)) 0)
      ⟨β q, (Set.ext_iff.1 hβ _).1 (mem_image_of_mem β hq), e⟩ rfl
    rw [hv] at h
    exact ⟨p, hp, h0, h, e⟩
  refine ⟨(hc.comp continuous_window).continuousOn,
    ((S.win_injective c).comp injective_window).injOn, fun q => S.win3 c (β q),
    h3 ▸ ψ.continuous.comp_continuousOn cβ, h3 ▸ ψ.injective.comp_injOn iβ, ?_, ?_, ?_, ?_,
    fun y hy => hm (fun p => 0 < p.1) (1, y) ⟨⟨by norm_num, le_rfl⟩, hy⟩ ?_,
    fun y hy => hm (fun p => p.1 < 0) (-1, y) ⟨⟨le_rfl, by norm_num⟩, hy⟩ ?_⟩
  · rw [← hβ, image_image]
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, e⟩ := hw p hp
    exact ⟨q, hq, (congrArg (S.win c) e).trans (S.vertProj_win3 c p).symm⟩
  · rw [← image_image (S.win3 c) β, ht, image_image]
    simp only [hl3]
  · rw [← image_image (S.win3 c) β, hb, image_image]
    simp only [hl3]
  · obtain ⟨p, hp, h0, -, e⟩ := hr y hy
    exact ⟨p, hp, h0, (congrArg (S.win3 c) e).trans (hl3 p 0)⟩
  · obtain ⟨p, hp, h0, -, e⟩ := hl y hy
    exact ⟨p, hp, h0, (congrArg (S.win3 c) e).trans (hl3 p 0)⟩

/-- **The band in a window of a picture is half-twisted.** -/
theorem isHalfTwistedBand_image_win3 (S : SeifertPicture ι κ) (M : BandModel) (c : κ) :
    IsHalfTwistedBand (fun q => S.win c (window q)) (fun y => M.ζo (3 / 4 * y))
      (fun y => M.ζu (3 / 4 * y)) univ (S.win3 c '' M.X) :=
  isHalfTwistedBand_image_win3_of_mem S M c (T := univ) fun _ _ _ => mem_univ _

/-- **The Seifert picture with smaller windows.**  If the circles and the windows of a valid picture
are an official Seifert state, so are the circles and the smaller windows over which the bands
lie. -/
theorem isSeifertPicture_window (hS : S.IsValid M) {x : P.crossings → κ}
    (h : IsSeifertState P (fun p q => S.win (x p) !₂[q.1, q.2]) S.circle) :
    IsSeifertState P (fun p q => S.win (x p) (window q)) S.circle := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  have hw : ∀ c, (fun q => S.win c (window q)) '' PlaneDiagram.square =
      S.win c '' {p | |p 0| ≤ 3 / 4 ∧ |p 1| ≤ 3 / 4} := fun c => by
    rw [image_win_window]
    exact congrArg _ (Set.ext fun _ => mem_square_iff)
  have hsub : {p : E2 | |p 0| ≤ 3 / 4 ∧ |p 1| ≤ 3 / 4} ⊆ square := fun p hp =>
    ⟨hp.1.trans (by norm_num), hp.2.trans (by norm_num)⟩
  have hdiag : ∀ p {z}, S.winSymm (x p) z ∈ square →
      (z ∈ ⋃ i, range (P i) ↔ |S.winSymm (x p) z 0| = |S.winSymm (x p) z 1|) := fun p z hz => by
    obtain ⟨_, -, -, -, h, -⟩ := h1 p
    simp only [SeifertPicture.image_win] at h
    have h := Set.ext_iff.1 h z
    rw [mem_inter_iff, S.mem_image_win_iff, S.mem_image_win_iff] at h
    have hz := SeifertPicture.mem_square_iff.2 hz
    exact ⟨fun hz' => (h.1 ⟨hz', hz⟩).2, fun hz' => (h.2 ⟨hz, hz'⟩).1⟩
  have hc : ∀ c, Continuous fun q => S.win c (window q) := fun c => by
    unfold SeifertPicture.win
    exact continuous_const.add ((S.frame c).continuous.comp continuous_window)
  have h43 : ∀ a b : ℝ, |4 / 3 * a| = 4 / 3 * b ↔ |a| = b := fun a b => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    exact mul_right_inj' (by norm_num)
  refine ⟨fun p => ?_, fun p q hpq => ?_, h3, h4, ?_, fun p => ?_⟩
  · obtain ⟨_, -, -, h0, -, ⟨i, j, σ, τ, hσ, hτ, cσ, cτ, h⟩, -⟩ := h1 p
    have hm : MapsTo (fun y : ℝ => 3 / 4 * y) (Icc (-1) 1) (Icc (-1) 1) := fun y hy =>
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hs : StrictMonoOn (fun y : ℝ => 3 / 4 * y) (Icc (-1) 1) := fun y _ z _ hyz => by
      show 3 / 4 * y < 3 / 4 * z
      linarith
    refine ⟨1, (hc _).continuousOn, ((S.win_injective _).comp injective_window).injOn, ?_, ?_,
      ⟨i, j, fun y => σ (3 / 4 * y), fun y => τ (3 / 4 * y), hσ.comp hs hm, hτ.comp hs hm,
        cσ.comp (by fun_prop) hm, cτ.comp (by fun_prop) hm, fun y hy => ⟨(h _ (hm hy)).1, ?_⟩⟩,
      continuousOn_const, rfl, rfl, fun y hy => ⟨abs_lt.2 hy, le_rfl⟩⟩
    · refine Eq.trans (congrArg (S.win (x p)) ?_) h0
      ext i
      fin_cases i <;> exact mul_zero _
    · rw [hw, image_win_window]
      ext z
      rw [mem_inter_iff, S.mem_image_win_iff, S.mem_image_win_iff]
      constructor
      · rintro ⟨hz, hq⟩
        refine ⟨mem_square_iff.2 hq, ?_⟩
        rw [abs_mul _ (S.winSymm (x p) z 1), ← (hdiag p (hsub hq)).1 hz, ← abs_mul]
      · rintro ⟨hq, h0⟩
        refine ⟨(hdiag p (hsub (mem_square_iff.1 hq))).2 ?_, mem_square_iff.1 hq⟩
        rw [abs_mul _ (S.winSymm (x p) z 1), abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)] at h0
        exact (h43 _ _).1 h0
    · rw [(h _ (hm hy)).2, ← mul_neg]
      rfl
  · have h := h2 hpq
    simp only [SeifertPicture.image_win_square] at h
    exact h.mono ((hw _).trans_subset (image_mono hsub)) ((hw _).trans_subset (image_mono hsub))
  · ext z
    refine and_congr_left fun hz => ?_
    simp only [hw, mem_iUnion, not_exists, S.mem_image_win_iff] at hz
    by_cases hz' : ∃ p, S.winSymm (x p) z ∈ square
    · obtain ⟨p, hp⟩ := hz'
      rw [hdiag p hp, ← hS.winSymm_mem_arcs_iff (x p) hp]
      show |_| = M.ρ (S.winSymm (x p) z 1) ↔ _
      rcases le_total (1 / 2) |S.winSymm (x p) z 1| with h | h
      · rw [M.ρ_eq _ h]
      · exact ⟨fun h' => absurd ⟨h'.trans_le (M.ρ_le _ (by linarith)), by linarith⟩ (hz p),
          fun h' => absurd ⟨by linarith, by linarith⟩ (hz p)⟩
    · have h := Set.ext_iff.1 h5 z
      simp only [SeifertPicture.image_win_square, mem_sdiff, mem_iUnion, S.mem_image_win_iff, hz',
        not_false_eq_true, and_true] at h
      simpa only [mem_iUnion] using h
  · refine ⟨⟨fun y => ⟨min (4 / 3 * M.ρ (3 / 4 * y)) 1,
      lt_min (mul_pos (by norm_num) (M.ρ_pos _)) one_pos, min_le_right _ _⟩,
      ((continuous_const.mul (M.contDiff_ρ.continuous.comp (continuous_const.mul
        continuous_id))).min continuous_const).subtype_mk _⟩, ?_⟩
    show _ ∩ (fun q => S.win (x p) (window q)) '' _ = (fun q => S.win (x p) (window q)) '' _
    rw [hw, image_win_window]
    ext z
    rw [mem_inter_iff, S.mem_image_win_iff, S.mem_image_win_iff]
    have key : |S.winSymm (x p) z 1| ≤ 3 / 4 →
        min (4 / 3 * M.ρ (3 / 4 * (4 / 3 * S.winSymm (x p) z 1))) 1 =
          4 / 3 * M.ρ (S.winSymm (x p) z 1) := fun h => by
      rw [show 3 / 4 * (4 / 3 * S.winSymm (x p) z 1) = S.winSymm (x p) z 1 by ring]
      exact min_eq_left (by linarith [M.ρ_le _ h])
    constructor
    · rintro ⟨hz, hq⟩
      exact ⟨mem_square_iff.2 hq, ((h43 _ _).2 ((hS.winSymm_mem_arcs_iff _ (hsub hq)).2 hz)).trans
        (key hq.2).symm⟩
    · rintro ⟨hq, h0⟩
      have hq := mem_square_iff.1 hq
      exact ⟨(hS.winSymm_mem_arcs_iff _ (hsub hq)).1 ((h43 _ _).1 (h0.trans (key hq.2))), hq⟩

/-- The strands of a model, over the diagonals of its window. -/
theorem strands_eq (M : BandModel) : strands M.ζo M.ζu =
    (fun y => PlaneDiagram.lift (window (y, y)) (M.ζo (3 / 4 * y))) '' Icc (-1) 1 ∪
      (fun y => PlaneDiagram.lift (window (-y, y)) (M.ζu (3 / 4 * y))) '' Icc (-1) 1 := by
  have h1 : ∀ y : ℝ, |y| ≤ 3 / 4 → 4 / 3 * y ∈ Icc (-1 : ℝ) 1 := fun y hy =>
    ⟨by linarith [(abs_le.1 hy).1], by linarith [(abs_le.1 hy).2]⟩
  have h2 : ∀ y ∈ Icc (-1 : ℝ) 1, |3 / 4 * y| ≤ 3 / 4 := fun y hy =>
    abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h3 : ∀ y : ℝ, 3 / 4 * (4 / 3 * y) = y := fun y => by ring
  have ho : ∀ y, PlaneDiagram.lift (window (y, y)) (M.ζo (3 / 4 * y)) =
      !₂[3 / 4 * y, 3 / 4 * y, M.ζo (3 / 4 * y)] := fun y => rfl
  have hu : ∀ y, PlaneDiagram.lift (window (-y, y)) (M.ζu (3 / 4 * y)) =
      !₂[-(3 / 4 * y), 3 / 4 * y, M.ζu (3 / 4 * y)] := fun y => by
    rw [← mul_neg]
    rfl
  simp only [ho, hu]
  ext q
  constructor
  · rintro ⟨y, hy, rfl | rfl⟩
    · exact Or.inl ⟨_, h1 y hy, by simp only [h3]⟩
    · exact Or.inr ⟨_, h1 y hy, by simp only [h3]⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨_, h2 y hy, Or.inl rfl⟩
    · exact ⟨_, h2 y hy, Or.inr rfl⟩

/-- **The surfaces of Seifert's algorithm agree.**  Let the circles and the windows of a valid
picture be an official Seifert state of a diagram, and let `L` be the knot of the picture, with
this diagram as its projection.  Then the surface of the picture is an official surface of Seifert's
algorithm over it. -/
theorem isSeifertSurfaceOver (hS : S.IsValid M) {cup : ι → Set E3}
    (hcup : IsCupSystem S.circle cup) {L : Knot.Link (𝓡 3) E3 n} (hL : L.carrier = S.edge M)
    (hP : P.IsProjectionOf L) {x : P.crossings → κ}
    (h : IsSeifertState P (fun p q => S.win (x p) !₂[q.1, q.2]) S.circle) :
    IsSeifertSurfaceOver P (fun p q => S.win (x p) (window q)) S.circle L (S.surface M cup) := by
  have hP' : ⋃ i, range (P i) = vertProj '' S.edge M := by
    rw [← hL, Knot.Link.carrier, image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [← range_comp]
    exact congrArg range (funext (hP.1 i))
  have hpic := isSeifertPicture_window hS h
  have hw : ∀ c, ∀ q ∈ S.win3 c '' M.X,
      vertProj q ∈ (fun q => S.win c (window q)) '' PlaneDiagram.square := fun c => by
    obtain ⟨-, -, -, -, -, -, h, -⟩ := isHalfTwistedBand_image_win3 S M c
    exact h
  have hw' : ∀ {c z}, z ∈ (fun q => S.win c (window q)) '' PlaneDiagram.square →
      |S.winSymm c z 0| ≤ 3 / 4 ∧ |S.winSymm c z 1| ≤ 3 / 4 := fun {c z} hz => by
    rw [image_win_window, S.mem_image_win_iff] at hz
    exact mem_square_iff.1 hz
  have hsq : ∀ {p : E2}, |p 0| ≤ 3 / 4 ∧ |p 1| ≤ 3 / 4 → p ∈ square := fun hp =>
    ⟨hp.1.trans (by norm_num), hp.2.trans (by norm_num)⟩
  -- the middle of a window lies on the diagram, but not on the circles
  have hsurj : Function.Surjective x := fun c => by
    have h0 : S.winSymm c (S.win c 0) = 0 := S.winSymm_win c 0
    have h1 : S.win c 0 ∈ ⋃ i, range (P i) := by
      have h := Set.ext_iff.1 (SeifertPicture.vertProj_image_edge_inter hS c) (S.win c 0)
      rw [hP']
      exact (h.2 ⟨0, ⟨hsq (by norm_num), rfl⟩, rfl⟩).1
    have h2 : S.win c 0 ∉ ⋃ j, S.circle j := fun h => by
      rw [← hS.winSymm_mem_arcs_iff c (h0.symm ▸ hsq (by norm_num)), h0] at h
      exact (M.ρ_pos 0).ne (abs_zero.symm.trans h)
    by_contra hne
    refine h2 ((Set.ext_iff.1 hpic.2.2.2.2.1 (S.win c 0)).2 ⟨h1, fun h => ?_⟩).1
    obtain ⟨p, hp⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hS.win_disjoint fun e => hne ⟨p, e⟩)
      ((S.mem_image_win_iff _ _ _).2 (hsq (hw' hp))) ⟨0, hsq (by norm_num), rfl⟩
  obtain ⟨δ, hδ, hcap, hd, hneg⟩ := CupSystem.exists_discs hcup
  refine ⟨hpic, hP, ?_, δ, fun p => S.win3 (x p) '' M.X, hcap, hd,
    fun i j z w hz hw => mul_pos_of_neg_of_neg (hneg i z hz) (hneg j w hw), fun p => ?_, ?_, ?_⟩
  · rw [hL]
    rintro q (⟨h, -⟩ | h) hq
    · exact h
    · obtain ⟨c, hc⟩ := mem_iUnion.1 h
      obtain ⟨p, rfl⟩ := hsurj c
      exact absurd (hw _ _ (image_mono M.strands_subset hc)) (hq p)
  · refine ⟨_, _, isHalfTwistedBand_image_win3_of_mem S M (x p) fun q hq hq0 =>
      hS.vertProj_mem_of_mem_surface hcup (Or.inr (mem_iUnion.2 ⟨_, hq⟩)) hq0, ?_⟩
    have h3 : S.win3 (x p) '' strands M.ζo M.ζu = _ := congrArg _ (strands_eq M)
    rw [image_union, image_image, image_image] at h3
    refine Eq.trans ?_ (h3.trans (congrArg₂ _ (image_congr fun y _ => S.win3_lift _ _ _)
      (image_congr fun y _ => S.win3_lift _ _ _)))
    rw [hL]
    ext q
    constructor
    · rintro ⟨⟨h0, h1, h2⟩ | h, hq⟩
      · have h3 := hw' hq
        have h4 : 3 / 4 ≤ |S.winSymm (x p) (vertProj q) 1| := not_lt.1 fun h => h2 <|
          mem_iUnion.2 ⟨_, (S.mem_image_win_iff _ _ _).2 ⟨h3.1.trans (by norm_num), h⟩⟩
        rw [S.mem_image_win3_iff, show q 2 = 0 from h0]
        exact (M.mem_strands_iff (q := lift (S.winSymm (x p) (vertProj q)) 0)
          (le_trans (by norm_num) h4)).2
          ⟨h3.2, (hS.winSymm_mem_arcs_iff _ (hsq h3)).2 h1, (M.ζo_eq_zero _ h4).symm⟩
      · obtain ⟨c, hc⟩ := mem_iUnion.1 h
        by_cases hcp : c = x p
        · exact hcp ▸ hc
        · exact absurd (image_mono M.strands_subset hc)
            (hS.notMem_image_win3 hcp (hsq (hw' hq)))
    · exact fun hq => ⟨Or.inr (mem_iUnion.2 ⟨_, hq⟩), hw _ _ (image_mono M.strands_subset hq)⟩
  · rintro j p q ⟨hq, q', hq', rfl⟩
    exact le_antisymm (hcup.le j _ (hδ j ▸ hq)) (M.subset q' hq').2.2.1
  · simp only [hδ]
    exact congrArg _ (hsurj.iUnion_comp fun c => S.win3 c '' M.X).symm

/-- **Which official surfaces are surfaces of the picture.**  Let the circles and the windows of a
valid picture be an official Seifert state of a diagram, and let `L` be the knot of the picture.  An
official surface over it is a surface of the picture exactly when it consists of closed discs that
cap the circles from below, smoothly and at a right angle to the plane, and of the bands of the
model. -/
theorem exists_isCupSystem_iff (hS : S.IsValid M) {L : Knot.Link (𝓡 3) E3 n}
    (hL : L.carrier = S.edge M) (hP : P.IsProjectionOf L) {x : P.crossings → κ}
    (h : IsSeifertState P (fun p q => S.win (x p) !₂[q.1, q.2]) S.circle) {F : Set E3} :
    (∃ cup, IsCupSystem S.circle cup ∧ F = S.surface M cup) ↔
      IsSeifertSurfaceOver P (fun p q => S.win (x p) (window q)) S.circle L F ∧
        ∃ δ : ι → Metric.closedBall (0 : ℂ) 1 → E3,
          (∀ i, Topology.IsEmbedding (δ i) ∧
            δ i '' {z | ‖(z : ℂ)‖ = 1} = (fun q => lift q 0) '' S.circle i) ∧
          Pairwise (fun i j => Disjoint (range (δ i)) (range (δ j))) ∧
          (∀ i (z : Metric.closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ < 1 → δ i z 2 < 0) ∧
          (∀ i, ∀ q ∈ range (δ i),
            Knot.IsSurfaceAt (CupSystem.withWalls (range (δ i)) (S.circle i)) q) ∧
          F = (⋃ i, range (δ i)) ∪ ⋃ c, S.win3 c '' M.X := by
  constructor
  · rintro ⟨cup, hcup, rfl⟩
    obtain ⟨δ, hδ, hcap, hd, hneg⟩ := CupSystem.exists_discs hcup
    obtain rfl : (fun i => range (δ i)) = cup := funext hδ
    exact ⟨isSeifertSurfaceOver hS hcup hL hP h, δ, hcap, hd, hneg,
      (CupSystem.isCupSystem_range_iff hcap hd hneg).1 hcup, rfl⟩
  · rintro ⟨-, δ, hcap, hd, hneg, hs, rfl⟩
    exact ⟨_, (CupSystem.isCupSystem_range_iff hcap hd hneg).2 hs, rfl⟩

/-- **Not every official surface belongs to a picture.**  Two domes over two concentric circles are
an official surface of Seifert's algorithm, but the surface of no valid picture, since cups lie
under the plane. -/
theorem exists_forall_ne_surface : ∃ (P : PlaneDiagram 2) (φ : P.crossings → ℝ × ℝ → E2)
    (C : Fin 2 → Set E2) (L : Knot.Link (𝓡 3) E3 2) (F : Set E3), IsSeifertSurfaceOver P φ C L F ∧
      ∀ {ι κ : Type} (S : SeifertPicture ι κ) (M : BandModel) (cup : ι → Set E3), S.IsValid M →
        IsCupSystem S.circle cup → F ≠ S.surface M cup := by
  have hP := PlaneDiagram.crossings_nestedPlane
  have : IsEmpty Example.nestedPlane.crossings := isEmpty_coe_sort.2 hP
  obtain ⟨L, hL, h0⟩ := Crossingless.exists_isProjectionOf hP 0
  have hpos : ∀ l : Fin 2, ∀ r : ℝ, r ≤ 1 → 0 ≤ (![1, 2] : Fin 2 → ℝ) l * (1 - r) := fun l r hr =>
    mul_nonneg (by fin_cases l <;> simp) (by linarith)
  refine ⟨Example.nestedPlane, isEmptyElim, _, L, ⋃ l, range (NestedDomes.dome ![1, 2] l),
    ⟨Crossingless.isSeifertState hP _, hL, ?_, NestedDomes.dome ![1, 2], isEmptyElim,
      fun i => ⟨NestedDomes.isEmbedding_dome i, NestedDomes.dome_rim i⟩,
      NestedDomes.pairwise_disjoint_dome fun r hr => ?_, fun i j z w hz hw => ?_,
      isEmptyElim, fun _ => isEmptyElim, ?_⟩, fun S M cup hS hcup e => ?_⟩
  · intro p hp _
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    rw [h0]
    rfl
  · simp
    nlinarith [hr.1]
  · have : ∀ l : Fin 2, ∀ z : ℂ, ‖z‖ < 1 → 0 < (![1, 2] : Fin 2 → ℝ) l * (1 - ‖z‖ ^ 2) :=
      fun l z hz => mul_pos (by fin_cases l <;> simp) (by nlinarith [norm_nonneg z])
    exact mul_pos (this i z hz) (this j w hw)
  · rw [iUnion_of_empty (ι := Example.nestedPlane.crossings), union_empty]
  · -- some cup has a point under the plane, and the domes have none
    obtain ⟨δ, hδ, -, -, hneg⟩ := CupSystem.exists_discs hcup
    let z : Metric.closedBall (0 : ℂ) 1 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    have hz : NestedDomes.dome ![1, 2] 0 z ∈ S.surface M cup := e ▸ mem_iUnion.2 ⟨0, z, rfl⟩
    obtain ⟨i⟩ : Nonempty _ := by
      rcases hz with h | h
      · exact ⟨(mem_iUnion.1 h).choose⟩
      · exact ⟨(hS.left_mem (mem_iUnion.1 h).choose).choose⟩
    have h1 : δ i z ∈ S.surface M cup := Or.inl (mem_iUnion.2 ⟨i, hδ i ▸ mem_range_self z⟩)
    rw [← e] at h1
    obtain ⟨l, w, hw⟩ := mem_iUnion.1 h1
    have h2 : (0 : ℝ) ≤ δ i z 2 := hw ▸ hpos l _ (by
      have := mem_closedBall_zero_iff.1 w.2
      nlinarith [norm_nonneg (w : ℂ)])
    exact absurd (hneg i z (by simp [z])) (not_lt.2 h2)

/-- **The surface over a positive diagram.**  Over a positive diagram of a knot, laid out with
straight crossings, lies a knot for which every surface of the proofs is an official surface of
Seifert's algorithm. -/
theorem exists_isSeifertSurfaceOver {C : PD} {o : C.Orientation} {D : PlaneDiagram 1}
    {par step : C.Dart → ℝ} {l : ℝ} (h : IsLayout o D par step l) (M : BandModel) :
    ∃ (L : Knot.Link (𝓡 3) E3 1) (x : D.crossings → C.Crossing),
      ∀ cup, IsCupSystem (layoutPicture o D par step l M).circle cup →
        IsSeifertSurfaceOver D (fun p q => (layoutPicture o D par step l M).win (x p) (window q))
          (layoutPicture o D par step l M).circle L
          ((layoutPicture o D par step l M).surface M cup) := by
  obtain ⟨L, hL, hc⟩ := h.exists_link M
  obtain ⟨x, -, hx⟩ := SeifertPicture.exists_isSeifertPicture h M
  rw [← h.iUnion_circle_diff M] at hc
  exact ⟨L, x, fun cup hcup => isSeifertSurfaceOver (h.isValid M) hcup hc hL hx⟩

end Published3.Links.PictureSurface
