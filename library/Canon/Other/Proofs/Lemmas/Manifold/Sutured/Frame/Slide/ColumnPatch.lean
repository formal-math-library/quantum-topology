import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Ends
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.LevelArcs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.PocketColumn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.PocketEnds

/-!
# The patch at the level above a negative gap

Let a pocket of a line reach no other column. Each of its two ends comes to the line at a level or
edge next to the gap, so one is the arc at the level `hi` above, alone at its patch. Another
crossing at this patch has a level beyond it, so `hi`, and the segment across the column at `hi`
passes it: it is the arc at `hi` of another ray.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.patch_inter_closure_piece_subset`
* `Canon.Sutured.Frame.Slides.IsSlid.patch_inter_discSet_subset`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] [SimplyConnectedSpace N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ}

namespace Slides.IsSlid

variable {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {b : S.Index} {m x₀ : ℝ} {s τ : ℝ} {R : Set N}
  (h : S.IsSlid F₂ G σ ψ φ) (hm₁ : m ∈ S.slopes b)
  (hx₀ : x₀ ∈ Ioo 0 (S.top b)) (hxl : x₀ ∉ S.levels b)
  (hR : F₂.IsPocket φ (S.point b m (5 / 2, x₀)) s τ R)
  (hone : ∀ n ∈ S.slopes b, n ≠ m →
    S.point b n (5 / 2, x₀) ∉ F₂.openPiece φ (S.point b m (5 / 2, x₀)))
  (hown : ∀ b', ∀ m' ∈ S.slopes b', ∀ x ∈ Ioo 0 (S.top b'), x ∉ S.levels b' →
    S.point b' m' (5 / 2, x) ∈ closure R →
    b' = b ∧ ∀ l ∈ S.levels b', l ∉ Ioo (min x x₀) (max x x₀))
include h hm₁ hx₀ hxl hR

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] [SimplyConnectedSpace N] hm₁ hR in
/-- The heights of the gap are on the line. -/
theorem openPiece_eq_of_mem_gap {n : ℝ} (hn₁ : n ∈ S.slopes b) {l x : ℝ}
    (hl : l ∈ Icc 0 (S.top b))
    (hadj : ∀ k ∈ S.levels b, k ∉ Ioo (min l x₀) (max l x₀))
    (hx : x ∈ Ioo (min l x₀) (max l x₀)) :
    x ∈ Ioo 0 (S.top b) ∧ x ∉ S.levels b ∧
      F₂.openPiece φ (S.point b n (5 / 2, x)) = F₂.openPiece φ (S.point b n (5 / 2, x₀)) := by
  have hxI : x ∈ Ioo 0 (S.top b) :=
    ⟨(le_min hl.1 hx₀.1.le).trans_lt hx.1, hx.2.trans_le (max_le hl.2 hx₀.2.le)⟩
  refine ⟨hxI, fun hk => hadj x hk hx, h.openPiece_point_eq hn₁ hxI hx₀ fun k hk hkI => ?_⟩
  rcases le_total l x₀ with hlx | hlx
  · rw [min_eq_left hlx, max_eq_right hlx] at hx hadj
    rw [min_eq_left hx.2.le, max_eq_right hx.2.le] at hkI
    exact hadj k hk ⟨hx.1.trans_le hkI.1, hkI.2.lt_of_ne fun e => hxl (e ▸ hk)⟩
  · rw [min_eq_right hlx, max_eq_left hlx] at hx hadj
    rw [min_eq_right hx.1.le, max_eq_left hx.1.le] at hkI
    exact hadj k hk ⟨hkI.1.lt_of_ne fun e => hxl (e ▸ hk), hkI.2.trans_lt hx.2⟩

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] [SimplyConnectedSpace N] hR in
/-- A line comes to the levels and the edge next to its gap. -/
theorem point_mem_closure_line {l : ℝ} (hl : l ∈ S.levels b ∨ l = 0)
    (hadj : ∀ k ∈ S.levels b, k ∉ Ioo (min l x₀) (max l x₀)) :
    S.point b m (5 / 2, l) ∈ closure (F₂.openPiece φ (S.point b m (5 / 2, x₀))) := by
  have htop := S.top_mem_Ioo b
  have hlI : l ∈ Icc 0 (S.top b) := hl.elim
    (fun hl => ⟨(S.level_mem_Ioc hl).1.le, (S.level_mem_Ioc hl).2⟩)
    fun hl => ⟨hl.ge, hl ▸ htop.1.le⟩
  have hne : l ≠ x₀ := fun e =>
    hl.elim (fun hl => hxl (e ▸ hl)) fun hl => hx₀.1.ne' (e.symm.trans hl)
  have hcl : l ∈ closure (Ioo (min l x₀) (max l x₀)) := by
    rw [closure_Ioo (min_lt_max.2 hne).ne]
    exact ⟨min_le_left _ _, le_max_left _ _⟩
  have hmaps : MapsTo (fun x => S.point b m (5 / 2, x)) (Ioo (min l x₀) (max l x₀))
      (F₂.openPiece φ (S.point b m (5 / 2, x₀))) := fun x hx => by
    obtain ⟨hxI, hxlev, heq⟩ := h.openPiece_eq_of_mem_gap hx₀ hxl hm₁ hlI hadj hx
    rw [← heq]
    exact mem_openPiece ⟨h.point_mem hm₁ (S.mem_slidStrip ⟨hxI.1.le, by linarith [hxI.2, htop.2]⟩),
      point_mem_openCut hm₁ hxI hxlev⟩
  have hst : ((5 / 2 : ℝ), l) ∈ slidStrip (S.shape b) m :=
    S.mem_slidStrip ⟨hlI.1, by linarith [hlI.2, htop.2]⟩
  exact closure_mono hmaps.image_subset (mem_closure_image (f := fun x => S.point b m (5 / 2, x))
    (((S.chart b).continuousAt ((S.isSlideChart b).box_subset
      ((S.isSlideChart b).slidRay_mem hm₁ hst).1)).comp
      (f := fun x => slidRay (S.shift b) m (5 / 2, x))
      (((continuous_slidRay (S.isSlideChart b).contDiff_profile.continuous m).comp
        (by fun_prop)).continuousAt)) hcl)

include hone hown

/-- At a patch a point at a level leads across the column to the line. -/
theorem across_mem_patch {b' : S.Index} {n l : ℝ} (hn₁ : n ∈ S.slopes b')
    (hl : l ∈ S.levels b') {x : N}
    (hmem : S.point b' n (5 / 2, l) ∈ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x) :
    b' = b ∧ n ∈ S.slopes b ∧ l ∈ S.levels b ∧
      (∀ k ∈ S.levels b, k ∉ Ioo (min l x₀) (max l x₀)) ∧
      (fun u : ℝ => S.chart b ((⟨u, 5 / 2⟩ : ℂ), l)) '' uIcc (-m * (5 / 2)) (-n * (5 / 2)) ⊆
        connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x := by
  have hmR := (connectedComponentIn_subset _ _ hmem).1
  obtain ⟨rfl, hadj⟩ := h.eq_and_notMem_Ioo hn₁ (.inl hl) hR hown hmR
  refine ⟨rfl, hn₁, hl, hadj, ?_⟩
  have he := S.isSlideChart b'
  have hl1 : l ∈ Icc (0 : ℝ) 1 :=
    ⟨(S.level_mem_Ioc hl).1.le, by linarith [(S.level_mem_Ioc hl).2, (S.top_mem_Ioo b').2]⟩
  have hsub : (fun u : ℝ => S.chart b' ((⟨u, 5 / 2⟩ : ℂ), l)) ''
      uIcc (-m * (5 / 2)) (-n * (5 / 2)) ⊆ closure R ∩ φ ⁻¹' {1} := fun w hw => by
    refine ⟨h.across_level_subset_closure hm₁ hn₁ hx₀ hxl (.inl hl) hR hone hown hmR hw, ?_⟩
    obtain ⟨u, hu, rfl⟩ := hw
    obtain ⟨hbox, hu'⟩ := across_mem_slideBox hm₁ hn₁ hu hl1
    exact (he.sheet_iff _ hbox hl1.1).2 ((he.levels l hl1 u hu').2 hl)
  rw [connectedComponentIn_eq hmem]
  exact (isPreconnected_uIcc.image _
    (continuousOn_across hm₁ hn₁ hl1)).subset_connectedComponentIn
    ⟨_, right_mem_uIcc, (point_eq_chart n l).symm⟩ hsub

variable (hleast : F.IsLeast φ) (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ)
  (hP : P.IsTaut) (hne : P.sutures.Nonempty) (hE : IsConnected P.edge)
  (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
  (hslopes : ∀ b, (S.slopes b).Nonempty)
  (hplanar : ∀ b, ∀ z ∈ S.baseSquare b, φ z = 1 →
    (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
  (hcollar : ∀ b, ∃ m₀ H, F.IsSquareCollar φ (S.baseSquare b)
    (S.chart b '' {p | p.1.im = 0 ∧ p.1.re ∈ Icc 1 (S.reach b) ∧ p.2 = S.arc b p.1.re})
    (S.belowTop b m₀ ∪ S.topArc b m₀) (S.topArc b m₀) H)
include hleast hN hm hP hne hE hinc hslopes hplanar hcollar

omit hplanar in
/-- The ends of the pocket come to the line at a level or the edge next to its gap. -/
theorem exists_mem_end {n : ℕ} {arc part : Fin n → Set N}
    (A : F₂.HasOuterParts φ (S.point b m (5 / 2, x₀)) arc part) {w : Set N}
    (hw : F₂.IsPocketEnd φ (S.point b m (5 / 2, x₀)) R arc w) :
    ∃ l, (∀ k ∈ S.levels b, k ∉ Ioo (min l x₀) (max l x₀)) ∧ S.point b m (5 / 2, l) ∈ w ∧
      ((l ∈ S.levels b ∧ ∃ j, w = arc j ∧ ∀ x ∈ arc j, ∀ k,
        arc k ⊆ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x → k = j) ∨ l = 0) := by
  set z := S.point b m (5 / 2, x₀)
  have hφ := h.isSheet
  rcases hw with ⟨j, rfl, honly⟩ | ⟨g, hg, rfl, hedge, hneg, hgK, hlow, -, hgR, hsheet, hopen⟩
  · obtain ⟨p, hp⟩ := (A.isConnected_arc j).nonempty
    have hpK : p ∈ closure (F₂.openPiece φ z) ∩ φ ⁻¹' {1} :=
      ⟨A.arc_subset_closure j hp, A.eq_one_of_mem_arc hp⟩
    have hpC : p ∈ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) p :=
      mem_connectedComponentIn (hR.arc_subset_patches hφ A j hp)
    have hpd : p ∈ discSet P F₂.core F₂.disc :=
      A.part_subset_discSet j (A.arc_subset_part j hp)
    have honly' : connectedComponentIn (closure R ∩ φ ⁻¹' {1}) p ∩ closure (F₂.openPiece φ z) ⊆
        connectedComponentIn (discSet P F₂.core F₂.disc ∩ φ ⁻¹' {1}) p := fun y hy => by
      obtain ⟨k, hk, hkC⟩ := hR.exists_arc_of_mem_patch hφ A hy.1 hy.2
      obtain rfl := honly p hp k hkC
      exact (A.isConnected_arc k).isPreconnected.subset_connectedComponentIn
        (F := discSet P F₂.core F₂.disc ∩ φ ⁻¹' {1}) hp (fun v hv =>
          ⟨A.part_subset_discSet k (A.arc_subset_part k hv), A.eq_one_of_mem_arc hv⟩) hk
    obtain ⟨b', n, hn₁, l, hl, hmem, -⟩ := h.exists_level_mem_patch hleast hm hslopes
      hcollar hR hN hP hne hE hinc hpK honly' ⟨hpC, hpd⟩
    obtain ⟨rfl, hn₁, hl, hadj, hsub⟩ := h.across_mem_patch hm₁ hx₀ hxl hR hone hown hn₁ hl hmem
    have hml := hsub ⟨_, left_mem_uIcc, rfl⟩
    simp only [← point_eq_chart] at hml
    obtain ⟨k, hk, hkC⟩ := hR.exists_arc_of_mem_patch hφ A hml
      (h.point_mem_closure_line hm₁ hx₀ hxl (.inl hl) hadj)
    obtain rfl := honly p hp k hkC
    exact ⟨l, hadj, hk, .inl ⟨hl, k, rfl, honly⟩⟩
  · obtain ⟨b', n, hn₁, hnmem⟩ := h.exists_bottom_of_band hleast hm hslopes hcollar hg
      hedge hneg (hgK.ge.trans inter_subset_right) (fun v hv => hlow (mem_image_of_mem g hv))
      hgR hsheet hopen
    obtain ⟨rfl, hadj⟩ := h.eq_and_notMem_Ioo hn₁ (.inr rfl) hR hown hnmem.2
    refine ⟨0, hadj, ?_, .inr rfl⟩
    have hKm := h.point_mem_closure_line hm₁ hx₀ hxl (.inr rfl) hadj
    have he := S.isSlideChart b'
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    set J := (fun u : ℝ => S.chart b' ((⟨u, 5 / 2⟩ : ℂ), (0 : ℝ))) ''
      uIcc (-m * (5 / 2)) (-n * (5 / 2))
    have hJ : ∀ v ∈ J, v ∈ P.edge ∧ φ v ≠ 1 := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨hbox, hu'⟩ := across_mem_slideBox hm₁ hn₁ hu h0
      exact ⟨(he.isLevelChart.eq_zero_iff _ (he.box_subset hbox)).2 rfl, fun h1 =>
        (he.top_mem.2 0 ((he.levels 0 h0 u hu').1 ((he.sheet_iff _ hbox le_rfl).1 h1))).1.false⟩
    have hJm : S.point b' m (5 / 2, 0) ∈ J := ⟨_, left_mem_uIcc, (point_eq_chart m 0).symm⟩
    have hJn : S.point b' n (5 / 2, 0) ∈ J := ⟨_, right_mem_uIcc, (point_eq_chart n 0).symm⟩
    by_cases hhit : ∃ v ∈ J, v ∈ g '' {v | ‖v‖ = 1 ∧ 0 ≤ v.im}
    · obtain ⟨_, ⟨u, hu, rfl⟩, hv⟩ := hhit
      have hvK := (hgK.ge hv).2
      obtain ⟨e, he', rfl⟩ := h.exists_ray_of_across hm₁ hn₁ hu h0
        (closure_minimal (fun y hy => (F₂.openPiece_subset φ z hy).1)
          F₂.isCompact_discSet.isClosed hvK)
      simp only [← point_eq_chart] at hvK hv
      rcases eq_or_ne e m with rfl | hem
      · exact hv
      obtain ⟨x, hxx, hx⟩ := mem_closure_iff_nhds.1
        (h.exists_beside he' (.inr rfl) hR.core_free hvK) (Iio x₀) (Iio_mem_nhds hx₀.1)
      refine absurd ?_ (hone e he' hem)
      rw [← openPiece_eq hx.2.2, (h.openPiece_eq_of_mem_gap hx₀ hxl he'
        (left_mem_Icc.2 (S.top_mem_Ioo b').1.le) hadj
        (by rw [min_eq_left hx₀.1.le, max_eq_right hx₀.1.le]; exact ⟨hx.1.1, hxx⟩)).2.2]
      exact mem_openPiece ⟨h.point_mem he' (S.mem_slidStrip ⟨hx₀.1.le,
        by linarith [hx₀.2, (S.top_mem_Ioo b').2]⟩), point_mem_openCut he' hx₀ hxl⟩
    · push Not at hhit
      obtain ⟨V, hV, hVe⟩ := hg.exists_isOpen_inter_eq P.hasPlaneCharts_edge
        fun v hv => (hedge (mem_image_of_mem g hv)).1
      have hin : ∀ v ∈ J, v ∈ g '' closedBall 0 1 → v ∈ V := by
        rintro v hv ⟨w, hw, rfl⟩
        rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h1 | h1
        · exact (hVe.ge (mem_image_of_mem g (mem_ball_zero_iff.2 h1))).2
        · refine absurd (le_total 0 w.im) (not_or.2 ⟨fun h2 => hhit _ hv ⟨w, ⟨h1, h2⟩, rfl⟩,
            fun h2 => (hJ _ hv).2 (hlow ⟨w, ⟨h1, h2⟩, rfl⟩)⟩)
      refine hgK.le ⟨?_, hKm⟩
      by_contra hout
      obtain ⟨v, hv, hvV, hvg⟩ := (isPreconnected_uIcc.image _
          (continuousOn_across hm₁ hn₁ h0)) V (g '' closedBall 0 1)ᶜ hV
        hg.isCompact_image.isClosed.isOpen_compl
        (fun v hv => (em (v ∈ g '' closedBall 0 1)).imp (hin v hv) id)
        ⟨_, hJn, hin _ hJn hnmem.1⟩ ⟨_, hJm, hout⟩
      exact hvg (image_mono ball_subset_closedBall (hVe.le ⟨(hJ v hv).1, hvV⟩))

omit hplanar in
/-- The arc at `hi` is alone at its patch. -/
theorem patch_inter_closure_piece_subset (hn : P.HasNormalRim φ)
    (hchild : ∀ Q, P.IsChild φ Q → Q.IsTaut ∧ Q.sutures.Nonempty) {hi : ℝ}
    (hhi : hi ∈ S.levels b) (hlt : x₀ < hi) (hgap : ∀ k ∈ S.levels b, k ∉ Ico x₀ hi) :
    connectedComponentIn (closure R ∩ φ ⁻¹' {1}) (S.point b m (5 / 2, hi)) ∩
        closure (F₂.openPiece φ (S.point b m (5 / 2, x₀))) ⊆ S.levelArc F₂ φ b m hi := by
  have hφ := h.isSheet
  have hpos := h.isTransversal
  obtain ⟨n, arc, part, h1, h2, h3, h4, h5, h6, -⟩ := hR.exists_outer_parts hφ hpos
  have A : F₂.HasOuterParts φ (S.point b m (5 / 2, x₀)) arc part :=
    ⟨h1, fun j => (h2 j).1, fun j => (h2 j).2.1, h3, h4, h5, h6⟩
  obtain ⟨u, v, huv, hint, hendu, hendv⟩ :=
    hR.exists_ends hφ hpos A hN hn hP hne hE hm hinc hchild
  -- two heights next to the gap, not both below
  have hbelow : ∀ l l', (∀ k ∈ S.levels b, k ∉ Ioo (min l x₀) (max l x₀)) →
      (∀ k ∈ S.levels b, k ∉ Ioo (min l' x₀) (max l' x₀)) → (l ∈ S.levels b ∨ l = 0) →
      (l' ∈ S.levels b ∨ l' = 0) → l < x₀ → l' < x₀ → l = l' := by
    intro l l' hadj hadj' hl hl' hlx hlx'
    rw [min_eq_left hlx.le, max_eq_right hlx.le] at hadj
    rw [min_eq_left hlx'.le, max_eq_right hlx'.le] at hadj'
    rcases lt_trichotomy l l' with hll | rfl | hll
    · rcases hl' with hl' | hl'
      · exact absurd ⟨hll, hlx'⟩ (hadj l' hl')
      · rcases hl with hl | hl
        · linarith [(S.level_mem_Ioc hl).1]
        · exact hl.trans hl'.symm
    · rfl
    · rcases hl with hl | hl
      · exact absurd ⟨hll, hlx⟩ (hadj' l hl)
      · rcases hl' with hl' | hl'
        · linarith [(S.level_mem_Ioc hl').1]
        · exact hl.trans hl'.symm
  have hend : ∀ w ∈ ({u, v} : Set (Set N)), _ := fun w hw =>
    h.exists_mem_end hm₁ hx₀ hxl hR hone hown hleast hN hm hP hne hE hinc hslopes hcollar
      A (w := w) (hw.elim (fun e => e ▸ hendu) fun e => (mem_singleton_iff.1 e) ▸ hendv)
  obtain ⟨j, hj, honly⟩ : ∃ j, S.point b m (5 / 2, hi) ∈ arc j ∧ ∀ x ∈ arc j, ∀ k,
      arc k ⊆ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x → k = j := by
    by_contra hno
    have hlow : ∀ w ∈ ({u, v} : Set (Set N)), ∃ l < x₀,
        (∀ k ∈ S.levels b, k ∉ Ioo (min l x₀) (max l x₀)) ∧ S.point b m (5 / 2, l) ∈ w ∧
        ((l ∈ S.levels b ∧ ∃ j, w = arc j) ∨ l = 0) := by
      intro w hw
      obtain ⟨l, hadj, hmem, ⟨hl, j, rfl, honly⟩ | hl⟩ := hend w hw
      · refine ⟨l, not_le.1 fun hge => hno ?_, hadj, hmem, .inl ⟨hl, j, rfl⟩⟩
        obtain rfl : l = hi := by
          rcases lt_trichotomy l hi with hlh | rfl | hlh
          · exact absurd ⟨hge, hlh⟩ (hgap l hl)
          · rfl
          · refine absurd ?_ (hadj hi hhi)
            rw [min_eq_right hge, max_eq_left hge]
            exact ⟨hlt, hlh⟩
        exact ⟨j, hmem, honly⟩
      · exact ⟨l, hl ▸ hx₀.1, hadj, hmem, .inr hl⟩
    obtain ⟨l, hlx, hadj, hmem, hcase⟩ := hlow u (by simp)
    obtain ⟨l', hlx', hadj', hmem', hcase'⟩ := hlow v (by simp)
    obtain rfl := hbelow l l' hadj hadj' (hcase.imp And.left id) (hcase'.imp And.left id) hlx hlx'
    rcases hcase with ⟨hl, j, rfl⟩ | hl
    · rcases hcase' with ⟨-, k, rfl⟩ | hl'
      · refine huv (congrArg arc ?_)
        by_contra hjk
        exact disjoint_left.1 (A.disjoint hjk) (A.arc_subset_part j hmem)
          (A.arc_subset_part k hmem')
      · exact (S.level_mem_Ioc hl).1.ne' hl'
    · have hst := S.mem_slidStrip (b := b) (m := m) (x := l) ⟨hl.ge, hl.le.trans zero_le_one⟩
      have h0 := (S.mem_levels_of_two_le hm₁ hst (by norm_num)).1 (hint ⟨hmem, hmem'⟩)
      exact (S.level_mem_Ioc h0).1.ne' hl
  rintro y ⟨hy, hyK⟩
  obtain ⟨k, hk, hkC⟩ := hR.exists_arc_of_mem_patch hφ A hy hyK
  obtain rfl := honly _ hj k hkC
  exact (A.isConnected_arc k).isPreconnected.subset_connectedComponentIn
    (F := discSet P F₂.core F₂.disc ∩ φ ⁻¹' {1}) hj (fun v hv =>
      ⟨A.part_subset_discSet k (A.arc_subset_part k hv), A.eq_one_of_mem_arc hv⟩) hk

/-- **The patch at the level above a negative gap meets the discs in the arcs at this level.** -/
theorem patch_inter_discSet_subset (hret : S.NoReturn) (hn : P.HasNormalRim φ)
    (hchild : ∀ Q, P.IsChild φ Q → Q.IsTaut ∧ Q.sutures.Nonempty) {hi : ℝ}
    (hhi : hi ∈ S.levels b) (hlt : x₀ < hi) (hgap : ∀ k ∈ S.levels b, k ∉ Ico x₀ hi) :
    ∀ z ∈ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) (S.point b m (5 / 2, hi)) ∩
        discSet P F₂.core F₂.disc, ∃ m' ∈ S.slopes b, z ∈ S.levelArc F₂ φ b m' hi := by
  rintro z ⟨hzX, hzd⟩
  have hadj : ∀ k ∈ S.levels b, k ∉ Ioo (min hi x₀) (max hi x₀) := fun k hk hkI => by
    rw [min_eq_right hlt.le, max_eq_left hlt.le] at hkI
    exact hgap k hk (Ioo_subset_Ico_self hkI)
  set p := S.point b m (5 / 2, hi)
  have hpK := h.point_mem_closure_line hm₁ hx₀ hxl (.inl hhi) hadj
  have hpX : p ∈ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) p :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, hzX⟩)
  have hK := h.patch_inter_closure_piece_subset hm₁ hx₀ hxl hR hone hown hleast hN hm hP hne hE
    hinc hslopes hcollar hn hchild hhi hlt hgap
  obtain ⟨b', n, hn₁, l, hl, hmem, hsep⟩ := h.exists_level_mem_patch hleast hm hslopes
    hcollar hR hN hP hne hE hinc (p := p) ⟨hpK, (connectedComponentIn_subset _ _ hpX).2⟩ hK
    ⟨hzX, hzd⟩
  obtain ⟨rfl, hn₁, hl, hadj', hsub⟩ := h.across_mem_patch hm₁ hx₀ hxl hR hone hown hn₁ hl hmem
  have hml := hsub ⟨_, left_mem_uIcc, rfl⟩
  simp only [← point_eq_chart] at hml
  have hlst : l ∈ Icc (0 : ℝ) 1 :=
    ⟨(S.level_mem_Ioc hl).1.le, by linarith [(S.level_mem_Ioc hl).2, (S.top_mem_Ioo b').2]⟩
  obtain rfl : l = hi := (h.eq_of_point_mem_levelArc hplanar hret hm₁ hhi hm₁ hlst
    (hK ⟨hml, h.point_mem_closure_line hm₁ hx₀ hxl (.inl hl) hadj'⟩)).2
  obtain ⟨_, ⟨u, hu, rfl⟩, hA⟩ := hsep _ (isPreconnected_uIcc.image _
    (continuousOn_across hm₁ hn₁ hlst)) hsub ⟨_, left_mem_uIcc, (point_eq_chart m l).symm⟩
    ⟨_, right_mem_uIcc, (point_eq_chart n l).symm⟩
  obtain ⟨e, he, rfl⟩ := h.exists_ray_of_across hm₁ hn₁ hu hlst
    (connectedComponentIn_subset _ _ hA).1
  simp only [← point_eq_chart] at hA
  refine ⟨e, he, ?_⟩
  show z ∈ connectedComponentIn _ _
  rw [← connectedComponentIn_eq hA]
  exact mem_connectedComponentIn ⟨hzd, (connectedComponentIn_subset _ _ hzX).2⟩

end Slides.IsSlid

end Canon.Sutured.Frame

end
