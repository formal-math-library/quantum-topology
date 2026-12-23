import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Canon.Other.Proofs.Lemmas.Manifold.Regular.PairArcs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.EdgeTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.SheetPart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerPattern
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.EdgeAdapted

/-!
# The cornered cut has circles for sutures and surfaces for edges

About a point of a seam the sheets, the edge of the piece and the two parts are half planes of
three coordinates. So the seams and the sutures of both patterns are circles, bent where an old
suture runs into a seam, and the edges of both patterns are surfaces, bent at the seams: above
the small height the sheets are graphs over the sheet of the piece.

Original definition: the cut with corners in the level argument for the genus bound in zero surgery.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsThin.hasArcs_seam`
* `Canon.Sutured.CutCollar.Bounds.IsThin.exists_circle_sutures`
* `Canon.Sutured.CutCollar.Bounds.IsThin.hasPlaneCharts_edge`
-/

noncomputable section

open Set Function Topology Filter Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon

/-- Where a set agrees with a surface on an open set it has charts to the plane. -/
theorem exists_planeChart_of_inter_eq {X : Type*} [TopologicalSpace X] {S T O : Set X}
    (hT : HasPlaneCharts T) (hO : IsOpen O) (hST : S ∩ O = T ∩ O) (x : S) (hx : x.1 ∈ O) :
    ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source := by
  have hD : IsOpen (Subtype.val ⁻¹' O : Set T) := hO.preimage continuous_subtype_val
  obtain ⟨g, hg, hgv⟩ := exists_isOpenEmbedding_of_inter_eq hO hST
    hD.isOpenEmbedding_subtypeVal fun d => d.2
  let d : (Subtype.val ⁻¹' O : Set T) := ⟨⟨x.1, (hST.subset ⟨x.2, hx⟩).1⟩, hx⟩
  have hxd : g d = x := Subtype.ext (hgv d)
  have : Nonempty (Subtype.val ⁻¹' O : Set T) := ⟨d⟩
  obtain ⟨e, he⟩ := hT.of_isOpenEmbedding hD.isOpenEmbedding_subtypeVal d
  refine ⟨(hg.toOpenPartialHomeomorph g).symm.trans e, ?_⟩
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, mem_inter_iff,
    mem_preimage]
  refine ⟨by rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact ⟨d, hxd⟩, ?_⟩
  rwa [← hxd, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

namespace Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- Off the edge the sheet is a surface. -/
theorem Piece.IsSheet.hasPlaneCharts_sheet (hφ : P.IsSheet φ) :
    HasPlaneCharts {x | x ∈ P.sheet φ ∧ 0 < P.height x} := by
  have hre : Continuous fun x => (φ x).re :=
    Complex.continuous_re.comp hφ.contMDiff.continuous
  let O : TopologicalSpace.Opens N := ⟨{x | 0 < P.height x ∧ 0 < (φ x).re},
    (isOpen_lt continuous_const P.continuous_height).inter (isOpen_lt continuous_const hre)⟩
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x : O => (φ x).im :=
    hφ.contMDiff_im.comp contMDiff_subtype_val
  have h1 : ∀ x : O, (φ x).im = 0 → φ x = 1 := fun x h =>
    hφ.eq_one_of_im_eq_zero x.2.1.le h x.2.2.le
  have hreg : ∀ x : O, (φ x).im = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x : O => (φ x).im) x ≠ 0 :=
    fun x hx h0 => hφ.regular x x.2.1.le (h1 x hx) <| ContinuousLinearMap.ext fun u => by
      have h := (((hφ.contMDiff_im x).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
        ((contMDiff_subtype_val (U := O) x).mdifferentiableAt (by simp :
          (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt).mfderiv
      rw [mfderiv_subtypeVal_opens] at h
      exact (DFunLike.congr_fun (h.symm.trans h0) u).trans rfl
  obtain ⟨cs, -⟩ := exists_isSurfaceIn_zeros hq hreg
  have hY : HasPlaneCharts {x : O // (φ x).im = 0} := hasPlaneCharts_of_chartedSpace_euclidean
  let e : {x | x ∈ P.sheet φ ∧ 0 < P.height x} ≃ₜ {x : O // (φ x).im = 0} :=
    { toFun := fun x => ⟨⟨x.1, x.2.2, by rw [x.2.1.2]; norm_num⟩, by simp [x.2.1.2]⟩
      invFun := fun x => ⟨x.1.1, ⟨x.1.2.1.le, h1 x.1 x.2⟩, x.1.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact hY.of_isOpenEmbedding e.isOpenEmbedding

omit [IsManifold (𝓡 3) ∞ N] in
/-- The seams of a cornered cut are compact. -/
theorem Piece.isCompact_seam_cornerCut (hφ : P.IsSheet φ) (c ε : ℝ) :
    IsCompact (seam P.pattern (P.cornerCut φ c ε)) :=
  P.isCompact_edge.inter_right
    ((isClosed_cornerCut_side hφ false).inter (isClosed_cornerCut_side hφ true))

variable [T2Space N] {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ}

namespace CutCollar.Bounds.IsThin

variable (hB : B.IsThin c ε) (hφ : P.IsSheet φ)
include hB hφ

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- **The cut at a seam.** In coordinates about a point of a seam the edge of the piece is `v = 0`,
the side is `0 ≤ v`, and there the parts are the two sides of `u = 0`. -/
theorem exists_seamChart {ρ : ℝ → P.rim φ} (hρ : IsOpenEmbedding ρ)
    {s₀ : Ioo (-1 : ℝ) 1} (hs₀ : |s₀.1| = C.wall (ε / c)) :
    ∃ Ψ : ℝ × ℝ × ℝ → N, IsOpenEmbedding Ψ ∧ Ψ 0 = (C.window (ρ 0, s₀)).1 ∧
      ∀ a u v : ℝ, (Ψ (a, u, v) ∈ P.edge ↔ v = 0) ∧
        (∀ b, Ψ (a, u, v) ∈ (P.cornerCut φ c ε b).side ↔ 0 ≤ v ∧ bif b then u ≤ 0 else 0 ≤ u) ∧
        ∃ s : Ioo (-1 : ℝ) 1, 0 < s₀.1 * s.1 ∧ Ψ (a, u, 0) = (C.window (ρ a, s)).1 := by
  have hd := C.depth_pos
  have h0 : C.depth * (0 : ℝ) ≤ c := by simpa using hB.height_pos.le
  have hW := C.wallAt_eq (ε := ε) h0
  have hne := hB.seam_param_ne hs₀
  obtain ⟨δ, hδ, hsd⟩ : ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ s₀.1 = δ * C.wallAt c ε 0 := by
    rcases hne.lt_or_gt with h | h
    · exact ⟨-1, Or.inr rfl, by rw [hW, ← hs₀, abs_of_neg h]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [hW, ← hs₀, abs_of_pos h]; ring⟩
  obtain ⟨Ψ, hΨ, hΨ0, hΨp⟩ := hB.exists_wallChart hφ hρ hδ (s₀ := s₀) (t₀ := ⟨0, by norm_num⟩)
    le_rfl (by simpa using mul_pos two_pos hB.height_pos) hsd
  refine ⟨Ψ, hΨ, hΨ0.trans (C.collar_zero _), fun a u v => ?_⟩
  obtain ⟨s, t, he, -, -, -, hz, hside⟩ := hΨp a u v
  obtain ⟨h0t, h0t'⟩ := hz rfl
  refine ⟨?_, fun b => ?_, ?_⟩
  · rw [he, ← h0t']
    show P.height (C.collar _) = 0 ↔ _
    rw [C.height_collar, mul_eq_zero, or_iff_right hd.ne']
  · rw [he]
    refine ⟨fun h => ?_, fun h => (hside (h0t.2 h.1) b).2 h.2⟩
    have ht : 0 ≤ t.1 := by
      have := h.1
      rw [show (C.collar (C.window (ρ a, s), t) ∈ P.side) = (0 ≤ P.height _) from rfl,
        C.height_collar] at this
      exact nonneg_of_mul_nonneg_right this hd
    exact ⟨h0t.1 ht, (hside ht b).1 h⟩
  · obtain ⟨s', t', he', hs', -, -, hz', -⟩ := hΨp a u 0
    refine ⟨s', ?_, ?_⟩
    · rw [hsd, hW, mul_right_comm, mul_comm]
      exact mul_pos (C.wall_pos_lt (div_pos hB.width_pos hB.height_pos) hB.div_le_width).1 hs'
    · rw [he', ← C.collar_zero (C.window (ρ a, s'))]
      exact congrArg (fun t => C.collar (C.window (ρ a, s'), t))
        (Subtype.ext ((hz' rfl).2.2 rfl))

/-- The seams are curves. -/
theorem hasArcs_seam : HasArcs ↥(seam P.pattern (P.cornerCut φ c ε)) := fun ⟨y, hy⟩ => by
  obtain ⟨l, s, hs, rfl⟩ := (hB.mem_seam_iff hφ).1 hy
  obtain ⟨ρ, hρ, hρ0, -⟩ := hφ.exists_rimArc l finite_empty
  obtain ⟨Ψ, hΨ, hΨ0, hΨp⟩ := hB.exists_seamChart hφ hρ hs
  have hh : IsEmbedding fun a : ℝ => (a, ((0 : ℝ), (0 : ℝ))) :=
    LeftInverse.isEmbedding (f := Prod.fst) (fun _ => rfl) continuous_fst
      (continuous_id.prodMk continuous_const)
  obtain ⟨g, hg, hgv⟩ := exists_isOpenEmbedding_section hΨ hh
    (S := seam P.pattern (P.cornerCut φ c ε)) fun ⟨a, u, v⟩ => by
      obtain ⟨he, hb, -⟩ := hΨp a u v
      show (Ψ (a, u, v) ∈ P.edge ∧ _ ∧ _) ↔ _
      rw [he, hb false, hb true]
      refine ⟨fun ⟨hv, h1, h2⟩ => ⟨a, ?_⟩, ?_⟩
      · rw [le_antisymm h2.2 h1.2, hv]
      · rintro ⟨a', h⟩
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        simp
  refine ⟨g, hg, 0, Subtype.ext ?_⟩
  rw [hgv, show ((0 : ℝ), ((0 : ℝ), (0 : ℝ))) = 0 from rfl, hΨ0, hρ0]

omit [T2Space N] in
/-- The sutures of both patterns are curves. -/
theorem hasArcs_cornerCut_sutures (b : Bool) :
    HasArcs ↥(P.cornerCut φ c ε b).sutures := fun ⟨x, hx⟩ => by
  set S := (P.cornerCut φ c ε b).sutures
  by_cases hm : x ∈ seam P.pattern (P.cornerCut φ c ε)
  · obtain ⟨l, s, hs, rfl⟩ := (hB.mem_seam_iff hφ).1 hm
    suffices ∃ (ρ : ℝ → P.rim φ) (Ψ : ℝ × ℝ × ℝ → N) (h : ℝ → ℝ × ℝ × ℝ), IsOpenEmbedding ρ ∧
        IsOpenEmbedding Ψ ∧ Ψ 0 = (C.window (ρ 0, s)).1 ∧ ρ 0 = l ∧ IsEmbedding h ∧ h 0 = 0 ∧
        ∀ w, Ψ w ∈ S ↔ w ∈ range h by
      obtain ⟨ρ, Ψ, h, -, hΨ, hΨ0, hρ0, hh, hh0, hiff⟩ := this
      obtain ⟨g, hg, hgv⟩ := exists_isOpenEmbedding_section hΨ hh hiff
      exact ⟨g, hg, 0, Subtype.ext (by rw [hgv, hh0, hΨ0, hρ0])⟩
    by_cases hl : P.sign l.1 = 0
    · obtain ⟨ρ, hρ, hρ0, hρs⟩ := hφ.exists_rimArc_sign hl
      obtain ⟨Ψ, hΨ, hΨ0, hΨp⟩ := hB.exists_seamChart hφ hρ hs
      set β : ℝ := bif b then -1 else 1 with hβ
      have hne := hB.seam_param_ne hs
      set κ : ℝ := β * (if 0 < s.1 then 1 else -1) with hκ
      have hββ : β * β = 1 := by cases b <;> simp [β]
      have hκκ : κ * κ = 1 := by
        rw [hκ]; split_ifs <;> linear_combination hββ
      have hu : ∀ u, (bif b then u ≤ 0 else 0 ≤ u) ↔ 0 ≤ β * u := fun u => by
        cases b <;> simp [β]
      let h : ℝ → ℝ × ℝ × ℝ := fun w => (κ * max w 0, β * max (-w) 0, 0)
      have hh : IsEmbedding h := by
        refine LeftInverse.isEmbedding (f := fun p : ℝ × ℝ × ℝ => κ * p.1 - β * p.2.1) (fun w => ?_)
          (by fun_prop) (by fun_prop)
        show κ * (κ * max w 0) - β * (β * max (-w) 0) = w
        rw [← mul_assoc, hκκ, ← mul_assoc, hββ, one_mul, one_mul]
        rcases le_total 0 w with hw | hw <;> simp [hw]
      refine ⟨ρ, Ψ, h, hρ, hΨ, hΨ0, hρ0, hh, by simp [h, Prod.ext_iff], fun ⟨a, u, v⟩ => ?_⟩
      obtain ⟨he, hb, s', hs', hw⟩ := hΨp a u v
      -- the sign along the arc
      have hsg : P.sign (C.window (ρ a, s')).1 = 0 ↔ a = 0 :=
        (C.sign_window_eq_zero_iff _ _).trans (hρs a).2
      have hsw : 0 ≤ β * (s'.1 * P.sign (ρ a).1) ↔ 0 ≤ κ * a := by
        obtain ⟨k, hk, hka⟩ : ∃ k > 0, P.sign (ρ a).1 = k * a := by
          rcases lt_trichotomy a 0 with ha | rfl | ha
          · refine ⟨P.sign (ρ a).1 / a, div_pos_of_neg_of_neg (lt_of_le_of_ne
              (not_lt.1 fun hp => ha.not_gt ((hρs a).1.1 hp)) fun h0 => ha.ne ((hρs a).2.1 h0)) ha,
              (div_mul_cancel₀ _ ha.ne).symm⟩
          · exact ⟨1, one_pos, by simpa using (hρs 0).2.2 rfl⟩
          · exact ⟨_, div_pos ((hρs a).1.2 ha) ha, (div_mul_cancel₀ _ ha.ne').symm⟩
        set δ : ℝ := if 0 < s.1 then 1 else -1 with hδ
        have hm : 0 < s'.1 * δ := by
          rcases mul_pos_iff.1 hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          exacts [by simp [δ, h1, h2], by simp [δ, h1.not_gt, h2]]
        have hδδ : δ * δ = 1 := by rw [hδ]; split_ifs <;> norm_num
        rw [hka, show β * (s'.1 * (k * a)) = s'.1 * δ * k * (κ * a) by
          rw [hκ]; linear_combination -(β * s'.1 * k * a) * hδδ]
        exact mul_nonneg_iff_of_pos_left (mul_pos hm hk)
      constructor
      · intro hxS
        rcases cornerCut_sutures_cases hxS with hP | hS
        · have hv := he.1 hP.1.1
          subst hv
          rw [hw] at hP
          have ha := hsg.1 hP.1.2
          subst ha
          have hu0 := (hu u).1 ((hb b).1 (hw ▸ hP.2)).2
          exact ⟨-(β * u), by simp [h, hu0, ← mul_assoc, hββ]⟩
        · have hv := he.1 hS.1
          subst hv
          have hu0 : u = 0 := le_antisymm ((hb true).1 hS.2.2).2 ((hb false).1 hS.2.1).2
          subst hu0
          rw [hw] at hS hxS
          obtain ⟨l', s'', hs'', he''⟩ := (hB.mem_seam_iff hφ).1 hS
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj
            (C.isOpenEmbedding_window.injective (Subtype.ext he''))
          have hka := hsw.1 ((hB.window_mem_sutures_iff hφ b _ hs'').1 hxS)
          exact ⟨κ * a, by simp [h, hka, ← mul_assoc, hκκ]⟩
      · rintro ⟨w, hw'⟩
        simp only [h, Prod.mk.injEq] at hw'
        obtain ⟨rfl, rfl, rfl⟩ := hw'
        rcases le_total 0 w with hw0 | hw0
        · have hu0 : β * max (-w) 0 = 0 := by simp [hw0]
          rw [hu0] at hw hb he ⊢
          have hS : Ψ (κ * max w 0, 0, 0) ∈ seam P.pattern (P.cornerCut φ c ε) :=
            ⟨he.2 rfl, (hb false).2 ⟨le_rfl, le_rfl⟩, (hb true).2 ⟨le_rfl, le_rfl⟩⟩
          rw [hw] at hS ⊢
          obtain ⟨l', s'', hs'', he''⟩ := (hB.mem_seam_iff hφ).1 hS
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj
            (C.isOpenEmbedding_window.injective (Subtype.ext he''))
          refine (hB.window_mem_sutures_iff hφ b _ hs'').2 (hsw.2 ?_)
          rw [← mul_assoc, hκκ, one_mul]
          exact le_max_right _ _
        · have ha : κ * max w 0 = 0 := by simp [hw0]
          refine Or.inl ⟨⟨he.2 rfl, ?_⟩, (hb b).2 ⟨le_rfl, (hu _).2 ?_⟩⟩
          · show P.sign _ = 0
            rw [hw]
            exact hsg.2 ha
          · rw [← mul_assoc, hββ, one_mul]
            exact le_max_right _ _
    · obtain ⟨g, hg, t, rfl⟩ := hφ.hasArcs_rim l
      obtain ⟨ρ, hρ, hρ0, hρO⟩ := exists_arc_subset hg t
        (((isOpen_ne_fun P.continuous_sign continuous_const).preimage
          continuous_subtype_val).mem_nhds (hl : (g t : N) ∈ {y | P.sign y ≠ 0}))
      obtain ⟨Ψ, hΨ, hΨ0, hΨp⟩ := hB.exists_seamChart hφ hρ hs
      have hh : IsEmbedding fun a : ℝ => (a, ((0 : ℝ), (0 : ℝ))) :=
        LeftInverse.isEmbedding (f := Prod.fst) (fun _ => rfl) continuous_fst
          (continuous_id.prodMk continuous_const)
      refine ⟨ρ, Ψ, _, hρ, hΨ, hΨ0, hρ0, hh, rfl, fun ⟨a, u, v⟩ => ?_⟩
      have hoff : ∀ a u, Ψ (a, u, 0) ∉ P.sutures := fun a u hP => by
        obtain ⟨-, -, s', -, hw⟩ := hΨp a u 0
        rw [hw] at hP
        exact (hρO (mem_range_self a)).1 ((C.sign_window_eq_zero_iff _ _).1 hP.2)
      have hline : ∀ a, Ψ (a, 0, 0) ∈ seam P.pattern (P.cornerCut φ c ε) \ P.sutures := fun a => by
        obtain ⟨he, hb, -⟩ := hΨp a 0 0
        exact ⟨⟨he.2 rfl, (hb false).2 ⟨le_rfl, le_rfl⟩, (hb true).2 ⟨le_rfl, le_rfl⟩⟩, hoff a 0⟩
      constructor
      · intro hxS
        obtain ⟨he, hb, -⟩ := hΨp a u v
        rcases cornerCut_sutures_cases hxS with hP | hS
        · obtain rfl := he.1 hP.1.1
          exact absurd hP.1 (hoff a u)
        · exact ⟨a, Prod.ext rfl (Prod.ext
            (le_antisymm ((hb false).1 hS.2.1).2 ((hb true).1 hS.2.2).2) (he.1 hS.1).symm)⟩
      · rintro ⟨a', h⟩
        rw [← h]
        refine (hB.cornerCut_preconnected hφ b (K := range fun a => Ψ (a, 0, 0))
          (range_subset_iff.2 hline) (isPreconnected_range (hΨ.continuous.comp hh.continuous))).1
          ⟨_, ⟨0, rfl⟩, ?_⟩ ⟨a', rfl⟩
        show Ψ 0 ∈ _
        rw [hΨ0, hρ0]
        exact hx
  · have hP := (cornerCut_sutures_cases hx).resolve_right hm
    have hxO : x ∈ ((P.cornerCut φ c ε (!b)).side)ᶜ := fun h => hm ⟨hP.1.1, by
      cases b
      exacts [⟨hP.2, h⟩, ⟨h, hP.2⟩]⟩
    have hO := (isClosed_cornerCut_side hφ (c := c) (ε := ε) (!b)).isOpen_compl
    obtain ⟨g, hg, t, ht⟩ := P.hasArcs_sutures ⟨x, hP.1⟩
    obtain ⟨ρ, hρ, hρ0, hρO⟩ := exists_arc_subset hg t
      ((hO.preimage continuous_subtype_val).mem_nhds (show (g t).1 ∈ _ by rw [ht]; exact hxO))
    have hST : S ∩ ((P.cornerCut φ c ε (!b)).side)ᶜ =
        P.sutures ∩ ((P.cornerCut φ c ε (!b)).side)ᶜ := by
      ext y
      refine ⟨fun h => ⟨((cornerCut_sutures_cases h.1).resolve_right fun hs => h.2 ?_).1, h.2⟩,
        fun h => ⟨Or.inl ⟨h.1, ?_⟩, h.2⟩⟩
      · cases b
        exacts [hs.2.2, hs.2.1]
      · have hy : y ∈ P.side := (show P.height y = 0 from h.1.1).ge
        rw [← cornerCut_union_side (φ := φ) (c := c) (ε := ε)] at hy
        cases b
        exacts [hy.resolve_right h.2, hy.resolve_left h.2]
    obtain ⟨g', hg', hg'v⟩ := exists_isOpenEmbedding_of_inter_eq hO hST hρ
      fun a => (hρO (mem_range_self a)).1
    exact ⟨g', hg', 0, Subtype.ext (by rw [hg'v, hρ0, ht])⟩

/-- A suture of a pattern of the cornered cut is a circle. -/
theorem exists_circle_sutures (b : Bool) {x : N} (hx : x ∈ (P.cornerCut φ c ε b).sutures) :
    ∃ γ : C(Circle, N), Injective γ ∧
      range γ = connectedComponentIn (P.cornerCut φ c ε b).sutures x :=
  exists_circle_range_eq ((P.isCompact_edge.of_isClosed_subset (hB.isClosed_cornerCut_sutures hφ b)
    fun _ hy => (cornerCut_sutures_cases hy).elim (fun h => h.1.1) fun h => h.1))
    (hB.hasArcs_cornerCut_sutures hφ b) hx

/-- The edges of both patterns are surfaces. -/
theorem hasPlaneCharts_edge (b : Bool) :
    HasPlaneCharts (P.cornerCut φ c ε b).edge := fun ⟨x, hx⟩ => by
  set q := P.cornerCut φ c ε
  have hc := hB.height_pos
  have hedge : ∀ y, y ∈ (q b).edge ↔ y ∈ P.edge ∩ (q b).side ∨ y ∈ Sutured.sheet q := fun y => by
    rw [show Sutured.sheet q = _ from cornerCut_inter_side]
    exact Iff.rfl
  by_cases hs : x ∈ Sutured.sheet q
  swap
  · have hxe := ((hedge x).1 hx).resolve_right hs
    refine exists_planeChart_of_inter_eq P.hasPlaneCharts_edge
      (isClosed_cornerCut_side hφ (c := c) (ε := ε) (!b)).isOpen_compl ?_ _ fun h => hs ?_
    · ext y
      refine ⟨fun h => ⟨(((hedge y).1 h.1).resolve_right fun hy => h.2 ?_).1, h.2⟩,
        fun h => ⟨(hedge y).2 (Or.inl ⟨h.1, ?_⟩), h.2⟩⟩
      · cases b
        exacts [hy.2, hy.1]
      · have hy : y ∈ P.side := (show P.height y = 0 from h.1).ge
        rw [← cornerCut_union_side (φ := φ) (c := c) (ε := ε)] at hy
        cases b
        exacts [hy.resolve_right h.2, hy.resolve_left h.2]
    · cases b
      exacts [⟨hxe.2, h⟩, ⟨h, hxe.2⟩]
  rcases lt_or_ge c (P.height x) with hlow | hlow
  · -- above the small height
    have hsq : ∀ y, y ∈ Sutured.sheet q ↔
        0 ≤ P.height y ∧ cutGauge φ y * max (P.height y) c = ε := fun y => by
      rw [show Sutured.sheet q = _ from cornerCut_inter_side]
      exact Iff.rfl
    have hcut : P.cutHeight φ ε x = 0 := sub_eq_zero.2 (by
      have := ((hsq x).1 hs).2
      rwa [max_eq_left hlow.le] at this)
    have him := (hB.near_sheet hφ hcut (by linarith)).2.2.2.2
    obtain ⟨e, hσ⟩ : ∃ e : Bool, 0 < (bif e then 1 else -1) * (φ x).im := by
      rcases him.lt_or_gt with h | h
      exacts [⟨false, by simpa using h⟩, ⟨true, by simpa using h⟩]
    set σ : ℝ := bif e then 1 else -1
    obtain ⟨E, hE⟩ := hB.exists_sheetGraph hφ e (a := c) (by linarith) hB.height_lt_depth
    have hd8 := hB.eight_mul_lt_depth
    have hEh : ∀ z, c < P.height z.1 ↔ c < P.height (E z).1 := fun z => by
      obtain ⟨⟨l, s⟩, hp, hpl⟩ := hE z
      rw [← hp, ← show l.1 = (E z).1 from hpl]
      rcases lt_or_ge (P.height l.1) C.depth with h | h
      · rw [C.height_sheetBand_eq l s h]
      · have := C.depth_le_height_sheetBand l s h
        exact iff_of_true (by linarith) (by linarith)
    set T : Set N := {z | P.cutHeight φ ε z = 0 ∧ c < P.height z ∧ 0 ≤ σ * (φ z).im}
    set O : Set N := {z | c < P.height z ∧ 0 < σ * (φ z).im}
    have hO : IsOpen O := (isOpen_lt continuous_const P.continuous_height).inter
      (isOpen_lt continuous_const (continuous_const.mul
        (Complex.continuous_im.comp hφ.contMDiff.continuous)))
    have hST : (q b).edge ∩ O = T ∩ O := by
      ext y
      refine ⟨fun ⟨hy, hyO⟩ => ⟨⟨sub_eq_zero.2 ?_, hyO.1, hyO.2.le⟩, hyO⟩,
        fun ⟨hy, hyO⟩ => ⟨(hedge y).2 (Or.inr ((hsq y).2 ⟨(hc.trans hy.2.1).le, ?_⟩)), hyO⟩⟩
      · have h := ((hedge y).1 hy).resolve_left fun h =>
          (hc.trans hyO.1).ne' (h.1 : P.height y = 0)
        have := ((hsq y).1 h).2
        rwa [max_eq_left hyO.1.le] at this
      · rw [max_eq_left hy.2.1.le]
        exact sub_eq_zero.1 hy.1
    -- the open part of the graph goes onto an open part of the sheet
    let Y : Set {x | x ∈ P.sheet φ ∧ 0 < P.height x} := {y | c < P.height y.1}
    have hY : IsOpen Y :=
      isOpen_lt continuous_const (P.continuous_height.comp continuous_subtype_val)
    let e' : T ≃ₜ Y :=
      { toFun := fun z => ⟨⟨(E ⟨z.1, z.2.1, z.2.2.1.le, z.2.2.2⟩).1, (E _).2.1,
          hc.trans_le (E _).2.2⟩, (hEh _).1 z.2.2.1⟩
        invFun := fun y => ⟨(E.symm ⟨y.1.1, y.1.2.1, y.2.le⟩).1, (E.symm _).2.1,
          (hEh _).2 (by rw [E.apply_symm_apply]; exact y.2), (E.symm _).2.2.2⟩
        left_inv := fun z => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (Subtype.ext (by simp))
        continuous_toFun := ((continuous_subtype_val.comp (E.continuous.comp
          (continuous_subtype_val.subtype_mk _))).subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp (E.symm.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_mk _ }
    exact exists_planeChart_of_inter_eq
      (hφ.hasPlaneCharts_sheet.of_isOpenEmbedding
        (hY.isOpenEmbedding_subtypeVal.comp e'.isOpenEmbedding)) hO hST _ ⟨hlow, hσ⟩
  · -- below twice the small height
    obtain ⟨l, s, t, ht, hst, rfl⟩ := hB.exists_eq_wall hφ hs (by linarith)
    have hne : s.1 ≠ 0 := fun h => by
      rw [h, abs_zero] at hst
      exact (hB.wallAt_pos_le t).1.ne hst
    obtain ⟨δ, hδ, hsd⟩ : ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ s.1 = δ * C.wallAt c ε t := by
      rcases hne.lt_or_gt with h | h
      · exact ⟨-1, Or.inr rfl, by rw [← hst, abs_of_neg h]; ring⟩
      · exact ⟨1, Or.inl rfl, by rw [← hst, abs_of_pos h]; ring⟩
    obtain ⟨ρ, hρ, hρ0, -⟩ := hφ.exists_rimArc l finite_empty
    rw [C.height_collar] at hlow
    obtain ⟨Ψ, hΨ, hΨ0, hΨp⟩ :=
      hB.exists_wallChart hφ hρ hδ (s₀ := s) (t₀ := t) ht (by linarith) hsd
    suffices ∃ h : ℂ → ℝ × ℝ × ℝ, IsEmbedding h ∧ h 0 = 0 ∧
        ∀ w, Ψ w ∈ (q b).edge ↔ w ∈ range h by
      obtain ⟨h, hh, hh0, hiff⟩ := this
      obtain ⟨g, hg, hgv⟩ := exists_isOpenEmbedding_section hΨ hh hiff
      refine ⟨(hg.toOpenPartialHomeomorph g).symm, ?_⟩
      simpa using ⟨0, Subtype.ext (by rw [hgv, hh0, hΨ0, hρ0])⟩
    rcases ht.eq_or_lt with h0 | h0
    · set β : ℝ := bif b then -1 else 1 with hβ
      have hββ : β * β = 1 := by cases b <;> simp [β]
      let h : ℂ → ℝ × ℝ × ℝ := fun w => (w.re, β * max (-w.im) 0, max w.im 0)
      have hh : IsEmbedding h := by
        refine LeftInverse.isEmbedding
          (f := fun p : ℝ × ℝ × ℝ => ((p.1 : ℂ) + ((p.2.2 - β * p.2.1 : ℝ) : ℂ) * Complex.I))
          (fun w => ?_) (by fun_prop) (by fun_prop)
        refine Complex.ext (by simp [h]) ?_
        simp only [h, ← mul_assoc, hββ, one_mul]
        rcases le_total 0 w.im with hw | hw <;> simp [hw]
      refine ⟨h, hh, by simp [h, Prod.ext_iff], fun ⟨a, u, v⟩ => ?_⟩
      obtain ⟨s', t', he, -, -, -, hz, hside⟩ := hΨp a u v
      obtain ⟨hv, hv0⟩ := hz h0.symm
      have hht : P.height (Ψ (a, u, v)) = C.depth * t'.1 := by rw [he, C.height_collar]
      have hu : ∀ b, 0 ≤ v → (Ψ (a, u, v) ∈ (q b).side ↔ bif b then u ≤ 0 else 0 ≤ u) :=
        fun b h' => he ▸ hside (hv.2 h') b
      have hnn : ∀ b, Ψ (a, u, v) ∈ (q b).side → 0 ≤ v := fun b h' => hv.1 <| by
        have := h'.1
        rw [show (Ψ (a, u, v) ∈ P.side) = (0 ≤ P.height _) from rfl, hht] at this
        exact nonneg_of_mul_nonneg_right this C.depth_pos
      rw [hedge]
      constructor
      · rintro (⟨hE, hsd⟩ | hsh)
        · obtain rfl : v = 0 := hv0.1 (by
            have h' : P.height (Ψ (a, u, v)) = 0 := hE
            rwa [hht, mul_eq_zero, or_iff_right C.depth_pos.ne'] at h')
          have h' : 0 ≤ β * u := by
            have := (hu b le_rfl).1 hsd
            cases b <;> simpa [β] using this
          exact ⟨⟨a, -(β * u)⟩, by simp [h, h', ← mul_assoc, hββ]⟩
        · have hvn := hnn _ hsh.1
          obtain rfl : u = 0 :=
            le_antisymm ((hu true hvn).1 hsh.2) ((hu false hvn).1 hsh.1)
          exact ⟨⟨a, v⟩, by simp [h, hvn]⟩
      · rintro ⟨w, hw⟩
        simp only [h, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl, rfl⟩ := hw
        rcases le_total 0 w.im with hw0 | hw0
        · exact Or.inr ⟨(hu false (le_max_right _ _)).2 (by simp [hw0]),
            (hu true (le_max_right _ _)).2 (by simp [hw0])⟩
        · refine Or.inl ⟨?_, (hu b (le_max_right _ _)).2 ?_⟩
          · show P.height _ = 0
            rw [hht, hv0.2 (by simp [hw0]), mul_zero]
          · cases b <;> simp [β]
    · let h : ℂ → ℝ × ℝ × ℝ := fun w => (w.re, 0, w.im)
      have hh : IsEmbedding h := LeftInverse.isEmbedding
        (f := fun p : ℝ × ℝ × ℝ => ((p.1 : ℂ) + (p.2.2 : ℂ) * Complex.I))
        (fun w => Complex.re_add_im w) (by fun_prop) (by fun_prop)
      refine ⟨h, hh, by simp [h, Prod.ext_iff], fun ⟨a, u, v⟩ => ?_⟩
      obtain ⟨s', t', he, -, -, hpos, -, hside⟩ := hΨp a u v
      have ht' := hpos h0
      rw [hedge, or_iff_right fun hh' => ?_]
      · rw [he]
        refine ⟨fun hsh => ⟨⟨a, v⟩, Prod.ext rfl (Prod.ext (le_antisymm
          ((hside ht'.le false).1 hsh.1) ((hside ht'.le true).1 hsh.2)) rfl)⟩, ?_⟩
        rintro ⟨w, hw⟩
        simp only [h, Prod.mk.injEq] at hw
        exact ⟨(hside ht'.le false).2 hw.2.1.le, (hside ht'.le true).2 hw.2.1.ge⟩
      · have h' : P.height (Ψ (a, u, v)) = 0 := hh'.1
        rw [he, C.height_collar] at h'
        exact (mul_pos C.depth_pos ht').ne' h'

end CutCollar.Bounds.IsThin

end Sutured

end Canon

end
