import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.FilmEnds
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Between
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage

/-!
# Children along a path of sheets

Along a smooth path of sheets, also between two pieces with the same sets, the children stay the
same up to diffeomorphisms fixed away from the piece, at every small width; a motion carries the
rim and what is known of it along.

## Main definitions

* `Canon.Sutured.Piece.HaveSameChildren`: up to such diffeomorphisms the children of one piece
  along one sheet are children of the other along another.

## Main results

* `Canon.Sutured.Piece.IsSheetFamily.haveSameChildren`
* `Canon.Sutured.Piece.haveSameChildren_of_path`
* `Canon.Sutured.Piece.exists_motion_of_path`
* `Canon.Sutured.Piece.IsChildOfWidth.exists_width`
* `Canon.Sutured.Piece.IsChildOfWidth.exists_sameSets`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Each child of `P` along `φ` is, up to a diffeomorphism fixed off `W₀`, a child of `Q` along
`ψ` of every small width. -/
def HaveSameChildren (P Q : Piece N) (W₀ : Set N) (φ ψ : N → ℂ) : Prop :=
  ∀ P', P.IsChild φ P' → ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀,
    ∃ (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (Q' : Piece N),
      (∀ x ∉ W₀, e x = x) ∧ Q.IsChildOfWidth ψ ε Q' ∧ (P'.comap e).HasSameSets Q'

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A diffeomorphism of one cut onto another that keeps the signs and the ends of the films maps
each child to a child, up to the same sets. -/
private theorem exists_child_of_motion {P Q P' : Piece N} {φ ψ : N → ℂ} {δ ε : ℝ}
    (hψ : Q.IsSheet ψ) (hε : Q.IsAdmissibleWidth ψ ε) (hc : P.IsChildOfWidth φ δ P')
    {f : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
    (hkey : ∀ x, (0 ≤ Q.cutHeight ψ ε (f x) ↔ 0 ≤ P.cutHeight φ δ x) ∧
      (Q.cutHeight ψ ε (f x) = 0 ↔ P.cutHeight φ δ x = 0) ∧
      (P.cutHeight φ δ x = 0 →
        (Q.cutSign ψ (f x) = 0 ↔ P.cutSign φ x = 0) ∧
        (0 < Q.cutSign ψ (f x) ↔ 0 < P.cutSign φ x)))
    (hends : ∀ x, P.cutHeight φ δ x = 0 → P.cutSign φ x = 0 →
      (Q.EndsFilled ψ ε (f x) ↔ P.EndsFilled φ δ x)) :
    ∃ Q', Q.IsChildOfWidth ψ ε Q' ∧ (P'.comap f.symm).HasSameSets Q' := by
  obtain ⟨x₀, hx₀, hside⟩ := hc.2.1
  obtain ⟨Q', hQ', hQside⟩ := hψ.exists_isChildOfWidth hε
    (show 0 ≤ Q.cutHeight ψ ε (f x₀) from (hkey x₀).1.2 hx₀)
  have hset : f '' {x | 0 ≤ P.cutHeight φ δ x} =
      {y | 0 ≤ Q.cutHeight ψ ε y} := Set.ext fun y =>
    ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (hkey x).1.2 hx,
      fun hy => ⟨f.symm y, (hkey _).1.1 (by rwa [f.apply_symm_apply]), f.apply_symm_apply y⟩⟩
  have hsides : ∀ x, f x ∈ Q'.side ↔ x ∈ P'.side := fun x => by
    rw [hQside, hside, ← hset, ← f.coe_toHomeomorph, ← f.toHomeomorph.image_connectedComponentIn
      hx₀, f.toHomeomorph.injective.mem_set_image]
  have hedge : ∀ x, f x ∈ Q'.edge ↔ x ∈ P'.edge := fun x => by
    rw [hQ'.edge_eq, hc.edge_eq]
    exact and_congr (hsides x) (hkey x).2.1
  have hsign : ∀ x ∈ P'.edge, (Q.cutSign ψ (f x) = 0 ↔ P.cutSign φ x = 0) ∧
      (0 < Q.cutSign ψ (f x) ↔ 0 < P.cutSign φ x) := fun x hx =>
    (hkey x).2.2 (hc.edge_eq.le hx).2
  have hplus : ∀ x, f x ∈ Q'.rPlus ↔ x ∈ P'.rPlus := fun x => by
    rw [hQ'.rPlus_eq, hc.rPlus_eq]
    refine (and_congr_left' (hedge x)).trans (and_congr_right fun hx => ?_)
    simp only [mem_ofPred_eq, le_iff_lt_or_eq, eq_comm (a := (0 : ℝ)), (hsign x hx).1,
      (hsign x hx).2]
  have hminus : ∀ x, f x ∈ Q'.rMinus ↔ x ∈ P'.rMinus := fun x => by
    rw [hQ'.rMinus_eq, hc.rMinus_eq]
    refine (and_congr_left' (hedge x)).trans (and_congr_right fun hx => ?_)
    simp only [mem_ofPred_eq, ← not_lt, (hsign x hx).2]
  have hsut : ∀ x, f x ∈ Q'.sutures ↔ x ∈ P'.sutures := fun x => by
    rw [hQ'.sutures_eq, hc.sutures_eq]
    exact (and_congr_left' (hedge x)).trans (and_congr_right fun hx => (hsign x hx).1)
  have hfilled : ∀ x, f x ∈ Q'.filled ↔ x ∈ P'.filled := fun x => by
    by_cases hx : x ∈ P'.sutures
    swap
    · exact iff_of_false (fun hf => hx ((hsut x).1 (Q'.filled_subset hf)))
        fun hf => hx (P'.filled_subset hf)
    rw [hQ'.mem_filled_iff ((hsut x).2 hx), hc.mem_filled_iff hx]
    obtain ⟨hxe, hxs⟩ := hc.sutures_eq.le hx
    exact hends x (hc.edge_eq.le hxe).2 hxs
  have himage : ∀ {S S' : Set N}, (∀ x, f x ∈ S' ↔ x ∈ S) → S' = f.symm ⁻¹' S := fun hS =>
    Set.ext fun y => by rw [mem_preimage, ← hS, f.apply_symm_apply]
  exact ⟨Q', hQ', ⟨himage hsides, himage hplus, himage hminus, himage hfilled⟩⟩

/-- A child of one admissible width is, up to a diffeomorphism, a child of each other one. -/
theorem IsChildOfWidth.exists_width {P P' : Piece N} {φ : N → ℂ} {a δ ε : ℝ}
    (hφ : P.IsSheet φ) (ha : P.IsAdmissibleWidth φ a) (hδ : δ ∈ Ioc 0 a) (hε : ε ∈ Ioc 0 a)
    (hc : P.IsChildOfWidth φ δ P') :
    ∃ (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (Q' : Piece N),
      P.IsChildOfWidth φ ε Q' ∧ (P'.comap e).HasSameSets Q' := by
  set w : ℝ → ℝ := fun s => δ + (ε - δ) * s
  have hw : ∀ s ∈ Icc (0 : ℝ) 1, w s ∈ Ioc 0 a := fun s hs => by
    constructor <;> simp only [w] <;>
      rcases le_total δ ε with h | h <;> nlinarith [hε.1, hε.2, hδ.1, hδ.2, hs.1, hs.2]
  obtain ⟨A, hA, -, hA0, -, hAS⟩ := hφ.isSheetFamily.exists_cutMotion isOpen_univ
    (subset_univ _) (w := w) (contDiff_const.add (contDiff_const.mul contDiff_id))
    fun s hs => ha.mono (hw s hs)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hkey := hAS 1 h1
  simp only [show w 0 = δ by simp [w], show w 1 = ε by simp [w]] at hkey
  suffices hends : ∀ x, P.cutHeight φ δ x = 0 → P.cutSign φ x = 0 →
      (P.EndsFilled φ ε (A 1 x) ↔ P.EndsFilled φ δ x) by
    obtain ⟨Q', hQ', hsets⟩ := exists_child_of_motion hφ (ha.mono hε) hc hkey hends
    exact ⟨(A 1).symm, Q', hQ', hsets⟩
  intro x hx hxs
  -- the path of the point stays in the film
  have hAx : ∀ t ∈ Icc (0 : ℝ) 1, A t x ∈ P.sutureFilm φ (w t) := fun t ht => by
    obtain ⟨-, a2, a3⟩ := hAS t ht x
    simp only [show w 0 = δ by simp [w]] at a2 a3
    exact mem_sutureFilm (hw t ht).1 (a2.2 hx) ((a3 hx).1.2 hxs)
  have hxδ := mem_sutureFilm hδ.1 hx hxs
  have hzε : A 1 x ∈ P.sutureFilm φ ε := by simpa [w] using hAx 1 h1
  have hxz : x ∈ connectedComponentIn (P.sutureFilm φ a) (A 1 x) := by
    refine (isPreconnected_Icc.image (fun t => A t x)
      (hA.comp (continuous_id.prodMk continuous_const)).continuousOn).subset_connectedComponentIn
      ⟨1, h1, rfl⟩ ?_ ⟨0, left_mem_Icc.2 zero_le_one, hA0 x⟩
    rintro _ ⟨t, ht, rfl⟩
    exact sutureFilm_mono (hw t ht).2 (hAx t ht)
  exact (ha.endsFilled_iff hφ hε (mem_connectedComponentIn (sutureFilm_mono hε.2 hzε)) hzε).trans
    (ha.endsFilled_iff hφ hδ hxz hxδ).symm

/-- Along a family of sheets the children of the first are those of the last. -/
theorem IsSheetFamily.haveSameChildren {P : ℝ → Piece N} {Φ : ℝ → N → ℂ} (h : IsSheetFamily P Φ)
    {W₀ : Set N} (hW₀ : IsOpen W₀) (hPW : (P 0).side ⊆ W₀) :
    HaveSameChildren (P 0) (P 1) W₀ (Φ 0) (Φ 1) := by
  rintro P' ⟨δ, hc⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one⟩
  obtain ⟨r, -, hr', -, -, hr⟩ := h.exists_endMotion hW₀ hPW
  have hend : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      (r t x ∈ (P t).sutures ∪ (P t).rim (Φ t) ↔ x ∈ (P 0).sutures ∪ (P 0).rim (Φ 0)) ∧
      (r t x ∈ (P t).filmEnd (Φ t) ↔ x ∈ (P 0).filmEnd (Φ 0)) := fun t ht x =>
    have ⟨hrim, hs, _, hf⟩ := (hr t ht).1.filmEnd_iff (hr t ht).2.1 x
    ⟨or_congr hs hrim, hf⟩
  obtain ⟨O₁, O₂, hO₁, hO₂, hd, h₁, h₂⟩ := (h.isSheet 0).exists_separated
  obtain ⟨ε₀, hε₀, hall⟩ := h.exists_endsFilled_iff hr' hend hO₁ hO₂ hd h₁ h₂ hc.1.1
  refine ⟨ε₀, hε₀.1, fun ε hε => ?_⟩
  have hεδ : ε ≤ δ := hε.2.trans hε₀.2
  have hadm : ∀ t ∈ Icc (0 : ℝ) 1, (P t).IsAdmissibleWidth (Φ t) ε := fun t ht =>
    (hall t ht).1.mono hε
  -- first the width goes down, then the sheet moves
  set w : ℝ → ℝ := fun s => δ + (ε - δ) * s
  have hw : ∀ s ∈ Icc (0 : ℝ) 1, w s ∈ Ioc 0 δ := fun s hs => by
    constructor <;> simp only [w] <;> nlinarith [hε.1, hs.1, hs.2]
  obtain ⟨A, hA, -, hA0, hAfix, hAS⟩ := (h.isSheet 0).isSheetFamily.exists_cutMotion hW₀ hPW
    (w := w) (contDiff_const.add (contDiff_const.mul contDiff_id))
    fun s hs => hc.1.mono (hw s hs)
  obtain ⟨B, hB, -, hB0, hBfix, hBS⟩ := h.exists_cutMotion hW₀ hPW (w := fun _ => ε)
    contDiff_const hadm
  set f := (A 1).trans (B 1)
  have hfix : ∀ x ∉ W₀, f x = x := fun x hx => by
    show B 1 (A 1 x) = x
    rw [hAfix 1 x hx, hBfix 1 x hx]
  have hkey : ∀ x,
      (0 ≤ (P 1).cutHeight (Φ 1) ε (f x) ↔ 0 ≤ (P 0).cutHeight (Φ 0) δ x) ∧
      ((P 1).cutHeight (Φ 1) ε (f x) = 0 ↔ (P 0).cutHeight (Φ 0) δ x = 0) ∧
      ((P 0).cutHeight (Φ 0) δ x = 0 →
        ((P 1).cutSign (Φ 1) (f x) = 0 ↔ (P 0).cutSign (Φ 0) x = 0) ∧
        (0 < (P 1).cutSign (Φ 1) (f x) ↔ 0 < (P 0).cutSign (Φ 0) x)) := fun x => by
    obtain ⟨a1, a2, a3⟩ := hAS 1 h01.2 x
    obtain ⟨b1, b2, b3⟩ := hBS 1 h01.2 (A 1 x)
    simp only [show w 0 = δ by simp [w], show w 1 = ε by simp [w]] at a1 a2 a3
    exact ⟨b1.trans a1, b2.trans a2, fun h0 =>
      ⟨(b3 (a2.2 h0)).1.trans (a3 h0).1, (b3 (a2.2 h0)).2.trans (a3 h0).2⟩⟩
  suffices hends : ∀ x, (P 0).cutHeight (Φ 0) δ x = 0 → (P 0).cutSign (Φ 0) x = 0 →
      ((P 1).EndsFilled (Φ 1) ε (f x) ↔ (P 0).EndsFilled (Φ 0) δ x) by
    obtain ⟨Q', hQ', hsets⟩ :=
      exists_child_of_motion (f := f) (h.isSheet 1) (hadm 1 h01.2) hc hkey hends
    refine ⟨f.symm, Q', fun x hx => ?_, hQ', hsets⟩
    conv_lhs => rw [← hfix x hx]
    exact f.symm_apply_apply x
  intro x hx0 hxs
  have hw0 : w 0 = δ := by simp [w]
  set z := A 1 x
  have hAx : ∀ t ∈ Icc (0 : ℝ) 1, A t x ∈ (P 0).sutureFilm (Φ 0) (w t) := fun t ht => by
    obtain ⟨-, a2, a3⟩ := hAS t ht x
    simp only [hw0] at a2 a3
    exact mem_sutureFilm (hw t ht).1 (a2.2 hx0) ((a3 hx0).1.2 hxs)
  have hz : z ∈ (P 0).sutureFilm (Φ 0) ε := by simpa [w] using hAx 1 h01.2
  have hzc : z ∈ connectedComponentIn ((P 0).sutureFilm (Φ 0) δ) x := by
    refine (isPreconnected_Icc.image (fun t => A t x)
      (hA.comp (continuous_id.prodMk continuous_const)).continuousOn).subset_connectedComponentIn
      ⟨0, h01.1, hA0 x⟩ ?_ ⟨1, h01.2, rfl⟩
    rintro _ ⟨t, ht, rfl⟩
    exact sutureFilm_mono (hw t ht).2 (hAx t ht)
  rw [← hc.1.endsFilled_iff (h.isSheet 0) ⟨hε.1, hεδ⟩ hzc hz]
  have hBz : ∀ t ∈ Icc (0 : ℝ) 1, B t z ∈ (P t).sutureFilm (Φ t) ε := fun t ht => by
    obtain ⟨-, b2, b3⟩ := hBS t ht z
    have hz0 : (P 0).cutHeight (Φ 0) ε z = 0 := by
      obtain ⟨-, a2, -⟩ := hAS 1 h01.2 x
      simp only [hw0, show w 1 = ε by simp [w]] at a2
      exact a2.2 hx0
    exact mem_sutureFilm hε.1 (b2.2 hz0) ((b3 hz0).1.2 hz.2)
  have hends : ∀ t ∈ Icc (0 : ℝ) 1, (r t).symm (B t z) ∈ O₁ ∪ O₂ ∧
      ((P t).EndsFilled (Φ t) ε (B t z) ↔ (r t).symm (B t z) ∈ O₁) := fun t ht => by
    have hy := sutureFilm_mono hε.2 (hBz t ht)
    obtain ⟨hO, hiff⟩ := (hall t ht).2 _ hy
    exact ⟨hO, ((hall t ht).1.endsFilled_iff (h.isSheet t) hε (mem_connectedComponentIn hy)
      (hBz t ht)).trans hiff⟩
  have hγ : IsPreconnected ((fun t => (r t).symm (B t z)) '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ (hr'.comp (continuous_id.prodMk
      (hB.comp (continuous_id.prodMk continuous_const)))).continuousOn
  have hsub : (fun t => (r t).symm (B t z)) '' Icc (0 : ℝ) 1 ⊆ O₁ ∪ O₂ :=
    image_subset_iff.2 fun t ht => (hends t ht).1
  have hsame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (r s).symm (B s z) ∈ O₁ → (r t).symm (B t z) ∈ O₁ := fun s hs t ht hsO =>
    hγ.subset_left_of_subset_union hO₁ hO₂ hd hsub
      ⟨_, mem_image_of_mem _ hs, hsO⟩ (mem_image_of_mem _ ht)
  have h0 := (hends 0 h01.1).2
  rw [hB0] at h0
  rw [show f x = B 1 z from rfl, (hends 1 h01.2).2, h0]
  have h00 : (r 0).symm z = (r 0).symm (B 0 z) := by rw [hB0]
  rw [h00]
  exact ⟨hsame 1 h01.2 0 h01.1, hsame 0 h01.1 1 h01.2⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- Having the same children is transitive. -/
theorem HaveSameChildren.trans {P Q R : Piece N} {W₀ : Set N} {φ ψ χ : N → ℂ}
    (h : P.HaveSameChildren Q W₀ φ ψ) (h' : Q.HaveSameChildren R W₀ ψ χ) :
    P.HaveSameChildren R W₀ φ χ := fun P' hP' => by
  obtain ⟨ε₁, hε₁, hall⟩ := h P' hP'
  obtain ⟨e, Q', he, hQ', hPQ⟩ := hall ε₁ ⟨hε₁, le_rfl⟩
  obtain ⟨ε₀, hε₀, hall'⟩ := h' Q' ⟨ε₁, hQ'⟩
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨f, R', hf, hR', hQR⟩ := hall' ε hε
  refine ⟨f.trans e, R', fun x hx => ?_, hR', ?_⟩
  · show e (f x) = x
    rw [hf x hx, he x hx]
  · rw [← comap_comap]
    exact (hPQ.comap f).trans hQR

/-- Paths of sheets keep children, also from one piece to another with the same sets. -/
theorem haveSameChildren_of_path {P Q : Piece N} (hPQ : P.HasSameSets Q) {W₀ : Set N}
    (hW₀ : IsOpen W₀) (hPW : P.side ⊆ W₀) {Φ : ℝ → N → ℂ} (hΦ : P.IsSheetPath Φ) :
    P.HaveSameChildren Q W₀ (Φ 0) (Φ 1) := by
  obtain ⟨R, hR0, hR1, hR, hH, hS⟩ := hPQ.exists_family
  have hfam : IsSheetFamily R fun s => Φ (Real.smoothTransition s) :=
    ⟨hH, hS, hΦ.isSheetFamily.contMDiff, fun s => hR0.symm ▸ hR s,
      fun s => (hR s).isSheet (hΦ.isSheetFamily.isSheet s)⟩
  simpa [hR0, hR1] using hfam.haveSameChildren hW₀ (hR0.symm ▸ hPW)

/-- A motion along a path of sheets carries the rim, its circles parallel to filled sutures, its
normality and the meeting of sheet and edge. -/
theorem exists_motion_of_path {P : Piece N} {W₀ : Set N} (hW₀ : IsOpen W₀) (hPW : P.side ⊆ W₀)
    {Φ : ℝ → N → ℂ} (hΦ : P.IsSheetPath Φ) :
    ∃ e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (∀ x ∉ W₀, e x = x) ∧ P.HasSameSets (P.comap e) ∧
      e ⁻¹' P.rim (Φ 0) = P.rim (Φ 1) ∧
      (∀ x, P.IsParallelToFilled (Φ 1) x ↔ P.IsParallelToFilled (Φ 0) (e x)) ∧
      (P.HasNormalRim (Φ 0) → P.HasNormalRim (Φ 1)) ∧
      (P.MeetsEdge (Φ 0) → P.MeetsEdge (Φ 1)) := by
  obtain ⟨r, -, -, -, hfix, hr⟩ := hΦ.isSheetFamily.exists_endMotion hW₀ hPW
  obtain ⟨hsets, hsheet, hside⟩ := hr 1 (right_mem_Icc.2 zero_le_one)
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one] at hsheet hside
  set e := (r 1).symm
  have hre : ∀ x, r 1 (e x) = x := (r 1).apply_symm_apply
  have he : P.HasSameSets (P.comap e) := by
    have := (hsets.comap e).symm
    rwa [show (P.comap (r 1)).comap e = P from comap_symm_comap e P] at this
  have hs : ∀ x, e x ∈ P.sheet (Φ 0) ↔ x ∈ P.sheet (Φ 1) := fun x => by
    rw [← hsheet (e x), hre]
  have hiff := fun x => he.filmEnd_iff hs x
  have hrim : e ⁻¹' P.rim (Φ 0) = P.rim (Φ 1) := Set.ext fun x => (hiff x).1
  refine ⟨e, fun x hx => ?_, he, hrim, fun x => (hiff x).2.2.1.symm, fun hn => ?_, fun hm => ?_⟩
  · conv_lhs => rw [← hfix 1 x hx]
    exact (r 1).symm_apply_apply x
  · obtain ⟨h1, h2, h3⟩ := hn.comap e
    simp only [comap_rim, hrim, he.edge_eq, he.filled_eq, he.sutures_eq] at h1 h2
    refine ⟨h1, h2, fun x hx => ?_⟩
    obtain ⟨c, hc, hi, hm, h0, hone, hsn, hco⟩ :=
      h3 x (isParallelToFilled_comap.2 ((hiff x).2.2.1.2 hx))
    rw [he.edge_eq] at hm
    rw [comap_rim, hrim] at h0
    rw [he.filled_eq] at hone
    have hm' : ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1, P.height (c (θ, s)) = 0 := fun θ s hs =>
      hm ⟨mem_univ _, hs⟩
    refine ⟨c, hc, hi, hm, h0, hone, fun θ s hs' => fun h0' =>
      hsn θ s hs' ((he.sign_eq_zero_iff (hm' θ s (Ico_subset_Icc_self hs'))).2 h0'), fun θ => ?_⟩
    have hrim0 : e (c (θ, 0)) ∈ P.rim (Φ 0) := by
      show c (θ, 0) ∈ e ⁻¹' P.rim (Φ 0)
      rw [hrim]
      exact connectedComponentIn_subset _ _ (h0.le (mem_image_of_mem _ ⟨mem_univ _, rfl⟩))
    have htend : Tendsto (fun s => e (c (θ, s))) (𝓝[>] (0 : ℝ)) (𝓝 (e (c (θ, 0)))) := by
      refine (e.continuous.tendsto _).comp ?_
      have h' : ContinuousWithinAt (fun s => c (θ, s)) (Icc (0 : ℝ) 1) 0 :=
        (hc.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs => ⟨mem_univ _, hs⟩) 0 (left_mem_Icc.2 zero_le_one)
      exact h'.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
        Ioo_subset_Icc_self))
    filter_upwards [hco θ, htend.eventually (hside _ hrim0), Ioo_mem_nhdsGT zero_lt_one]
      with s hs1 hs2 hs3
    have hy := hm' θ s (Ioo_subset_Icc_self hs3)
    have hey : P.height (e (c (θ, s))) = 0 := (he.height_eq_zero_iff _).2 hy
    obtain ⟨hneg, hpos⟩ := hs2 hey
    rw [hre] at hneg hpos
    simp only [comap_sign, comp_apply] at hs1
    have hsp := he.sign_pos_iff hy
    have hsz := he.sign_eq_zero_iff hy
    simp only [comap_sign, comp_apply] at hsp hsz
    rcases mul_neg_iff.1 hs1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact mul_neg_of_pos_of_neg (hsp.1 ha) (hneg.2 hb)
    · refine mul_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.1 fun h => ?_) fun h => ?_) (hpos.2 hb)
      · exact ha.not_gt (hsp.2 h)
      · exact ha.ne (hsz.2 h)
  · intro x hx
    have hsh : P.sheet (Φ 1) = e ⁻¹' P.sheet (Φ 0) := Set.ext fun y => (hs y).symm
    have := (hm.comap e) x (by rwa [comap_sheet, ← hsh])
    rwa [comap_sheet, ← hsh, he.edge_eq] at this

/-- A child has the sets of one whose height and suture function near the edge are those of the
cut, up to a factor. -/
theorem IsChildOfWidth.exists_sameSets {P P' : Piece N} {φ : N → ℂ} {ε : ℝ} (hφ : P.IsSheet φ)
    (h : P.IsChildOfWidth φ ε P') :
    ∃ (Q : Piece N) (U : Set N) (C : ℝ), P.IsChildOfWidth φ ε Q ∧ P'.HasSameSets Q ∧ 0 < C ∧
      IsOpen U ∧ Q.edge ⊆ U ∧ EqOn Q.height (P.cutHeight φ ε) U ∧
      EqOn Q.sign (fun x => C * P.cutSign φ x) U := by
  obtain ⟨x₀, hx₀, hside⟩ := h.2.1
  obtain ⟨Q, hQ, hQside, C, hC, hsign⟩ := hφ.exists_isChildOfWidth_scaled h.1 hx₀
  obtain ⟨U, hU, hsU, hEq⟩ := hQ.2.2.1
  have hs : Q.side = P'.side := hQside.trans hside.symm
  have he : Q.edge = P'.edge := by rw [hQ.edge_eq, h.edge_eq, hs]
  have hsut : Q.sutures = P'.sutures := by rw [hQ.sutures_eq, h.sutures_eq, he]
  refine ⟨Q, U, C, hQ, ⟨hs, by rw [hQ.rPlus_eq, h.rPlus_eq, he],
    by rw [hQ.rMinus_eq, h.rMinus_eq, he], Set.ext fun y => ?_⟩, hC, hU,
    fun y hy => hsU (show (0 : ℝ) ≤ Q.height y from (show Q.height y = 0 from hy).ge), hEq,
    fun y _ => congrFun hsign y⟩
  by_cases hy : y ∈ P'.sutures
  · rw [hQ.mem_filled_iff (hsut.ge hy), h.mem_filled_iff hy]
  · exact iff_of_false (fun hf => hy (hsut.le (Q.filled_subset hf)))
      fun hf => hy (P'.filled_subset hf)

end Canon.Sutured.Piece

end
