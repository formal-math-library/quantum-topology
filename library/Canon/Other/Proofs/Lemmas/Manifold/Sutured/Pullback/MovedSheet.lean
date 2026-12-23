import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.CutPath
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage.ProductSheet

/-!
# Moved sheets

A sheet moved by a diffeomorphism that keeps the sets of the piece, along a path of sheets, or
read on a piece with the same sets, keeps what the pullback of tautness needs: it is carried onto
the old one, and each of its children is, up to a diffeomorphism, a child of the old one of any
admissible width.

## Main definitions

* `Canon.Sutured.Piece.IsMovedSheet`

## Main results

* `Canon.Sutured.Piece.IsMovedSheet.of_diffeomorph`, `Canon.Sutured.Piece.IsMovedSheet.of_path`
* `Canon.Sutured.Piece.IsMovedSheet.isProductSheet`
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- The sheet `φ₁` of `P₁` is the sheet `φ` of `P` moved: the sets of the pieces are the same, a
diffeomorphism keeping them carries the one sheet onto the other, and children correspond. -/
structure IsMovedSheet (P : Piece N) (φ : N → ℂ) (P₁ : Piece N) (φ₁ : N → ℂ) : Prop where
  hasSameSets : P.HasSameSets P₁
  isSheet : P₁.IsSheet φ₁
  exists_motion : ∃ e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
    P.HasSameSets (P.comap e) ∧ e ⁻¹' P.sheet φ = P₁.sheet φ₁
  isNullSheet : IsNullSheet P₁ φ₁ → IsNullSheet P φ
  hasNormalRim : P.HasNormalRim φ → P₁.HasNormalRim φ₁
  exists_child : ∀ P'', P₁.IsChild φ₁ P'' → ∀ ε, P.IsAdmissibleWidth φ ε →
    ∃ (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (P' : Piece N),
      P.IsChildOfWidth φ ε P' ∧ (P''.comap e).HasSameSets P'

namespace IsMovedSheet

variable {P P₁ P₂ : Piece N} {φ φ₁ φ₂ : N → ℂ}

/-- Children that correspond at all small widths correspond at every admissible one. -/
private theorem exists_child_of_haveSame (hφ : P.IsSheet φ)
    (h : P₁.HaveSameChildren P univ φ₁ φ) : ∀ P'', P₁.IsChild φ₁ P'' → ∀ ε,
      P.IsAdmissibleWidth φ ε → ∃ (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (P' : Piece N),
        P.IsChildOfWidth φ ε P' ∧ (P''.comap e).HasSameSets P' := fun P'' hc ε hε => by
  obtain ⟨ε₀, hε₀, hall⟩ := h P'' hc
  obtain ⟨f, R, -, hR, hsets⟩ := hall (min ε₀ ε) ⟨lt_min hε₀ hε.1, min_le_left _ _⟩
  obtain ⟨e, P', hP', hsets'⟩ := hR.exists_width hφ hε ⟨lt_min hε₀ hε.1, min_le_right _ _⟩
    ⟨hε.1, le_rfl⟩
  refine ⟨e.trans f, P', hP', ?_⟩
  rw [← comap_comap]
  exact (hsets.comap e).trans hsets'

omit [SigmaCompactSpace N] in
theorem trans (h : IsMovedSheet P φ P₁ φ₁) (h' : IsMovedSheet P₁ φ₁ P₂ φ₂) :
    IsMovedSheet P φ P₂ φ₂ where
  hasSameSets := h.hasSameSets.trans h'.hasSameSets
  isSheet := h'.isSheet
  exists_motion := by
    obtain ⟨e, he, hes⟩ := h.exists_motion
    obtain ⟨f, hf, hfs⟩ := h'.exists_motion
    refine ⟨f.trans e, ?_, ?_⟩
    · rw [← comap_comap]
      exact (h.hasSameSets.trans (hf.trans (h.hasSameSets.symm.comap f))).trans (he.comap f)
    · rw [← hfs, ← hes]
      rfl
  isNullSheet hn := h.isNullSheet (h'.isNullSheet hn)
  hasNormalRim hn := h'.hasNormalRim (h.hasNormalRim hn)
  exists_child P'' hc ε hε := by
    obtain ⟨a, ha⟩ := h.isSheet.exists_isAdmissibleWidth one_pos
    obtain ⟨e, R, hR, hes⟩ := h'.exists_child P'' hc a ha.2
    obtain ⟨f, P', hP', hfs⟩ := h.exists_child R ⟨a, hR⟩ ε hε
    refine ⟨f.trans e, P', hP', ?_⟩
    rw [← comap_comap]
    exact (hes.comap f).trans hfs

/-- A diffeomorphism keeping the sets moves a sheet. -/
theorem of_diffeomorph (hφ : P.IsSheet φ) {Ψ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
    (hΨ : P.HasSameSets (P.comap Ψ)) : IsMovedSheet P φ P (φ ∘ Ψ) where
  hasSameSets := HasSameSets.refl P
  isSheet := hΨ.isSheet_iff.1 (hφ.comap Ψ)
  exists_motion := ⟨Ψ, hΨ, by rw [← comap_sheet, hΨ.sheet_eq]⟩
  isNullSheet := by
    rintro ⟨θ, hθ, hθe⟩
    have hside : ∀ x ∈ P.side, Ψ.symm x ∈ P.side := fun x hx => by
      rw [← hΨ.side_eq]
      simpa using hx
    refine ⟨θ ∘ Ψ.symm, hθ.comp Ψ.symm.continuous.continuousOn hside, fun x hx => ?_⟩
    simpa using hθe _ (hside x hx)
  hasNormalRim hn := hΨ.symm.hasNormalRim (hn.comap Ψ)
  exists_child := exists_child_of_haveSame hφ fun P'' hc => by
    obtain ⟨ε₀, hε₀, hall⟩ := haveSameChildren_of_path hΨ isOpen_univ (subset_univ _)
      (IsSheetPath.const (hΨ.isSheet_iff.1 (hφ.comap Ψ))) P'' hc
    refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
    obtain ⟨e, R, -, hR, hsets⟩ := hall ε hε
    refine ⟨Ψ.symm.trans e, R.comap Ψ.symm, fun x hx => (hx (mem_univ x)).elim, ?_, ?_⟩
    · have := hR.comap (hφ.comap Ψ) Ψ.symm
      rwa [comap_comap_symm, show (φ ∘ Ψ) ∘ Ψ.symm = φ from
        funext fun x => by simp] at this
    · rw [← comap_comap]
      exact hsets.comap Ψ.symm

/-- A path of sheets turned by angles moves the first to the last, also onto a piece with the same
sets. -/
theorem of_path (hPQ : P.HasSameSets P₁) {Φ : ℝ → N → ℂ} (hΦ : P.IsSheetPath Φ) {F : N → ℝ}
    (hF : ContinuousOn F P.side)
    (hΦF : ∀ x ∈ P.side, Φ 1 x = Φ 0 x * Complex.exp (F x * Complex.I)) :
    IsMovedSheet P (Φ 0) P₁ (Φ 1) where
  hasSameSets := hPQ
  isSheet := hPQ.isSheet (hΦ.isSheet 1 (right_mem_Icc.2 zero_le_one))
  exists_motion := by
    obtain ⟨r, -, -, -, -, hr⟩ :=
      hΦ.isSheetFamily.exists_endMotion isOpen_univ (subset_univ _)
    obtain ⟨hsets, hsheet, -⟩ := hr 1 (right_mem_Icc.2 zero_le_one)
    simp only [Real.smoothTransition.zero, Real.smoothTransition.one] at hsheet
    refine ⟨(r 1).symm, ?_, Set.ext fun x => ?_⟩
    · have := (hsets.comap (r 1).symm).symm
      rwa [comap_comap_symm] at this
    · rw [mem_preimage, hPQ.sheet_eq, ← hsheet]
      simp
  isNullSheet := by
    rintro ⟨θ, hθ, hθe⟩
    rw [hPQ.side_eq] at hθ hθe
    refine ⟨fun x => θ x - F x, hθ.sub hF, fun x hx => ?_⟩
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hθe x hx, hΦF x hx,
      mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  hasNormalRim hn :=
    let ⟨_, _, _, _, _, h, _⟩ := exists_motion_of_path isOpen_univ (subset_univ _) hΦ
    hPQ.hasNormalRim (h hn)
  exists_child := by
    refine exists_child_of_haveSame (hΦ.isSheet 0 (left_mem_Icc.2 zero_le_one)) ?_
    have hrev : P₁.IsSheetPath fun u => Φ (1 - u) :=
      ⟨hΦ.reverse.contMDiff, fun u hu => hPQ.isSheet (hΦ.reverse.isSheet u hu)⟩
    simpa using haveSameChildren_of_path hPQ.symm isOpen_univ (subset_univ _) hrev

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- Meeting the edge is kept. -/
theorem meetsEdge (h : IsMovedSheet P φ P₁ φ₁) (hm : P.MeetsEdge φ) : P₁.MeetsEdge φ₁ := by
  obtain ⟨e, he, hes⟩ := h.exists_motion
  intro x hx
  have := (hm.comap e) x (by rwa [comap_sheet, hes])
  rwa [comap_sheet, hes, ← he.edge_eq.trans h.hasSameSets.edge_eq.symm] at *

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- A moved product sheet is a product sheet. -/
theorem isProductSheet (h : IsMovedSheet P φ P₁ φ₁) (hp : IsProductSheet P φ) :
    IsProductSheet P₁ φ₁ := by
  obtain ⟨e, he, hes⟩ := h.exists_motion
  refine ⟨h.hasNormalRim hp.1, ?_⟩
  have hrim : e ⁻¹' P.rim φ = P₁.rim φ₁ := Set.ext fun x => by
    have h1 : e x ∈ P.sheet φ ↔ x ∈ P₁.sheet φ₁ := Set.ext_iff.1 hes x
    have h2 : e x ∈ P.edge ↔ x ∈ P₁.edge := by
      rw [h.hasSameSets.edge_eq]
      exact Set.ext_iff.1 he.edge_eq x
    exact ⟨fun hx => ⟨h2.1 hx.1, (h1.1 ⟨hx.1.ge, hx.2⟩).2⟩,
      fun hx => ⟨h2.2 hx.1, (h1.2 ⟨hx.1.ge, hx.2⟩).2⟩⟩
  have hhomeo : Nonempty (P₁.sheet φ₁ ≃ₜ P.sheet φ) :=
    ⟨(e.toHomeomorph.subtype fun x => by rw [← hes]; rfl)⟩
  have hconn : IsConnected (P.sheet φ) → IsConnected (P₁.sheet φ₁) := fun hc => by
    rw [← hes, ← e.coe_toHomeomorph]
    exact e.toHomeomorph.isConnected_preimage.2 hc
  have hpart : ∀ {S : Set N}, e ⁻¹' S = S → (P.rim φ ∩ S).Nonempty →
      (P₁.rim φ₁ ∩ S).Nonempty := fun {S} hS ⟨y, hy, hy'⟩ => by
    refine ⟨e.symm y, ?_, ?_⟩
    · rw [← hrim, mem_preimage, e.apply_symm_apply]
      exact hy
    · rw [← hS, mem_preimage, e.apply_symm_apply]
      exact hy'
  rcases hp.2 with ⟨-, hc, hn, ⟨a⟩, hd, hplus, hminus, hess⟩ | ⟨-, hc, hn, ⟨a⟩, hcard⟩
  · left
    refine ⟨h.isSheet, hconn hc, fun h' => hn (h.isNullSheet h'),
      hhomeo.map (·.trans a), ?_, ?_, ?_,
      fun x hx ⟨f, hf, hm, hi, hfr⟩ => ?_⟩
    · rw [← hrim, h.hasSameSets.sutures_eq, ← he.sutures_eq, comap_sutures]
      exact hd.preimage e
    · rw [h.hasSameSets.rPlus_eq]
      exact hpart he.rPlus_eq hplus
    · rw [h.hasSameSets.rMinus_eq]
      exact hpart he.rMinus_eq hminus
    · have hex : e x ∈ P.rim φ := by rwa [← mem_preimage, hrim]
      refine hess (e x) hex ⟨e ∘ f, e.continuous.comp_continuousOn hf, fun z hz => ?_,
        e.injective.comp_injOn hi, ?_⟩
      · have := hm hz
        rw [h.hasSameSets.side_eq, ← he.side_eq] at this
        exact this
      · rw [image_comp, hfr, ← hrim, ← e.coe_toHomeomorph,
          e.toHomeomorph.image_connectedComponentIn (show x ∈ e.toHomeomorph ⁻¹' P.rim φ from hex),
          Homeomorph.image_preimage]
  · right
    refine ⟨h.isSheet, hconn hc, fun h' => hn (h.isNullSheet h'), hhomeo.map (·.trans a), ?_⟩
    rw [← hrim, h.hasSameSets.sutures_eq, ← he.sutures_eq, comap_sutures, ← preimage_inter]
    rw [ncard_preimage_of_injective_subset_range (f := ⇑e) e.injective
      (by simp), hcard]

end IsMovedSheet

end Canon.Sutured.Piece

end
