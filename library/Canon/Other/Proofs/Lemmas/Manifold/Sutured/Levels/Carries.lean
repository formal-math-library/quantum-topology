import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.CutPath
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Window
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.SameSets

/-!
# A sheet that carries the children of another

While the levels of a window are arranged for a sheet, the piece and the sheet are changed by
paths of sheets, by diffeomorphisms that fix the knot and by pieces with the same sets. None of
these steps loses the children or what is known about the sheet.

## Main definitions

* `Canon.Sutured.Carries`: a sheet of a piece stands in for that of another, off the knot.
* `Canon.Sutured.Kept`: it does so and has not changed near the edge.

## Main results

* `Canon.Sutured.Carries.start`, `Carries.step_path`, `Carries.step_comap`,
  `Carries.step_sameSets`
* `Canon.Sutured.Kept.of_path`, `Kept.step_move`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {K : Knot} {W : Window K} {P Q : Piece SphereThree} {φ ψ : SphereThree → ℂ}

/-- `ψ` on `Q` has taken the place of `φ` on `P`. -/
structure Carries (K : Knot) (P Q : Piece SphereThree) (φ ψ : SphereThree → ℂ) : Prop where
  isSheet : Q.IsSheet ψ
  meetsEdge : Q.MeetsEdge ψ
  normalRim : Q.HasNormalRim ψ
  isTaut : Q.IsTaut
  childTaut : ∀ Q', Q.IsChild ψ Q' → Q'.IsTaut
  childSutures : ∀ Q', Q.IsChild ψ Q' → Q'.sutures.Nonempty
  nonempty : Q.filled.Nonempty
  disjoint : Disjoint Q.side K.1.sphereImage
  sameChildren : P.HaveSameChildren Q K.1.sphereImageᶜ φ ψ

private theorem isOpen_compl_knot : IsOpen (K.1.sphereImage)ᶜ :=
  (Link.isClosed_sphereImage K.1).isOpen_compl

/-- Between pieces with the same sets a sheet stands in for itself. -/
theorem Carries.start (h : HasLevels W Q) (hPQ : P.HasSameSets Q) (htP : P.IsTaut)
    (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) (hn : P.HasNormalRim φ)
    (ht : ∀ P', P.IsChild φ P' → P'.IsTaut) (hsu : ∀ P', P.IsChild φ P' → P'.sutures.Nonempty)
    (hf : P.filled.Nonempty) :
    Carries K P Q φ φ := by
  have hfQ : Q.filled.Nonempty := hPQ.filled_eq.symm ▸ hf
  have hd := h.inWindow.disjoint_side hfQ
  have hsub : Q.side ⊆ K.1.sphereImageᶜ := disjoint_left.1 hd
  refine ⟨hPQ.isSheet hφ, hPQ.meetsEdge hm, hPQ.hasNormalRim hn, hPQ.isTaut htP, fun Q' hQ' => ?_,
    fun Q' hQ' =>
      ?_, hfQ, hd, Piece.haveSameChildren_of_path hPQ isOpen_compl_knot (hPQ.side_eq ▸ hsub)
      (.const hφ)⟩
  all_goals
    obtain ⟨ε, hε, hall⟩ := Piece.haveSameChildren_of_path hPQ.symm isOpen_compl_knot hsub
      (.const (hPQ.isSheet hφ)) Q' hQ'
    obtain ⟨e, P', -, hP', hs⟩ := hall ε ⟨hε, le_rfl⟩
  · have h' := (hs.symm.isTaut (ht P' ⟨ε, hP'⟩)).comap e.symm
    rwa [Piece.comap_comap_symm] at h'
  · exact nonempty_of_nonempty_preimage (hs.sutures_eq ▸ hsu P' ⟨ε, hP'⟩)

/-- The sheet may move along a path of sheets. -/
theorem Carries.step_path (h : Carries K P Q φ ψ)
    {Φ : ℝ → SphereThree → ℂ} (hΦ : Q.IsSheetPath Φ) (h0 : Φ 0 = ψ) :
    Carries K P Q φ (Φ 1) := by
  have hsub : Q.side ⊆ K.1.sphereImageᶜ := disjoint_left.1 h.disjoint
  obtain ⟨e, -, -, -, -, hn, hm⟩ := Piece.exists_motion_of_path isOpen_compl_knot hsub hΦ
  refine ⟨hΦ.isSheet 1 ⟨zero_le_one, le_rfl⟩, hm (h0 ▸ h.meetsEdge), hn (h0 ▸ h.normalRim),
    h.isTaut, fun Q' hQ' => ?_, fun Q' hQ' => ?_, h.nonempty, h.disjoint, ?_⟩
  iterate 2
    obtain ⟨ε, hε, hall⟩ := Piece.haveSameChildren_of_path (Piece.HasSameSets.refl Q)
      isOpen_compl_knot hsub hΦ.reverse Q' (by simpa using hQ')
    obtain ⟨e, Q'', -, hQ'', hs⟩ := hall ε ⟨hε, le_rfl⟩
    have hc : Q.IsChild ψ Q'' := ⟨ε, by simpa [h0] using hQ''⟩
    first
      | exact nonempty_of_nonempty_preimage (hs.sutures_eq ▸ h.childSutures Q'' hc)
      | have h' := (hs.symm.isTaut (h.childTaut Q'' hc)).comap e.symm
        rw [Piece.comap_comap_symm] at h'
        exact h'
  · have := Piece.haveSameChildren_of_path (Piece.HasSameSets.refl Q) isOpen_compl_knot hsub hΦ
    rw [h0] at this
    exact h.sameChildren.trans this

/-- The piece may be moved by a diffeomorphism that fixes the knot. -/
theorem Carries.step_comap (h : Carries K P Q φ ψ)
    {Ψ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} (hΨ : ∀ x ∈ K.1.sphereImage, Ψ x = x) :
    Carries K P (Q.comap Ψ) φ (ψ ∘ Ψ) := by
  have hback : ∀ x ∈ K.1.sphereImage, Ψ.symm x = x := fun x hx => by
    conv_lhs => rw [← hΨ x hx, Ψ.symm_apply_apply]
  refine ⟨h.isSheet.comap Ψ, h.meetsEdge.comap Ψ, h.normalRim.comap Ψ, h.isTaut.comap Ψ,
    fun Q' hQ' => ?_, fun Q' hQ' => ?_, h.nonempty.preimage Ψ.toHomeomorph.surjective, ?_,
    fun P' hP' => ?_⟩
  · have hc := hQ'.comap (h.isSheet.comap Ψ) Ψ.symm
    rw [Piece.comap_comap_symm, show (ψ ∘ Ψ) ∘ Ψ.symm = ψ from
      funext fun y => congrArg ψ (Ψ.apply_symm_apply y)] at hc
    have h' := (h.childTaut _ hc).comap Ψ
    rwa [Piece.comap_symm_comap] at h'
  · have hc := hQ'.comap (h.isSheet.comap Ψ) Ψ.symm
    rw [Piece.comap_comap_symm, show (ψ ∘ Ψ) ∘ Ψ.symm = ψ from
      funext fun y => congrArg ψ (Ψ.apply_symm_apply y)] at hc
    exact nonempty_of_nonempty_preimage (f := Ψ.symm) (h.childSutures (Q'.comap Ψ.symm) hc)
  · refine disjoint_left.2 fun x hx hxK => disjoint_left.1 h.disjoint hx ?_
    show Ψ x ∈ K.1.sphereImage
    rwa [hΨ x hxK]
  · obtain ⟨ε₀, hε₀, hall⟩ := h.sameChildren P' hP'
    refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
    obtain ⟨e, Q', he, hQ', hs⟩ := hall ε hε
    refine ⟨Ψ.trans e, Q'.comap Ψ, fun x hx => ?_, hQ'.comap h.isSheet Ψ, ?_⟩
    · show e (Ψ x) = x
      rw [hΨ x (not_notMem.1 hx), he x hx]
    · rw [← Piece.comap_comap]
      exact hs.comap Ψ

/-- The piece may be exchanged for one with the same sets. -/
theorem Carries.step_sameSets {R : Piece SphereThree}
    (h : Carries K P Q φ ψ) (hQR : Q.HasSameSets R) : Carries K P R φ ψ := by
  have hd : Disjoint R.side K.1.sphereImage := hQR.side_eq.symm ▸ h.disjoint
  refine ⟨hQR.isSheet h.isSheet, hQR.meetsEdge h.meetsEdge, hQR.hasNormalRim h.normalRim,
    hQR.isTaut h.isTaut, fun R' hR' => ?_, fun R' hR' => ?_, hQR.filled_eq.symm ▸ h.nonempty, hd,
    h.sameChildren.trans (Piece.haveSameChildren_of_path hQR isOpen_compl_knot
      (disjoint_left.1 h.disjoint) (.const h.isSheet))⟩
  all_goals
    obtain ⟨ε, hε, hall⟩ := Piece.haveSameChildren_of_path hQR.symm isOpen_compl_knot
      (disjoint_left.1 hd) (.const (hQR.isSheet h.isSheet)) R' hR'
    obtain ⟨e, Q', -, hQ', hs⟩ := hall ε ⟨hε, le_rfl⟩
  · have h' := (hs.symm.isTaut (h.childTaut Q' ⟨ε, hQ'⟩)).comap e.symm
    rwa [Piece.comap_comap_symm] at h'
  · exact nonempty_of_nonempty_preimage (hs.sutures_eq ▸ h.childSutures Q' ⟨ε, hQ'⟩)

/-- `ψ` carries `φ` and is `ψ₀` near the edge. -/
def Kept (K : Knot) (P Q : Piece SphereThree) (φ ψ₀ ψ : SphereThree → ℂ) : Prop :=
  Carries K P Q φ ψ ∧ ∃ U, IsOpen U ∧ Q.edge ⊆ U ∧ EqOn ψ ψ₀ U

/-- The sheet may be moved by a diffeomorphism that is the identity near the outside of the piece
and its edge. -/
theorem Kept.step_move {ψ₀ : SphereThree → ℂ} (h : Kept K P Q φ ψ₀ ψ)
    {Θ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {U : Set SphereThree} (hU : IsOpen U)
    (hsub : {x | Q.height x ≤ 0} ⊆ U) (hfix : ∀ x ∈ U, Θ x = x) :
    Kept K P Q φ ψ₀ (ψ ∘ Θ.symm) := by
  obtain ⟨hc, V, hV, hEV, hψ⟩ := h
  have hfix' : ∀ x ∈ U, Θ.symm x = x := fun x hx =>
    (congrArg Θ.symm (hfix x hx).symm).trans (Θ.symm_apply_apply x)
  have hside : ∀ x, Q.height x ≤ 0 ↔ Q.height (Θ.symm x) ≤ 0 := fun x =>
    ⟨fun h => by rwa [hfix' x (hsub h)], fun h => by
      have := hfix _ (hsub h)
      rw [Θ.apply_symm_apply] at this
      rwa [← this] at h⟩
  have hedge : ∀ x, Q.height x = 0 ↔ Q.height (Θ.symm x) = 0 := fun x =>
    ⟨fun h => by rwa [hfix' x (hsub h.le)], fun h => by
      have := hfix _ (hsub h.le)
      rw [Θ.apply_symm_apply] at this
      rwa [← this] at h⟩
  have hsame : (Q.comap Θ.symm).HasSameSets Q := by
    have hfx : ∀ {x}, Q.height x = 0 → Θ.symm x = x := fun {x} h => hfix' x (hsub h.le)
    refine ⟨Set.ext fun x => ?_, Set.ext fun x => ?_, Set.ext fun x => ?_, Set.ext fun x => ?_⟩
    · show 0 ≤ Q.height x ↔ 0 ≤ Q.height (Θ.symm x)
      constructor <;> intro h
      · rcases h.eq_or_lt with h0 | h0
        · exact ((hedge x).1 h0.symm).ge
        · exact (not_le.1 fun h' => h0.not_ge ((hside x).2 h')).le
      · rcases h.eq_or_lt with h0 | h0
        · exact ((hedge x).2 h0.symm).ge
        · exact (not_le.1 fun h' => h0.not_ge ((hside x).1 h')).le
    · exact ⟨fun h => ⟨(hedge x).1 h.1, show 0 ≤ Q.sign (Θ.symm x) by rw [hfx h.1]; exact h.2⟩,
        fun h => ⟨(hedge x).2 h.1, by
          have h2 : 0 ≤ Q.sign (Θ.symm x) := h.2
          rwa [hfx ((hedge x).2 h.1)] at h2⟩⟩
    · exact ⟨fun h => ⟨(hedge x).1 h.1, show Q.sign (Θ.symm x) ≤ 0 by rw [hfx h.1]; exact h.2⟩,
        fun h => ⟨(hedge x).2 h.1, by
          have h2 : Q.sign (Θ.symm x) ≤ 0 := h.2
          rwa [hfx ((hedge x).2 h.1)] at h2⟩⟩
    · show x ∈ Q.filled ↔ Θ.symm x ∈ Q.filled
      constructor <;> intro h
      · rwa [hfx (Q.filled_subset h).1]
      · rwa [hfx ((hedge x).2 (Q.filled_subset h).1)] at h
  refine ⟨(hc.step_comap fun x hx => hfix' x (hsub (show Q.height x ≤ 0 from not_lt.1 fun h =>
    disjoint_left.1 hc.disjoint (show 0 ≤ Q.height x from h.le) hx))).step_sameSets hsame,
    V ∩ U, hV.inter hU, fun x hx => ⟨hEV hx, hsub (le_of_eq hx)⟩, fun x hx => ?_⟩
  show ψ (Θ.symm x) = ψ₀ x
  rw [hfix' x hx.2, hψ hx.1]

/-- A path of sheets that stops near the edge keeps the sheet. -/
theorem Kept.of_path (h : Carries K P Q φ ψ) {Φ : ℝ → SphereThree → ℂ}
    (hΦ : Q.IsSheetPath Φ) (h0 : Φ 0 = ψ)
    (hU : ∃ U, IsOpen U ∧ Q.edge ⊆ U ∧ ∀ u, EqOn (Φ u) ψ U) : Kept K P Q φ ψ (Φ 1) :=
  have ⟨U, hU, hEU, he⟩ := hU
  ⟨h.step_path hΦ h0, U, hU, hEU, he 1⟩

/-- Keeping is transitive. -/
theorem Kept.trans {ψ' ψ'' : SphereThree → ℂ} (h : Kept K P Q φ ψ ψ')
    (h' : Kept K P Q φ ψ' ψ'') : Kept K P Q φ ψ ψ'' := by
  obtain ⟨-, U, hU, hEU, he⟩ := h
  obtain ⟨hc, V, hV, hEV, he'⟩ := h'
  exact ⟨hc, U ∩ V, hU.inter hV, subset_inter hEU hEV, fun x hx => (he' hx.2).trans (he hx.1)⟩

/-- A sheet keeps itself. -/
theorem Kept.refl (h : Carries K P Q φ ψ) : Kept K P Q φ ψ ψ :=
  ⟨h, univ, isOpen_univ, subset_univ _, fun _ _ => rfl⟩

end Canon.Sutured

end
