import Canon.Lemmas.FurtherNotions.FermionTwist.GermCoefficients
import Canon.Lemmas.Supergeometry.Line.BoundaryFrames

/-!
# Spinors on closed components as functionals

## Main definitions

* `Supermanifold.LineBordism.vanishingEquiv`: over a point the harmonic spinors on the closed
  components of a bordism are the functionals on the components of the spin double cover that vanish
  at the ends.

## Main results

* `Supermanifold.LineBordism.vanishingEquiv_spinMap`: the functional of the pullback of a spinor
  along the germ of an isometry.
-/

open TopologicalSpace Set Module FurtherTheory
open scoped Manifold

noncomputable section

namespace Supermanifold

open LineFamily

variable {S S' : Supermanifold.{0}}

/-- The pullback of a spinor along the germ of an isometry has in a frame the coefficient that the
spinor has in the image of the frame. -/
theorem LineFamily.Frame.IsImage.hasCoefficient_pullback {Y' : LineFamily S'} {Y : LineFamily S}
    {A' : Set Y'.total.space} {A : Set Y.total.space} [Subsingleton S'.space] (hS : S'.oddDim = 0)
    {φ : Germ A' A} {b' : Y'.Frame A'} {b : Y.Frame A} (h : Frame.IsImage φ b' b)
    {U : Opens Y.total.space} {V : Opens Y'.total.space} {ψ : Y.total.functions U}
    {a : Y'.total.functions V} (ha : φ.IsPullback ψ a) {r : ℝ} (hb : b.HasCoefficient ψ r) :
    b'.HasCoefficient a r := by
  obtain ⟨κ, rfl, hκ, hs⟩ := h
  obtain ⟨W, hW, hW', hA, e⟩ := Germ.isPullback_mk_iff.1 ha
  have h₁ : IsMultipleAt (κ.1.map.pullback U ψ) (κ.1.map.pullback _ b.2.1.1.coords.odd)
      ⟨b'.point, κ.2.1 b'.point.2⟩ ((b.1 : ℤ) * r) := IsMultipleAt.pullback κ.1.map (hκ ▸ hb)
  refine (congrArg (IsMultipleAt _ _ _) ?_).mp (FurtherNotions.isMultipleAt_of_sub
    (x := ⟨b'.point, κ.2.1 b'.point.2⟩) (h₁.trans (hs.isMultipleAt hS)) hW hW' (hA b'.point.2) e)
  rcases Int.units_eq_one_or b.1 with h | h <;> simp [h, mul_comm]

namespace LineBordism

variable {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁} {Y₀' Y₁' : LineObject S'}
  {B' : LineBordism Y₀' Y₁'} (hS : S.IsPoint) (hS' : S'.IsPoint)

include hS in
variable (B) in
/-- The harmonic spinors on the closed components of a bordism over a point are the functionals on
the components of the spin double cover that vanish at the ends: a spinor has twice its coefficients
as values. -/
theorem exists_vanishingEquiv (s : S.space) : ∃ e : B.closedSpinors ≃ₗ[ℝ]
    Fock.vanishing ((B.pieces s).copies (-1)).pieces.piece, ∀ a i (b : B.FibreFrame s) r,
      b.1.HasCoefficient a.1 r → (e a).1 (.of (toPiece (i, b))) = 2 * r := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  have h := B.exists_coefficients hS.2.1 1 s
  obtain ⟨e, he⟩ := h
  have h : (B.vanishingSpinors 1 s).comap (spinorEquiv (n := -1)).toLinearMap =
      Fock.vanishing ((B.pieces s).copies (-1)).pieces.piece :=
    SetLike.ext fun u => (mem_vanishing_iff (B := B) (n := -1) (u := u)).symm
  let e' := ((LinearEquiv.funUnique (Fin 1) ℝ _).symm.trans e).trans
    (((spinorEquiv (n := -1)).ofSubmodule' _).symm.trans (LinearEquiv.ofEq _ _ h))
  let V := Fock.vanishing ((B.pieces s).copies (-1)).pieces.piece
  refine ⟨e'.trans (.smulOfNeZero ℝ V 2 two_ne_zero), fun a i b r hr => ?_⟩
  have h := congrFun (congrArg Subtype.val ((spinorEquiv (n := -1)).apply_symm_apply
    (e fun _ => a).1)) (i, b)
  exact congrArg (2 * ·) (h.trans ((he (fun _ => a) i b).unique hr))

variable (B) in
/-- The harmonic spinors on the closed components of a bordism over a point as functionals. -/
def vanishingEquiv (s : S.space) :
    B.closedSpinors ≃ₗ[ℝ] Fock.vanishing ((B.pieces s).copies (-1)).pieces.piece :=
  (B.exists_vanishingEquiv hS s).choose

theorem vanishingEquiv_toPiece {s : S.space} {a : B.closedSpinors} {b : B.FibreFrame s} {r : ℝ}
    (h : b.1.HasCoefficient a.1 r) (i) :
    (B.vanishingEquiv hS s a).1 (.of (toPiece (i, b))) = 2 * r :=
  (B.exists_vanishingEquiv hS s).choose_spec a i b r h

/-- The functional of the pullback of a spinor. -/
theorem vanishingEquiv_spinMap {f : Hom S' S} {φ : Germ B'.core B.core}
    (hφ : IsIsometricGerm f B'.family B.family φ) {a : B.closedSpinors} {a' : B'.closedSpinors}
    (h : φ.IsPullback a.1 a'.1) {t : S'.space} (x : B'.Pieces (-1) t) :
    (B'.vanishingEquiv hS' t a').1 (.of x) =
      (B.vanishingEquiv hS (f t) a).1 (.of ⟨x.1, spinMap hφ t x.2⟩) := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  have : Subsingleton S'.space := hS'.2.2.elim fun _ => inferInstance
  obtain ⟨⟨i, b'⟩, rfl⟩ := surjective_toPiece x
  obtain ⟨b, hb⟩ := Frame.surjective_toSpin (Spin.map hφ b'.1.toSpin)
  have hi := (Frame.isImage_iff hφ).2 hb.symm
  obtain ⟨r, hr⟩ := Frame.exists_hasCoefficient (b := b) hS.2.1 a.2.1 trivial
  rw [vanishingEquiv_toPiece hS' (hi.hasCoefficient_pullback hS'.2.1 h hr),
    ← vanishingEquiv_toPiece hS (b := ⟨b, Subsingleton.elim _ _⟩) hr i]
  exact congrArg (fun x => (B.vanishingEquiv hS (f t) a).1 (.of ⟨i, x⟩))
    (congrArg ConnectedComponents.mk (Subtype.ext hb))

end LineBordism

end Supermanifold

end
