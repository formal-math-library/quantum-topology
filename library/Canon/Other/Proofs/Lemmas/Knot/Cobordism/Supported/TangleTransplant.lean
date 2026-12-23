import Canon.Other.Proofs.Knot.Cobordism.TangleCobordism
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.MovieExistence
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Euler
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Rim
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InsertionExists
import Canon.Other.Proofs.Lemmas.LinkHomology.StackEuler

/-!
# Transplanting cobordisms between tangle diagrams

A cobordism between tangle diagrams placed into other drawn links is one between the same tangle
diagrams, of the same degree.

## Main results

* `TangleCobordism.hasEulerChar`, `TangleCobordism.eulerCharacteristic_eq_degree`;
* `TangleCobordism.exists_transplant`.
-/

noncomputable section

open Set

namespace Canon

variable {b : ℕ} {c : ℝ × ℝ} {r : ℝ} {W W' : DrawnTangle b}

namespace TangleCobordism

variable {X Y X₀ Y₀ : DrawnDiagram} (C : TangleCobordism X₀ Y₀ c r W W')

/-- The degree is the Euler characteristic, which the cobordism has. -/
theorem hasEulerChar : HasEulerChar C.carrier C.degree := by
  obtain ⟨T, -, hT, ⟨J⟩⟩ := LinkCobordism.exists_isotopic_collared_movie C.isCollared
    X₀.drawing Y₀.drawing
  obtain ⟨F, hF, hF', -, -, himg, -⟩ := hT
  let φ : SpaceTime ≃ₜ SpaceTime :=
    { toEquiv := F 1
      continuous_toFun :=
        (LinkCobordism.contDiff_apply_one hF).continuous
      continuous_invFun :=
        (LinkCobordism.contDiff_symm_apply_one hF').continuous }
  have h := (J.hasEulerChar_below le_rfl T.hasEulerChar_below_zero).2 le_rfl
  rw [LinkCobordism.below_one, zero_add] at h
  have hC := (h.of_homeomorph (Homeomorph.setCongr himg.symm)).of_homeomorph
    (φ.image C.carrier).symm
  rw [degree, hC.eulerCharacteristic_eq]
  exact hC

/-- A link cobordism that agrees over the disc with a cobordism between tangle diagrams, and is
supported there, has the degree of that one as Euler characteristic. -/
theorem eulerCharacteristic_eq_degree {S : LinkCobordism X.link Y.link}
    (hS : S.IsSupportedOver c r) (h : S.AgreesOver C.toLinkCobordism c r) :
    eulerCharacteristic S.carrier = C.degree :=
  h.eulerCharacteristic_eq hS C.isSupported C.isOver.isPiece.isRimList C.hasEulerChar

/-- A cobordism between tangle diagrams is transplanted into drawn links that agree with its own
over the disc and with each other outside, without change of degree. -/
theorem exists_transplant (hX : X₀.link.AgreesOn X.link (roundDisc c r))
    (hY : Y₀.link.AgreesOn Y.link (roundDisc c r))
    (hout : X.link.AgreesOn Y.link (openRoundDisc c r)ᶜ) :
    ∃ C' : TangleCobordism X Y c r W W',
      C'.toLinkCobordism.AgreesOver C.toLinkCobordism c r ∧ C'.degree = C.degree := by
  obtain ⟨S, hS, hag⟩ := C.toCollaredCobordism.exists_transplant C.isSupported hX hY hout
  exact ⟨⟨S, hS, C.isOver.of_agreesOn hX, C.isOver'.of_agreesOn hY, C.rim_eq⟩, hag,
    C.eulerCharacteristic_eq_degree hS hag⟩

end TangleCobordism

end Canon

end
