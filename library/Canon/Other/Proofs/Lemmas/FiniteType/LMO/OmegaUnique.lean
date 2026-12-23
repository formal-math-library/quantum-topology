import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaValueReversal
import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.Unknot.FramedType

/-!
# `Ω_n` of a framed link has one value

Framed unknots with one framing number are isotopic up to direction and the classes `[ι_n Ž]` do
not see directions, so the normalising classes, and with them `Ω_n`, are unique and depend only
on the unoriented isotopy class.

## Main results

* `Canon.FiniteType.LMO.IsUnknotValue.unique`, `Canon.FiniteType.LMO.IsOmega.unique`,
  `Canon.FiniteType.LMO.IsOmega.of_isIsotopicUnoriented`.
-/

namespace Canon.FiniteType.LMO

variable {n : ℕ} {F G : SpatialFramedLink} {w w' : TruncatedTrivalentAlgebra ℂ n}

/-- Framed links isotopic up to direction have the same class. -/
theorem IsIotaValue.of_isIsotopicUnoriented (h : IsIotaValue n F w)
    (hFG : F.IsIsotopicUnoriented G) : IsIotaValue n G w :=
  let ⟨r, hr⟩ := hFG
  (h.reverseComponents r).of_isIsotopic hr

/-- The unknots with one framing number have one class. -/
theorem IsUnknotValue.unique {f : ℤ} (h : IsUnknotValue n f w) (h' : IsUnknotValue n f w') :
    w = w' := by
  obtain ⟨U, hU, hf, hw⟩ := h
  obtain ⟨U', hU', hf', hw'⟩ := h'
  exact (hw.of_isIsotopicUnoriented
    (SpatialFramedLink.isIsotopicUnoriented_of_isUnknot hU hU' hf hf')).unique hw'

/-- A framed link has one value `Ω_n`. -/
theorem IsOmega.unique {x x' : TruncatedTrivalentAlgebra ℂ n} (h : IsOmega n F x)
    (h' : IsOmega n F x') : x = x' := by
  obtain ⟨a, b, w, ha, hb, hw, rfl⟩ := h
  obtain ⟨a', b', w', ha', hb', hw', rfl⟩ := h'
  obtain rfl := Units.ext (ha.unique ha')
  obtain rfl := Units.ext (hb.unique hb')
  rw [hw.unique hw']

/-- Framed links isotopic up to direction have the same `Ω_n`. -/
theorem IsOmega.of_isIsotopicUnoriented {x : TruncatedTrivalentAlgebra ℂ n} (h : IsOmega n F x)
    (hFG : F.IsIsotopicUnoriented G) : IsOmega n G x := by
  obtain ⟨a, b, w, ha, hb, hw, rfl⟩ := h
  obtain ⟨hp, hm⟩ := hFG.inertia_eq
  refine ⟨a, b, w, ha, hb, hw.of_isIsotopicUnoriented hFG, ?_⟩
  simp only [SpatialFramedLink.sigmaPos, SpatialFramedLink.sigmaNeg, hp, hm]

end Canon.FiniteType.LMO
