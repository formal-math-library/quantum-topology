import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSphere
import Canon.Published3.Triangulation.OrientableGluing

/-!
# Signs on tetrahedra and orientable gluings

The proofs on normal surfaces give the tetrahedra of a gluing signs in `ℤ / 2` that go over across
every face as orientations do. These are the official orientations of the gluing, written
additively.

## Main results

* `Published3.Links.OrientableGluing.isSigning_iff`: signs are orientations.
* `Published3.Links.OrientableGluing.hasSigns_iff`: a gluing has signs if and only if it is
  orientable.
-/

open NormalSurfaces

namespace Published3.Links.OrientableGluing

/-- The sign `(-1) ^ a` of a number modulo two. -/
def sign (a : ZMod 2) : ℤˣ := if a = 0 then 1 else -1

theorem surjective_sign : Function.Surjective sign := by decide

variable {n : ℕ} (g : TetrahedralGluing (Fin n))

/-- **Signs are orientations.** The signs of the proofs orient the gluing in the official sense. -/
theorem isSigning_iff (μ : Fin n → ZMod 2) :
    IsSigning g μ ↔ IsGluingOrientation g.toPartialGluing fun t => sign (μ t) := by
  have key : ∀ (a b : ZMod 2) (s : ℤˣ),
      b = a + (if s = 1 then 1 else 0) ↔ sign b = -s * sign a := by decide
  constructor
  · rintro h f _ _ ⟨⟩
    exact (key _ _ _).1 (h f)
  · exact fun h f => (key _ _ _).2 (h f _ _ rfl)

/-- **Orientable gluings.** A gluing of all faces has signs in the sense of the proofs exactly when
it is orientable. -/
theorem hasSigns_iff : HasSigns g ↔ IsOrientableGluing g.toPartialGluing := by
  constructor
  · exact fun ⟨μ, h⟩ => ⟨_, (isSigning_iff g μ).1 h⟩
  · rintro ⟨ε, h⟩
    choose μ hμ using fun t => surjective_sign (ε t)
    obtain rfl : (fun t => sign (μ t)) = ε := funext hμ
    exact ⟨μ, (isSigning_iff g μ).2 h⟩

end Published3.Links.OrientableGluing
