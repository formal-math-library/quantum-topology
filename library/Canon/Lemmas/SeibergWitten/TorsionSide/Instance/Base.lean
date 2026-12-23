/-
The decorations of pieces by centres of the degrees of their fields.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricCentre
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Datum

/-!
# Connected pieces decorated by centres

A decoration of a connected piece is a centre of the degrees of its fields.  It fixes the classes
of the monopoles, and with them the shift of every filling and gluing; only the signs of fillings
and gluings are further data.  The system is centred by its decorations.

## Main definitions

* `SeibergWitten.TorsionSide.Comparison.ofDegree`: the decorations, for given signs.
* `SeibergWitten.TorsionSide.Comparison.ofDegreeCentring`: its centring.
-/

noncomputable section

namespace SeibergWitten.TorsionSide.Comparison

variable (fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop)
  (glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop)

/-- The decorations by centres on connected pieces, with the given signs. -/
def ofDegree : Comparison where
  Base E := {m : E.H // ConnectedSpace E.carrier ∧ E.IsCentre m}
  IsFillComparison b b' f s σ := f.inclH b.1 + 2 • s + f.core = b'.1 ∧ fillSign f σ
  IsGlueComparison b₁ b₂ b f s σ :=
    b.1 + 2 • s = f.inclH₁ b₁.1 + f.inclH₂ b₂.1 ∧ glueSign f σ

/-- The centring by the decorations. -/
def ofDegreeCentring : Centring (geometricSystem (ofDegree fillSign glueSign)) where
  centre E φ := φ E.base.1
  centre_fill {E M} f c := by
    have h : ∀ {A : Type} [AddCommGroup A] (c : A →+ ℤ) {x y z w : A},
        x + 2 • y + z = w → c x + 2 * c y + c z = c w := fun c x y z w e => by
      rw [← e, map_add, map_add, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
    exact h (A := M.manifold.H) c f.isComparison.1
  centre_glue {E₁ E₂ M} f c := by
    have h : ∀ {A : Type} [AddCommGroup A] (c : A →+ ℤ) {x y z w : A},
        x + 2 • y = z + w → c x + 2 * c y = c z + c w := fun c x y z w e => by
      rw [← map_add c z, ← e, map_add, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
    exact h (A := M.manifold.H) c f.isComparison.1

end SeibergWitten.TorsionSide.Comparison

end
