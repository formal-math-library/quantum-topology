/-
Centred decorations of the geometric torus system.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Centre
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem

/-!
# Centres of pieces with torus ends

A centre of a piece is a class of `H₁` modulo torsion, twice the degree of its base structure.
Any decoration is refined by centres, with shifts which a filling and a gluing must respect; the
refined system is centred.

## Main definitions

* `SeibergWitten.TorsionSide.Comparison.centred`: decorations with a centre.
* `SeibergWitten.TorsionSide.Comparison.centring`: the centring of the refined system.

## Main results

* `SeibergWitten.TorsionSide.Comparison.exists_centre_fill`: the centre after a filling is
  determined by the one before, the shift and the core.
-/

noncomputable section

namespace SeibergWitten.TorsionSide

namespace Comparison

variable (K : Comparison)

/-- The decorations of `K` with a centre. -/
def centred : Comparison where
  Base E := K.Base E × E.H
  IsFillComparison b b' f s σ :=
    K.IsFillComparison b.1 b'.1 f s σ ∧ f.inclH b.2 + 2 • s + f.core = b'.2
  IsGlueComparison b₁ b₂ b f s σ :=
    K.IsGlueComparison b₁.1 b₂.1 b.1 f s σ ∧
      b.2 + 2 • s = f.inclH₁ b₁.2 + f.inclH₂ b₂.2

/-- The system of decorations with centres is centred. -/
def centring : Centring (geometricSystem K.centred) where
  centre E φ := φ E.base.2
  centre_fill {E M} f c := by
    have h : ∀ {A : Type} [AddCommGroup A] (c : A →+ ℤ) {x y z w : A},
        x + 2 • y + z = w → c x + 2 * c y + c z = c w := fun c x y z w e => by
      rw [← e, map_add, map_add, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
    exact h (A := M.manifold.H) c f.isComparison.2
  centre_glue {E₁ E₂ M} f c := by
    have h : ∀ {A : Type} [AddCommGroup A] (c : A →+ ℤ) {x y z w : A},
        x + 2 • y = z + w → c x + 2 * c y = c z + c w := fun c x y z w e => by
      rw [← map_add c z, ← e, map_add, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
    exact h (A := M.manifold.H) c f.isComparison.2

variable {K}

/-- The centre after a filling exists, whatever the centre before. -/
theorem exists_centre_fill {E M : TorusManifold} {b : K.centred.Base E} {b' : K.Base M}
    {f : TorusFilling E M} {s : M.H} {σ : ℤˣ} (h : K.IsFillComparison b.1 b' f s σ) :
    ∃ m : M.H, K.centred.IsFillComparison b (b', m) f s σ :=
  ⟨_, h, rfl⟩

end Comparison

end SeibergWitten.TorsionSide

end
