/-
The signs of cappings and of gluings followed by cappings.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Base
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Cut
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.GlueParity
import Canon.Lemmas.SeibergWitten.TorsionSide.Capping

/-!
# The signs of cappings

With the signs of fillings read on closings, the fillings of a capping compose to a closing of
the capped piece, and their signs multiply.  So the parity of a field of the piece, completed
over all the cores, is that of the closed manifold up to the product of these signs and one sign
for each core; a gluing followed by a capping brings in the sign of the gluing as well.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.Closing.ofClosed`: the closing of a closed manifold.
* `SeibergWitten.TorsionSide.Comparison.Capping.closing`: the closing of a capping.

## Main results

* `SeibergWitten.TorsionSide.Comparison.Capping.sign_closing`: the signs of cappings telescope.
* `SeibergWitten.TorsionSide.Comparison.Capping.closedParity_capField_closing`: the parity of
  the capped field of a piece.
* `SeibergWitten.TorsionSide.Comparison.Capping.closedParity_capField_gluedField`: the parity of
  the capped field of a gluing.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace SeibergWitten.TorsionSide

namespace TorusManifold.Closing

/-- **The closing of a closed manifold**: itself, with no solid tori. -/
def ofClosed (M : TorusManifold) (h : M.numEnds = 0) : M.Closing :=
  have : IsEmpty (Fin M.numEnds) := by rw [h]; infer_instance
  { space := M
    numEnds_eq := h
    tubes :=
      { tube := isEmptyElim
        isOpenEmbedding_tube := fun i => isEmptyElim i
        isLocalDiffeomorph_tube := fun i => isEmptyElim i
        disjoint_tube := fun i => isEmptyElim i
        disjoint_tube_torusEnd := fun i => isEmptyElim i }
    incl := ContinuousMap.id _
    isOpenEmbedding_incl := Topology.IsOpenEmbedding.id
    isLocalDiffeomorph_incl := (Diffeomorph.refl (𝓡 3) M.carrier ∞).isLocalDiffeomorph
    preserves_incl := Manifold.Orientation.Preserves.id M.orientation
    range_incl := by simp [TorusTubes.coreSet]
    coord := isEmptyElim
    coord_mul := fun i => isEmptyElim i
    incl_torusEnd := fun i => isEmptyElim i }

/-- On a closed manifold the field of the closing is the field itself. -/
theorem capField_ofClosed (M : TorusManifold) (h : M.numEnds = 0) (Q : M.OutwardField) :
    (ofClosed M h).capField Q = Q.toFun := by
  have : IsEmpty (Fin M.numEnds) := by rw [h]; infer_instance
  funext x
  simp only [capField, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  exact (pushFieldZero_apply Function.injective_id Q.toFun x).trans
    (DFunLike.congr_fun mfderiv_id (Q.toFun x))

/-- **The sign of the closing of a closed manifold** is the parity of its field. -/
theorem sign_ofClosed (M : TorusManifold) (h : M.numEnds = 0)
    (hQ : ∃ Q : M.OutwardField, Q.bound ≤ -1) :
    (ofClosed M h).sign = M.closedParity hQ.choose.toFun := by
  rw [sign_eq_fieldSign _ hQ, fieldSign, h, pow_zero, one_mul, capField_ofClosed M h]
  rfl

/-- The parity of the capped field from the sign against the field. -/
theorem closedParity_capField {E : TorusManifold} (κ : E.Closing) (Q : E.OutwardField) :
    κ.space.closedParity (κ.capField Q) = (-1) ^ E.numEnds * κ.fieldSign Q := by
  rw [fieldSign, ← mul_assoc, Int.units_mul_self, one_mul]

end TorusManifold.Closing

namespace Comparison

namespace Capping

variable {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}

/-- **The closing of a capping**: its fillings, followed by the closed manifold. -/
def closing : ∀ {E : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Piece},
    Capping E → E.manifold.Closing
  | E, nil h => .ofClosed E.manifold h
  | _, cons f c => (closing c).comp f.filling f.isComparison.2.isLinear

/-- The closing of a capping closes up to the closed manifold of the capping. -/
theorem space_closing :
    ∀ {E : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Piece} (c : Capping E),
      c.closing.space = c.closed.manifold
  | _, nil _ => rfl
  | _, cons _ c => space_closing c

/-- **The signs of cappings telescope.** -/
theorem sign_closing :
    ∀ {E : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Piece} (c : Capping E),
      c.closing.sign =
        c.totalSign * (TorusManifold.Closing.ofClosed c.closed.manifold c.numEnds_closed).sign
  | _, nil _ => (one_mul _).symm
  | _, cons f c => by
    show ((closing c).comp f.filling _).sign = f.sign * totalSign c * _
    rw [f.isComparison.2.sign_comp, sign_closing c, mul_assoc]
    rfl

variable {E M : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Piece}

/-- The sign of the closing of a capping is its product times the parity of the closed field. -/
theorem sign_closing_eq (c : Capping M)
    (h : ∃ Q : c.closed.manifold.OutwardField, Q.bound ≤ -1) :
    c.closing.sign = c.totalSign * c.closed.manifold.closedParity h.choose.toFun := by
  rw [sign_closing, TorusManifold.Closing.sign_ofClosed]

/-- **The parity of the capped field of a piece**: one sign for each core, the signs of the
fillings and the parity of the closed manifold. -/
theorem closedParity_capField_closing (c : Capping E)
    (hE : ∃ Q : E.manifold.OutwardField, Q.bound ≤ -1)
    (h : ∃ Q : c.closed.manifold.OutwardField, Q.bound ≤ -1) :
    c.closing.space.closedParity (c.closing.capField hE.choose) =
      (-1) ^ E.manifold.numEnds * c.totalSign * c.closed.manifold.closedParity h.choose.toFun := by
  rw [TorusManifold.Closing.closedParity_capField,
    ← TorusManifold.Closing.sign_eq_fieldSign _ hE, sign_closing_eq c h, mul_assoc]

variable {E₁ E₂ N : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ)
  (fun {_ _ _} f σ => TorusGluing.HasSign f σ)).Piece}

/-- A gluing followed by a capping multiplies the sign of the closing by that of the gluing. -/
theorem fieldSign_gluedField (f : Glue _ E₁ E₂ N) (c : Capping N)
    (h₁ : ∃ Q : E₁.manifold.OutwardField, Q.bound ≤ -1)
    (h₂ : ∃ Q : E₂.manifold.OutwardField, Q.bound ≤ -1) :
    c.closing.fieldSign (f.gluing.gluedField h₁ h₂) = f.sign * c.closing.sign :=
  f.isComparison.2.fieldSign_gluedField h₁ h₂ _

/-- **The parity of the capped field of a gluing**: the sign of the gluing times one sign for
each core, the signs of the fillings and the parity of the closed manifold. -/
theorem closedParity_capField_gluedField (f : Glue _ E₁ E₂ N) (c : Capping N)
    (h₁ : ∃ Q : E₁.manifold.OutwardField, Q.bound ≤ -1)
    (h₂ : ∃ Q : E₂.manifold.OutwardField, Q.bound ≤ -1)
    (h : ∃ Q : c.closed.manifold.OutwardField, Q.bound ≤ -1) :
    c.closing.space.closedParity (c.closing.capField (f.gluing.gluedField h₁ h₂)) =
      (-1) ^ N.manifold.numEnds * (f.sign * c.totalSign) *
        c.closed.manifold.closedParity h.choose.toFun := by
  rw [TorusManifold.Closing.closedParity_capField, fieldSign_gluedField f c h₁ h₂,
    sign_closing_eq c h]
  simp only [mul_assoc]

end Capping

end Comparison

end SeibergWitten.TorsionSide

end
