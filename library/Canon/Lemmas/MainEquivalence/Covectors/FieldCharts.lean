import Canon.Lemmas.MainEquivalence.Covectors.ProductPoints
import Canon.Lemmas.MainEquivalence.Covectors.SmoothLocal

/-!
# Charts at the points with values in fields

A smooth stack has charts at its points with values in a field, at least over a larger field.  So a
product of two such stacks has charts that are products.

## Main definition

* `DerivedGeometry.ClassicalPrestack.HasFieldCharts`: charts at points with values in fields.

## Main results

* `DerivedGeometry.ClassicalPrestack.HasFieldCharts.exists_isProductPoint`: products of charts.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k]

/-- **Charts at points with values in fields**: over a larger field such a point comes from a smooth
algebra with coordinates, which lifts along square-zero thickenings and belongs to a given class. -/
def HasFieldCharts (X : ClassicalPrestack k) (C : ObjectProperty X.obj := ⊤) : Prop :=
  ∀ ⦃x : X.obj⦄, IsField (X.p.obj x) → ∃ (y : X.obj) (_ : x ⟶ y) (w : X.obj) (_ : w ⟶ y) (n : ℕ)
    (_ : CoordinateSystem k (X.p.obj w) (Fin n)), C w ∧ IsField (X.p.obj y) ∧
      Algebra.Smooth k (X.p.obj w) ∧ X.HasInfinitesimalLifting w

variable {W T : ClassicalPrestack k} {C : ObjectProperty T.obj}

/-- **Charts of products**: over a larger field a point of a product with values in a field comes
from a product of charts. -/
theorem HasFieldCharts.exists_isProductPoint (hW : W.HasFieldCharts) (hT : T.HasFieldCharts C)
    {z : (W.prod T).obj} (hz : IsField ((W.prod T).p.obj z)) :
    ∃ (y : (W.prod T).obj) (_ : z ⟶ y) (w : W.obj) (u : T.obj) (P : (W.prod T).obj)
      (m : w ⟶ P.fst) (n : u ⟶ P.snd) (_ : P ⟶ y) (i j : ℕ)
      (_ : CoordinateSystem k (W.p.obj w) (Fin i)) (_ : CoordinateSystem k (T.p.obj u) (Fin j)),
      IsProductPoint m n ∧ C u ∧ IsField ((W.prod T).p.obj y) ∧ Algebra.Smooth k (W.p.obj w) ∧
        Algebra.Smooth k (T.p.obj u) ∧ W.HasInfinitesimalLifting w ∧
          T.HasInfinitesimalLifting u := by
  have he {A B : CommAlgCat.{u} k} (e : A ≅ B) (hA : IsField A) : IsField B :=
    (CommAlgCat.algEquivOfIso e).symm.toRingEquiv.isField hA
  obtain ⟨y₁, f₁, w, g₁, i, c, -, hy₁, hw, hw'⟩ := hW (x := z.fst) hz
  obtain ⟨z₁, l₁, e₁, hl₁⟩ := (W.prod T).exists_lift_iso z (W.p.map f₁)
  obtain ⟨a₁, -, -⟩ := W.exists_factor f₁ l₁.fst e₁.hom hl₁
  obtain ⟨y₂, f₂, u, g₂, j, d, hC, hy₂, hu, hu'⟩ := hT (x := z₁.snd)
    (he (e₁ ≪≫ eqToIso z₁.base_eq.symm) hy₁)
  obtain ⟨z₂, l₂, e₂, hl₂⟩ : ∃ (z₂ : (W.prod T).obj) (l₂ : z₁ ⟶ z₂)
      (e₂ : T.p.obj y₂ ≅ W.p.obj z₂.fst),
        W.p.map l₂.fst = (eqToHom z₁.base_eq.symm ≫ T.p.map f₂) ≫ e₂.hom :=
    (W.prod T).exists_lift_iso z₁ _
  obtain ⟨a₂, -, -⟩ := T.exists_factor f₂ l₂.snd (e₂.hom ≫ eqToHom z₂.base_eq.symm) (by
    rw [← cancel_mono (eqToHom z₂.base_eq), map_snd_eqToHom, hl₂]
    simp)
  obtain ⟨P, m, n, h⟩ := ClassicalPrestack.exists_isProductPoint w u
  obtain ⟨t, -, -⟩ := h.existsUnique (z := z₂) (g₁ ≫ a₁ ≫ l₂.fst) (g₂ ≫ a₂)
  exact ⟨z₂, l₁ ≫ l₂, w, u, P, m, n, t, i, j, c, d, h, hC, he e₂ hy₂, hw, hu, hw', hu'⟩

end DerivedGeometry.ClassicalPrestack
