import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FreeAtlas
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ColourCoefficient
import Canon.Lemmas.MainEquivalence.Push.PairAtlas

/-!
# Coefficients on free atlases and on universal points

A point with exactly one map to every point over a reduced algebra of finite type may replace a free
atlas: the atlas is an affine space over it, and coefficients do not change along affine spaces.

## Main results

* `MainEquivalence.IsFreeAtlas.exists_isFreeExtension`: the affine space.
* `SatakeTheory.MainEquivalence.nonempty_colourCoefficient_iso_of_isFreeExtension`: coefficients.
-/

noncomputable section

universe u

open CategoryTheory Limits LanglandsSpectral
open DerivedGeometry (ClassicalPrestack differentialOperators)
open BunUnipotent (IsFreeExtension)
open SatakeTheory.CoarseFunctor

namespace MainEquivalence

/-- A free atlas is an affine space over an object that has exactly one map to every object over a
reduced algebra of finite type. -/
theorem IsFreeAtlas.exists_isFreeExtension {k : Type u} [Field k] {E : Type*} [Category* E]
    {p : E ⥤ CommAlgCat.{u} k} {z e : E} (hz : IsFreeAtlas p z) [Algebra.FiniteType k (p.obj z)]
    [IsReduced (p.obj z)] [Algebra.FiniteType k (p.obj e)] [IsReduced (p.obj e)]
    (he : ∀ w, Algebra.FiniteType k (p.obj w) → IsReduced (p.obj w) → Nonempty (Unique (e ⟶ w))) :
    ∃ (m : e ⟶ z) (n : ℕ) (x : Fin n → p.obj z), IsFreeExtension (p.map m) x := by
  obtain ⟨c, i, j, n, x, hx, h⟩ := isFreeAtlas_iff.1 hz e
  obtain ⟨a, -⟩ := hx.exists_iso_mvPolynomial
  have hc : Algebra.FiniteType k (p.obj c) :=
    .equiv (.trans (S := p.obj e) ‹_› inferInstance) (CommAlgCat.algEquivOfIso a)
  have hc' : IsReduced (p.obj c) :=
    isReduced_of_injective _ (CommAlgCat.algEquivOfIso a).symm.injective
  obtain ⟨u⟩ := he c hc hc'
  obtain ⟨m⟩ := he z ‹_› ‹_›
  obtain ⟨s, ⟨hs, hs'⟩, -⟩ := h m.default (𝟙 z)
  have hj : s ≫ j = 𝟙 c := (h i j).unique ⟨(u.uniq _).trans (u.uniq _).symm,
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j) hs').trans (Category.id_comp j))⟩
    ⟨Category.comp_id _, Category.comp_id _⟩
  let t : c ≅ z := ⟨s, j, hj, hs'⟩
  exact ⟨m.default, n, _, hx.of_iso (.refl _) (p.mapIso t) (by
    rw [← hs, Functor.map_comp]
    exact Category.id_comp _)⟩

end MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {S : CommAlgCat.{u} k} [Algebra.Smooth k S] {X : ClassicalPrestack k}

/-- **A coefficient of sheaves does not change** along affine spaces. -/
theorem nonempty_colourCoefficient_iso_of_isFreeExtension {v w : X.obj}
    [Algebra.Smooth k (X.p.obj v)] [Algebra.Smooth k (X.p.obj w)] (m : v ⟶ w) {n : ℕ}
    {x : Fin n → X.p.obj w} (h : IsFreeExtension (X.p.map m) x) (f : S ⟶ X.p.obj v)
    (ψ : X.p.obj v) :
    Nonempty (colourCoefficient v f ψ ≅ colourCoefficient w (f ≫ X.p.map m) (X.p.map m ψ)) := by
  have := isEquivalence_toSheafColours X.deRham
  have e (z : X.obj) [Algebra.Smooth k (X.p.obj z)] (g : S ⟶ X.p.obj z) (φ : X.p.obj z) :
      colourCoefficient z g φ = (toSheafColours X.deRham).inv ⋙ Joint.coefficient z g.hom φ := rfl
  rw [e, e]
  exact (h.nonempty_coefficient_iso m f.hom ψ).map (Functor.isoWhiskerLeft _)

end SatakeTheory.MainEquivalence

end
