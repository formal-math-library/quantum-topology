/-
Simplices of spaces of morphisms of little discs.
-/
import Canon.Lemmas.InfinityCat.CoherentExtension
import Canon.Published5.LittleDiscs

/-!
# Simplices of spaces of morphisms of little discs

A simplex of a mapping object of `Published5.LittleDiscs n` is a continuous family of morphisms.
Composition is pointwise, and a simplex lies over a map of pointed sets exactly when each of its
morphisms does.

## Main definitions and results

* `Links5.LittleDiscs.familyOf`: the continuous family of morphisms of a simplex.
* `Links5.LittleDiscs.familyOf_sComp`: the family of a composite.
* `Links5.LittleDiscs.index_familyOf`: the map of pointed sets of a simplex over it.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SimplicialCategory

noncomputable section

namespace Links5.LittleDiscs

open Published5 (LittleDiscs)
open Published5.LittleDiscs (indexFunctor)

variable {n : ℕ} {p q r : LittleDiscs n} {d : SimplexCategoryᵒᵖ}

/-- The continuous family of morphisms of a simplex of a mapping object. -/
def familyOf (x : (sHom p q).obj d) : C(stdSimplex ℝ (Fin (d.unop.len + 1)), p ⟶ q) :=
  TopCat.toSSetObjEquiv (TopCat.of (p ⟶ q)) d x

/-- A simplex is determined by its family of morphisms. -/
theorem familyOf_ext {x y : (sHom p q).obj d} (h : ∀ t, familyOf x t = familyOf y t) : x = y :=
  (TopCat.toSSetObjEquiv (TopCat.of (p ⟶ q)) d).injective (ContinuousMap.ext h)

/-- The family of a composite of simplices is the pointwise composite. -/
theorem familyOf_sComp (x : (sHom p q).obj d) (y : (sHom q r).obj d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    familyOf (CoherentNerve.sComp x y) t = familyOf x t ≫ familyOf y t := by
  have hc : sHomComp p q r = Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (p ⟶ q))
      (TopCat.of (q ⟶ r)) ≫ TopCat.toSSet.map (eComp TopCat p q r) := rfl
  set w := (Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (p ⟶ q)) (TopCat.of (q ⟶ r))).app d
    (x, y)
  have h1 : (TopCat.toSSet.map (CartesianMonoidalCategory.fst (TopCat.of (p ⟶ q))
      (TopCat.of (q ⟶ r)))).app d w = x :=
    congrArg (fun φ => φ.app d (x, y))
      (Functor.Monoidal.μ_fst TopCat.toSSet (TopCat.of (p ⟶ q)) (TopCat.of (q ⟶ r)))
  have h2 : (TopCat.toSSet.map (CartesianMonoidalCategory.snd (TopCat.of (p ⟶ q))
      (TopCat.of (q ⟶ r)))).app d w = y :=
    congrArg (fun φ => φ.app d (x, y))
      (Functor.Monoidal.μ_snd TopCat.toSSet (TopCat.of (p ⟶ q)) (TopCat.of (q ⟶ r)))
  change familyOf ((sHomComp p q r).app d (x, y)) t = _
  rw [hc]
  change (eComp TopCat p q r) (TopCat.toSSetObjEquiv _ d w t) = _
  rw [← h1, ← h2]
  rfl

/-- The vertex of a mapping object given by a morphism. -/
theorem homEquiv'_eq (f : p ⟶ q) :
    homEquiv' p q f = (TopCat.toSSetObj₀Equiv (X := TopCat.of (p ⟶ q))).symm f := by
  rw [Equiv.eq_symm_apply, ← Published5.LittleDiscs.homEquiv'_symm_eq, Equiv.symm_apply_apply]

/-- The family of the constant simplex at a morphism is constant. -/
theorem familyOf_constSimplex (f : p ⟶ q) (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    familyOf (CoherentNerve.constSimplex f d) t = f := by
  unfold CoherentNerve.constSimplex
  rw [homEquiv'_eq]
  rfl

/-- All morphisms of a simplex over a map of pointed sets have this map of pointed sets. -/
theorem index_familyOf {γ : (indexFunctor n).obj p ⟶ (indexFunctor n).obj q}
    {x : (sHom p q).obj d} (hx : CoherentNerve.Over (indexFunctor n) γ x)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) : (indexFunctor n).map (familyOf x t) = γ := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
    isPreconnected_iff_preconnectedSpace.1
      (convex_stdSimplex ℝ (Fin (d.unop.len + 1))).isPreconnected
  have h := hx 0
  rw [Published5.LittleDiscs.homEquiv'_symm_eq] at h
  exact (funext fun i => Published5.LittleDiscs.Slot.index_eq_of_continuous
    ((Published5.LittleDiscs.continuous_slot i).comp (familyOf x).continuous) t _).trans h

end Links5.LittleDiscs
