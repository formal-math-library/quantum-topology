import Canon.Lemmas.MainEquivalence.Covectors.Proofs.CrystalRules
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.HalfTwisted
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.Charts

/-!
# Covectors of truncated crystals

The degrees of half-twisted crystals for a t-structure are read on smooth charts. On a chart a
truncation of a crystal has the same cohomology as the crystal in some degrees and none in the
others. So the covectors of the truncation are covectors of the crystal.

## Main results

* `SatakeTheory.MainEquivalence.IsCovectorOf.of_truncLE`: truncation from above.
* `SatakeTheory.MainEquivalence.IsCovectorOf.of_truncGE`: truncation from below.
-/

noncomputable section

universe u

open CategoryTheory Limits Triangulated DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsStatement
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {L : StackLine X}

/-- A map of half-twisted crystals on the cohomology on a chart. -/
theorem bijective_chartModule_map {M N : StableHomotopy (isStableCategory_halfTwisted L)}
    {f : M ⟶ N} {w : (squareRootGerbe L).obj} [hw : Algebra.Smooth k ((squareRootGerbe L).p.obj w)]
    (hwl : (squareRootGerbe L).HasInfinitesimalLifting w) {i : ℤ}
    (h : IsIso ((ofHalfTwisted L ⋙ chartHomology ⟨w, hw, hwl⟩).map (f⟦i⟧' ))) :
    Function.Bijective ((chartModule w).map (((ofHalfTwisted L).map f)⟦i⟧' )).hom :=
  (ConcreteCategory.isIso_iff_bijective ((chartHomology ⟨w, hw, hwl⟩).map
    (((ofHalfTwisted L).map f)⟦i⟧' ))).1 ((NatIso.isIso_map_iff (Functor.isoWhiskerRight
      ((ofHalfTwisted L).commShiftIso i) (chartHomology ⟨w, hw, hwl⟩)) f).1 h)

/-- The cohomology of a half-twisted crystal on a chart in a degree in which there is none. -/
theorem subsingleton_chartModule {M : StableHomotopy (isStableCategory_halfTwisted L)}
    {w : (squareRootGerbe L).obj} [hw : Algebra.Smooth k ((squareRootGerbe L).p.obj w)]
    (hwl : (squareRootGerbe L).HasInfinitesimalLifting w) {i : ℤ}
    (h : IsZero ((ofHalfTwisted L ⋙ chartHomology ⟨w, hw, hwl⟩).obj (M⟦i⟧))) :
    Subsingleton ((chartModule w).obj (((ofHalfTwisted L).obj M)⟦i⟧)) :=
  ModuleCat.subsingleton_of_isZero ((isZero_chartHomology_iff w hwl _).1
    (((chartHomology ⟨w, hw, hwl⟩).mapIso (((ofHalfTwisted L).commShiftIso i).app M)).isZero_iff.1
      h))

variable {t : TStructure (StableHomotopy (isStableCategory_halfTwisted L))}
  (ht : IsReadOn t fun w => ofHalfTwisted L ⋙ chartHomology w) {A : Type u} [CommRing A]
  [Algebra k A] {N : StableHomotopy (isStableCategory_halfTwisted L)}
  {α : A →ₐ[k] End ((ofHalfTwisted L).obj N)} {x : X.obj} {ξ : Covector x} {n : ℤ}

include ht

/-- **Truncation from below** gives no new covectors. -/
theorem IsCovectorOf.of_truncGE {β : A →ₐ[k] End ((ofHalfTwisted L).obj ((t.truncGE n).obj N))}
    (hβ : ∀ a, α a ≫ (ofHalfTwisted L).map ((t.truncGEπ n).app N) =
      (ofHalfTwisted L).map ((t.truncGEπ n).app N) ≫ β a) (h : IsCovectorOf β ξ) :
    IsCovectorOf α ξ := by
  obtain ⟨P, u, ξ', hP, χ, hf, hu, w, hw, m, c, p, i, hwl, h⟩ := h
  refine ⟨P, u, ξ', hP, χ, hf, hu, w, hw, m, c, p, i, hwl,
    h.of_surjective (chartAction_comp_map hβ w i) ?_⟩
  by_cases hi : n ≤ i
  · exact (bijective_chartModule_map hwl (ht.isIso_map_truncGEπ N hi ⟨w, hw, hwl⟩)).2
  · have := subsingleton_chartModule hwl
      ((ht.ge_iff n _).1 (t.isGE_truncGE_obj N n n le_rfl).ge ⟨w, hw, hwl⟩ i (by lia))
    exact fun y => ⟨0, Subsingleton.elim _ _⟩

/-- **Truncation from above** gives no new covectors. -/
theorem IsCovectorOf.of_truncLE {β : A →ₐ[k] End ((ofHalfTwisted L).obj ((t.truncLE n).obj N))}
    (hβ : ∀ a, β a ≫ (ofHalfTwisted L).map ((t.truncLEι n).app N) =
      (ofHalfTwisted L).map ((t.truncLEι n).app N) ≫ α a) (h : IsCovectorOf β ξ) :
    IsCovectorOf α ξ := by
  obtain ⟨P, u, ξ', hP, χ, hf, hu, w, hw, m, c, p, i, hwl, h⟩ := h
  refine ⟨P, u, ξ', hP, χ, hf, hu, w, hw, m, c, p, i, hwl, ?_⟩
  by_cases hi : i ≤ n
  · have h0 := bijective_chartModule_map hwl (ht.isIso_map_truncLEι N hi ⟨w, hw, hwl⟩)
    have := (ConcreteCategory.isIso_iff_bijective ((chartModule w).map
      (((ofHalfTwisted L).map ((t.truncLEι n).app N))⟦i⟧' ))).2 h0
    exact (CoordinateSystem.isCharacteristic_iff_of_iso (@asIso _ _ _ _ _ this)
      (chartAction_comp_map hβ w i)).1 h
  · have := subsingleton_chartModule hwl
      ((ht.le_iff n _).1 (t.isLE_truncLE_obj N n n le_rfl).le ⟨w, hw, hwl⟩ i (by lia))
    exact h.of_surjective (f := 0) (by simp) fun y => ⟨0, Subsingleton.elim _ _⟩

end SatakeTheory.MainEquivalence
