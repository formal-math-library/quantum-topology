import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.PointClasses
import Canon.Lemmas.LanglandsStatement.RankOne.BasePoint
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.PartEndomorphisms
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.SchemeDetermined

/-!
# Classes of degree at most zero on the de Rham prestack of a smooth scheme

A smooth integral scheme with a rational point over an algebraically closed field has a de Rham
prestack that is determined at this point.  On such a prestack the classes of negative degree
vanish, and the endomorphisms of the unit are the scalars.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Drinfeld and Gaitsgory, On some finiteness questions for algebraic stacks,
arXiv:1108.5351, 7.1.

## Main results

* `SatakeTheory.Tori.IsDeterminedAt.eq_zero_of_pointClass_neg`: negative degrees.
* `SatakeTheory.Tori.IsDeterminedAt.exists_eq_scalarEnd`: degree zero.
* `SatakeTheory.Tori.exists_isDeterminedAt_schemeDeRham`: smooth schemes.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet Opposite InfinityCat
  InfinityFoundations DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RK1 AlgebraicGeometry

noncomputable section

namespace SatakeTheory.Tori

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves preadditive_hoSheaves
  hasShift_hoSheaves hasZeroObject_hoSheaves additive_shift_hoSheaves

variable {k : Type u} [Field k] [CharZero k]

/-- Endomorphisms of the unit of the point, on the point. -/
theorem scalarEnd_point (v : LanglandsSpectral.unitSheaf (point k) ⟶
    LanglandsSpectral.unitSheaf (point k)) : scalarEnd (point k) v = v :=
  (map_congr_eqToHom ((congrArg hoPullback (toPoint_ext (toPoint (point k)) (𝟙 _))).trans
    (sheafPullback_id _)) v _ _).trans ((Category.id_comp _).trans (Category.comp_id _))

section Determined

variable {Y : Prestack k} {y : point k ⟶ Y} (h : IsDeterminedAt Y fun _ : Unit => y)

include h

/-- **The endomorphisms of the unit are the scalars** on a prestack determined at a point. -/
theorem IsDeterminedAt.exists_eq_scalarEnd
    (φ : LanglandsSpectral.unitSheaf Y ⟶ LanglandsSpectral.unitSheaf Y) :
    ∃ v, φ = scalarEnd Y v := by
  let v := eqToHom (hoPullback_obj_unitSheaf y).symm ≫ (hoPullback y).map φ ≫
    eqToHom (hoPullback_obj_unitSheaf y)
  refine ⟨v, h _ (connectiveHo_unitSheaf Y) φ (scalarEnd Y v) fun _ => ?_⟩
  have h₁ := (map_scalarEnd y v).trans (scalarEnd_point v)
  exact ((cancel_mono _).1 ((cancel_epi _).1 h₁)).symm

/-- There are no maps from a positive shift of the unit to the unit on a prestack determined at a
point. -/
theorem IsDeterminedAt.eq_zero_of_shift {n : ℤ} (hn : 0 < n)
    (f : (LanglandsSpectral.unitSheaf Y)⟦n⟧ ⟶ LanglandsSpectral.unitSheaf Y) : f = 0 := by
  let N : hoFunctor.obj (QCoh Y : SSet.{u + 1}) := (LanglandsSpectral.unitSheaf Y)⟦n⟧
  have := h.subsingleton_hom (N := N) fun p a m hm =>
    (homologyVanishes_valueTuple_shift_iff (suspensionShiftIso (isStableCategory_qcoh Y)) _ p n m).2
      (fun a => connectiveHo_unitSheaf Y p a _ (by omega)) a
  exact this.elim _ _

/-- **Classes of negative degree vanish** on a prestack determined at a point. -/
theorem IsDeterminedAt.eq_zero_of_pointClass_neg {n : ℤ} (hn : n < 0)
    (e : LanglandsSpectral.unitSheaf Y ⟶
      (hoPullback (toPoint Y)).obj ((LanglandsSpectral.unitSheaf (point k))⟦n⟧)) : e = 0 := by
  obtain ⟨j⟩ := nonempty_iso_hoPullback_shift (toPoint Y) n
  have h₁ := (cancel_mono _).1 ((h.eq_zero_of_shift (n := -n) (by omega) ((e ≫ j.hom)⟦-n⟧' ≫
    (shiftFunctorCompIsoId _ n (-n) (by simp)).hom.app _)).trans zero_comp.symm)
  exact (cancel_mono j.hom).1 (((shiftFunctor _ (-n)).map_injective
    (h₁.trans (Functor.map_zero _ _ _).symm)).trans zero_comp.symm)

end Determined

/-- **The de Rham prestack of a smooth integral scheme with a rational point** is determined at a
point. -/
theorem exists_isDeterminedAt_schemeDeRham [IsAlgClosed k]
    {W : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [Smooth W.hom] [IsSeparated W.hom]
    [IsIntegral W.left] (o : 𝟙_ (Over (AlgebraicGeometry.Spec (CommRingCat.of k))) ⟶ W) :
    ∃ y : point k ⟶ (schemeDeRham k).obj W,
      IsDeterminedAt ((schemeDeRham k).obj W) fun _ : Unit => y :=
  ⟨_, isDeterminedAt_schemeDeRham
    (LanglandsStatement.BasePoint.baseSection k ≫ (schemeDeRham k).map o)⟩

end SatakeTheory.Tori

end
