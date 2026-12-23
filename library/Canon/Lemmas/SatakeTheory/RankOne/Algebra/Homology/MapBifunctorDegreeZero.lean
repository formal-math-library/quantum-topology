import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Bifunctor

/-!
# The value of a bifunctor at a complex and a complex with a single term

For a bifunctor `F`, a complex `K` and a complex `L` whose terms vanish outside degree zero, the
complex `mapBifunctor K L F` is `F(-, L⁰)` applied in each degree to `K`, naturally in `K`.

## Main definitions and results

* `HomologicalComplex.mapBifunctorDegreeZero`: the comparison.
* `HomologicalComplex.isIso_mapBifunctorDegreeZero`: it is an isomorphism.
* `HomologicalComplex.mapBifunctorDegreeZero_naturality`: it is natural.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

open CategoryTheory Limits HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.defeqAttrib.useBackward true

namespace SatakeTheory.RankOne.HomologicalComplex

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms]
  [∀ X, (F.obj X).PreservesZeroMorphisms] {L : CochainComplex C₂ ℤ} {P : C₂}
  [(F.flip.obj P).PreservesZeroMorphisms] (e : P ≅ L.X 0) (hL : ∀ n, n ≠ 0 → IsZero (L.X n))
  (K : CochainComplex C₁ ℤ) [HasMapBifunctor K L F (ComplexShape.up ℤ)]

/-- The inclusion of the only summands, as a map of complexes. -/
def mapBifunctorDegreeZero :
    ((F.flip.obj P).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
      mapBifunctor K L F (ComplexShape.up ℤ) where
  f m := (F.obj (K.X m)).map e.hom ≫
    ιMapBifunctor K L F (ComplexShape.up ℤ) m 0 m (add_zero m)
  comm' m m' h := by
    have h₀ : m + 1 = m' := h
    subst h₀
    rw [Functor.mapHomologicalComplex_obj_d, Category.assoc]
    change (F.obj (K.X m)).map _ ≫ ιMapBifunctor K L F _ m 0 m _ ≫
      (mapBifunctor.D₁ K L F _ m (m + 1) + mapBifunctor.D₂ K L F _ m (m + 1)) = _
    rw [Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
      mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel m (m + 1) from rfl) 0 (m + 1)
        (add_zero _),
      mapBifunctor.d₂_eq _ _ _ _ m (show (ComplexShape.up ℤ).Rel 0 (0 + 1) from rfl) (m + 1)
        (by simp), (hL 1 one_ne_zero).eq_of_tgt (L.d 0 (0 + 1)) 0, Functor.map_zero]
    simp [NatTrans.naturality_assoc]

/-- The comparison is an isomorphism. -/
theorem isIso_mapBifunctorDegreeZero : IsIso (mapBifunctorDegreeZero F e hL K) := by
  have (m : ℤ) : IsIso ((mapBifunctorDegreeZero F e hL K).f m) := by
    refine ⟨mapBifunctorDesc fun i j hij => if hj : j = 0 then
      (F.obj (K.X i)).map (eqToHom (congrArg L.X hj) ≫ e.inv) ≫
        eqToHom (by
          have h₀ : i + j = m := hij
          obtain rfl : i = m := by omega
          rfl) else 0, ?_, mapBifunctor.hom_ext fun i j hij => ?_⟩
    · simp [mapBifunctorDegreeZero, ι_mapBifunctorDesc, ← Functor.map_comp]
    · have h₀ : i + j = m := hij
      rw [Category.comp_id, ι_mapBifunctorDesc_assoc]
      by_cases hj : j = 0
      · subst hj
        obtain rfl : i = m := by omega
        simp [mapBifunctorDegreeZero, ← Functor.map_comp_assoc]
      · exact ((F.obj (K.X i)).map_isZero (hL j hj)).eq_of_src _ _
  exact Hom.isIso_of_components _

variable {K} {K' : CochainComplex C₁ ℤ} [HasMapBifunctor K' L F (ComplexShape.up ℤ)]

/-- The comparison is natural. -/
theorem mapBifunctorDegreeZero_naturality (φ : K ⟶ K') :
    ((F.flip.obj P).mapHomologicalComplex (ComplexShape.up ℤ)).map φ ≫
        mapBifunctorDegreeZero F e hL K' =
      mapBifunctorDegreeZero F e hL K ≫
        mapBifunctorMap φ (𝟙 L) F (ComplexShape.up ℤ) := by
  refine HomologicalComplex.hom_ext _ _ fun m => ?_
  simp [mapBifunctorDegreeZero, NatTrans.naturality_assoc]

end SatakeTheory.RankOne.HomologicalComplex

end
