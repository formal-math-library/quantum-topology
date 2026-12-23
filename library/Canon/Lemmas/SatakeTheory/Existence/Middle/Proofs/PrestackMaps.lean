import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.UniversalValues

/-!
# Points over one operation under composites of maps of spaces

## Main results

* `SatakeTheory.operationPrestackMap_comp`, `SatakeTheory.operationPrestackMap_id`
-/

universe u

open CategoryTheory Limits CartesianMonoidalCategory InfinityCat DerivedGeometry SSet
  LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {W M M' : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {ω' : M ⟶ nerve (Operation π)} {a' : M ⟶ animatedAlgebras k} {ω'' : M' ⟶ nerve (Operation π)}
  {a'' : M' ⟶ animatedAlgebras k} {g : M ⟶ W} {g' : M' ⟶ M}

/-- The points over one operation under a composite of maps of spaces. -/
theorem operationPrestackMap_comp (hω : g ≫ ω = ω') (ha : g ≫ a = a') (hω' : g' ≫ ω' = ω'')
    (ha' : g' ≫ a' = a'') (hW : leftFibrations (lift ω a)) (hM : leftFibrations (lift ω' a'))
    (hM' : leftFibrations (lift ω'' a'')) (ρ : Operation π) {h : M' ⟶ W} (hh : g' ≫ g = h)
    (hhω : h ≫ ω = ω'') (hha : h ≫ a = a'') :
    operationPrestackMap hω' ha' hM hM' ρ ≫ operationPrestackMap hω ha hW hM ρ =
      operationPrestackMap hhω hha hW hM' ρ := by
  subst hh
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
        (pullback.lift_snd _ _ _).symm)))

/-- The points over one operation under an identity. -/
theorem operationPrestackMap_id (hW : leftFibrations (lift ω a)) (ρ : Operation π)
    {h : W ⟶ W} (hh : h = 𝟙 W) (hhω : h ≫ ω = ω) (hha : h ≫ a = a) :
    operationPrestackMap hhω hha hW hW ρ = 𝟙 _ := by
  subst hh
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · exact (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm
  · exact (pullback.lift_snd _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)

end SatakeTheory

end
