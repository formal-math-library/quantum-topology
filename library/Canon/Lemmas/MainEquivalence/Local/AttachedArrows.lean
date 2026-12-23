import Canon.Lemmas.SatakeTheory.Existence.Duals.PureJoins
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# Arrows through which all maps to a class of objects go

If all maps from an object to a class of objects go through one arrow, so do those from the join of
a value after this object, when the class is closed under joining values.  If all maps from an
object to the values of an additive functor at simple objects go through one arrow, so do those to
all values.

## Main results

* `SatakeTheory.MainEquivalence.surjective_comp_attach`: joins of values.
* `SatakeTheory.MainEquivalence.surjective_comp_of_simple`: values of additive functors.
-/

universe w v₁ u₁ v₂ u₂ v v' u u'

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad TensorCat
  SatakeTheory.OneLabelFunctor

namespace SatakeTheory.MainEquivalence

/-- **Joins of values**: if all maps from an object to a class go through an arrow, all maps from
the join of a value after the object go through the join of the value after the arrow. -/
theorem surjective_comp_attach {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
    {F : OneLabelFunctor C P} {hP : HasTuples P} {c : FactorisationColour.{w}}
    {hc : c.isHecke = true} (hF : F.KeepsUnits hP) {𝒵 : ObjectProperty (P.Fiber (single c))}
    (h𝒵 : ∀ {N J : P.Fiber (single c)} {V : C} {j : c.Label} {i : F.add hP N.1 V ⟶ J.1},
      P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i → 𝒵 N → 𝒵 J)
    {N N' J J' : P.Fiber (single c)} {τ : N ⟶ N'}
    (hτ : ∀ M, 𝒵 M → Function.Surjective fun g : N' ⟶ M => τ ≫ g) {V : C} {j : c.Label}
    {i : F.add hP N.1 V ⟶ J.1} (hi : P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i)
    {i' : F.add hP N'.1 V ⟶ J'.1}
    (hi' : P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i') {τ' : J ⟶ J'}
    (e : F.addMap hP τ.1 (𝟙 V) ≫ i' = i ≫ τ'.1) (M : P.Fiber (single c)) (hM : 𝒵 M) :
    Function.Surjective fun g : J' ⟶ M => τ' ≫ g := fun f => by
  have hid : Sends (𝟙 (single c)) (0 : Fin 1) j (0 : Fin 1) j := ⟨rfl, rfl⟩
  obtain ⟨L, m, hm⟩ :=
    hP.hasImages (attachStep hc j (Equiv.swap 0 1)) (F.add hP M.1 (Vᘁ)) (F.obj_add hP M.2 (Vᘁ))
  have hL := IsHomLift.codomain_eq P (attachStep hc j (Equiv.swap 0 1)) m
  obtain ⟨h, ⟨hh, hfh⟩, -⟩ := existsUnique_isMate hF N.2 hi hid hm f.2
  obtain ⟨h', e'⟩ := hτ ⟨L, hL⟩ (h𝒵 hm hM) ⟨h, hh⟩
  obtain rfl : τ.1 ≫ h'.1 = h := congrArg Subtype.val e'
  obtain ⟨f', ⟨hf', hfh'⟩, -⟩ := existsUnique_isMate_right hF N'.2 hi' hid hm M.2 h'.2
  exact ⟨⟨f', hf'⟩, Subtype.ext ((existsUnique_isMate_right hF N.2 hi hid hm M.2 hh).unique
    ⟨(τ' ≫ (⟨f', hf'⟩ : J' ⟶ M)).2, hfh'.comp_left hF N.2 τ.2 e⟩ ⟨f.2, hfh⟩)⟩

/-- **Values of additive functors**: if all maps to the values at simple objects go through an
arrow, so do the maps to all values. -/
theorem surjective_comp_of_simple {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'}
    [Category.{v'} D] [Preadditive D] (T : C ⥤ D) [T.Additive] (k : Type w) [Field k] [Linear k C]
    [IsLocallyFinite k C] [IsSemisimple C] {N N' : D} (τ : N ⟶ N')
    (h : ∀ (V : C) [Simple V], Function.Surjective fun g : N' ⟶ T.obj V => τ ≫ g) (B : C) :
    Function.Surjective fun g : N' ⟶ T.obj B => τ ≫ g := fun f => by
  obtain ⟨d⟩ := nonempty_decomposition_out k B
  choose g hg using fun i => h _ (f ≫ T.map (d.π i))
  have hf : f = ∑ i, f ≫ T.map (d.π i) ≫ T.map (d.ι i) := by
    simp only [← T.map_comp, ← Preadditive.comp_sum, ← T.map_sum, d.total, T.map_id,
      Category.comp_id]
  refine ⟨∑ i, g i ≫ T.map (d.ι i), (Preadditive.comp_sum _ _ _).trans (.trans ?_ hf.symm)⟩
  exact Finset.sum_congr rfl fun i _ => by rw [← Category.assoc, ← Category.assoc, ← hg i]

end SatakeTheory.MainEquivalence
