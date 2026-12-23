import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemValues

/-!
# Hecke colours that act in turn

Let objects over operators of Hecke actions with labels be read as tuples of sheaves on local
systems with points.  A Hecke colour is read as its sheaf.  Two colours that act in turn act by the
tensor product of their sheaves.

## Main definitions and results

* `SatakeTheory.MainEquivalence.SystemPair.ofColour`: the colour of a sheaf beside a module.
* `SatakeTheory.MainEquivalence.SystemOp.isValue_ofColours_tensor`: two colours in turn.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)
open SatakeTheory.ModuleFibre (forgetColours)

noncomputable section

namespace SatakeTheory.MainEquivalence

open CommonSlots SystemOp SystemReading

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {P' : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}}
  {R : SheafReading hm X W P' O} {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {c : 𝒴 ⥤ 𝒳} {ℰ : ℕ → Type*}
  [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} {T : SystemReading R P c Z}
  {r s t n : ℕ}

section Turns

variable {x : BaseChange (forget.{u + 1} (Fin (n + 1))) P}
  {A B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))}
  {D M N : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin (n + 1))))}
  {u : SheafOp R ((colourObjects T.keepsLifts (n + 1)).obj x) A}
  {v : SheafOp R ((colourObjects T.keepsLifts (n + 1)).obj x) B} {d : SystemOp T x D}
  {a : SystemOp T x M} {b : SystemOp T x N} {f : (systemRestrict hm X W n).obj A ⊗ D ⟶ M}
  {g : (systemRestrict hm X W n).obj B ⊗ M ⟶ N}

/-- **Two colours in turn** act as their tensor product. -/
theorem SystemOp.isValue_ofColours_tensor (hf : OpTo.IsValue (ofColours T u) d a f)
    (hg : OpTo.IsValue (ofColours T v) a b g) (H : Operators.Disjoint v.positions u.positions) :
    OpTo.IsValue (ofColours T (OpTo.tensor v u H)) d b (δ (systemRestrict hm X W n) B A ▷ D ≫
      (α_ _ _ _).hom ≫ (systemRestrict hm X W n).obj B ◁ f ≫ g) := by
  have h := hf.trans hg (disjoint_ofColours T H)
  have e : OpTo.tensor (ofColours T v) (ofColours T u) (disjoint_ofColours T H) =
      OpTo.map (ofColours T (OpTo.tensor v u H)) (δ (systemRestrict hm X W n) B A) := by
    rw [ofColours_tensor, ← OpTo.map_comp, Functor.Monoidal.μ_δ, OpTo.map_id]
  rw [e, ← OpTo.map_id d] at h
  rw [← tensorHom_id]
  exact h.map

end Turns

namespace SystemPair

variable {e : Fin (r + 1) → Fin (t + 1)} {l : Fin s → Fin (t + 1)} {y : 𝒴}
  {C : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {D : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin s)))}

/-- A Hecke colour beside a module, as a map to the colour of a sheaf. -/
abbrev colourMap (hy : P.obj y = ModuleFibre.withModule (oneColour r true) s)
    {γ : c.obj y ⟶ (R.colour r).obj C} (hγ : P'.IsHomLift (𝟙 (wholeObj.{u} r)) γ) :
    (colourObjects T.keepsLifts (t + 1)).obj ⟨pairSlots true e l, y, hy⟩ ⟶
      (relabelObjects e).obj ((R.point r).obj C) :=
  ⟨⟨𝟙 (wholeObj.{u} r), fun a b h i => by
    obtain rfl := Option.some_injective _ (show some a = some b from h)
    rfl⟩, γ, hγ⟩

/-- **The colour of a sheaf** beside a module. -/
def ofColour (hy : P.obj y = ModuleFibre.withModule (oneColour r true) s)
    {γ : c.obj y ⟶ (R.colour r).obj C} (hγ : P'.IsStronglyCocartesian (𝟙 (wholeObj.{u} r)) γ)
    {m : y ⟶ (T.module s).obj D}
    (hm' : P.IsStronglyCocartesian (forgetColours (oneColour r true) s) m) :
    SystemPair T true e l y ((sheafRelabel e).obj C) D where
  obj_eq := hy
  colour := SheafOp.ofPart R e (colourMap (T := T) hy hγ.toIsHomLift)
  isUniversalArrow_colour := SheafOp.isUniversalArrow_ofPart R hγ
  positions_colour := by
    refine (SheafOp.positions_ofPart R _).trans ((congrArg (eqToHom _ ≫ ·) ?_).trans
      (comp_allPoints_of_isIso _))
    funext (p : Fin 1)
    match p with
    | 0 => rfl
  module := m
  isStronglyCocartesian_module := hm'

end SystemPair

end SatakeTheory.MainEquivalence

end
