import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemReading

/-!
# Operations to sheaves on local systems

Let objects over operators of Hecke actions with labels be read as tuples of sheaves on local
systems with points.  The maps from an object to a module are the operations from its reading to the
sheaf.  The readings of the colours are restricted to the neighbourhoods of the points.

## Main definitions and results

* `SatakeTheory.MainEquivalence.SystemOp`: the operations from the reading of an object to a sheaf.
* `SatakeTheory.MainEquivalence.SystemOp.relabel`: their pullbacks along maps of labels.
* `SatakeTheory.MainEquivalence.SystemOp.ofColours`: the restrictions of operations from colours.
* `SatakeTheory.MainEquivalence.SystemOp.ofHom`: maps to modules.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (moduleObject)

noncomputable section

namespace SatakeTheory.MainEquivalence

open CommonSlots

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {P' : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}}
  {R : SheafReading hm X W P' O} {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {c : 𝒴 ⥤ 𝒳} {ℰ : ℕ → Type*}
  [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} (T : SystemReading R P c Z) {m n : ℕ}

/-- The sheaves as readings. -/
abbrev systemReadings (n : ℕ) : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n))) ⥤
    Colours (T.isOperatorCategory n) :=
  colourFunctor (isOperatorCategory_homotopyIndex _) (T.isOperatorCategory n) (T.sheaf n)

instance : (systemReadings T n).Faithful where
  map_injective h := T.bijective_sheaf.1 h

instance : (systemReadings T n).Full where
  map_surjective f := T.bijective_sheaf.2 f

/-- Pullback of sheaves along a map of labels. -/
abbrev systemRelabel (φ : Fin m → Fin n) :
    ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin m))) ⥤
      ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n))) :=
  pullbackColourMap hm (tupleChange X W fun i => ⟨φ i.down⟩)

variable (hm X W) in
/-- Restriction of sheaves to the neighbourhoods of the points. -/
abbrev systemRestrict (n : ℕ) : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)) ⥤
    ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin (n + 1)))) :=
  pullbackColourMap hm (restrictToTuple X W (Labels.{u} n))

/-- The operations from the reading of an object to a sheaf. -/
abbrev SystemOp (x : BaseChange (forget.{u + 1} (Fin n)) P)
    (A : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))) :=
  OpTo (systemReadings T n) ((T.read n).obj ((levelObjects P 0 n).obj x)) A

/-- Readings of sheaves at other labels are those of the pullbacks. -/
def pullSystems (φ : Fin m → Fin n) :
    systemReadings T m ⋙ colourFunctor (T.isOperatorCategory m) (T.isOperatorCategory n)
        (T.pull φ) ⟶
      systemRelabel φ ⋙ systemReadings T n :=
  (colourFunctorComp _ _ _ (T.sheaf m) (T.pull φ)).inv ≫
    (colourFunctorCongr _ _ (OperatorMap.ext' (T.sheaf_pull φ) : (T.sheaf m).comp (T.pull φ) =
      (systemTuples.relabel hm X W φ).comp (T.sheaf n))).hom ≫
      (colourFunctorComp _ _ _ (systemTuples.relabel hm X W φ) (T.sheaf n)).hom

instance (φ : Fin m → Fin n) : NatTrans.IsMonoidal (pullSystems T φ) :=
  inferInstanceAs (NatTrans.IsMonoidal ((colourFunctorComp (isOperatorCategory_homotopyIndex _)
    (T.isOperatorCategory m) (T.isOperatorCategory n) (T.sheaf m) (T.pull φ)).inv ≫
    (colourFunctorCongr _ _ (OperatorMap.ext' (T.sheaf_pull φ) : (T.sheaf m).comp (T.pull φ) =
      (systemTuples.relabel hm X W φ).comp (T.sheaf n))).hom ≫
      (colourFunctorComp (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
        (T.isOperatorCategory n) (systemTuples.relabel hm X W φ) (T.sheaf n)).hom))

/-- Readings of restrictions of sheaves are restrictions of their readings. -/
def restrictReadings (n : ℕ) :
    sheafReadings R n ⋙ colourFunctor (R.isOperatorCategory n) (T.isOperatorCategory (n + 1))
        (T.restrict n) ⟶
      systemRestrict hm X W n ⋙ systemReadings T (n + 1) :=
  (colourFunctorComp _ _ _ (R.sheaf n) (T.restrict n)).inv ≫
    (colourFunctorCongr _ _ (OperatorMap.ext' (T.sheaf_restrict n) :
      (R.sheaf n).comp (T.restrict n) =
        (systemTuples.restrict hm X W n).comp (T.sheaf (n + 1)))).hom ≫
      (colourFunctorComp _ _ _ (systemTuples.restrict hm X W n) (T.sheaf (n + 1))).hom

instance : NatTrans.IsMonoidal (restrictReadings T n) :=
  inferInstanceAs (NatTrans.IsMonoidal ((colourFunctorComp (isOperatorCategory_homotopyIndex _)
    (R.isOperatorCategory n) (T.isOperatorCategory (n + 1)) (R.sheaf n) (T.restrict n)).inv ≫
    (colourFunctorCongr _ _ (OperatorMap.ext' (T.sheaf_restrict n) :
      (R.sheaf n).comp (T.restrict n) =
        (systemTuples.restrict hm X W n).comp (T.sheaf (n + 1)))).hom ≫
      (colourFunctorComp (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
        (T.isOperatorCategory (n + 1)) (systemTuples.restrict hm X W n) (T.sheaf (n + 1))).hom))

/-- The functor of a map of labels. -/
abbrev relabelModules (P : 𝒴 ⥤ HeckeActionOperad.{u + 1}) (φ : Fin m → Fin n) :
    BaseChange (forget.{u + 1} (Fin m)) P ⥤ BaseChange (forget.{u + 1} (Fin n)) P :=
  BaseChange.lift _ P (BaseChange.toBase _ _ ⋙ CommonSlots.relabel φ)
    (BaseChange.toTotal (forget _) P) fun f => f.isHomLift

variable (P n) in
/-- Only the colours are kept. -/
def keepColours : levelObjects P 0 n ⟶ levelObjects P 1 n where
  app x := ⟨(toSecondLevel _).app x.base, 𝟙 x.total, IsHomLift.id x.obj_total⟩
  naturality _ _ f := BaseChange.Hom.ext ((toSecondLevel _).naturality f.base)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- A sheaf as a module with its labels. -/
abbrev SystemReading.point (n : ℕ) :
    ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n))) ⥤
      BaseChange (forget.{u + 1} (Fin n)) P :=
  BaseChange.lift _ P ((Functor.const _).obj (moduleAlone n)) (T.module n) T.isHomLift_module

/-- Its reading is the sheaf. -/
theorem SystemReading.read_point
    (A : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))) :
    (T.read n).obj ((levelObjects P 0 n).obj ((T.point n).obj A)) = (T.sheaf n).functor.obj A.1 :=
  Functor.congr_obj (T.module_read n) A

/-- Its reading at other labels is the pullback of the sheaf. -/
theorem SystemReading.read_relabel_point (φ : Fin m → Fin n)
    (A : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin m)))) :
    (T.read n).obj ((levelObjects P 0 n).obj ((relabelModules P φ).obj ((T.point m).obj A))) =
      (T.sheaf n).functor.obj ((systemRelabel φ).obj A).1 :=
  (Functor.congr_obj (T.relabel_read φ) ((levelObjects P 0 m).obj ((T.point m).obj A))).trans
    ((congrArg (T.pull φ).functor.obj (T.read_point A)).trans
      (Functor.congr_obj (T.sheaf_pull φ) A.1))

namespace SystemOp

/-- The reading of a map to a module, with labels of the module among the given ones. -/
def ofHom {x : BaseChange (forget.{u + 1} (Fin n)) P}
    {A : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin m)))} (φ : Fin m → Fin n)
    (f : x ⟶ (relabelModules P φ).obj ((T.point m).obj A)) :
    SystemOp T x ((systemRelabel φ).obj A) :=
  (T.read n).map ((levelObjects P 0 n).map f) ≫ eqToHom (T.read_relabel_point φ A)

section

variable {x : BaseChange (forget.{u + 1} (Fin m)) P}
  {A B : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin m)))} (φ : Fin m → Fin n)

/-- An operation, at other labels. -/
def relabel (u : SystemOp T x A) :
    SystemOp T ((relabelModules P φ).obj x) ((systemRelabel φ).obj A) :=
  (OpTo.push (T.pull φ) (pullSystems T φ) u).comp
    (eqToHom (Functor.congr_obj (T.relabel_read φ) ((levelObjects P 0 m).obj x)))

theorem relabel_map (u : SystemOp T x A) (s : A ⟶ B) :
    relabel T φ (OpTo.map u s) = (relabel T φ u).map ((systemRelabel φ).map s) :=
  (congrArg (_ ≫ ·) (OpTo.push_map _ _ u s)).trans (OpTo.comp_map _ _ _).symm

end

section

variable {x : BaseChange (forget.{u + 1} (Fin (n + 1))) P}
  {A B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))}

/-- The restriction of an operation from the colours. -/
def ofColours (u : SheafOp R ((colourObjects T.keepsLifts (n + 1)).obj x) A) :
    SystemOp T x ((systemRestrict hm X W n).obj A) :=
  (OpTo.push (T.restrict n) (restrictReadings T n) u).comp
    ((T.read (n + 1)).map ((keepColours P (n + 1)).app x) ≫
      eqToHom (Functor.congr_obj (T.colours_read n) x))

theorem ofColours_map (u : SheafOp R ((colourObjects T.keepsLifts (n + 1)).obj x) A) (s : A ⟶ B) :
    ofColours T (OpTo.map u s) = (ofColours T u).map ((systemRestrict hm X W n).map s) :=
  (congrArg (_ ≫ ·) (OpTo.push_map _ _ u s)).trans (OpTo.comp_map _ _ _).symm

end

end SystemOp

end SatakeTheory.MainEquivalence

end
