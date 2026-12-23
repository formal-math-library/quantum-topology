import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadValues
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.CrystalMaps
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.PulledCrystals
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemSpaces

/-!
# Base colours read as crystals

Let the objects over operators of Hecke actions without Hecke colours, with labels, be read as
tuples of sheaves on spaces with points.  Their colours are sheaves on tuples of points, and these
are read as the pullbacks of crystals.

## Main definitions and results

* `SatakeTheory.MainEquivalence.CrystalOps`: the crystal of a base colour as an operation.
* `SatakeTheory.MainEquivalence.CrystalOps.pair`: a crystal beside a module.
-/

universe u

open CategoryTheory SSet DerivedGeometry InfinityCat LanglandsStatement AlgebraicGeometry
  InfinityCat.Operators LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  SatakeTheory.ModuleFibre
open DerivedGeometry.Prestack (pullbackColourMap)
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}

theorem PointedSpaces.relabel_pullCrystals (G : PointedSpaces X) {m n : ℕ}
    (φ : Fin (m + 1) → Fin (n + 1)) (A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} m))) :
    (G.pullSheaves φ).obj ((pullbackColourMap hm (G.tuple (m + 1))).obj A) =
      (pullbackColourMap hm (G.tuple (n + 1))).obj ((crystalRelabel X hm φ).obj A) :=
  (Functor.congr_obj (pullbackColourMap_comp hm (G.relabel_tuple φ)) A).trans
    (Functor.congr_obj (pullbackColourMap_comp hm rfl) A).symm

variable {G : PointedSpaces X} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}}
  {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)]
  {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)} (T : BundleRead G P Z I) {E : SSet.{u + 1}}
  {p : E ⟶ nerve FactorisationOperad.{u + 1}} {g : tupleFamily X ⟶ E}
  (hg : g ≫ p = tupleFamily.proj X) {c : 𝒴 ⥤ hoFunctor.obj E}

/-- The colours of objects over operators without Hecke colours. -/
abbrev baseColours (hc : KeepsLifts P (indexFunctor p) HeckeActionOperad.algebraPart c) (n : ℕ) :
    BaseChange (BaseSlots.forget.{u} (Fin n)) P ⥤
      BaseChange (CommonLabels.forget.{u + 1} (Fin n)) (indexFunctor p) :=
  BaseSlots.toSlots P n ⋙ colourObjects hc n

variable {n : ℕ} in
/-- The colour of a crystal, in the family of the colours. -/
abbrev pulledCrystal (A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))) : hoFunctor.obj E :=
  ((mapObjects (CommonLabels.forget _) hg).obj ((crystalPoint X n hm).obj A)).total

/-- **Base colours are read as crystals**: a map from the colours of an object to the colour of a
crystal gives an operation from the reading of the object to the pullback of the crystal. -/
structure CrystalOps (hm) (hc : KeepsLifts P (indexFunctor p) HeckeActionOperad.algebraPart c) where
  /-- The operation. -/
  op {n : ℕ} {x : BaseChange (BaseSlots.forget.{u} (Fin (n + 1))) P}
    {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))}
    (γ : (baseColours hc (n + 1)).obj x ⟶
      (mapObjects (CommonLabels.forget _) hg).obj ((crystalPoint X n hm).obj A)) :
    T.Op x ((pullbackColourMap hm (G.tuple (n + 1))).obj A)
  positions_op {n : ℕ} {x : BaseChange (BaseSlots.forget.{u} (Fin (n + 1))) P}
    {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))}
    (γ : (baseColours hc (n + 1)).obj x ⟶
      (mapObjects (CommonLabels.forget _) hg).obj ((crystalPoint X n hm).obj A)) :
    (op γ).positions = eqToHom (Functor.congr_obj (T.read_comp (n + 1)) x) ≫
      (CommonSlots.colourPositions.{u} (Fin (n + 1))).forgetOthers.app x.base.obj ≫
        FactorisationOperad.toFinPtd.map γ.base.1
  isUniversalArrow_op {n : ℕ} {x : BaseChange (BaseSlots.forget.{u} (Fin (n + 1))) P}
    {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))}
    {γ : (baseColours hc (n + 1)).obj x ⟶
      (mapObjects (CommonLabels.forget _) hg).obj ((crystalPoint X n hm).obj A)}
    (_ : IsIso γ.total) : IsUniversalArrow (Z (n + 1)) (op γ)
  op_comp {n : ℕ} {x y : BaseChange (BaseSlots.forget.{u} (Fin (n + 1))) P}
    {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))} (h : y ⟶ x)
    (γ : (baseColours hc (n + 1)).obj x ⟶
      (mapObjects (CommonLabels.forget _) hg).obj ((crystalPoint X n hm).obj A)) :
    op ((baseColours hc (n + 1)).map h ≫ γ) = OpTo.comp ((T.read (n + 1)).map h) (op γ)
  op_map {n : ℕ} {x : BaseChange (BaseSlots.forget.{u} (Fin (n + 1))) P}
    {A B : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))} (s : A ⟶ B)
    (γ : (baseColours hc (n + 1)).obj x ⟶
      (mapObjects (CommonLabels.forget _) hg).obj ((crystalPoint X n hm).obj A)) :
    op (γ ≫ (mapObjects (CommonLabels.forget _) hg).map ((crystalPoint X n hm).map s)) =
      OpTo.map (op γ) ((pullbackColourMap hm (G.tuple (n + 1))).map s)
  op_relabel {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1))
    {x : BaseChange (BaseSlots.forget.{u} (Fin (m + 1))) P}
    {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} m))}
    {B : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))}
    (γ : (baseColours hc (m + 1)).obj x ⟶
      (mapObjects (CommonLabels.forget _) hg).obj ((crystalPoint X m hm).obj A))
    {ψ : (relabelObjects φ).obj ((crystalPoint X m hm).obj A) ⟶ (crystalPoint X n hm).obj B}
    {f : (crystalRelabel X hm φ).obj A ⟶ B}
    (_ : (crystalOp hm B).comp ((crystalRead X n hm).map ψ) =
      (CrystalOp.relabel φ (crystalOp hm A)).map f) :
    op (x := (BaseSlots.relabelObjects P φ).obj x)
        ((relabelObjects φ).map γ ≫ (mapObjects (CommonLabels.forget _) hg).map ψ) =
      OpTo.map (T.relabel φ (op γ)) (eqToHom (G.relabel_pullCrystals φ A) ≫
        (pullbackColourMap hm (G.tuple (n + 1))).map f)

namespace CrystalOps

variable {T hg} {hc : KeepsLifts P (indexFunctor p) HeckeActionOperad.algebraPart c}
  (K : CrystalOps T hg hm hc) {n s : ℕ} {l : Fin s → Fin (n + 1)} {y : 𝒴}
  {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))} {M : ℳ s}

/-- The colour of a pair as a crystal with its labels. -/
abbrev colourMap (hy : P.obj y = ModuleFibre.withModule (oneColour n false) s)
    {γ : c.obj y ⟶ pulledCrystal hg A}
    (hγ : (indexFunctor p).IsHomLift (𝟙 (baseColour.{u + 1} n)) γ) :
    (baseColours hc (n + 1)).obj ⟨BaseSlots.pairSlots id l, y, hy⟩ ⟶
      (mapObjects (CommonLabels.forget _) hg).obj ((crystalPoint X n hm).obj A) :=
  ⟨⟨𝟙 (baseColour.{u + 1} n), fun a b h i => by
    obtain rfl := Option.some_injective _ (show some a = some b from h)
    rfl⟩, γ, hγ⟩

/-- **A crystal beside a module.** -/
def pair (hy : P.obj y = ModuleFibre.withModule (oneColour n false) s)
    {γ : c.obj y ⟶ pulledCrystal hg A}
    (hγ : (indexFunctor p).IsStronglyCocartesian (𝟙 (baseColour.{u + 1} n)) γ)
    {m : y ⟶ (T.module s).obj M}
    (hm' : P.IsStronglyCocartesian (forgetColours (oneColour n false) s) m) :
    BasePair T id l y ((pullbackColourMap hm (G.tuple (n + 1))).obj A) M where
  obj_eq := hy
  colour := K.op (colourMap hy hγ.toIsHomLift)
  isUniversalArrow_colour := K.isUniversalArrow_op (γ := colourMap hy hγ.toIsHomLift)
    (Functor.IsStronglyCocartesian.isIso_of_base_isIso (indexFunctor p)
      (𝟙 (baseColour.{u + 1} n)) γ)
  positions_colour := by
    refine (K.positions_op _).trans (congrArg (eqToHom _ ≫ ·) (congrArg (_ ≫ ·) ?_))
    funext (p : Fin 1)
    match p with
    | 0 => rfl
  module := m
  isStronglyCocartesian_module := hm'

end CrystalOps

end SatakeTheory.MainEquivalence
