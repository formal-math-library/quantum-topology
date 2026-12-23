import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.TupleTransport
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.LocalSystemMembers
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ProductOperators
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PuncturedCurve
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.BundleImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.RepresentationBundles
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.KernelParts
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.EntryRestriction

/-!
# Coefficients that are large enough for the classes of deformations

Let `W` be a nonempty affine open part of a curve.  There is a sheaf `P` on the de Rham space of the
curve, with a map from the unit, such that a map of sheaves that vanishes over `W` vanishes with
coefficients in `P`.  For a representation `Q` let `T` and `T'` be the universal sheaves on local
systems that receive its value at a point of the curve, without and with coefficients in `P`.  Then
the maps from `T` to the suspension of the direct image of a module come from `T'`: the sheaf `P` is
made from the functions at the points outside `W`, where the value is a vector bundle, and this has
no maps of degree two.

## Main results

* `SatakeTheory.MainEquivalence.exists_affineCoefficients`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  LanglandsStatement LanglandsTheory LanglandsSpectral Limits Functor.LaxMonoidal
  MonoidalCategory SatakeTheory.Tori SatakeTheory.CoarseFunctor Pretriangulated
open DerivedGeometry.Prestack hiding colourPullback
open LanglandsTheory.CrystalPoint (schemePrestack openDeRham)

namespace SatakeTheory.MainEquivalence

/-- The tuples with one label are the points. -/
theorem isIso_entryPoint_default {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    {J : Type u} [Unique J] : IsIso (entryPoint X (default : J)) := by
  have := isIso_stackTuples X J
  have : IsIso (ClassicalPrestack.deRhamMap (tupleEntry X (default : J))) :=
    ⟨ClassicalPrestack.deRhamMap (CrystalPoint.constantTuple X J),
      (CrystalPoint.deRhamMap_ofFunctorMap_comp _ _).trans
        (congrArg (fun α => ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap α))
          (CrystalPoint.tuplePointHom_comp_constantTupleHom X J)),
      rfl⟩
  exact (isIso_comp_left_iff (stackTuples X J) _).1 (by rwa [stackTuples_entryPoint X default])

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] additiveColours

variable {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}

/-- **Coefficients for an affine open part `W` of the curve**: they kill the maps that vanish over
`W`, and the maps from the universal sheaf to the suspension of the direct image of a module come
from the universal sheaf with coefficients. -/
theorem exists_affineCoefficients (hη : IsClassifyingStack k Hd η) {W : X.left.Opens}
    (hW : IsAffineOpen W) (hW' : (W : Set X.left).Nonempty) :
    ∃ (P : sheafColours (schemePrestack X).deRham) (u : 𝟙_ _ ⟶ P),
      (∀ {Z Z' : Prestack k} {p : Z ⟶ (schemePrestack X).deRham} {a : Z' ⟶ _} {i : Z' ⟶ Z},
        IsPullback (Hom.points a) (Hom.points i) (Hom.points (openDeRham W)) (Hom.points p) →
          ∀ {F G : sheafColours Z} {g : F ⟶ G}, (colourPullback i).map g = 0 →
            g ≫ (ρ_ G).inv ≫ G ◁ (ε (colourPullback p) ≫ (colourPullback p).map u) = 0) ∧
      ∀ {V : FDComod.{u, u} k Hd ⥤ sheafColours BG}
        (_ : ∀ U, IsRepresentationClass η (SatakeTheory.degreeZero U) (toSkeleton (V.obj U)))
        {Q : FDComod.{u, u} k Hd} {T T' : sheafColours (localSystems X BG)}
        {t : (ColourProduct.pointValues X V).obj Q ⟶
          (colourPullback (forgetTuple X BG PUnit)).obj T}
        {t' : (ColourProduct.pointValues X V).obj Q ⊗
          (colourPullback (withTuplesTuple X BG PUnit ≫ entryPoint X PUnit.unit)).obj P ⟶
            (colourPullback (forgetTuple X BG PUnit)).obj T'}
        (_ : Functor.IsUniversalArrowTo _ t) (_ : Functor.IsUniversalArrowTo _ t') {r : T ⟶ T'}
        (_ : t ≫ (colourPullback (forgetTuple X BG PUnit)).map r = (ρ_ _).inv ≫ _ ◁ (ε _ ≫
          (colourPullback (withTuplesTuple X BG PUnit ≫ entryPoint X PUnit.unit)).map u) ≫ t')
        {J : Type (u + 1)} [Category.{u} J] {D : J ⥤ CommAlgCat.{u} k} {x s}
        (h : IsResolvedLift (nerveMap D) (x : _ ⟶ (localSystems X BG).points) s) {j : J} {G}
        (_ : h.value j ⊣ G) (M : ModuleCat (D.obj j))
        (κ : T ⟶ (toColours _).obj (G.obj (((ordinaryModules _).obj M)⟦(1 : ℤ)⟧))),
          ∃ κ', κ = r ≫ κ' := by
  have := quasicategory_dgAlgebra k
  obtain ⟨P, u, h₁, h₂⟩ := exists_curve_cofibre (isCoCartesianFamily_moduleFamilyProj k) hW hW'
  refine ⟨P, u, fun {Z Z' p a i} sq {F G g} hg => ?_,
    fun {V} hV {Q T T' t t'} ht ht' {r} hr {J} _ {D y s} h {j G} adj M κ => ?_⟩
  · have := additive_colourPullback i
    refine h₁ sq F G ?_
    rw [Functor.map_comp, hg, zero_comp, Functor.map_zero]
  let e : tuplesDeRham X PUnit.{u + 1} ⟶ (schemePrestack X).deRham := entryPoint X PUnit.unit
  have : IsIso e := isIso_entryPoint_default X
  have he : IsIso e.hom.left := inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map e))
  obtain ⟨g', hg'⟩ := h₂ (r := withTuplesTuple X BG PUnit ≫ e)
    (K := (ColourProduct.pointValues X V).obj Q) (fun z => by
      let x : point k ⟶ tuplesDeRham X PUnit.{u + 1} := z ≫ inv e
      let b : localSystems X BG ⟶ localSystemsWithTuples X BG PUnit.{u + 1} :=
        prod.lift (𝟙 _) (toPoint _ ≫ x)
      have hb : b ≫ forgetTuple X BG PUnit = 𝟙 _ := prod.lift_fst _ _
      have hK : toSkeleton ((colourPullback b).obj ((ColourProduct.pointValues X V).obj Q)) ∈
          bundleClasses (localSystems X BG) := by
        rw [toSkeleton_colourPullback, Functor.comp_obj, toSkeleton_colourPullback]
        exact pullbackClass_mem_bundleClasses _ (pullbackClass_mem_bundleClasses _
          (mem_bundleClasses_of_isRepresentationClass hη (hV Q)))
      have sq : IsPullback (𝟙 (point k).obj.left) x.hom.left z.hom.left e.hom.left :=
        IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans
          (congrArg Hom.points (show x ≫ e = z by rw [Category.assoc, IsIso.inv_hom_id,
            Category.comp_id])).symm⟩
      refine ⟨localSystems X BG, toPoint _, b, ?_, ?_⟩
      · have h := (isPullback_toPoint_lift (Y := localSystems X BG) x).paste_horiz sq
        rwa [Category.comp_id] at h
      · rw [show (colourPullback b).obj ((colourPullback (forgetTuple X BG PUnit)).obj _) = _ from
          colourPullback_obj_eq_self hb _]
        exact subsingleton_hom_image h adj M one_pos hK) (t ≫ (colourPullback _).map κ)
  obtain ⟨κ', rfl⟩ := (ht' _).2 g'
  refine ⟨κ', (ht _).1 (hg'.trans ?_)⟩
  refine Eq.trans ?_ ((congrArg (· ≫ _) hr).symm.trans ((Category.assoc _ _ _).trans
    (congrArg (t ≫ ·) ((colourPullback _).map_comp r κ').symm)))
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

end SatakeTheory.MainEquivalence
