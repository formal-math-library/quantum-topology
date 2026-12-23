import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PushCounit
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.CrystalFibre
import Mathlib.CategoryTheory.CatCommSq

/-!
# The crystal of a point

A crystal on a scheme is zero if its fibre at a rational point and its restriction to the complement
are.  The crystal pushed forward from the point has the unit as fibre there and is zero on the
complement.  Both come from closed immersions of schemes.

## Main results

* `SatakeTheory.CoarseFunctor.isZero_of_isZero_pullback`
* `SatakeTheory.CoarseFunctor.isIso_and_isZero_of_universal`
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack InfinityCat Opposite SSet Simplicial
open LanglandsTheory
open LanglandsTheory.CrystalPoint (schemePrestack openDeRham)
open LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k]

section RationalPoint

variable {X : (smoothSeparatedFiniteType k).FullSubcategory}

/-- Rational points of separated schemes are closed. -/
theorem isClosedImmersion_smoothPoint (x : smoothPoint k ⟶ X) : IsClosedImmersion x.hom.left := by
  have : IsSeparated X.obj.hom := X.property.2.1
  have : IsClosedImmersion (x.hom.left ≫ X.obj.hom) := by
    rw [Over.w x.hom]
    exact inferInstanceAs (IsClosedImmersion (𝟙 (Spec (CommRingCat.of k))))
  exact .of_comp x.hom.left X.obj.hom

/-- The complement of a rational point is the complement of its image. -/
theorem eq_compl_range {x : smoothPoint k ⟶ X} {W : X.obj.left.Opens}
    (hW : (W : Set X.obj.left) = {ratPointImage x.hom}ᶜ) :
    (W : Set X.obj.left) = (Set.range x.hom.left)ᶜ := by
  have : Unique (smoothPoint k).obj.left := inferInstanceAs (Unique (PrimeSpectrum k))
  rw [hW, Set.range_unique]
  exact congrArg (fun y => {x.hom.left y}ᶜ) (Subsingleton.elim _ _)

/-- The schemes are separated and of finite type. -/
theorem isSeparatedFiniteType_obj (X : (smoothSeparatedFiniteType k).FullSubcategory) :
    IsSeparatedFiniteType X.obj :=
  have : Smooth X.obj.hom := X.property.1
  ⟨X.property.2.1, inferInstance, X.property.2.2⟩

end RationalPoint

variable [CharZero k]

section ClosedImmersion

/-- There are points of the scheme below a field point. -/
theorem nonempty_pointRange {X : Over (Spec (CommRingCat.of k))}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R)
    {p : (dgPoints ((schemeDeRham k).obj X) : SSet.{u + 1}) _⦋0⦌}
    (hp : (dgPoints.algebra ((schemeDeRham k).obj X)).app _ p = algebraVertex R) :
    (ClosedSupport.pointRange (ClassicalPrestack.classicalPointAt
      (X := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X))
        p)).Nonempty := by
  let q := ClassicalPrestack.classicalPointAt
    (X := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X)) p
  have hq : q.1 = reducedComponents R := (CrystalPoint.classicalPointAt_fst
    (Z := (Scheme.schemePoints (CommRingCat.of k)).obj X) p).trans (congrArg reducedComponents
      ((congrArg algebraOf hp).trans (show algebraOf (algebraVertex R) = R from rfl)))
  obtain ⟨ε⟩ := nonempty_iso_reducedComponents_of_isFieldAlgebra hR
  have : Nontrivial R.1.zeroHomology := hR.1.nontrivial
  have : Nontrivial q.1 := hq ▸ ε.inv.hom.toRingHom.domain_nontrivial
  have : Nonempty (PrimeSpectrum q.1) := inferInstance
  exact @Set.range_nonempty _ _ this _

variable {Z X : Over (Spec (CommRingCat.of k))} (i : Z ⟶ X)

/-- A crystal without restriction to an immersed piece has no values at its field points. -/
theorem vanishesOff_compl_of_isZero [IsImmersion i.left]
    {K : qcohHo.obj (op ((schemeDeRham k).obj X))}
    (hK : IsZero ((sheafPullback ((schemeDeRham k).map i)).obj K)) {U : Set X.left}
    (hU : Uᶜ ⊆ Set.range i.left) : vanishesOff X U K := by
  obtain ⟨F, rfl⟩ : ∃ F : (QCoh ((schemeDeRham k).obj X) : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj F : SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj X) : SSet.{u + 1})) = K :=
    SSet.Truncated.HomotopyCategory.mk_surjective K
  refine (vanishesOff_hoObj_iff F).2 fun R p hp hR hT n => ?_
  obtain ⟨x, hx⟩ := nonempty_pointRange hR hp
  obtain ⟨z, rfl⟩ := exists_dgPoint_over_of_mem_range i hR hp hx (hU (hT hx))
  exact forall_homologyVanishes_of_isZero_sheafPullback ((schemeDeRham k).map i) F hK z n

variable [IsClosedImmersion i.left] {W : X.left.Opens}
  (hW : (W : Set X.left) = (Set.range i.left)ᶜ)

include hW in
/-- A crystal that is zero on a closed subscheme and on the complement is zero. -/
theorem isZero_of_isZero_openDeRham [LocallyOfFiniteType X.hom]
    {K : qcohHo.obj (op ((schemeDeRham k).obj X))}
    (hK : IsZero ((sheafPullback ((schemeDeRham k).map i)).obj K))
    (hK' : IsZero ((sheafPullback (openDeRham W)).obj K)) : IsZero K :=
  have : IsOpenImmersion (openι W).left := inferInstanceAs (IsOpenImmersion W.ι)
  isZero_of_vanishesOff_of_isZero_pullback i (vanishesOff_compl_of_isZero (openι W) hK'
    (hW.symm.trans W.range_ι.symm).le) hK

variable (hX : IsSeparatedFiniteType X) {M : qcohHo.obj (op ((schemeDeRham k).obj Z))}
  {N : qcohHo.obj (op ((schemeDeRham k).obj X))}
  {η : M ⟶ (sheafPullback ((schemeDeRham k).map i)).obj N}
  (hη : (sheafPullback ((schemeDeRham k).map i)).IsUniversalArrowTo η)

include hX hη

/-- Crystals pushed forward from a closed subscheme restrict back. -/
theorem isIso_of_isUniversalArrowTo_sheafPullback : IsIso η := by
  have : Mono i := Over.mono_of_mono_left i
  have e : sheafPullback ((schemeDeRham k).map (𝟙 Z)) = 𝟭 _ := by
    rw [CategoryTheory.Functor.map_id, sheafPullback_id]
  exact (NatIso.isIso_map_iff (eqToIso e) η).1 ((isIso_comp_right_iff _ _).1
    (isIso_of_isUniversalArrowTo_id e (isKeptUniversal_schemeDeRham (IsKernelPair.id_of_mono i)
      (isUniversallyLeftAdjointable_schemeDeRham_of_isProper i hX) hη)))

include hW in
/-- Crystals pushed forward from a closed subscheme are zero on the complement. -/
theorem isZero_openDeRham_of_isUniversalArrowTo :
    IsZero ((sheafPullback (openDeRham W)).obj N) := by
  have := hX.2.1
  have : LocallyOfFiniteType (openOver W).hom := inferInstanceAs (LocallyOfFiniteType (W.ι ≫ X.hom))
  have h := vanishesOff_sheafPullback (openι W) (vanishesOff_image_of_isProper i hX
    isOpen_univ.isLocallyClosed (fun R p hp hR hT => ((nonempty_pointRange hR hp).ne_empty
      (Set.subset_empty_iff.1 (hT.trans_eq Set.compl_univ))).elim) hη)
  refine isZero_of_forall_fieldBound _ fun m R p hp hR n _ => h R p hp hR ?_ n
  rintro w - ⟨v, -, hv⟩
  exact (hW.subset w.2) ⟨v, hv⟩

end ClosedImmersion

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

variable (hm) in
/-- Pullback of colours and of sheaves, for the inverse comparison. -/
theorem nonempty_pullbackColourMap_inv_iso {Y Z : Prestack k} (f : Y ⟶ Z) :
    Nonempty (pullbackColourMap hm f ⋙ (toColours hm Y).inv ≅ (toColours hm Z).inv ⋙ hoPull f) :=
  ⟨(CatCommSq.hInv (toColours hm Z).asEquivalence (hoPull f) (pullbackColourMap hm f)
    (toColours hm Y).asEquivalence ⟨(toColoursPull hm f).symm⟩).iso.symm⟩

variable {X : (smoothSeparatedFiniteType k).FullSubcategory} {x : smoothPoint k ⟶ X}
  {z : point k ⟶ (schemePrestack X.obj).deRham} (hz : toPoint _ ≫ z = (schemeDeRham k).map x.hom)

include hz

variable (hm) in
/-- The fibre of colours at a point is the fibre of crystals. -/
theorem exists_fibre_iso : ∃ T : ColoursQCoh hm (point k) ⥤
      StableHomotopy (isStableCategory_qcoh ((schemeDeRham k).obj (smoothPoint k).obj)),
    T.IsEquivalence ∧ Nonempty (pullbackColourMap hm z ⋙ T ≅
      (toColours hm _).inv ⋙ hoPull ((schemeDeRham k).map x.hom)) := by
  have : IsIso ((schemeDeRham k).obj (smoothPoint k).obj).proj :=
    isIso_proj_schemeDeRham_final (k := k)
  have : (hoPull (toPoint ((schemeDeRham k).obj (smoothPoint k).obj))).IsEquivalence :=
    StableHomotopy.isEquivalence_map
      (LanglandsSpectral.RK1.isEquivalence_underlyingPullback_toPoint_of_isIso k _)
  obtain ⟨e⟩ := nonempty_pullbackColourMap_inv_iso hm z
  exact ⟨(toColours hm (point k)).inv ⋙ hoPull (toPoint _), inferInstance,
    ⟨Functor.isoWhiskerRight e (hoPull (toPoint _)) ≪≫
      Functor.isoWhiskerLeft (toColours hm _).inv (hoPullComp hz)⟩⟩

variable {W : X.obj.left.Opens} (hW : (W : Set X.obj.left) = {ratPointImage x.hom}ᶜ)

include hW

/-- **Crystals without fibre at a point and on its complement** are zero. -/
theorem isZero_of_isZero_pullback {K : ColoursQCoh hm (schemePrestack X.obj).deRham}
    (hK : IsZero ((pullbackColourMap hm z).obj K))
    (hK' : IsZero ((pullbackColourMap hm (openDeRham W)).obj K)) : IsZero K := by
  obtain ⟨T, _, ⟨e⟩⟩ := exists_fibre_iso hm hz
  obtain ⟨e'⟩ := nonempty_pullbackColourMap_inv_iso hm (openDeRham W)
  have := isClosedImmersion_smoothPoint x
  have := (isSeparatedFiniteType_obj X).2.1
  exact IsZero.of_full_of_faithful_of_isZero (toColours hm _).inv K
    (isZero_of_isZero_openDeRham x.hom (eq_compl_range hW)
      ((Scheme.isZero_obj_of_isEquivalence T hK).of_iso (e.symm.app K))
      ((Scheme.isZero_obj_of_isEquivalence (toColours hm _).inv hK').of_iso (e'.symm.app K)))

/-- **The crystal of a point** has the unit as fibre and is zero on the complement. -/
theorem isIso_and_isZero_of_universal {s : ColoursQCoh hm (schemePrestack X.obj).deRham}
    {u : 𝟙_ _ ⟶ (pullbackColourMap hm z).obj s}
    (hu : ∀ c, Function.Bijective fun φ : s ⟶ c => u ≫ (pullbackColourMap hm z).map φ) :
    IsIso u ∧ IsZero ((pullbackColourMap hm (openDeRham W)).obj s) := by
  obtain ⟨T, _, ⟨e⟩⟩ := exists_fibre_iso hm hz
  obtain ⟨e'⟩ := nonempty_pullbackColourMap_inv_iso hm (openDeRham W)
  have := isClosedImmersion_smoothPoint x
  have hX := isSeparatedFiniteType_obj X
  have h := (Functor.IsUniversalArrowTo.map_equivalence_iff e u).2 hu
  have h' : IsIso (T.map u ≫ e.hom.app s) :=
    isIso_of_isUniversalArrowTo_sheafPullback x.hom hX h
  have := (isIso_comp_right_iff (T.map u) (e.hom.app s)).1 h'
  exact ⟨isIso_of_reflects_iso u T, IsZero.of_full_of_faithful_of_isZero (toColours hm _).inv _
    ((isZero_openDeRham_of_isUniversalArrowTo x.hom (eq_compl_range hW) hX h).of_iso (e'.app s))⟩

end SatakeTheory.CoarseFunctor

end
