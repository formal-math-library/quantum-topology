import Canon.Bridge.Proofs.InfinityCat.PrLLimits.Preimage
import Canon.Lemmas.CategoryTheory.Triangulated.IsoDetection
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.Proofs.Correspondence
import Canon.Lemmas.InfinityCat.Stable.OrthogonalClosure
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorArrows
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.MarkedUniversal

/-!
# Exterior products with generators detect isomorphisms

Let `W` be a perfect Artin stack and `T` a prestack with a presentable category of sheaves.  If a
set of sheaves generates the sheaves on `W` under small colimits, exterior products with its
elements detect isomorphisms of sheaves on `W × T`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 3.

## Main results

* `SatakeTheory.isClosedUnderSmallColimits_orthogonal_shifts`: objects without maps to the shifts of
  another one are closed under small colimits.
* `SatakeTheory.isIso_of_bijective_exteriorWith`: exterior products detect isomorphisms.
-/

noncomputable section

universe w u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory InfinityFoundations LanglandsSpectral
  LanglandsSpectral.RankOne LanglandsTheory

namespace SatakeTheory

/-- The objects of a stable infinity-category without maps to the shifts of another one are closed
under small colimits. -/
theorem isClosedUnderSmallColimits_orthogonal_shifts {C : SSet.{u}} (hC : IsStableCategory C)
    [HasShift (hoFunctor.obj C) ℤ] (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    (Z : hoFunctor.obj C) :
    IsClosedUnderSmallColimits.{w} C {v | ∀ m : ℤ, Subsingleton (hoObj v ⟶ Z⟦m⟧)} := by
  have := hC.quasicategory
  have hN : ∀ y ∈ {y : C _⦋0⦌ | ∃ m : ℤ, Nonempty (hoObj y ≅ Z⟦m⟧)}, ∀ v,
      InfinityCat.IsSuspension C v y → v ∈ {y : C _⦋0⦌ | ∃ m : ℤ, Nonempty (hoObj y ≅ Z⟦m⟧)} :=
    fun y ⟨m, ⟨e⟩⟩ v h => by
      obtain ⟨i⟩ := nonempty_shift_iso_of_isSuspension φ h
      exact ⟨m - 1, ⟨(shiftFunctor _ (1 : ℤ)).preimageIso
        (i ≪≫ e ≪≫ (shiftFunctorAdd' _ (m - 1) 1 m (by omega)).app Z)⟩⟩
  convert isClosedUnderSmallColimits_leftOrthogonal.{w} hC hN (exists_isSuspension_to hC) using 1
  ext v
  exact ⟨fun h y ⟨m, ⟨e⟩⟩ => ((Iso.refl _).homCongr e).subsingleton_congr.2 (h m),
    fun h m => h (Z⟦m⟧).as.as ⟨m, ⟨Iso.refl _⟩⟩⟩

variable {k : Type u} [Field k] [CharZero k] {W T : Prestack k}

/-- Tensoring a sheaf with a class. -/
theorem Tori.nonempty_tensorClass_obj_iso {Y : Prestack k} {c : SheafClasses Y}
    {a x : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (h : sheafClass x = sheafClass a * c) :
    Nonempty ((tensorClass c).obj (hoObj a) ≅ hoObj x) := by
  have := quasicategory_dgAlgebra k
  let K := (exists_sheafClass_eq c).choose
  obtain ⟨i⟩ := sheafClass_eq_iff.1 ((sheafClass_tensorProduct
    (isCoCartesianFamily_moduleFamilyProj k)
    (Operators.exists_tensorProduct _).choose_spec a K).trans (h.trans
      (congrArg _ (exists_sheafClass_eq c).choose_spec.symm)).symm)
  exact ⟨eqToIso (congrArg (fun b => hoObj ((Operators.exists_tensorProduct
    (qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) Y)).choose.app _ (a, b)))
      (SSet.const_app_vertex K a)) ≪≫ i⟩

/-- Exterior products with a sheaf, object by object. -/
theorem nonempty_exteriorWith_obj_iso {y : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    {z : (QCoh T : SSet.{u + 1}) _⦋0⦌} {x : (QCoh (prod W T) : SSet.{u + 1}) _⦋0⦌}
    (hx : sheafClass x = pullbackClass (prod.fst W T) (sheafClass y) *
      pullbackClass (prod.snd W T) (sheafClass z)) :
    Nonempty ((exteriorWith W T (sheafClass y)).obj (hoObj z) ≅ hoObj x) :=
  Tori.nonempty_tensorClass_obj_iso (a := (underlyingPullback (prod.snd W T)).app _ z) (by
    rw [hx, mul_comm, pullbackClass_sheafClass (prod.snd W T)])

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh pretriangulated_hoQCoh hasShiftColours
  commShiftPullback commShiftRightColours

section Shift

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- Exterior products with a sheaf commute with shifts. -/
theorem nonempty_exteriorWith_shift_iso (y : (QCoh W : SSet.{u + 1}) _⦋0⦌)
    (z : hoFunctor.obj (underlyingSSet (qcohMonoidal hm T))) (n : ℤ) :
    Nonempty ((hoToColours hm (prod W T)).obj ((exteriorWith W T (sheafClass y)).obj
        ((shiftFunctor (hoFunctor.obj (underlyingSSet (qcohMonoidal hm T))) n).obj z)) ≅
      ((hoToColours hm (prod W T)).obj ((exteriorWith W T (sheafClass y)).obj z))⟦n⟧) := by
  obtain ⟨a⟩ := nonempty_exteriorWith_iso hm T y
  let _ : (hoToColours hm T).CommShift ℤ := (chosenColours hm T).commShift
  let K := (pullbackColourMap hm (prod.fst W T)).obj ((hoToColours hm W).obj (hoObj y))
  let F := pullbackColourMap hm (prod.snd W T)
  exact ⟨a.app _ ≪≫ whiskerRightIso (F.mapIso (((hoToColours hm T).commShiftIso n).app z) ≪≫
    (F.commShiftIso n).app _) K ≪≫ ((tensorRight K).commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso (a.app z).symm⟩

end Shift

/-- **Exterior products with generators detect isomorphisms.** -/
theorem isIso_of_bijective_exteriorWith (hW : IsPerfectArtinStack W)
    {hT₀ : Quasicategory (QCoh T : SSet.{u + 1})}
    (hT : InfinityCat.IsPresentable.{u} (QCoh T : SSet.{u + 1}))
    {S : Set ((QCoh W : SSet.{u + 1}) _⦋0⦌)}
    (hS : ∀ P : Set ((QCoh W : SSet.{u + 1}) _⦋0⦌),
      IsClosedUnderSmallColimits.{u} (QCoh W : SSet.{u + 1}) P → S ⊆ P → ∀ y, y ∈ P)
    {M N : hoFunctor.obj (QCoh (prod W T) : SSet.{u + 1})} (f : M ⟶ N)
    (hf : ∀ y ∈ S, ∀ z, Function.Bijective fun g :
      (exteriorWith W T (sheafClass y)).obj z ⟶ M => g ≫ f) : IsIso f := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  let _ := hasShift_hoQCoh hq T
  let _ := hasShift_hoQCoh hq (prod W T)
  let _ := preadditive_hoQCoh hq (prod W T)
  have := hasZeroObject_hoQCoh hq (prod W T)
  have := additive_shift_hoQCoh hq (prod W T)
  let _ := pretriangulated_hoQCoh hq (prod W T)
  let U := hoToColours hq (prod W T)
  have : U.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hq (prod W T))
  let _ : U.CommShift ℤ := (chosenColours hq (prod W T)).commShift
  let E (y : (QCoh W : SSet.{u + 1}) _⦋0⦌) := exteriorWith W T (sheafClass y)
  have hshift (y z) (n : ℤ) : Nonempty ((E y).obj (z⟦n⟧) ≅ ((E y).obj z)⟦n⟧) :=
    (nonempty_exteriorWith_shift_iso hq y z n).map fun a =>
      U.preimageIso (a ≪≫ ((U.commShiftIso n).app _).symm)
  refine Triangulated.isIso_of_bijective_of_detects
    (fun p : S × hoFunctor.obj (QCoh T : SSet.{u + 1}) => (E p.1.1).obj p.2)
    (fun p n => ⟨⟨p.1, p.2⟦n⟧⟩, hshift p.1.1 p.2 n⟩) (fun Z hZ => ?_) f fun p => hf _ p.1.2 p.2
  have hC := isStableCategory_qcoh (prod W T)
  have := hC.quasicategory
  let P : Set ((QCoh (prod W T) : SSet.{u + 1}) _⦋0⦌) :=
    {v | ∀ m : ℤ, Subsingleton (hoObj v ⟶ Z⟦m⟧)}
  have hP : IsClosedUnderSmallColimits.{u} _ P :=
    isClosedUnderSmallColimits_orthogonal_shifts hC (suspensionHoQCoh hq (prod W T)) Z
  have hZ' := generatesUnderColimits_prod_of_iso hW hT (Iso.refl T) (· ∈ P) (fun M ⟨A, t, hM⟩ => ?_)
    (fun K h y hK hh hv => hP.mem_of_isColimitCocone hK hh hv)
    (fun e he hy => hP.mem_of_isInvertibleEdge hy e he) Z.as.as
  · exact (IsZero.iff_id_eq_zero _).2 ((((Iso.refl Z).homCongr
      ((shiftFunctorZero _ ℤ).app Z)).subsingleton_congr.1 (hZ' 0)).elim _ _)
  -- exterior products have no maps to the shifts of `Z`
  obtain ⟨D, hD⟩ := Operators.exists_tensorProduct (qcohMonoidal hq (prod W T))
  let t' := (underlyingPullback (prod.snd W T)).app _ t
  let Φ : (QCoh W : SSet.{u + 1}) ⟶ QCoh (prod W T) :=
    underlyingPullback (prod.fst W T) ≫ lift (𝟙 _) (SSet.const t') ≫ D
  have hΦ : SSet.PreservesSmallColimits.{u} Φ := PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_underlyingPullback_field _)
    ((preservesColimitsInEachVariable_qcoh_of_field hq (prod W T) hD).1 t')
  have hc (y) : sheafClass (Φ.app _ y) = pullbackClass (prod.fst W T) (sheafClass y) *
      pullbackClass (prod.snd W T) (sheafClass t) := by
    rw [pullbackClass_sheafClass, pullbackClass_sheafClass, ← sheafClass_tensorProduct hq hD]
    let y' := (underlyingPullback (prod.fst W T)).app _ y
    exact congrArg (fun b => sheafClass (D.app _ (y', b))) (SSet.const_app_vertex t' y')
  obtain ⟨i⟩ := sheafClass_eq_iff.1 (hM.trans (hc A).symm)
  refine fun m => (i.homCongr (Iso.refl _)).subsingleton_congr.2
    (hS _ (hP.preimage hΦ) (fun y hy m => ?_) A m)
  obtain ⟨a⟩ := nonempty_exteriorWith_obj_iso (hc y)
  obtain ⟨b⟩ := hshift y ((hoObj t)⟦-m⟧) m
  let j := a.symm ≪≫ (E y).mapIso
    ((shiftFunctorCompIsoId _ (-m) m (neg_add_cancel m)).app (hoObj t)).symm ≪≫ b
  have : Subsingleton ((E y).obj ((hoObj t)⟦-m⟧) ⟶ Z) :=
    subsingleton_of_forall_eq 0 fun g => hZ ⟨⟨y, hy⟩, _⟩ g
  exact ((j.homCongr (Iso.refl _)).trans (Functor.FullyFaithful.ofFullyFaithful
    (shiftFunctor _ m)).homEquiv.symm).subsingleton

end SatakeTheory
