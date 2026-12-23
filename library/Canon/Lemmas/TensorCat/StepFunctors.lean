import Canon.Lemmas.TensorCat.FiniteModules.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.NNRat
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Subobject.ArtinianObject

/-!
# Families of vector spaces over the nonnegative rationals that change at finitely many times

Let `k` be a field. A functor `ℚ≥0 ⥤ FGModuleCat k` is a family of finite-dimensional vector
spaces `V t`, one for each rational time `t ≥ 0`, with maps `V s ⟶ V t` for `s ≤ t`. The families
that change at finitely many times only are a full subcategory which is abelian, has
finite-dimensional morphism spaces and enough projective objects, and has no simple object at all.
So its nonzero objects do not have finite length. Everything is stated over Mathlib alone.

* `TensorCat.StepFunctors.stepwise`: the property of families.
* It passes to kernels, cokernels and finite products; so the full subcategory is abelian.
* `finite_hom`: the morphism spaces are finite dimensional.
* `enoughProjectives`: the families `0 ⟶ V` that start at a time `u` with a space `V` and are
  constant from then on are projective, and cover.
* `not_simple`: there is no simple object.
* `isZero_of_isArtinianObject`: no object other than zero is Artinian.
-/

open CategoryTheory CategoryTheory.Limits

open scoped NNRat

universe u

namespace TensorCat.StepFunctors

/-- A natural transformation between functors that preserve a limit is an isomorphism on the limit
when it is one on the diagram. -/
theorem isIso_app_conePt {C D J : Type*} [Category* C] [Category* D] [Category* J] (K : J ⥤ C)
    {L L' : C ⥤ D} (α : L ⟶ L') (hα : ∀ j, IsIso (α.app (K.obj j))) (c : Cone K) (hc : IsLimit c)
    [PreservesLimit K L] [PreservesLimit K L'] : IsIso (α.app c.pt) := by
  have : ∀ j, IsIso ((K.whiskerLeft α).app j) := hα
  have : IsIso (K.whiskerLeft α) := NatIso.isIso_of_isIso_app _
  let e := IsLimit.conePointsIsoOfNatIso
    (isLimitOfPreserves L hc) (isLimitOfPreserves L' hc) (asIso (K.whiskerLeft α))
  have he : α.app c.pt = e.hom := (isLimitOfPreserves L' hc).hom_ext fun j =>
    (α.naturality (c.π.app j)).symm.trans
      (IsLimit.map_π (L.mapCone c) (isLimitOfPreserves L' hc) (K.whiskerLeft α) j).symm
  rw [he]
  infer_instance

variable (k : Type u) [Field k]

/-- The property of a family of finite-dimensional vector spaces over the nonnegative rationals
that it changes at finitely many times only: there is a finite set `S` of times such that the map
from `s` to a later time `t` is an isomorphism when no member of `S` lies after `s` and not after
`t`. -/
def stepwise : ObjectProperty (ℚ≥0 ⥤ FGModuleCat.{u} k) := fun F =>
  ∃ S : Finset ℚ≥0, ∀ ⦃s t : ℚ≥0⦄ (h : s ≤ t), (∀ u ∈ S, u ≤ t → u ≤ s) → IsIso (F.map (homOfLE h))

variable {k}

/-- A finite diagram of families that change at finitely many times has one finite set of times for
all of its members. -/
theorem exists_finset {J : Type*} [Finite J] {F : J → (ℚ≥0 ⥤ FGModuleCat.{u} k)}
    (hF : ∀ j, stepwise k (F j)) :
    ∃ S : Finset ℚ≥0, ∀ j, ∀ ⦃s t : ℚ≥0⦄ (h : s ≤ t), (∀ u ∈ S, u ≤ t → u ≤ s) →
      IsIso ((F j).map (homOfLE h)) := by
  classical
  have := Fintype.ofFinite J
  choose S hS using hF
  exact ⟨Finset.univ.biUnion S, fun j s t h hu => hS j h fun u hj =>
    hu u (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hj⟩)⟩

theorem stepwise_of_isLimit {J : Type*} [Category* J] [Finite J] {F : J ⥤ ℚ≥0 ⥤ FGModuleCat.{u} k}
    (hF : ∀ j, stepwise k (F.obj j)) {c : Cone F} (hc : IsLimit c)
    [∀ t, PreservesLimit F ((evaluation ℚ≥0 (FGModuleCat.{u} k)).obj t)] : stepwise k c.pt := by
  obtain ⟨S, hS⟩ := exists_finset hF
  exact ⟨S, fun s t h hu => isIso_app_conePt F
    ((evaluation ℚ≥0 (FGModuleCat.{u} k)).map (homOfLE h)) (fun j => hS j h hu) c hc⟩

theorem stepwise_of_isColimit {J : Type*} [Category* J] [Finite J]
    {F : J ⥤ ℚ≥0 ⥤ FGModuleCat.{u} k} (hF : ∀ j, stepwise k (F.obj j)) {c : Cocone F}
    (hc : IsColimit c) [∀ t, PreservesColimit F ((evaluation ℚ≥0 (FGModuleCat.{u} k)).obj t)] :
    stepwise k c.pt := by
  obtain ⟨S, hS⟩ := exists_finset hF
  refine ⟨S, fun s t h hu => ?_⟩
  have : ∀ j, IsIso ((F.whiskerLeft
      ((evaluation ℚ≥0 (FGModuleCat.{u} k)).map (homOfLE h))).app j) := fun j => hS j h hu
  have : IsIso (F.whiskerLeft ((evaluation ℚ≥0 (FGModuleCat.{u} k)).map (homOfLE h))) :=
    NatIso.isIso_of_isIso_app _
  exact isIso_app_coconePt_of_preservesColimit F
    ((evaluation ℚ≥0 (FGModuleCat.{u} k)).map (homOfLE h)) c hc

instance : (stepwise k).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, c, hc, hf⟩
    exact stepwise_of_isLimit (by rintro (_ | _); exacts [hf.1, hf.2]) hc

instance : (stepwise k).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, c, hc, hf⟩
    exact stepwise_of_isColimit (by rintro (_ | _); exacts [hf.1, hf.2]) hc

instance : (stepwise k).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape _ _ :=
    ⟨fun _ ⟨h⟩ => stepwise_of_isLimit h.prop_diag_obj h.isLimit⟩

open ZeroObject in
instance : (stepwise k).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, ∅, fun _ _ _ _ =>
    ⟨0, ((isZero_zero (ℚ≥0 ⥤ FGModuleCat.{u} k)).obj _).eq_of_src _ _,
      ((isZero_zero (ℚ≥0 ⥤ FGModuleCat.{u} k)).obj _).eq_of_src _ _⟩⟩

/-- Among finitely many times and the time `0` there is a last one that is not after a given time
`t`. -/
theorem exists_last (S : Finset ℚ≥0) (t : ℚ≥0) :
    ∃ u ∈ insert 0 S, u ≤ t ∧ ∀ v ∈ S, v ≤ t → v ≤ u := by
  obtain ⟨u, hu, hmax⟩ := ((insert 0 S).filter (· ≤ t)).exists_max_image id
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_insert_self 0 S, zero_le⟩⟩
  rw [Finset.mem_filter] at hu
  exact ⟨u, hu.1, hu.2, fun v hv hvt =>
    hmax v (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hv, hvt⟩)⟩

/-- After every time `u` there is a later time `c` such that none of finitely many given times lies
after `u` and not after `c`. -/
theorem exists_next (S : Finset ℚ≥0) (u : ℚ≥0) : ∃ c, u < c ∧ ∀ v ∈ S, v ≤ c → v ≤ u := by
  induction S using Finset.induction_on with
  | empty => exact ⟨u + 1, lt_add_one u, by simp⟩
  | insert v S _ ih =>
    obtain ⟨c, hc, h⟩ := ih
    rcases le_or_gt v u with hv | hv
    · exact ⟨c, hc, fun w hw hwc => (Finset.mem_insert.1 hw).elim (fun e => e ▸ hv) fun hw => h w hw hwc⟩
    · obtain ⟨d, hd, hd'⟩ := exists_between (lt_min hc hv)
      refine ⟨d, hd, fun w hw hwd => (Finset.mem_insert.1 hw).elim (fun e => ?_) fun hw =>
        h w hw (hwd.trans (hd'.le.trans (min_le_left _ _)))⟩
      exact absurd (e ▸ hwd) (not_le.2 (hd'.trans_le (min_le_right _ _)))

/-- A morphism out of a family that changes at the times `S` only is determined by its components
at the time `0` and at the times of `S`. -/
theorem hom_ext {S : Finset ℚ≥0} {F G : ℚ≥0 ⥤ FGModuleCat.{u} k}
    (hS : ∀ ⦃s t : ℚ≥0⦄ (h : s ≤ t), (∀ u ∈ S, u ≤ t → u ≤ s) → IsIso (F.map (homOfLE h)))
    {a b : F ⟶ G} (h : ∀ u ∈ insert 0 S, a.app u = b.app u) : a = b := by
  ext t : 2
  obtain ⟨u, hu, hut, hlast⟩ := exists_last S t
  have := hS hut hlast
  rw [← cancel_epi (F.map (homOfLE hut)), a.naturality, b.naturality, h u hu]

/-- The morphism spaces between families that change at finitely many times are finite
dimensional. -/
theorem finite_hom (X Y : (stepwise k).FullSubcategory) : Module.Finite k (X ⟶ Y) := by
  obtain ⟨S, hS⟩ := X.property
  let Φ : (X.obj ⟶ Y.obj) →ₗ[k] (∀ u : (insert 0 S : Finset ℚ≥0), (X.obj.obj u ⟶ Y.obj.obj u)) :=
    LinearMap.pi fun u => NatTrans.appLinearMap (R := k) (u : ℚ≥0)
  have hΦ : Function.Injective Φ := fun a b hab =>
    hom_ext hS fun u hu => congrFun hab ⟨u, hu⟩
  exact (Module.Finite.of_injective Φ hΦ).equiv InducedCategory.homLinearEquiv.symm

/-- The family that starts at the time `u` with the space `V` and is constant from then on. It is
given by the left adjoint of the evaluation at `u`. -/
noncomputable def free (u : ℚ≥0) (V : FGModuleCat.{u} k) : (stepwise k).FullSubcategory where
  obj := (evaluationLeftAdjoint (FGModuleCat.{u} k) u).obj V
  property := by
    refine ⟨{u}, fun s t h hu => ⟨Sigma.desc fun g => Sigma.ι (fun _ : u ⟶ s => V)
      (homOfLE (hu u (Finset.mem_singleton_self u) (leOfHom g))), ?_, ?_⟩⟩
    · exact Sigma.hom_ext _ _ fun g => (Sigma.ι_desc_assoc _ _ _).trans
        ((Sigma.ι_desc _ _).trans (Category.comp_id _).symm)
    · exact Sigma.hom_ext _ _ fun g => (Sigma.ι_desc_assoc _ _ _).trans
        ((Sigma.ι_desc _ _).trans (Category.comp_id _).symm)

/-- The morphism to a family from the family that starts at the time `u` with the space at `u`. -/
noncomputable def fromFree (u : ℚ≥0) (X : (stepwise k).FullSubcategory) :
    free u (X.obj.obj u) ⟶ X :=
  ObjectProperty.homMk ((evaluationAdjunctionRight (FGModuleCat.{u} k) u).counit.app X.obj)

instance (u : ℚ≥0) (X : (stepwise k).FullSubcategory) : Epi ((fromFree u X).hom.app u) :=
  have : IsSplitEpi ((fromFree u X).hom.app u) := ⟨⟨_,
    (evaluationAdjunctionRight (FGModuleCat.{u} k) u).right_triangle_components X.obj⟩⟩
  inferInstance

instance (u : ℚ≥0) (V : FGModuleCat.{u} k) : Projective (free u V) :=
  have := (stepwise k).preservesEpimorphisms_ι_of_isNormalMonoCategory
  (stepwise k).ι.projective_of_map_projective
    ((evaluationAdjunctionRight (FGModuleCat.{u} k) u).map_projective V
      (FiniteModules.projective_of_module_projective V))

/-- The families that change at finitely many times have enough projective objects. -/
theorem enoughProjectives : EnoughProjectives (stepwise k).FullSubcategory where
  presentation X := by
    obtain ⟨S, hS⟩ := X.property
    let P (u : (insert 0 S : Finset ℚ≥0)) : (stepwise k).FullSubcategory :=
      free (u : ℚ≥0) (X.obj.obj u)
    refine ⟨{ p := ∐ P
              projective := ⟨fun f e _ => ⟨Sigma.desc fun u =>
                Projective.factorThru (Sigma.ι P u ≫ f) e, Sigma.hom_ext _ _ fun u => by simp⟩⟩
              f := Sigma.desc fun u => fromFree (u : ℚ≥0) X
              epi := ⟨fun a b hab => ObjectProperty.hom_ext _ (hom_ext hS fun u hu => ?_)⟩ }⟩
    have h := Sigma.ι P ⟨u, hu⟩ ≫= hab
    rw [Sigma.ι_desc_assoc, Sigma.ι_desc_assoc] at h
    rw [← cancel_epi ((fromFree u X).hom.app u)]
    exact congrArg (fun f => f.hom.app u) h

/-- There is no simple object among the families that change at finitely many times: a family with
a nonzero space at a time `u` has a proper nonzero subobject, which starts a little later. -/
theorem not_simple (X : (stepwise k).FullSubcategory) : ¬ Simple X := by
  intro h
  obtain ⟨S, hS⟩ := X.property
  refine id_nonzero X (ObjectProperty.hom_ext _ (hom_ext hS fun u _ => ?_))
  suffices hX : IsZero (X.obj.obj u) from hX.eq_of_src _ _
  obtain ⟨c, huc, hc⟩ := exists_next S u
  by_cases h0 : fromFree c X = 0
  · have := hS huc.le hc
    exact (IsZero.of_epi_eq_zero ((fromFree c X).hom.app c) (by rw [h0]; rfl)).of_iso
      (asIso (X.obj.map (homOfLE huc.le)))
  · have := epi_of_nonzero_to_simple h0
    have := (stepwise k).preservesEpimorphisms_ι_of_isNormalMonoCategory
    have : Epi ((fromFree c X).hom.app u) := inferInstanceAs
      (Epi (((evaluation _ _).obj u).map ((stepwise k).ι.map (fromFree c X))))
    refine IsZero.of_epi ((fromFree c X).hom.app u) ((IsZero.iff_id_eq_zero _).2 ?_)
    exact Sigma.hom_ext _ _ fun g => absurd (leOfHom g) (not_le.2 huc)

/-- An Artinian object among the families that change at finitely many times is zero. -/
theorem isZero_of_isArtinianObject (X : (stepwise k).FullSubcategory) [IsArtinianObject X] :
    IsZero X := by
  by_contra h
  obtain ⟨Y, hY⟩ := exists_simple_subobject h
  exact not_simple _ hY

variable (k) in
/-- The constant family of the line `k`. -/
def line : (stepwise k).FullSubcategory where
  obj := (Functor.const ℚ≥0).obj (FGModuleCat.of k k)
  property := ⟨∅, fun _ _ _ _ => inferInstanceAs (IsIso (𝟙 (FGModuleCat.of k k)))⟩

/-- The constant family of the line is not Artinian. -/
theorem not_isArtinianObject_line : ¬ IsArtinianObject (line k) := by
  intro h
  have h0 : (𝟙 (line k) : line k ⟶ line k) = 0 := (isZero_of_isArtinianObject (line k)).eq_of_src _ _
  exact one_ne_zero (α := k) (congrArg (fun f => (f.hom.app 0).hom.hom (1 : k)) h0)

end TensorCat.StepFunctors
