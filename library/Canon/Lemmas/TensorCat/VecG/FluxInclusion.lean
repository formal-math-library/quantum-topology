/-
The fluxes of the double of the group with two elements as a copy of its representations.
-/
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.GroupTheoretical.RepLagrangian
import Canon.Lemmas.TensorCat.RibbonSpherical
import Canon.Lemmas.TensorCat.SubcategoryLift
import Canon.Lemmas.TensorCat.VecG.CenterLift
import Canon.Lemmas.TensorCat.VecG.ToricModular
import Canon.TensorCat.Modular

/-!
# The fluxes of the double of the group with two elements

In the Drinfeld centre of the vector spaces graded by the group with two elements the objects with
trivial half-braiding scalars form a second copy of the representations of the group, next to the
objects of degree `1`.

## Main results

* `TensorCat.VecG.exists_repGrading`: the representations of the group are the vector spaces graded
  by it.
* `TensorCat.VecG.exists_fluxInclusion`: a fully faithful linear braided functor from the
  representations to the centre, with trivial twist, that takes a value outside the degree `1`.
-/

open CategoryTheory MonoidalCategory groupCohomology
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

noncomputable section

namespace TensorCat.VecG

open ToricCenter

variable (k : Type) [Field k]

/-- The group with two elements. -/
abbrev GroupTwo : Type := Multiplicative (ZMod 2)

/-- The vector spaces graded by the group with two elements, with trivial associator. -/
abbrev GradedByTwo := VecG k (1 : mulCocycles₃ GroupTwo kˣ)

/-- The charges: every degree goes to `1`, with the sign pairing. -/
def chargeLift : GradedByTwo k ⥤ DrinfeldCenter (GradedByTwo k) :=
  centerLift (CocycleHom.ofTrivial (k := k) (1 : GroupTwo →* GroupTwo) fun _ _ _ => rfl)
    { toFun := fun h => (toricSignChar k).comp
        (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (Multiplicative.toAdd h)))
      map_one' := MonoidHom.ext fun u => by
        change toricSignChar k (Multiplicative.ofAdd ((0 : ZMod 2) * Multiplicative.toAdd u)) = 1
        rw [zero_mul]; exact map_one _
      map_mul' := fun p q => MonoidHom.ext fun u => by
        change toricSignChar k (Multiplicative.ofAdd
          ((Multiplicative.toAdd p + Multiplicative.toAdd q) * Multiplicative.toAdd u)) = _
        rw [add_mul, ofAdd_add, map_mul]; rfl }

/-- The fluxes: every degree stays, with the trivial pairing. -/
def fluxLift : GradedByTwo k ⥤ DrinfeldCenter (GradedByTwo k) :=
  centerLift (CocycleHom.ofTrivial (k := k) (MonoidHom.id GroupTwo) fun _ _ _ => rfl) 1

instance : (fluxLift k).Additive := inferInstanceAs (centerLift _ _).Additive
instance : (fluxLift k).Linear k := inferInstanceAs ((centerLift _ _).Linear k)
instance : (fluxLift k).Faithful := inferInstanceAs (centerLift _ _).Faithful
instance : (fluxLift k).Full := centerLift_full _ _ fun _ _ h _ => h
instance : (chargeLift k).Additive := inferInstanceAs (centerLift _ _).Additive
instance : (chargeLift k).Linear k := inferInstanceAs ((centerLift _ _).Linear k)
instance : (chargeLift k).Faithful := inferInstanceAs (centerLift _ _).Faithful

/-- The flux of each degree braids trivially with itself. -/
theorem braiding_fluxLift_single (g : GroupTwo) :
    (β_ ((fluxLift k).obj (single k (1 : mulCocycles₃ GroupTwo kˣ) g))
      ((fluxLift k).obj (single k (1 : mulCocycles₃ GroupTwo kˣ) g))).hom = 𝟙 _ := by
  let _ : BraidedCategory (GradedByTwo k) := braidedOfScalars 1 isAbelianMulCocycle₃_one
  let _ : (fluxLift k).Braided := centerLiftBraided _ _ 1 isAbelianMulCocycle₃_one fun _ _ => rfl
  let S := single k (1 : mulCocycles₃ GroupTwo kˣ) g
  have hS : (β_ S S).hom = 𝟙 (S ⊗ S) := by
    rw [id_eq_mono]
    exact mono_congr (he := degPreserving_prodComm _ _) (fun _ => rfl) (fun _ => rfl)
  have h := Functor.LaxBraided.braided (F := fluxLift k) S S
  rw [hS, (fluxLift k).map_id, Category.comp_id] at h
  rw [← cancel_mono (Functor.LaxMonoidal.μ (fluxLift k) S S), ← h]
  exact (Category.id_comp _).symm

/-- The twist of the centre is the identity on an object with one basis vector that braids
trivially with itself and on which the twist is a scalar. -/
theorem pivotalTwist_app_eq_id_of_braiding_eq_id [CharZero k] [IsAlgClosed k]
    {Z : DrinfeldCenter (GradedByTwo k)}
    (hZ : Fintype.card ((DrinfeldCenter.forget (GradedByTwo k)).obj Z).ι = 1)
    (hβ : (β_ Z Z).hom = 𝟙 (Z ⊗ Z)) {a : k}
    (ha : (pivotalTwist (DrinfeldCenter (GradedByTwo k)) pivotalIso
        pivotalIso_naturality).inv.app Z =
      a • 𝟙 Z) :
    (pivotalTwist (DrinfeldCenter (GradedByTwo k)) pivotalIso pivotalIso_naturality).hom.app Z =
      𝟙 Z := by
  obtain ⟨hfus, hrib⟩ := (isModular_pivotalTwist_drinfeldCenter k
    (1 : mulCocycles₃ GroupTwo kˣ)
    (by exact_mod_cast Nat.card_pos.ne')).1
  have hinv : (β_ Z Z).inv = 𝟙 (Z ⊗ Z) := by
    exact (Category.comp_id _).symm.trans
      ((congrArg ((β_ Z Z).inv ≫ ·) hβ.symm).trans (β_ Z Z).inv_hom_id)
  have key := IsRibbon.ribbonTrace_braiding_inv_self hrib Z
  rw [hinv, ha, ribbonTrace_smul] at key
  have hZZ : Fintype.card ((DrinfeldCenter.forget (GradedByTwo k)).obj (Z ⊗ Z)).ι = 1 := by
    change Fintype.card (((DrinfeldCenter.forget (GradedByTwo k)).obj Z).ι ×
      ((DrinfeldCenter.forget (GradedByTwo k)).obj Z).ι) = 1
    rw [Fintype.card_prod, hZ]
  have h11 := ribbonDim_pivotalTwist_drinfeldCenter Z hZ
  have h12 := ribbonDim_pivotalTwist_drinfeldCenter (Z ⊗ Z) hZZ
  rw [ribbonDim] at h11 h12
  rw [h11, h12] at key
  have hu := hfus.unit_end
  have ha1 : a = 1 := by
    have := congrArg (endScalar k) key
    rw [endScalar_smul hu, endScalar_id k (id_ne_zero_of_bijective_algebraMap hu), mul_one]
      at this
    exact this.symm
  rw [ha1, one_smul] at ha
  have h1 := (pivotalTwist (DrinfeldCenter (GradedByTwo k)) pivotalIso
    pivotalIso_naturality).hom_inv_id_app Z
  rw [ha] at h1
  exact (Category.comp_id _).symm.trans h1

/-- The twist of the centre is the identity on the flux of each degree: the flux is invertible
with trivial braiding. -/
theorem pivotalTwist_app_fluxLift_single [CharZero k] [IsAlgClosed k] (g : GroupTwo) :
    (pivotalTwist (DrinfeldCenter (GradedByTwo k)) pivotalIso pivotalIso_naturality).hom.app
      ((fluxLift k).obj (single k (1 : mulCocycles₃ GroupTwo kˣ) g)) = 𝟙 _ := by
  obtain ⟨a, ha⟩ := exists_eq_smul_id_of_single g ((fluxLift k).preimage
    ((pivotalTwist (DrinfeldCenter (GradedByTwo k)) pivotalIso pivotalIso_naturality).inv.app
      ((fluxLift k).obj (single k (1 : mulCocycles₃ GroupTwo kˣ) g))))
  refine pivotalTwist_app_eq_id_of_braiding_eq_id k rfl (braiding_fluxLift_single k g) (a := a) ?_
  exact ((fluxLift k).map_preimage _).symm.trans ((congrArg (fluxLift k).map ha).trans
    (((fluxLift k).map_smul (r := a) _).trans (congrArg (a • ·) ((fluxLift k).map_id _))))

/-- The twist of the centre is the identity on every flux. -/
theorem pivotalTwist_app_fluxLift [CharZero k] [IsAlgClosed k] (X : GradedByTwo k) :
    (pivotalTwist (DrinfeldCenter (GradedByTwo k)) pivotalIso pivotalIso_naturality).hom.app
      ((fluxLift k).obj X) = 𝟙 _ := by
  let θ := pivotalTwist (DrinfeldCenter (GradedByTwo k)) pivotalIso pivotalIso_naturality
  have key : θ.hom.app ((fluxLift k).obj X) ≫ (fluxLift k).map (∑ i, proj X i ≫ incl X i) =
      (fluxLift k).map (∑ i, proj X i ≫ incl X i) := by
    rw [(fluxLift k).map_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Functor.map_comp, ← Category.assoc]
    congr 1
    refine (θ.hom.naturality ((fluxLift k).map (proj X i))).symm.trans ?_
    rw [Functor.id_map, pivotalTwist_app_fluxLift_single]
    exact Category.comp_id _
  rw [proj_incl_total, (fluxLift k).map_id] at key
  exact (Category.comp_id _).symm.trans key

/-- The charge with a given character is the anyon of degree `1` with that sign. -/
theorem nonempty_anyon_iso_chargeLift (s : Bool) :
    letI : BraidedCategory (GradedByTwo k) := braidedOfScalars 1 isAbelianMulCocycle₃_one
    Nonempty ((zmodTwoPointData k 1).anyon false s ≅ (chargeLift k).obj
      (single k (1 : mulCocycles₃ GroupTwo kˣ) (Multiplicative.ofAdd (bitOfBool s)))) := by
  let _ : BraidedCategory (GradedByTwo k) := braidedOfScalars 1 isAbelianMulCocycle₃_one
  refine (zmodTwoPointData k 1).nonempty_iso_of_pt (a := false) (Iso.refl _) ?_
    ((zmodTwoPointData k 1).psi_anyon false s) ?_
  · exact Iso.refl _
  · apply psi_eq_of_halfBraiding
    rw [MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight, Linear.smul_comp,
      Category.id_comp]
    apply hom_ext
    rintro ⟨i, j⟩ ⟨j', i'⟩
    change (if (j, i) = (j', i') then
        ((toricSignChar k (Multiplicative.ofAdd (bitOfBool s * 1)) : kˣ) : k)
      else 0) = (zmodTwoPointData k 1).sgn s * (if (j, i) = (j', i') then ((1 : kˣ) : k) else 0)
    have hs : ((toricSignChar k (Multiplicative.ofAdd (bitOfBool s * 1)) : kˣ) : k) =
        (zmodTwoPointData k 1).sgn s := by
      cases s <;> rfl
    rw [hs, Units.val_one, mul_ite, mul_one, mul_zero]

/-- The representations of the group with two elements are the vector spaces graded by it, as
linear braided categories, the latter with the trivial braiding scalars. -/
theorem exists_repGrading [CharZero k] [IsAlgClosed k] :
    letI : BraidedCategory (GradedByTwo k) := braidedOfScalars 1 isAbelianMulCocycle₃_one
    ∃ (E : FDRep k GroupTwo ⥤ GradedByTwo k) (_ : E.Braided),
      E.Additive ∧ E.Linear k ∧ E.IsEquivalence := by
  classical
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  let _ : BraidedCategory (GradedByTwo k) := braidedOfScalars 1 isAbelianMulCocycle₃_one
  let _ : (chargeLift k).Braided :=
    centerLiftBraided _ _ 1 isAbelianMulCocycle₃_one fun _ _ => (map_one _).symm
  have : (chargeLift k).Full := centerLift_full _ _ fun x y _ h => by
    have hg := h zmodTwoGen
    rcases eq_one_or_eq_zmodTwoGen x with rfl | rfl <;>
      rcases eq_one_or_eq_zmodTwoGen y with rfl | rfl
    · rfl
    · exact absurd hg.symm (units_neg_one_ne_one h2)
    · exact absurd hg (units_neg_one_ne_one h2)
    · rfl
  -- the charges fill the objects of degree `1`
  let P := centerDegreeOne k (1 : mulCocycles₃ GroupTwo kˣ)
  have hP : ∀ X, P ((chargeLift k).obj X) := fun _ _ => rfl
  let Φ : GradedByTwo k ⥤ P.FullSubcategory := P.lift (chargeLift k) hP
  let _ : Φ.Monoidal := SubcategoryLift.monoidal P (chargeLift k) hP
  let _ : Φ.Braided :=
    { braided := fun X Y => P.ι.map_injective (by
        change Functor.LaxMonoidal.μ (chargeLift k) X Y ≫ (chargeLift k).map (β_ X Y).hom =
          (β_ ((chargeLift k).obj X) ((chargeLift k).obj Y)).hom ≫
            Functor.LaxMonoidal.μ (chargeLift k) Y X
        exact Functor.Braided.braided X Y) }
  have : Φ.Additive := SubcategoryLift.additive P (chargeLift k) hP
  have : Φ.Linear k := SubcategoryLift.linear (k := k) P (chargeLift k) hP
  have : IsIdempotentComplete (GradedByTwo k) :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  have hiso := nonempty_anyon_iso_chargeLift k
  have : Φ.EssSurj := Φ.essSurj_of_sum_comp_eq_id fun Y => by
    obtain ⟨J, hJ, a, s, π, ι, h⟩ := (zmodTwoPointData k 1).exists_cover_anyon h2 Y.obj
    refine ⟨J, hJ, fun j => single k (1 : mulCocycles₃ GroupTwo kˣ)
      (Multiplicative.ofAdd (bitOfBool (s j))),
      fun j => if ha : a j = false then ObjectProperty.homMk
        ((π j ≫ eqToHom (by rw [ha])) ≫ (hiso (s j)).some.hom) else 0,
      fun j => if ha : a j = false then ObjectProperty.homMk
        ((hiso (s j)).some.inv ≫ eqToHom (by rw [ha]) ≫ ι j) else 0,
      P.ι.map_injective ?_⟩
    rw [P.ι.map_sum]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans h
    beta_reduce
    by_cases ha : a j = false
    · rw [dif_pos ha, dif_pos ha]
      change ((π j ≫ _) ≫ _) ≫ (_ ≫ _ ≫ ι j) = _
      simp
    · rw [dif_neg ha, dif_neg ha]
      rw [Bool.not_eq_false] at ha
      have hι : ι j = 0 := DrinfeldCenter.hom_ext (hom_ext fun i i' => by
        refine (mat_eq_zero _ ?_).trans rfl
        have hdeg : ∀ (b : Bool) (x : ((zmodTwoPointData k 1).pt b).ι), b = true →
            ((zmodTwoPointData k 1).pt b).deg x = zmodTwoGen := by
          rintro b x rfl; rfl
        exact fun he => zmodTwoGen_ne_one
          (((hdeg (a j) i ha).symm.trans he).trans (Y.property i')))
      simp [hι]
  have : Φ.IsEquivalence := { }
  -- the representations of the group are the objects of degree `1`
  let C : P.FullSubcategory ⥤ FDRep k GroupTwo := centerRepFunctor (MulEquiv.refl GroupTwo)
  let _ : Φ.asEquivalence.functor.Braided := (inferInstance : Φ.Braided)
  let _ : C.asEquivalence.functor.Braided := (inferInstance :
    (centerRepFunctor (k := k) (ω := 1) (MulEquiv.refl GroupTwo)).Braided)
  have : C.asEquivalence.functor.Additive := (inferInstance :
    (centerRepFunctor (k := k) (ω := 1) (MulEquiv.refl GroupTwo)).Additive)
  have : C.asEquivalence.functor.Linear k := (inferInstance :
    (centerRepFunctor (k := k) (ω := 1) (MulEquiv.refl GroupTwo)).Linear k)
  have : Φ.asEquivalence.functor.Additive := (inferInstance : Φ.Additive)
  have : Φ.asEquivalence.functor.Linear k := (inferInstance : Φ.Linear k)
  let _ : C.asEquivalence.inverse.Braided := inverseBraided C.asEquivalence
  let _ : Φ.asEquivalence.inverse.Braided := inverseBraided Φ.asEquivalence
  have : C.asEquivalence.inverse.Additive := C.asEquivalence.inverse_additive
  have : Φ.asEquivalence.inverse.Additive := Φ.asEquivalence.inverse_additive
  have : C.asEquivalence.inverse.Linear k := Equivalence.inverseLinear k C.asEquivalence
  have : Φ.asEquivalence.inverse.Linear k := Equivalence.inverseLinear k Φ.asEquivalence
  exact ⟨C.asEquivalence.inverse ⋙ Φ.asEquivalence.inverse, inferInstance, inferInstance,
    inferInstance, inferInstance⟩

/-- In the double of the group with two elements the representations of the group have a fully
faithful linear braided functor to the centre with trivial twist that takes a value of degree
different from `1`: the inclusion of the fluxes. -/
theorem exists_fluxInclusion [CharZero k] [IsAlgClosed k] :
    ∃ (F : FDRep k GroupTwo ⥤ DrinfeldCenter (GradedByTwo k)) (_ : F.Monoidal),
      F.Additive ∧ F.Linear k ∧ F.Full ∧ F.Faithful ∧
      (∀ X Y, Functor.LaxMonoidal.μ F X Y ≫ F.map (β_ X Y).hom =
        (β_ (F.obj X) (F.obj Y)).hom ≫ Functor.LaxMonoidal.μ F Y X) ∧
      (∀ X, (pivotalTwist (DrinfeldCenter (GradedByTwo k)) pivotalIso
          pivotalIso_naturality).hom.app
        (F.obj X) = 𝟙 (F.obj X)) ∧
      ∃ Z, F.essImage Z ∧ ¬ centerDegreeOne k (1 : mulCocycles₃ GroupTwo kˣ) Z := by
  let _ : BraidedCategory (GradedByTwo k) := braidedOfScalars 1 isAbelianMulCocycle₃_one
  let _ : (fluxLift k).Braided := centerLiftBraided _ _ 1 isAbelianMulCocycle₃_one fun _ _ => rfl
  obtain ⟨E, _, _, _, _⟩ := exists_repGrading k
  refine ⟨E ⋙ fluxLift k, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    fun X Y => Functor.LaxBraided.braided X Y, fun X => pivotalTwist_app_fluxLift k _,
    (fluxLift k).obj (single k (1 : mulCocycles₃ GroupTwo kˣ) zmodTwoGen), ?_, ?_⟩
  · exact ⟨E.objPreimage _, ⟨(fluxLift k).mapIso (E.objObjPreimageIso _)⟩⟩
  · exact fun h => zmodTwoGen_ne_one (h PUnit.unit)

end TensorCat.VecG
