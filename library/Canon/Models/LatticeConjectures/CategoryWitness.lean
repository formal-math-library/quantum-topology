/-
The category of a braided fusion theory as a unitary premodular category.
-/
import Canon.FusionTheory.Coordinates
import Canon.Lemmas.FusionTheory.FusionCategory
import Canon.Lemmas.FusionTheory.SemionBraiding
import Canon.Lemmas.LatticeConjectures.Modular.Rigid
import Canon.Lemmas.SemisimpleAbelian.Fusion

/-!
# Categories that the skein statements speak about

The category `T.Obj` of a fusion theory `T` is a fusion category, and with the braiding and the
twist of a braiding `B` it is premodular with `T`, `B` as its coordinates for the objects of the
labels. So every braided fusion theory is an input of the statements that relate the Walker–Wang
model to skein modules, the semion theory for example.

* `LatticeConjectures.CategoryWitness.rightRigidObj`: the duals.
* `LatticeConjectures.CategoryWitness.isFusion_obj`: the category is fusion.
* `LatticeConjectures.CategoryWitness.isPremodular_isCoordinatesOf_obj`: it is premodular, with
  the theory as its coordinates.
* `LatticeConjectures.CategoryWitness.exists_isPremodular_isCoordinatesOf_semion`: the semions.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory FusionTheory TensorCat

universe u

namespace LatticeConjectures.CategoryWitness

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- Every object has a right dual. -/
@[implicit_reducible]
noncomputable def rightRigidObj (T : FusionTheory M) : RightRigidCategory T.Obj where
  rightDual X := @HasRightDual.mk _ _ _ X (dualObj X) (exactPairing X)

/-- Every object has a left dual. -/
@[implicit_reducible]
noncomputable def leftRigidObj (T : FusionTheory M) : LeftRigidCategory T.Obj where
  leftDual X := @HasLeftDual.mk _ _ _ X (dualObj X) (exactPairingReverse X)

/-- The sum of finitely many objects. -/
abbrev sumObj {n : ℕ} (f : Fin n → T.Obj) : T.Obj where
  carrier a := Σ i, (f i).carrier a

/-- The sum with its inclusions and projections. -/
noncomputable def sumBicone {n : ℕ} (f : Fin n → T.Obj) : Bicone f where
  pt := sumObj f
  π i := fun a => Matrix.of fun (x : Σ j, (f j).carrier a) y => if x = ⟨i, y⟩ then 1 else 0
  ι i := fun a => Matrix.of fun y (x : Σ j, (f j).carrier a) => if x = ⟨i, y⟩ then 1 else 0
  ι_π i j := by
    split_ifs with h
    · subst h
      refine Obj.hom_ext fun a => Matrix.ext fun y z => ?_
      refine (Matrix.mul_apply.trans (Finset.sum_eq_single (⟨i, y⟩ : Σ i, (f i).carrier a)
        (fun x _ hx => ?_) (by simp))).trans ?_
      · exact mul_eq_zero_of_left (if_neg hx) _
      · by_cases hy : y = z
        · subst hy
          simp
        · simp [hy, Matrix.one_apply_ne hy]
    · refine Obj.hom_ext fun a => Matrix.ext fun y z => ?_
      refine (Matrix.mul_apply.trans (Finset.sum_eq_zero fun x _ => ?_))
      by_cases hx : x = (⟨i, y⟩ : Σ i, (f i).carrier a)
      · exact mul_eq_zero_of_right _ (if_neg fun hz => h
          (congrArg Sigma.fst (hx.symm.trans hz)))
      · exact mul_eq_zero_of_left (if_neg hx) _

/-- The sum is a biproduct. -/
theorem total_sumBicone {n : ℕ} (f : Fin n → T.Obj) :
    ∑ i, (sumBicone f).π i ≫ (sumBicone f).ι i = 𝟙 (sumBicone f).pt := by
  refine Obj.hom_ext fun a => Matrix.ext fun x y => ?_
  refine (congrFun (congrFun (Obj.sum_apply _ _ a) x) y).trans ?_
  rw [Matrix.sum_apply]
  obtain ⟨i, x⟩ := x
  refine (Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)).trans ?_
  · refine Matrix.mul_apply.trans (Finset.sum_eq_zero fun z _ => mul_eq_zero_of_left ?_ _)
    exact if_neg fun h => hj (congrArg Sigma.fst h).symm
  refine (Matrix.mul_apply.trans (Finset.sum_eq_single x (fun z _ hz => ?_) (by simp))).trans ?_
  · refine mul_eq_zero_of_left ?_ _
    exact if_neg fun (h : (⟨i, x⟩ : Σ j, (f j).carrier a) = ⟨i, z⟩) =>
      hz (eq_of_heq (Sigma.mk.inj_iff.1 h).2).symm
  · refine (congrArg (· * _) (if_pos rfl)).trans ((one_mul _).trans ?_)
    by_cases hy : y = (⟨i, x⟩ : Σ j, (f j).carrier a)
    · exact (if_pos hy).trans (hy ▸ (Matrix.one_apply_eq _).symm)
    · exact (if_neg hy).trans (Matrix.one_apply_ne (Ne.symm hy)).symm

/-- Finitely many objects have a biproduct. -/
theorem hasFiniteBiproducts_obj : HasFiniteBiproducts T.Obj :=
  ⟨fun _ => ⟨fun f => HasBiproduct.mk
    ⟨sumBicone f, isBilimitOfTotal _ (total_sumBicone f)⟩⟩⟩

/-- Every object is a finite sum of the objects of labels. -/
theorem exists_bicone_simpleObj (X : T.Obj) :
    ∃ (n : ℕ) (c : Fin n → M) (b : Bicone fun i => simpleObj T (c i)),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  let e := Fintype.equivFin (Σ a, X.carrier a)
  have key : ∀ p q : Σ a, X.carrier a, p ≠ q → component p.2 ≫ coordinate q.2 = 0 := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    by_cases hab : a = b
    · subst hab
      rw [component_comp_coordinate, if_neg fun (hxy : x = y) => h (hxy ▸ rfl), zero_smul]
    · exact component_comp_coordinate_of_ne hab x y
  have hπ : ∀ i j, component (e.symm i).2 ≫ coordinate (e.symm j).2 =
      if h : i = j then eqToHom (congrArg (fun k => simpleObj T (e.symm k).1) h) else 0 := by
    intro i j
    split_ifs with h
    · subst h
      exact component_comp_coordinate_self _
    · exact key _ _ (e.symm.injective.ne h)
  refine ⟨_, fun i => (e.symm i).1,
    { pt := X
      π := fun i => coordinate (e.symm i).2
      ι := fun i => component (e.symm i).2
      ι_π := fun i j => by rw [hπ]; split_ifs <;> rfl }, ⟨isBilimitOfTotal _ ?_⟩, ⟨Iso.refl _⟩⟩
  show ∑ i, coordinate (e.symm i).2 ≫ component (e.symm i).2 = 𝟙 X
  rw [Equiv.sum_comp e.symm fun k => coordinate k.2 ≫ component k.2, Fintype.sum_sigma]
  exact sum_coordinate_comp_component X

/-- The category of a fusion theory is a fusion category. -/
theorem isFusion_obj : IsFusion ℂ T.Obj := by
  have := hasFiniteBiproducts_obj (T := T)
  let r := rightRigidObj T
  let l := leftRigidObj T
  have hend : ∀ (a : M) (f : simpleObj T a ⟶ simpleObj T a), ∃ c : ℂ, f = c • 𝟙 _ :=
    fun a f => ⟨_, eq_scalar_smul_id f⟩
  refine SemisimpleAbelian.isFusion_of_split_family ℂ (simpleObj T) hend
    (fun a b h f => simpleObj_hom_eq_zero h f) exists_bicone_simpleObj
    ⟨{ toRightRigidCategory := r, toLeftRigidCategory := l }⟩ inferInstance inferInstance ?_
  refine ⟨fun z z' h => smul_left_injective ℂ (id_simpleObj_ne_zero (T := T) T.one) h, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hend T.one f
  exact ⟨c, hc.symm⟩

/-- The twist of a braiding is a ribbon structure. -/
theorem isRibbon_twistNatIso (B : T.Braiding) :
    letI := B.braidedCategory
    letI := rightRigidObj T
    IsRibbon B.twistNatIso := by
  let _ := B.braidedCategory
  let _ := rightRigidObj T
  refine ⟨fun X Y => B.twist_tensor X Y, fun X => ?_⟩
  have hco : ∀ {Y : T.Obj} {c : M} (y : Y.carrier c), (B.twist Y).hom ≫ coordinate y =
      T.topologicalSpin B c • coordinate y := fun y => by
    rw [← B.twist_natural, B.twist_simpleObj, Linear.comp_smul, Category.comp_id]
  -- both twists come out of the annihilation as the spin of the label
  have key : ((B.twist (dualObj X)).hom ▷ X) ≫ evaluation X =
      (dualObj X ◁ (B.twist X).hom) ≫ evaluation X := by
    simp only [evaluation, Preadditive.comp_sum, ← tensorHom_id, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, hco, B.topologicalSpin_dual]
    simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, Category.assoc]
  show rightAdjointMate (B.twist X).hom = (B.twist (dualObj X)).hom
  rw [rightAdjointMate]
  change (ρ_ _).inv ≫ (_ ◁ coevaluation X) ≫ (_ ◁ (B.twist X).hom ▷ _) ≫ (α_ _ _ _).inv ≫
    (evaluation X ▷ _) ≫ (λ_ _).hom = _
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← key,
    comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc,
    reassoc_of% (coevaluation_evaluation X)]
  simp

/-- Every braided fusion theory is the coordinates of a premodular category. -/
theorem isPremodular_isCoordinatesOf_obj (B : T.Braiding) :
    letI := B.braidedCategory
    letI := rightRigidObj T
    IsPremodular ℂ B.twistNatIso ∧ B.IsCoordinatesOf B.twistNatIso (simpleObj T) := by
  let _ := B.braidedCategory
  let _ := rightRigidObj T
  refine ⟨⟨isFusion_obj, isRibbon_twistNatIso B⟩, ⟨inferInstance, inferInstance⟩,
    hasFiniteBiproducts_obj, FusionTheory.isSemisimple_obj, B.isTwist_twistNatIso,
    simple_simpleObj, fun a b ⟨e⟩ => by_contra fun h => id_simpleObj_ne_zero (T := T) a ?_,
    exists_iso_simpleObj, finrank_end_simpleObj, nonempty_exactPairing_simpleObj,
    fun a => B.twist_simpleObj a, Iso.refl _, splittingBasis, fun a => ?_, fun a => ?_, ?_, ?_⟩
  · rw [← e.hom_inv_id, simpleObj_hom_eq_zero h e.hom, zero_comp]
  · simpa [splittingBasis_apply] using splitting_unitL_comp_rightUnitor (T := T) a
  · simpa [splittingBasis_apply] using splitting_unitR_comp_leftUnitor (T := T) a
  · intro a b c u l
    simp only [splittingBasis_apply]
    exact splitting_comp_associator a b c u l
  · intro a b c ψ
    simp only [splittingBasis_apply]
    exact Braiding.splitting_comp_exchange B.R ψ

/-- The semion category is a premodular category over `ℂ` with the semion theory as its
coordinates: the hypotheses on the category in the skein and Crane–Yetter statements can be met. -/
theorem exists_isPremodular_isCoordinatesOf_semion :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : BraidedCategory C) (_ : RightRigidCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (θ : 𝟭 C ≅ 𝟭 C) (S : ℤˣ → C),
      IsPremodular ℂ θ ∧ semionBraiding.IsCoordinatesOf θ S :=
  ⟨semion.Obj, inferInstance, inferInstance, inferInstance, inferInstance,
    semionBraiding.braidedCategory, rightRigidObj semion, inferInstance, inferInstance,
    semionBraiding.twistNatIso, simpleObj semion, isPremodular_isCoordinatesOf_obj semionBraiding⟩

end LatticeConjectures.CategoryWitness
