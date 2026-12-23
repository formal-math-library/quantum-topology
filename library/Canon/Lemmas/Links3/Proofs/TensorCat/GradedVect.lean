import Canon.Other.Proofs.Category.Fusion.VecG
import Canon.TensorCat.TwistedGradedVect

/-!
# Two matrix models of the category of twisted graded vector spaces

Let `ω` be a three-cocycle of a group `G` with values in the units of `k`.  The monoidal category
`Canon.VecG ω` and the monoidal category `TensorCat.VecG k ω` both have finite homogeneous bases as
objects and matrices that preserve degrees as morphisms.  The index types of the bases lie in the
universe of `G` in the first and in the lowest universe in the second, so that the two categories
are equivalent and in general not equal.

## Main results

* `cocycleEquiv`: the three-cocycles are the same.
* `functor`: the functor that keeps bases, degrees and matrices; it is a linear equivalence and
  monoidal, the tensorators matching pairs of basis vectors with the scalar one.
* `exists_linear_monoidal_equivalence`: the two linear monoidal categories are equivalent.
-/

open CategoryTheory MonoidalCategory

universe u v

namespace Published3.Links.VecG

section Cocycle

variable {G A : Type*} [Group G] [CommGroup A]

/-- The three-cocycles of a group with values in a commutative group are the same in both
definitions. -/
def cocycleEquiv : groupCohomology.mulCocycles₃ G A ≃* Canon.ThreeCocycle G A where
  toFun ω := ⟨ω.1, ω.2⟩
  invFun ω := ⟨ω.toFun, ω.isThreeCocycle'⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem cocycleEquiv_apply (ω : groupCohomology.mulCocycles₃ G A) (a b c : G) :
    cocycleEquiv ω a b c = ω.1 a b c :=
  rfl

end Cocycle

variable {k : Type v} [CommRing k] {G : Type u} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The functor between the two models that keeps the homogeneous basis of an object, with its
degrees, and the matrix of a morphism. -/
def functor : TensorCat.VecG k ω ⥤ Canon.VecG (cocycleEquiv ω) where
  obj X := (⟨ULift X.ι, fun i => X.deg i.down⟩ : Canon.GradedVect k G)
  map f := Canon.GradedVect.homMk (fun i j => TensorCat.VecG.mat f i.down j.down)
    fun _ _ h => TensorCat.VecG.mat_eq_zero f h
  map_id X := Canon.GradedVect.hom_ext fun i j => by
    refine Eq.trans ?_ (Canon.GradedVect.matrix_id_apply i j).symm
    refine (Matrix.one_apply (i := i.down) (j := j.down)).trans ?_
    by_cases h : i = j
    · rw [if_pos h, if_pos (congrArg ULift.down h)]
    · rw [if_neg h, if_neg fun h' => h (ULift.down_injective h')]
  map_comp {X Y Z} f g := Canon.GradedVect.hom_ext fun i j => by
    refine (TensorCat.VecG.mat_comp_apply f g i.down j.down).trans ?_
    exact (Equiv.ulift.sum_comp fun l : Y.ι =>
      TensorCat.VecG.mat f i.down l * TensorCat.VecG.mat g l j.down).symm

theorem matrix_functor_map {X Y : TensorCat.VecG k ω} (f : X ⟶ Y) (i : ULift X.ι)
    (j : ULift Y.ι) : Canon.GradedVect.matrix ((functor ω).map f) i j =
      TensorCat.VecG.mat f i.down j.down :=
  rfl

theorem matrix_id_functor_obj (X : TensorCat.VecG k ω) (i j : ULift X.ι) :
    Canon.GradedVect.matrix (𝟙 ((functor ω).obj X)) i j =
      TensorCat.VecG.mat (𝟙 X) i.down j.down :=
  congrArg (fun f => Canon.GradedVect.matrix f i j) ((functor ω).map_id X).symm

instance functor_additive : (functor ω).Additive where
  map_add := rfl

instance functor_linear : (functor ω).Linear k where
  map_smul _ _ := rfl

/-- The functor between the two models is fully faithful. -/
def fullyFaithful : (functor ω).FullyFaithful where
  preimage g := TensorCat.VecG.ofMat
    (Matrix.of fun i j => Canon.GradedVect.matrix g ⟨i⟩ ⟨j⟩)
    fun i j h => Canon.GradedVect.matrix_eq_zero g (s := ⟨i⟩) (t := ⟨j⟩) h
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- The functor between the two models is an equivalence of categories. -/
theorem functor_isEquivalence : (functor ω).IsEquivalence where
  faithful := (fullyFaithful ω).faithful
  full := (fullyFaithful ω).full
  essSurj := ⟨fun Y => by
    let Y' : Canon.GradedVect k G := Y
    let e := Fintype.equivFin Y'.Index
    refine ⟨TensorCat.VecG.Obj.of k ω (Fin (Fintype.card Y'.Index)) fun i =>
      Y'.degree (e.symm i), ⟨?_⟩⟩
    exact Canon.VecG.monomialIso (X := ⟨ULift (Fin (Fintype.card Y'.Index)), fun i =>
      Y'.degree (e.symm i.down)⟩) (Y := Y') (Equiv.ulift.trans e.symm) (fun _ => rfl) fun _ => 1⟩

/-- The functor sends a monomial matrix to the monomial matrix with the same entries. -/
theorem functor_map_mono {X Y : TensorCat.VecG k ω} (e : X.ι ≃ Y.ι)
    (he : TensorCat.VecG.Obj.DegPreserving X Y e) (s : X.ι → k) :
    (functor ω).map (TensorCat.VecG.mono e he s) = Canon.VecG.monomial
      (X := ⟨ULift X.ι, fun i => X.deg i.down⟩) (Y := ⟨ULift Y.ι, fun i => Y.deg i.down⟩)
      (Equiv.ulift.trans (e.trans Equiv.ulift.symm)) (fun i => he i.down) fun i => s i.down := by
  classical
  refine Canon.GradedVect.hom_ext fun i j => ?_
  refine Eq.trans ?_ (Canon.VecG.matrix_monomial _ _ _ i j).symm
  exact if_congr ULift.up_inj.symm rfl rfl

/-- The bases of `X ⊗ Y` in the two models: pairs of basis vectors. -/
def pairEquiv (I J : Type) : ULift.{u} I × ULift.{u} J ≃ ULift.{u} (I × J) where
  toFun p := ⟨p.1.down, p.2.down⟩
  invFun q := ⟨⟨q.down.1⟩, ⟨q.down.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The tensorator of the functor between the two models: it matches the pairs of basis vectors,
with the scalar one. -/
noncomputable def tensorator (X Y : TensorCat.VecG k ω) :
    (functor ω).obj X ⊗ (functor ω).obj Y ≅ (functor ω).obj (X ⊗ Y) :=
  Canon.VecG.monomialIso
    (X := Canon.VecG.tensorObj (k := k) ⟨ULift X.ι, fun i => X.deg i.down⟩
      ⟨ULift Y.ι, fun i => Y.deg i.down⟩)
    (Y := ⟨ULift (X.ι × Y.ι), fun i => X.deg i.down.1 * Y.deg i.down.2⟩)
    (pairEquiv X.ι Y.ι) (fun _ => rfl) fun _ => 1

/-- The comparison of the unit objects: it matches the basis vectors, with the scalar one. -/
noncomputable def unitIso : 𝟙_ (Canon.VecG (cocycleEquiv ω)) ≅ (functor ω).obj (𝟙_ _) :=
  Canon.VecG.monomialIso (X := Canon.VecG.unitObj (k := k) (G := G))
    (Y := ⟨ULift PUnit, fun _ => 1⟩)
    ⟨fun _ => ⟨PUnit.unit⟩, fun _ => PUnit.unit, fun _ => rfl, fun _ => rfl⟩ (fun _ => rfl)
    fun _ => 1

section Whisker

variable {ω' : Canon.ThreeCocycle G kˣ} {X Y : Canon.GradedVect k G}

theorem monomial_whiskerRight (e : X.Index ≃ Y.Index) (he : ∀ s, Y.degree (e s) = X.degree s)
    (c : X.Index → k) (Z : Canon.GradedVect k G) :
    MonoidalCategoryStruct.whiskerRight (C := Canon.VecG ω') (Canon.VecG.monomial e he c) Z =
      Canon.VecG.monomial (X := Canon.VecG.tensorObj X Z) (Y := Canon.VecG.tensorObj Y Z)
        (e.prodCongr (Equiv.refl _)) (fun p => by simp [he]) fun p => c p.1 := by
  refine (congrArg (Canon.VecG.tensorHom (Canon.VecG.monomial e he c))
    (Canon.VecG.id_eq_monomial Z)).trans ?_
  refine (Canon.VecG.tensorHom_monomial _ _ _ _ _ _).trans ?_
  exact Canon.VecG.monomial_congr _ _ (fun _ => rfl) fun _ => mul_one _

theorem whiskerLeft_monomial (e : X.Index ≃ Y.Index) (he : ∀ s, Y.degree (e s) = X.degree s)
    (c : X.Index → k) (Z : Canon.GradedVect k G) :
    MonoidalCategoryStruct.whiskerLeft (C := Canon.VecG ω') Z (Canon.VecG.monomial e he c) =
      Canon.VecG.monomial (X := Canon.VecG.tensorObj Z X) (Y := Canon.VecG.tensorObj Z Y)
        ((Equiv.refl _).prodCongr e) (fun p => by simp [he]) fun p => c p.2 := by
  refine (congrArg (Canon.VecG.tensorHom · (Canon.VecG.monomial e he c))
    (Canon.VecG.id_eq_monomial Z)).trans ?_
  refine (Canon.VecG.tensorHom_monomial _ _ _ _ _ _).trans ?_
  exact Canon.VecG.monomial_congr _ _ (fun _ => rfl) fun _ => one_mul _

variable (ω')

theorem associator_hom_eq (X Y Z : Canon.GradedVect k G) :
    (MonoidalCategoryStruct.associator (C := Canon.VecG ω') X Y Z).hom = Canon.VecG.monomial
      (X := Canon.VecG.tensorObj (Canon.VecG.tensorObj X Y) Z)
      (Y := Canon.VecG.tensorObj X (Canon.VecG.tensorObj Y Z)) (Equiv.prodAssoc _ _ _)
      (fun _ => (mul_assoc _ _ _).symm)
      fun p => (ω' (X.degree p.1.1) (Y.degree p.1.2) (Z.degree p.2) : k) :=
  rfl

theorem leftUnitor_hom_eq (X : Canon.GradedVect k G) :
    (MonoidalCategoryStruct.leftUnitor (C := Canon.VecG ω') X).hom = Canon.VecG.monomial
      (X := Canon.VecG.tensorObj Canon.VecG.unitObj X) (Y := X) (Equiv.punitProd _)
      (fun _ => (one_mul _).symm) fun p => (((ω' 1 1 (X.degree p.2))⁻¹ : kˣ) : k) :=
  rfl

theorem rightUnitor_hom_eq (X : Canon.GradedVect k G) :
    (MonoidalCategoryStruct.rightUnitor (C := Canon.VecG ω') X).hom = Canon.VecG.monomial
      (X := Canon.VecG.tensorObj X Canon.VecG.unitObj) (Y := X) (Equiv.prodPUnit _)
      (fun _ => (mul_one _).symm) fun p => (ω' (X.degree p.1) 1 1 : k) :=
  rfl

end Whisker

/-- The functor between the two models is monoidal: it carries the associator and the unitors of
one model to those of the other. -/
noncomputable def coreMonoidal : (functor ω).CoreMonoidal where
  εIso := unitIso ω
  μIso := tensorator ω
  μIso_hom_natural_left {X Y} f X' := by
    refine Canon.GradedVect.hom_ext fun p q => ?_
    refine (Canon.VecG.comp_monomialIso_apply _ _ _).trans
      (Eq.trans ?_ (Canon.VecG.monomialIso_comp_apply _ _ _).symm)
    refine (mul_one _).trans (Eq.trans ?_ (one_mul _).symm)
    exact congrArg (TensorCat.VecG.mat f p.1.down q.down.1 * ·)
      (matrix_id_functor_obj ω X' p.2 ⟨q.down.2⟩)
  μIso_hom_natural_right {X Y} X' f := by
    refine Canon.GradedVect.hom_ext fun p q => ?_
    refine (Canon.VecG.comp_monomialIso_apply _ _ _).trans
      (Eq.trans ?_ (Canon.VecG.monomialIso_comp_apply _ _ _).symm)
    refine (mul_one _).trans (Eq.trans ?_ (one_mul _).symm)
    exact congrArg (· * TensorCat.VecG.mat f p.2.down q.down.2)
      (matrix_id_functor_obj ω X' p.1 ⟨q.down.1⟩)
  associativity X Y Z := by
    rw [TensorCat.VecG.associator_hom_eq, functor_map_mono]
    refine (congrArg₂ CategoryStruct.comp (monomial_whiskerRight _ (fun _ => rfl) _ _)
      (Canon.VecG.monomial_comp_monomial _ (fun _ => rfl) _ _ _ _)).trans ?_
    refine (Canon.VecG.monomial_comp_monomial _ _ _ _ _ _).trans (Eq.symm ?_)
    refine (congrArg₂ CategoryStruct.comp (associator_hom_eq _ _ _ _)
      (congrArg₂ CategoryStruct.comp (whiskerLeft_monomial _ (fun _ => rfl) _ _) rfl)).trans ?_
    refine (congrArg (CategoryStruct.comp _)
      (Canon.VecG.monomial_comp_monomial _ _ _ _ (fun _ => rfl) _)).trans ?_
    refine (Canon.VecG.monomial_comp_monomial _ _ _ _ _ _).trans ?_
    refine Canon.VecG.monomial_congr _ _ (fun _ => rfl) fun _ => ?_
    simp only [Units.val_one, one_mul, mul_one]
    rfl
  left_unitality X := by
    rw [TensorCat.VecG.leftUnitor_hom_eq, functor_map_mono]
    refine (leftUnitor_hom_eq _ _).trans (Eq.symm ?_)
    refine (congrArg₂ CategoryStruct.comp (monomial_whiskerRight _ (fun _ => rfl) _ _)
      (Canon.VecG.monomial_comp_monomial _ (fun _ => rfl) _ _ _ _)).trans ?_
    refine (Canon.VecG.monomial_comp_monomial _ _ _ _ _ _).trans ?_
    refine Canon.VecG.monomial_congr _ _ (fun _ => rfl) fun _ => ?_
    simp only [Units.val_one, one_mul]
    rfl
  right_unitality X := by
    rw [TensorCat.VecG.rightUnitor_hom_eq, functor_map_mono]
    refine (rightUnitor_hom_eq _ _).trans (Eq.symm ?_)
    refine (congrArg₂ CategoryStruct.comp (whiskerLeft_monomial _ (fun _ => rfl) _ _)
      (Canon.VecG.monomial_comp_monomial _ (fun _ => rfl) _ _ _ _)).trans ?_
    refine (Canon.VecG.monomial_comp_monomial _ _ _ _ _ _).trans ?_
    refine Canon.VecG.monomial_congr _ _ (fun _ => rfl) fun _ => ?_
    simp only [Units.val_one, one_mul]
    rfl

noncomputable instance functor_monoidal : (functor ω).Monoidal :=
  (coreMonoidal ω).toMonoidal

/-- The functor between the two models sends the one-dimensional object of degree `g` to the
one-dimensional object of degree `g`. -/
noncomputable def functorObjSingle (g : G) :
    (functor ω).obj (TensorCat.VecG.single k ω g) ≅ Canon.VecG.δ (cocycleEquiv ω) g :=
  Canon.VecG.monomialIso (X := ⟨ULift PUnit, fun _ => g⟩) (Y := Canon.GradedVect.single g)
    ⟨fun _ => PUnit.unit, fun _ => ⟨PUnit.unit⟩, fun _ => rfl, fun _ => rfl⟩ (fun _ => rfl)
    fun _ => 1

/-- **The two linear monoidal categories of graded vector spaces twisted by a three-cocycle are
equivalent**: a linear monoidal equivalence leads from the official one to the graded vector spaces
with the monoidal structure `Canon.VecG.twistedMonoidalCategory`, and it preserves the
one-dimensional spaces of each degree. -/
theorem exists_linear_monoidal_equivalence (k : Type v) [Field k] {G : Type u} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) :
    letI := Canon.VecG.twistedMonoidalCategory (cocycleEquiv ω)
    ∃ F : TensorCat.twistedGradedVect k ω ⥤ Canon.GradedVect k G,
      F.IsEquivalence ∧ Nonempty F.Monoidal ∧ F.Additive ∧ F.Linear k ∧
        ∀ g : G, Nonempty (F.obj (TensorCat.VecG.single k ω g) ≅ Canon.GradedVect.single g) :=
  ⟨functor ω, functor_isEquivalence ω, ⟨functor_monoidal ω⟩, functor_additive ω,
    functor_linear ω, fun g => ⟨functorObjSingle ω g⟩⟩

end Published3.Links.VecG
