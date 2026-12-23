import Canon.FurtherTheory.VecG.Rigid
import Canon.Other.Proofs.Category.Fusion.VecG

/-!
# The graded vector spaces of the proofs

Some proofs work in a category `Canon.VecG` of graded vector spaces of their own, with an associator
twisted by a three-cocycle. Like the official category `TensorCat.VecG` it describes a graded space
by a homogeneous basis and a linear map by its matrix; only the universes of the bases differ. So
the functor that keeps bases and matrices is an equivalence of linear monoidal categories. It
carries each piece of the official structure to the piece of the same name in the proofs.

## Main results

* `Published3.Links.VecG.comparison`: the functor, with instances that make it monoidal, linear and
  an equivalence.
* `Published3.Links.VecG.μ_comparison`, `Published3.Links.VecG.tensorHom_comp_tensorIso`: tensor
  products of objects and morphisms.
* `Published3.Links.VecG.ε_comparison`: the unit object.
* `Published3.Links.VecG.tensorδIso_comp`: the lines `δ_g` and their fusion rule.
* `Published3.Links.VecG.associator_comp`, `Published3.Links.VecG.leftUnitor_comp`,
  `Published3.Links.VecG.rightUnitor_comp`: the associativity and unit constraints.
* `Published3.Links.VecG.dual_eq`, `Published3.Links.VecG.coev_comp`,
  `Published3.Links.VecG.ev_comp`, `Published3.Links.VecG.exactPairing_comp`: the duals.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.VecG

open Canon.VecG Canon.GradedVect

variable {k : Type v} [CommRing k] {G : Type u} [Group G]

/-- A 3-cocycle as a three-cocycle of the proofs: the same function. -/
def cocycle (ω : groupCohomology.mulCocycles₃ G kˣ) : Canon.ThreeCocycle G kˣ where
  toFun := ω.1
  isThreeCocycle' := groupCohomology.mem_mulCocycles₃.1 ω.2

/-- The two kinds of 3-cocycles correspond one to one. -/
theorem bijective_cocycle :
    Function.Bijective (cocycle : groupCohomology.mulCocycles₃ G kˣ → Canon.ThreeCocycle G kˣ) :=
  ⟨fun _ _ h => Subtype.ext (congrArg Canon.ThreeCocycle.toFun h), fun ω =>
    ⟨⟨ω, groupCohomology.mem_mulCocycles₃.2 ω.isThreeCocycle⟩, rfl⟩⟩

variable {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- An object of `Vec_G^ω` as a graded space of the proofs: the same homogeneous basis. -/
abbrev obj (X : TensorCat.VecG k ω) : Canon.GradedVect k G :=
  ⟨ULift.{u} X.ι, fun i => X.deg i.down⟩

/-- A morphism of `Vec_G^ω` as one of the proofs: the same matrix. -/
def map {X Y : TensorCat.VecG k ω} (f : X ⟶ Y) : obj X ⟶ obj Y :=
  homMk (fun i j => TensorCat.VecG.mat f i.down j.down) fun _ _ h => TensorCat.VecG.mat_eq_zero f h

theorem matrix_map {X Y : TensorCat.VecG k ω} (f : X ⟶ Y) (i : (obj X).Index) (j : (obj Y).Index) :
    matrix (map f) i j = TensorCat.VecG.mat f i.down j.down :=
  rfl

/-- A bijection between two bases of `Vec_G^ω`, for the bases of the proofs. -/
abbrev lift {X Y : TensorCat.VecG k ω} (e : X.ι ≃ Y.ι) : (obj X).Index ≃ (obj Y).Index :=
  Equiv.ulift.trans (e.trans Equiv.ulift.symm)

theorem map_mono {X Y : TensorCat.VecG k ω} (e : X.ι ≃ Y.ι) (he) (s : X.ι → k) :
    map (TensorCat.VecG.mono e he s) =
      monomial (lift e) (fun i => he i.down) fun i => s i.down := by
  classical
  refine hom_ext fun i j => Eq.trans ?_ (matrix_monomial _ _ _ i j).symm
  rw [matrix_map, TensorCat.VecG.mat_mono_apply]
  by_cases h : e i.down = j.down
  · exact (if_pos h).trans (if_pos (ULift.down_injective h)).symm
  · exact (if_neg h).trans (if_neg fun h' => h (congrArg ULift.down h')).symm

variable (ω) in
/-- The functor from `Vec_G^ω` to the category of the proofs that keeps bases and matrices. -/
def comparison : TensorCat.VecG k ω ⥤ Canon.VecG (cocycle ω) where
  obj := obj
  map := map
  map_id X := by
    rw [TensorCat.VecG.id_eq_mono, map_mono]
    exact (id_eq_monomial (obj X)).symm
  map_comp f g := by
    refine hom_ext fun i j => ?_
    rw [matrix_map, TensorCat.VecG.mat_comp_apply]
    exact (Equiv.ulift.sum_comp _).symm.trans
      (Matrix.mul_apply (M := matrix (map f)) (N := matrix (map g))).symm

/-- On both sides the pairs of basis vectors are a basis of the tensor product. -/
noncomputable def tensorIso (X Y : TensorCat.VecG k ω) :
    tensorObj (obj X) (obj Y) ≅ obj (X ⊗ Y) :=
  monomialIso ((Equiv.ulift.prodCongr Equiv.ulift).trans Equiv.ulift.symm) (fun _ => rfl) fun _ => 1

/-- The tensor product of two morphisms is the same on both sides. -/
theorem tensorHom_comp_tensorIso {X Y X' Y' : TensorCat.VecG k ω} (f : X ⟶ Y) (g : X' ⟶ Y') :
    tensorHom (map f) (map g) ≫ (tensorIso Y Y').hom = (tensorIso X X').hom ≫ map (f ⊗ₘ g) := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  refine (comp_monomialIso_apply _ _ _).trans (Eq.trans ?_ (monomialIso_comp_apply _ _ _).symm)
  exact (mul_one _).trans (one_mul _).symm

variable (ω) in
/-- The line `δ_g` is the same on both sides; for `g = 1` it is the unit object. -/
noncomputable def singleIso (g : G) : single g ≅ obj (TensorCat.VecG.single k ω g) :=
  monomialIso (Equiv.ofUnique PUnit.{u + 1} (ULift.{u} PUnit.{1})) (fun _ => rfl) fun _ => 1

/-- The associativity constraint of the proofs is that of `Vec_G^ω`. -/
theorem associator_comp (X Y Z : TensorCat.VecG k ω) :
    (Canon.VecG.associator (cocycle ω) (obj X) (obj Y) (obj Z)).hom ≫
        tensorHom (𝟙 (obj X)) (tensorIso Y Z).hom ≫ (tensorIso X (Y ⊗ Z)).hom =
      tensorHom (tensorIso X Y).hom (𝟙 (obj Z)) ≫ (tensorIso (X ⊗ Y) Z).hom ≫
        map (α_ X Y Z).hom := by
  simp only [TensorCat.VecG.associator_hom_eq, map_mono, tensorIso, Canon.VecG.associator,
    id_eq_monomial]
  erw [tensorHom_monomial, tensorHom_monomial, monomial_comp_monomial, monomial_comp_monomial,
    monomial_comp_monomial, monomial_comp_monomial]
  · refine monomial_congr _ _ (fun _ => rfl) fun _ => ?_
    simp only [Units.val_one, mul_one, one_mul]
    rfl
  all_goals first | exact fun _ => rfl | exact fun _ => (mul_assoc _ _ _).symm

/-- The left unit constraint of the proofs is that of `Vec_G^ω`. -/
theorem leftUnitor_comp (X : TensorCat.VecG k ω) :
    (Canon.VecG.leftUnitor (cocycle ω) (obj X)).hom =
      tensorHom (singleIso ω 1).hom (𝟙 (obj X)) ≫ (tensorIso (𝟙_ _) X).hom ≫ map (λ_ X).hom := by
  simp only [TensorCat.VecG.leftUnitor_hom_eq, map_mono, tensorIso, Canon.VecG.leftUnitor,
    id_eq_monomial, singleIso]
  erw [tensorHom_monomial, monomial_comp_monomial, monomial_comp_monomial]
  · refine monomial_congr (fun _ => (one_mul _).symm) _ (fun _ => rfl) fun _ => ?_
    simp only [Units.val_one, mul_one, one_mul]
    rfl
  all_goals exact fun _ => rfl

/-- The right unit constraint of the proofs is that of `Vec_G^ω`. -/
theorem rightUnitor_comp (X : TensorCat.VecG k ω) :
    (Canon.VecG.rightUnitor (cocycle ω) (obj X)).hom =
      tensorHom (𝟙 (obj X)) (singleIso ω 1).hom ≫ (tensorIso X (𝟙_ _)).hom ≫ map (ρ_ X).hom := by
  simp only [TensorCat.VecG.rightUnitor_hom_eq, map_mono, tensorIso, Canon.VecG.rightUnitor,
    id_eq_monomial, singleIso]
  erw [tensorHom_monomial, monomial_comp_monomial, monomial_comp_monomial]
  · refine monomial_congr (fun _ => (mul_one _).symm) _ (fun _ => rfl) fun _ => ?_
    simp only [Units.val_one, mul_one, one_mul]
    rfl
  all_goals exact fun _ => rfl

/-- The isomorphism `δ_g ⊗ δ_h ≅ δ_{gh}` of the proofs matches the only basis vectors of the two
sides in `Vec_G^ω`. -/
theorem tensorδIso_comp (g h : G) :
    (tensorδIso (cocycle ω) g h).hom ≫ (singleIso ω (g * h)).hom =
      tensorHom (singleIso ω g).hom (singleIso ω h).hom ≫ (tensorIso _ _).hom ≫
        map (TensorCat.VecG.monoIso (X := TensorCat.VecG.single k ω g ⊗ TensorCat.VecG.single k ω h)
          (Y := TensorCat.VecG.single k ω (g * h)) (Equiv.punitProd _) (fun _ => rfl)
          fun _ => 1).hom := by
  have h' := map_mono (X := TensorCat.VecG.single k ω g ⊗ TensorCat.VecG.single k ω h)
    (Y := TensorCat.VecG.single k ω (g * h)) (Equiv.punitProd _) (fun _ => rfl) fun _ => 1
  refine Eq.trans ?_ (congrArg (fun t => Canon.VecG.tensorHom (singleIso ω g).hom
    (singleIso ω h).hom ≫ (tensorIso _ _).hom ≫ t) h').symm
  simp only [tensorIso, tensorδIso, singleIso]
  erw [tensorHom_monomial, monomial_comp_monomial, monomial_comp_monomial, monomial_comp_monomial]
  · exact monomial_congr (fun _ => rfl) _ (fun _ => rfl) fun _ => by simp
  all_goals exact fun _ => rfl

noncomputable instance : (comparison ω).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := singleIso ω 1
      μIso := tensorIso
      μIso_hom_natural_left := fun f X' => by
        have h := tensorHom_comp_tensorIso f (𝟙 X')
        rw [tensorHom_id] at h
        exact (congrArg (fun t => tensorHom (map f) t ≫ (tensorIso _ X').hom)
          ((comparison ω).map_id X').symm).trans h
      μIso_hom_natural_right := fun X' f => by
        have h := tensorHom_comp_tensorIso (𝟙 X') f
        rw [id_tensorHom] at h
        exact (congrArg (fun t => tensorHom t (map f) ≫ (tensorIso X' _).hom)
          ((comparison ω).map_id X').symm).trans h
      associativity := fun X Y Z => (associator_comp X Y Z).symm
      left_unitality := leftUnitor_comp
      right_unitality := rightUnitor_comp }

/-- The unit object of the proofs, the line `δ_1`, is that of `Vec_G^ω`: as a monoidal functor the
comparison matches their basis vectors. -/
theorem ε_comparison : @Eq (unitObj ⟶ obj (𝟙_ (TensorCat.VecG k ω)))
    (Functor.LaxMonoidal.ε (comparison ω)) (singleIso ω 1).hom :=
  rfl

/-- The tensor product of the proofs is that of `Vec_G^ω`: as a monoidal functor the comparison
matches the pairs of basis vectors. -/
theorem μ_comparison (X Y : TensorCat.VecG k ω) :
    (Functor.LaxMonoidal.μ (comparison ω) X Y : tensorObj (obj X) (obj Y) ⟶ obj (X ⊗ Y)) =
      (tensorIso X Y).hom :=
  rfl

instance : (comparison ω).Additive where

instance : (comparison ω).Linear k where

instance : (comparison ω).IsEquivalence where
  faithful := ⟨fun {X Y _ _} h => TensorCat.VecG.hom_ext fun i j =>
    congrArg (fun t : obj X ⟶ obj Y => matrix t ⟨i⟩ ⟨j⟩) h⟩
  full := ⟨fun {X Y} (f : obj X ⟶ obj Y) =>
    ⟨TensorCat.VecG.ofMat (.of fun i j => matrix f ⟨i⟩ ⟨j⟩) fun _ _ h => matrix_eq_zero f h, rfl⟩⟩
  essSurj := ⟨fun Y : Canon.GradedVect k G =>
    let e := (Fintype.equivFin Y.Index).symm
    ⟨.of k ω (Fin _) fun i => Y.degree (e i),
      ⟨monomialIso (Equiv.ulift.trans e) (fun _ => rfl) fun _ => 1⟩⟩⟩

section Dual

/-- The dual of the proofs is the dual in `Vec_G^ω`. -/
theorem dual_eq (X : TensorCat.VecG k ω) :
    letI := (FurtherTheory.VecG.rigidCategory ω).rightDual X
    dual (cocycle ω) (obj X) = obj (Xᘁ) :=
  rfl

variable {X Y : TensorCat.VecG k ω} (e : X.ι ≃ Y.ι) (he : ∀ i, Y.deg (e i) = (X.deg i)⁻¹)

/-- Two objects `X`, `Y` of `Vec_G^ω` whose bases are matched in inverse degrees: the matching is an
isomorphism from the dual of `X` to `Y`. -/
def dualIso :
    letI := (FurtherTheory.VecG.rigidCategory ω).rightDual X
    Xᘁ ≅ Y :=
  TensorCat.VecG.monoIso (X := TensorCat.VecG.dual X) e he fun _ => 1

/-- The coevaluation of the proofs is that of `Vec_G^ω`. -/
theorem coev_comp :
    letI := (FurtherTheory.VecG.rigidCategory ω).rightDual X
    coev (lift e) (fun i => he i.down) ≫ (tensorIso X Y).hom =
      (singleIso ω 1).hom ≫ map (η_ X (Xᘁ) ≫ X ◁ (dualIso e he).hom) := by
  classical
  ext ⟨⟩ ⟨i, j⟩
  refine (comp_monomialIso_apply _ _ _).trans (Eq.trans ?_ (monomialIso_comp_apply _ _ _).symm)
  refine (mul_one _).trans (Eq.trans ?_ (one_mul _).symm)
  have h := TensorCat.VecG.whiskerLeft_mono X (X := TensorCat.VecG.dual X) e he fun _ => (1 : k)
  refine Eq.trans ?_
    (congrArg (fun t => TensorCat.VecG.mat (TensorCat.VecG.coev X ≫ t) ⟨⟩ (i, j)) h).symm
  rw [TensorCat.VecG.mat_comp_mono]
  refine Eq.trans ?_ (mul_one _).symm
  by_cases h : e i = j
  · exact (if_pos (congrArg ULift.up h)).trans (if_pos (e.eq_symm_apply.2 h)).symm
  · exact (if_neg fun h' => h (congrArg ULift.down h')).trans
      (if_neg fun h' => h (e.eq_symm_apply.1 h')).symm

/-- The evaluation of the proofs is that of `Vec_G^ω`. -/
theorem ev_comp :
    letI := (FurtherTheory.VecG.rigidCategory ω).rightDual X
    ev (cocycle ω) (lift e) (fun i => he i.down) ≫ (singleIso ω 1).hom =
      (tensorIso Y X).hom ≫ map ((dualIso e he).inv ▷ X ≫ ε_ X (Xᘁ)) := by
  classical
  ext ⟨⟨i⟩, ⟨j⟩⟩ ⟨⟩
  refine (comp_monomialIso_apply _ _ _).trans (Eq.trans ?_ (monomialIso_comp_apply _ _ _).symm)
  refine (mul_one _).trans (Eq.trans ?_ (one_mul _).symm)
  have h := TensorCat.VecG.mono_whiskerRight (X := Y) (Y := TensorCat.VecG.dual X) e.symm
    (TensorCat.VecG.Obj.DegPreserving.symm (X := TensorCat.VecG.dual X) he)
    (fun _ => (((1 : kˣ)⁻¹ : kˣ) : k)) X
  refine Eq.trans ?_
    (congrArg (fun t => TensorCat.VecG.mat (t ≫ TensorCat.VecG.ev X) (i, j) ⟨⟩) h).symm
  rw [TensorCat.VecG.mat_mono_comp]
  refine Eq.trans ?_ ((congrArg (· * _) (by simp)).trans (one_mul _)).symm
  by_cases h : e j = i
  · have h' := e.symm_apply_eq.2 h.symm
    refine (if_pos (congrArg ULift.up h)).trans (Eq.trans ?_ (if_pos h').symm)
    refine congrArg Units.val (Eq.trans ?_ (congrArg _ (congrArg X.deg h')).symm)
    exact (congrArg _ (mul_assoc _ _ _)).trans ((mul_inv _ _).trans (congrArg _ (mul_inv _ _)))
  · exact (if_neg fun h' => h (congrArg ULift.down h')).trans
      (if_neg fun h' => h (e.symm_apply_eq.1 h').symm).symm

/-- The duality pairing of the proofs is that of `Vec_G^ω`. -/
theorem exactPairing_comp :
    letI := (FurtherTheory.VecG.rigidCategory ω).rightDual X
    let p : ExactPairing (C := Canon.VecG (cocycle ω)) (obj X) (obj Y) :=
      exactPairing (cocycle ω) (lift e) fun i => he i.down
    p.coevaluation' ≫ (tensorIso X Y).hom =
        (singleIso ω 1).hom ≫ map (η_ X (Xᘁ) ≫ X ◁ (dualIso e he).hom) ∧
      p.evaluation' ≫ (singleIso ω 1).hom =
        (tensorIso Y X).hom ≫ map ((dualIso e he).inv ▷ X ≫ ε_ X (Xᘁ)) :=
  ⟨coev_comp e he, ev_comp e he⟩

end Dual

end Published3.Links.VecG
