/-
Functions on the simple objects read from half-braidings.
-/
import Canon.Lemmas.Center.InductionCount
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.GlobalDimCenter
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.TensorCat.DrinfeldCenter.Embedding

/-!
# Functions on the simple objects read from half-braidings

An object `w` of the Drinfeld centre with morphisms `i : 𝟙 ⟶ w` and `p : w ⟶ 𝟙` of `C` gives a
natural endomorphism of the identity functor: put in `w` by `i`, carry it across by the
half-braiding and take it out by `p`. Its scalars on the simple objects form a function on the
classes of simple objects, and all functions arise uniquely from the simple summands of the
induction of the unit.

* `HigherFusion.halfBraidingEnd`, `HigherFusion.halfBraidingScalar`: the endomorphism and its
  scalar.
* `HigherFusion.exists_bijective_halfBraidingScalar`: every function, uniquely.
* `HigherFusion.halfBraidingScalar_fermion`: the effect of tensoring with an object whose double
  braiding with `w` is a scalar.
* `HigherFusion.halfBraidingScalar_dual`: duals of `w` and of the simple object.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal TensorCat
open CategoryTheory.Semisimple CenterInduction

noncomputable section

universe v u

namespace HigherFusion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The endomorphism of `U` given by putting in `w`, carrying it across and taking it out. -/
def halfBraidingEnd (w : DrinfeldCenter C) (i : 𝟙_ C ⟶ (DrinfeldCenter.forget C).obj w)
    (p : (DrinfeldCenter.forget C).obj w ⟶ 𝟙_ C) (U : C) : U ⟶ U :=
  (λ_ U).inv ≫ i ▷ U ≫ (DrinfeldCenter.halfBraiding w U).hom ≫ U ◁ p ≫ (ρ_ U).hom

variable {w : DrinfeldCenter C} (i : 𝟙_ C ⟶ (DrinfeldCenter.forget C).obj w)
  (p : (DrinfeldCenter.forget C).obj w ⟶ 𝟙_ C)

/-- The endomorphism is natural in the object. -/
@[reassoc]
theorem halfBraidingEnd_naturality {U U' : C} (g : U ⟶ U') :
    g ≫ halfBraidingEnd w i p U' = halfBraidingEnd w i p U ≫ g := by
  simp only [halfBraidingEnd, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    DrinfeldCenter.halfBraiding_naturality_assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality]

/-- The endomorphism is natural in `w`. -/
theorem halfBraidingEnd_map {v : DrinfeldCenter C} (t : w ⟶ v)
    (q : (DrinfeldCenter.forget C).obj v ⟶ 𝟙_ C) (U : C) :
    halfBraidingEnd v (i ≫ (DrinfeldCenter.forget C).map t) q U =
      halfBraidingEnd w i ((DrinfeldCenter.forget C).map t ≫ q) U := by
  simp only [halfBraidingEnd, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [DrinfeldCenter.halfBraiding_comm_assoc]

/-- The component on `b' ⊗ 𝟙 ⊗ b` of the morphism out of the induction of the unit given by
`i`, followed by `p`, is the endomorphism closed by the evaluation. -/
theorem adjComp_comp_eq (U U' : C) [ExactPairing U U'] :
    adjComp (show Center C from w).2 i U U' ≫ p =
      U' ◁ ((λ_ U).hom ≫ halfBraidingEnd w i p U) ≫ ε_ U U' := by
  change (U' ◁ (i ▷ U ≫ (DrinfeldCenter.halfBraiding w U).hom) ≫
      (α_ U' U ((DrinfeldCenter.forget C).obj w)).inv ≫
        ε_ U U' ▷ (DrinfeldCenter.forget C).obj w ≫
          (λ_ ((DrinfeldCenter.forget C).obj w)).hom) ≫ p = _
  simp only [halfBraidingEnd, Iso.hom_inv_id_assoc]
  calc
    _ = U' ◁ i ▷ U ≫ U' ◁ (DrinfeldCenter.halfBraiding w U).hom ≫
          (α_ U' U ((DrinfeldCenter.forget C).obj w)).inv ≫
            (ε_ U U' ▷ (DrinfeldCenter.forget C).obj w ≫ 𝟙_ C ◁ p) ≫ (λ_ _).hom := by monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

/-- A morphism bent around a pairing is recovered by the zigzag. -/
theorem bent_pairing_eq (T T' : C) [ExactPairing T T'] {V : C} (K : V ⟶ T ⊗ V) (q : T ⟶ 𝟙_ C) :
    (λ_ V).inv ≫ (η_ T T' ≫ q ▷ T' ≫ (λ_ T').hom) ▷ V ≫ T' ◁ K ≫ (α_ T' T V).inv ≫
        ε_ T T' ▷ V ≫ (λ_ V).hom = K ≫ q ▷ V ≫ (λ_ V).hom := by
  calc
    _ = 𝟙 _ ⊗≫ η_ T T' ▷ V ⊗≫ (q ▷ (T' ⊗ V) ≫ 𝟙_ C ◁ T' ◁ K) ⊗≫ ε_ T T' ▷ V ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ η_ T T' ▷ V ⊗≫ (T ⊗ T') ◁ K ⊗≫
          (q ▷ ((T' ⊗ T) ⊗ V) ≫ 𝟙_ C ◁ ε_ T T' ▷ V) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ T T' ▷ V ≫ (T ⊗ T') ◁ K) ⊗≫ T ◁ ε_ T T' ▷ V ⊗≫ q ▷ V ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ K ⊗≫ (η_ T T' ▷ T ⊗≫ T ◁ ε_ T T') ▷ V ⊗≫ q ▷ V ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = K ≫ q ▷ V ≫ (λ_ V).hom := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

section Duality

variable (w' : DrinfeldCenter C) [ExactPairing w w']

attribute [local instance] forgetPairing

/-- The half-braiding of a dual, closed by the evaluation, is the inverse half-braiding closed by
the evaluation. -/
theorem halfBraiding_dual_evaluation (U : C) :
    (DrinfeldCenter.halfBraiding w' U).hom ▷ (DrinfeldCenter.forget C).obj w ≫ (α_ _ _ _).hom ≫
        U ◁ ε_ ((DrinfeldCenter.forget C).obj w) ((DrinfeldCenter.forget C).obj w') =
      (α_ _ _ _).hom ≫ (DrinfeldCenter.forget C).obj w' ◁
          (DrinfeldCenter.halfBraiding w U).inv ≫ (α_ _ _ _).inv ≫
        ε_ ((DrinfeldCenter.forget C).obj w) ((DrinfeldCenter.forget C).obj w') ▷ U ≫
          (λ_ U).hom ≫ (ρ_ U).inv := by
  let T := (DrinfeldCenter.forget C).obj w
  let T' := (DrinfeldCenter.forget C).obj w'
  have h : ε_ T T' ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv =
      ((α_ T' T U).hom ≫ T' ◁ (DrinfeldCenter.halfBraiding w U).hom ≫ (α_ T' U T).inv ≫
        (DrinfeldCenter.halfBraiding w' U).hom ▷ T ≫ (α_ U T' T).hom) ≫ U ◁ ε_ T T' :=
    DrinfeldCenter.halfBraiding_comm (ε_ w w') U
  change _ = (α_ T' U T).hom ≫ T' ◁ (DrinfeldCenter.halfBraiding w U).inv ≫ (α_ T' T U).inv ≫
    ε_ T T' ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    whiskerLeft_inv_hom_assoc]
  rfl

/-- The endomorphism of a dual with the mates of `i` and `p` is the endomorphism given by the
inverse half-braiding. -/
theorem halfBraidingEnd_dual_eq (V : C) :
    halfBraidingEnd w'
        (η_ ((DrinfeldCenter.forget C).obj w) ((DrinfeldCenter.forget C).obj w') ≫
          p ▷ (DrinfeldCenter.forget C).obj w' ≫ (λ_ _).hom)
        ((ρ_ _).inv ≫ (DrinfeldCenter.forget C).obj w' ◁ i ≫
          ε_ ((DrinfeldCenter.forget C).obj w) ((DrinfeldCenter.forget C).obj w')) V =
      (ρ_ V).inv ≫ V ◁ i ≫ (DrinfeldCenter.halfBraiding w V).inv ≫ p ▷ V ≫ (λ_ V).hom := by
  let T := (DrinfeldCenter.forget C).obj w
  let T' := (DrinfeldCenter.forget C).obj w'
  have h := halfBraiding_dual_evaluation w' (w := w) V
  have e : (DrinfeldCenter.halfBraiding w' V).hom ≫ V ◁ ((ρ_ T').inv ≫ T' ◁ i ≫ ε_ T T') ≫
      (ρ_ V).hom =
      T' ◁ ((ρ_ V).inv ≫ V ◁ i ≫ (DrinfeldCenter.halfBraiding w V).inv) ≫
        (α_ _ _ _).inv ≫ ε_ T T' ▷ V ≫ (λ_ V).hom := by
    calc
      _ = (ρ_ (T' ⊗ V)).inv ≫ ((DrinfeldCenter.halfBraiding w' V).hom ▷ 𝟙_ C ≫ (V ⊗ T') ◁ i) ≫
            (α_ _ _ _).hom ≫ V ◁ ε_ T T' ≫ (ρ_ V).hom := by monoidal
      _ = (ρ_ (T' ⊗ V)).inv ≫ (T' ⊗ V) ◁ i ≫ ((DrinfeldCenter.halfBraiding w' V).hom ▷ T ≫
            (α_ _ _ _).hom ≫ V ◁ ε_ T T') ≫ (ρ_ V).hom := by
        rw [← whisker_exchange]
        simp only [Category.assoc]
        rfl
      _ = _ := by
        rw [h]
        monoidal
  simp only [halfBraidingEnd]
  rw [e]
  exact (bent_pairing_eq T T' ((ρ_ V).inv ≫ V ◁ i ≫ (DrinfeldCenter.halfBraiding w V).inv) p).trans
    (by simp only [Category.assoc])

/-- **Duality.** The endomorphism of a dual of `w` at a dual of `U` is the mate of that of `w`
at `U`. -/
theorem halfBraidingEnd_dual (U U' : C) [ExactPairing U U'] :
    halfBraidingEnd w'
        (η_ ((DrinfeldCenter.forget C).obj w) ((DrinfeldCenter.forget C).obj w') ≫
          p ▷ (DrinfeldCenter.forget C).obj w' ≫ (λ_ _).hom)
        ((ρ_ _).inv ≫ (DrinfeldCenter.forget C).obj w' ◁ i ≫
          ε_ ((DrinfeldCenter.forget C).obj w) ((DrinfeldCenter.forget C).obj w')) U' =
      rightMate U U' U U' (halfBraidingEnd w i p U) := by
  apply eq_rightMate_of_evaluation
  rw [halfBraidingEnd_dual_eq]
  let T := (DrinfeldCenter.forget C).obj w
  let γ := DrinfeldCenter.halfBraiding w
  have hn := DrinfeldCenter.halfBraiding_naturality w (ε_ U U')
  have hu : (γ (𝟙_ C)).hom = (ρ_ T).hom ≫ (λ_ T).inv := HalfBraiding.β_unit_hom _
  rw [DrinfeldCenter.halfBraiding_tensor, hu] at hn
  have key : U' ◁ (γ U).hom ≫ (α_ _ _ _).inv ≫ ε_ U U' ▷ T =
      (α_ _ _ _).inv ≫ (γ U').inv ▷ U ≫ (α_ _ _ _).hom ≫ T ◁ ε_ U U' ≫ (ρ_ T).hom ≫
        (λ_ T).inv := by
    rw [hn]
    simp only [γ, T, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      inv_hom_whiskerRight_assoc]
  symm
  calc
    _ = U' ◁ (λ_ U).inv ≫ U' ◁ i ▷ U ≫ U' ◁ (γ U).hom ≫ (α_ U' U T).inv ≫
          ((U' ⊗ U) ◁ p ≫ ε_ U U' ▷ 𝟙_ C) ≫ (λ_ _).hom := by
      simp only [halfBraidingEnd]; monoidal
    _ = U' ◁ (λ_ U).inv ≫ U' ◁ i ▷ U ≫ (U' ◁ (γ U).hom ≫ (α_ U' U T).inv ≫
          ε_ U U' ▷ T) ≫ 𝟙_ C ◁ p ≫ (λ_ _).hom := by
      rw [whisker_exchange]
      simp only [Category.assoc]
    _ = (((ρ_ U').inv ≫ U' ◁ i ≫ (γ U').inv) ▷ U) ≫ (α_ _ _ _).hom ≫
          (T ◁ ε_ U U' ≫ p ▷ 𝟙_ C) ≫ (ρ_ _).hom := by
      rw [key]; monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

end Duality

section Parity

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C] [BraidedCategory C]

/-- If `f` has double braiding `s` with `w`, the endomorphism at `f ⊗ U` is `s` times that at
`U`, whiskered by `f`. -/
theorem halfBraidingEnd_tensor_of_monodromy (f U : C) (s : k)
    (hs : (β_ ((DrinfeldCenter.ofBraided C).obj f) w).hom ≫
        (β_ w ((DrinfeldCenter.ofBraided C).obj f)).hom = s • 𝟙 _) :
    halfBraidingEnd w i p (f ⊗ U) = s • f ◁ halfBraidingEnd w i p U := by
  let T := (DrinfeldCenter.forget C).obj w
  let γ := DrinfeldCenter.halfBraiding w
  have h : (β_ f T).hom ≫ (γ f).hom = s • 𝟙 (f ⊗ T) := by
    have := congrArg (fun g => (DrinfeldCenter.forget C).map g) hs
    simp only [Functor.map_comp, DrinfeldCenter.forget_map_braiding_hom,
      DrinfeldCenter.forget_map_smul, CategoryTheory.Functor.map_id] at this
    exact this
  have hγ : (γ f).hom = s • (β_ f T).inv := by
    rw [← Iso.inv_hom_id_assoc (β_ f T) (γ f).hom, h, Linear.comp_smul, Category.comp_id]
  have hi : i ▷ f ≫ (β_ f T).inv = (λ_ f).hom ≫ (ρ_ f).inv ≫ f ◁ i := by
    rw [BraidedCategory.braiding_inv_naturality_left, ← Category.assoc (λ_ f).hom]
    congr 1
    exact braiding_inv_tensorUnit_right f
  have hif : i ▷ f ≫ (γ f).hom = s • ((λ_ f).hom ≫ (ρ_ f).inv ≫ f ◁ i) := by
    rw [hγ, Linear.comp_smul, hi]
  calc
    _ = (λ_ (f ⊗ U)).inv ≫ (α_ _ _ _).inv ≫ (i ▷ f ≫ (γ f).hom) ▷ U ≫ (α_ _ _ _).hom ≫
          f ◁ ((γ U).hom ≫ U ◁ p ≫ (ρ_ U).hom) := by
      simp only [halfBraidingEnd]
      rw [DrinfeldCenter.halfBraiding_tensor]
      monoidal
    _ = _ := by
      rw [hif]
      simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
      congr 1
      simp only [halfBraidingEnd]
      monoidal

end Parity

section Scalar

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- An endomorphism of a simple object is a unique scalar. -/
theorem existsUnique_eq_smul_id (b : SimpleClass C) (g : b.out ⟶ b.out) :
    ∃! z : ℂ, g = z • 𝟙 b.out := by
  obtain ⟨z, hz⟩ := exists_eq_smul_id_of_surjective_algebraMap
    (IsLocallyFinite.bijective_algebraMap_end ℂ b.out).2 g
  exact ⟨z, hz, fun z' h => smul_id_injective ℂ (SimpleClass.id_out_ne_zero b) (h.symm.trans hz)⟩

/-- The scalar of `halfBraidingEnd` at a class of simple objects. -/
def halfBraidingScalar (w : DrinfeldCenter C) (i : 𝟙_ C ⟶ (DrinfeldCenter.forget C).obj w)
    (p : (DrinfeldCenter.forget C).obj w ⟶ 𝟙_ C) (b : SimpleClass C) : ℂ :=
  (existsUnique_eq_smul_id b (halfBraidingEnd w i p b.out)).choose

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The endomorphism is that scalar. -/
theorem halfBraidingEnd_out (b : SimpleClass C) :
    halfBraidingEnd w i p b.out = halfBraidingScalar w i p b • 𝟙 b.out :=
  (existsUnique_eq_smul_id b _).choose_spec.1

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The scalar is determined by the endomorphism. -/
theorem halfBraidingScalar_eq {b : SimpleClass C} {z : ℂ}
    (h : halfBraidingEnd w i p b.out = z • 𝟙 b.out) : halfBraidingScalar w i p b = z :=
  ((existsUnique_eq_smul_id b _).choose_spec.2 z h).symm

omit [MonoidalLinear ℂ C] in
/-- The scalar is additive in `i`. -/
theorem halfBraidingScalar_add_left (i' : 𝟙_ C ⟶ (DrinfeldCenter.forget C).obj w)
    (b : SimpleClass C) :
    halfBraidingScalar w (i + i') p b =
      halfBraidingScalar w i p b + halfBraidingScalar w i' p b := by
  refine halfBraidingScalar_eq _ _ ?_
  rw [add_smul, ← halfBraidingEnd_out, ← halfBraidingEnd_out]
  simp [halfBraidingEnd]

omit [MonoidalLinear ℂ C] in
/-- The scalar is additive in `p`. -/
theorem halfBraidingScalar_add_right (p' : (DrinfeldCenter.forget C).obj w ⟶ 𝟙_ C)
    (b : SimpleClass C) :
    halfBraidingScalar w i (p + p') b =
      halfBraidingScalar w i p b + halfBraidingScalar w i p' b := by
  refine halfBraidingScalar_eq _ _ ?_
  rw [add_smul, ← halfBraidingEnd_out, ← halfBraidingEnd_out]
  simp [halfBraidingEnd]

/-- The scalar is homogeneous in `p`. -/
theorem halfBraidingScalar_smul_right (z : ℂ) (b : SimpleClass C) :
    halfBraidingScalar w i (z • p) b = z * halfBraidingScalar w i p b := by
  refine halfBraidingScalar_eq _ _ ?_
  rw [mul_smul, ← halfBraidingEnd_out]
  simp [halfBraidingEnd]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The scalar is natural in `w`. -/
theorem halfBraidingScalar_map {v : DrinfeldCenter C} (t : w ⟶ v)
    (q : (DrinfeldCenter.forget C).obj v ⟶ 𝟙_ C) (b : SimpleClass C) :
    halfBraidingScalar v (i ≫ (DrinfeldCenter.forget C).map t) q b =
      halfBraidingScalar w i ((DrinfeldCenter.forget C).map t ≫ q) b :=
  halfBraidingScalar_eq _ _ (by rw [halfBraidingEnd_map, halfBraidingEnd_out])

/-- **Parity.** When `f` has double braiding `s` with `w` and `b'` is the class of `f ⊗ b`, the
scalar at `b'` is `s` times that at `b`. -/
theorem halfBraidingScalar_fermion [BraidedCategory C] {f : C} {s : ℂ}
    (hs : (β_ ((DrinfeldCenter.ofBraided C).obj f) w).hom ≫
        (β_ w ((DrinfeldCenter.ofBraided C).obj f)).hom = s • 𝟙 _)
    {b b' : SimpleClass C} (e : f ⊗ b.out ≅ b'.out) :
    halfBraidingScalar w i p b' = s * halfBraidingScalar w i p b := by
  refine halfBraidingScalar_eq _ _ ?_
  rw [← Iso.inv_hom_id_assoc e (halfBraidingEnd w i p b'.out), halfBraidingEnd_naturality,
    halfBraidingEnd_tensor_of_monodromy i p f b.out s hs, halfBraidingEnd_out]
  simp [smul_smul]

attribute [local instance] forgetPairing in
/-- **Duality.** With the mates of `i` and `p`, a dual of `w` has at the dual class the scalar
of `w`. -/
theorem halfBraidingScalar_dual (w' : DrinfeldCenter C) [ExactPairing w w'] (b : SimpleClass C) :
    halfBraidingScalar w'
        (η_ ((DrinfeldCenter.forget C).obj w) ((DrinfeldCenter.forget C).obj w') ≫
          p ▷ (DrinfeldCenter.forget C).obj w' ≫ (λ_ _).hom)
        ((ρ_ _).inv ≫ (DrinfeldCenter.forget C).obj w' ◁ i ≫
          ε_ ((DrinfeldCenter.forget C).obj w) ((DrinfeldCenter.forget C).obj w'))
        (SimpleClass.dual ℂ b) = halfBraidingScalar w i p b := by
  obtain ⟨q⟩ := SimpleClass.nonempty_exactPairing_out_dual ℂ b
  refine halfBraidingScalar_eq _ _ ?_
  rw [halfBraidingEnd_dual i p w' b.out, halfBraidingEnd_out, rightMate_smul, rightMate_id]

/-- **Every function, uniquely.** The simple summands `w j` of the induction of the unit, with
the restrictions `i j` of the unit of the induction, represent the functions on the simple
classes by the morphisms `w j ⟶ 𝟙`, and every morphism `𝟙 ⟶ v` comes from them. -/
theorem exists_bijective_halfBraidingScalar :
    ∃ (n : ℕ) (w : Fin n → DrinfeldCenter C)
      (i : ∀ j, 𝟙_ C ⟶ (DrinfeldCenter.forget C).obj (w j)),
      (∀ j, Simple (w j)) ∧
      Function.Bijective (fun (p : ∀ j, (DrinfeldCenter.forget C).obj (w j) ⟶ 𝟙_ C)
        (b : SimpleClass C) => ∑ j, halfBraidingScalar (w j) (i j) (p j) b) ∧
      ∀ (v : DrinfeldCenter C) (i' : 𝟙_ C ⟶ (DrinfeldCenter.forget C).obj v),
        ∃ t : ∀ j, w j ⟶ v, i' = ∑ j, i j ≫ (DrinfeldCenter.forget C).map (t j) := by
  classical
  have hZ : IsFusion ℂ (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  obtain ⟨R⟩ := IsMultitensor.rigid (k := ℂ) (C := C)
  have hC : IsFusion ℂ C := inferInstance
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let F := DrinfeldCenter.forget C
  let X' : SimpleClass C → C := fun a => (a.out)ᘁ
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := ℂ) (C := C)
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  have h := isSplitSemisimple_out ℂ hC
  obtain ⟨E⟩ := (isSplitSemisimple_out ℂ hZ).decomp (inductionCenter X' (𝟙_ C) h)
  let u := inductionCenterUnit X' (𝟙_ C) h
  let φ : ∀ b : SimpleClass C, X' b ⊗ 𝟙_ C ⊗ b.out ⟶ 𝟙_ C := fun b =>
    X' b ◁ (λ_ b.out).hom ≫ ε_ b.out (X' b)
  have hφ : ∀ b, φ b ≠ 0 := fun b h0 => by
    have hε : ε_ b.out (X' b) = 0 := by
      rw [← Iso.inv_hom_id_assoc (whiskerLeftIso (X' b) (λ_ b.out)) (ε_ b.out (X' b))]
      change _ ≫ φ b = 0
      rw [h0, comp_zero]
    apply SimpleClass.id_out_ne_zero b
    have z := ExactPairing.evaluation_coevaluation b.out (X' b)
    rw [hε, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at z
    calc 𝟙 b.out = (λ_ b.out).inv ≫ ((λ_ b.out).hom ≫ (ρ_ b.out).inv) ≫ (ρ_ b.out).hom := by simp
      _ = 0 := by rw [← z, zero_comp, comp_zero]
  let J : ∀ b : SimpleClass C, X' b ⊗ 𝟙_ C ⊗ b.out ⟶
      F.obj (inductionCenter X' (𝟙_ C) h) := fun b => inj _ X' (𝟙_ C) b
  let Ψ : (∀ j, F.obj ((E.idx j).out) ⟶ 𝟙_ C) → (F.obj (inductionCenter X' (𝟙_ C) h) ⟶ 𝟙_ C) :=
    fun p => ∑ j, F.map (E.π j) ≫ p j
  have hJ : ∀ {Y : DrinfeldCenter C} (G : inductionCenter X' (𝟙_ C) h ⟶ Y)
      (q : F.obj Y ⟶ 𝟙_ C) (b : SimpleClass C),
      J b ≫ F.map G ≫ q = halfBraidingScalar Y (u ≫ F.map G) q b • φ b := by
    intro Y G q b
    have hG : F.map G = adjHom X' (𝟙_ C) (show Center C from Y).2 (u ≫ F.map G) :=
      (congrArg Center.Hom.f ((inductionHomEquiv X' h Y).left_inv G)).symm
    have hb : J b ≫ adjHom X' (𝟙_ C) (show Center C from Y).2 (u ≫ F.map G) =
        adjComp (show Center C from Y).2 (u ≫ F.map G) b.out (X' b) :=
      (congrArg (· ≫ _) (iota_family X' (𝟙_ C) h b).symm).trans (iota_adjHom X' h _ _ _ _)
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ q) ((congrArg (J b ≫ ·) hG).trans hb))).trans ?_
    refine (adjComp_comp_eq (w := Y) (u ≫ F.map G) q b.out (X' b)).trans ?_
    rw [halfBraidingEnd_out, Linear.comp_smul, Category.comp_id,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
  have hΨ : ∀ p b, J b ≫ Ψ p =
      (∑ j, halfBraidingScalar _ (u ≫ F.map (E.π j)) (p j) b) • φ b := by
    intro p b
    simp only [Ψ]
    rw [Preadditive.comp_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => hJ (E.π j) (p j) b
  have hret : ∀ p j, F.map (E.ι j) ≫ Ψ p = p j := by
    intro p j
    simp only [Ψ]
    rw [Preadditive.comp_sum, Finset.sum_eq_single j]
    · rw [← Category.assoc, ← F.map_comp, E.ι_π]; simp
    · intro l _ hl
      rw [← Category.assoc, ← F.map_comp, E.ι_π_ne j l (Ne.symm hl)]; simp [F]
    · simp
  refine ⟨E.n, fun j => (E.idx j).out, fun j => u ≫ F.map (E.π j), fun j => inferInstance,
    ⟨fun p p' hp => ?_, fun a => ?_⟩, fun v i' => ?_⟩
  · have : Ψ p = Ψ p' := map_indObj_hom_ext X' (𝟙_ C) (𝟭 C) fun b =>
      ((hΨ p b).trans (congrArg (· • φ b) (congrFun hp b))).trans (hΨ p' b).symm
    funext j
    rw [← hret p j, this, hret]
  · let P : F.obj (inductionCenter X' (𝟙_ C) h) ⟶ 𝟙_ C :=
      (∑ b, prj _ X' (𝟙_ C) b ≫ (a b • φ b) : indObj _ X' (𝟙_ C) ⟶ 𝟙_ C)
    refine ⟨fun j => F.map (E.ι j) ≫ P, funext fun b => ?_⟩
    have hP : Ψ (fun j => F.map (E.ι j) ≫ P) = P := by
      simp only [Ψ, ← Category.assoc, ← F.map_comp]
      rw [← Preadditive.sum_comp, ← F.map_sum, E.total, F.map_id]
      exact Category.id_comp _
    have hb : J b ≫ P = a b • φ b :=
      map_inj_desc X' (𝟙_ C) (𝟭 C) (fun b => a b • φ b) b
    rw [← hP, hΨ] at hb
    exact smul_left_injective ℂ (hφ b) hb
  · obtain ⟨G, hG⟩ := exists_inductionCenter_hom X' (𝟙_ C) h i'
    refine ⟨fun j => E.ι j ≫ G, ?_⟩
    simp only [F, Functor.map_comp, Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc, ← Functor.map_comp]
    rw [← Functor.map_sum, ← Preadditive.sum_comp, E.total, Category.id_comp]
    exact hG.symm

end Scalar

end HigherFusion

end
