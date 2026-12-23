import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RegularOrbit
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepLocalSystem.Monodromy
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The action of coordinates given by monodromy data

For monodromy data on a functor `F` with right adjoint `R`, moving one point along `γ` relative to
a fixed one makes a function `o` on the group act on the module of each `R e`. These endomorphisms
are multiplicative in `o`, commute for different elements of the group, and a product of elements
acts through the comultiplication.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace Canon.RepMonodromy

universe v w u

open AlgebraicRep

variable {k : Type u} [CommRing k] {E : Type w} [Category.{v} E] {Γ : Type u} [Group Γ]

section Move

variable {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {F : AlgebraicRep G ⥤ E} (θ : RepMonodromy Γ F)
  {R : E ⥤ AlgebraicRep G} (adj : F ⊣ R)

/-- A monodromy datum moves maps from diagonal restrictions into the values of the right
adjoint. -/
def move {I : Type u} [Finite I] (γ : I → Γ) {W : AlgebraicRep (groupFunctorPi k G I)} {e : E}
    (φ : (restrict (powerDiag G I)).obj W ⟶ R.obj e) :
    (restrict (powerDiag G I)).obj W ⟶ R.obj e :=
  adj.homEquiv _ _ ((θ.hom I γ).hom.app W ≫ (adj.homEquiv _ _).symm φ)

variable {I : Type u} [Finite I] {e : E} {W : AlgebraicRep (groupFunctorPi k G I)}

theorem move_natural (γ : I → Γ) {W' : AlgebraicRep (groupFunctorPi k G I)} (h : W' ⟶ W)
    (φ : (restrict (powerDiag G I)).obj W ⟶ R.obj e) :
    θ.move adj γ ((restrict (powerDiag G I)).map h ≫ φ) =
      (restrict (powerDiag G I)).map h ≫ θ.move adj γ φ := by
  have hn : F.map ((restrict (powerDiag G I)).map h) ≫ (θ.hom I γ).hom.app W =
      (θ.hom I γ).hom.app W' ≫ F.map ((restrict (powerDiag G I)).map h) :=
    (θ.hom I γ).hom.naturality h
  rw [move, move, adj.homEquiv_naturality_left_symm]
  erw [← reassoc_of% hn]
  rw [adj.homEquiv_naturality_left]

theorem move_comp_map (γ : I → Γ) {e' : E} (f : e ⟶ e')
    (φ : (restrict (powerDiag G I)).obj W ⟶ R.obj e) :
    θ.move adj γ (φ ≫ R.map f) = θ.move adj γ φ ≫ R.map f := by
  simp only [move, adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_right,
    Category.assoc]

theorem move_one (φ : (restrict (powerDiag G I)).obj W ⟶ R.obj e) :
    θ.move adj (1 : I → Γ) φ = φ := by
  rw [move, map_one]
  erw [Category.id_comp]
  exact (adj.homEquiv _ _).apply_symm_apply φ

theorem move_mul (γ δ : I → Γ) (φ : (restrict (powerDiag G I)).obj W ⟶ R.obj e) :
    θ.move adj (γ * δ) φ = θ.move adj δ (θ.move adj γ φ) := by
  simp only [move, Equiv.symm_apply_apply, map_mul]
  erw [Category.assoc]

/-- Moving commutes with pulling back along a map of index types. -/
theorem move_comp {J : Type u} [Finite J] (f : I → J) (δ : J → Γ)
    (φ : (restrict (powerDiag G I)).obj W ⟶ R.obj e) :
    θ.move adj (δ ∘ f) φ =
      θ.move adj δ (W := (restrict (groupFunctorPiMap G f)).obj W) φ := by
  show adj.homEquiv _ _ (_ ≫ _) = _
  rw [θ.hom_comp]
  rfl

end Move

variable {O : Type u} [CommRing O] [HopfAlgebra k O] {F : AlgebraicRep (affineGroupPoints k O) ⥤ E}
  (θ : RepMonodromy Γ F) {R : E ⥤ AlgebraicRep (affineGroupPoints k O)} (adj : F ⊣ R)

/-- The family on two indices which is neutral at the fixed one. -/
def single (γ : Γ) : Pair.{u} → Γ :=
  fun i ↦ i.elim 1 fun _ ↦ γ

theorem single_mul (γ δ : Γ) : single γ * single δ = single (γ * δ) :=
  funext fun i ↦ by cases i <;> simp [single]

theorem single_one : single (1 : Γ) = 1 :=
  funext fun i ↦ by cases i <;> simp [single]

/-- Evaluation at the neutral point, moved along `γ`. -/
def step (γ : Γ) (e : E) :
    (restrict (powerDiag (affineGroupPoints k O) Pair.{u})).obj (functions (R.obj e)) ⟶ R.obj e :=
  θ.move adj (single γ) (evalBase (R.obj e))

/-- Moving one point is composing the orbit map with the moved evaluation. -/
theorem move_single (γ : Γ) {e : E}
    {W : AlgebraicRep (groupFunctorPi k (affineGroupPoints k O) Pair.{u})}
    (φ : (restrict (powerDiag _ Pair.{u})).obj W ⟶ R.obj e) :
    θ.move adj (single γ) φ =
      (restrict (powerDiag _ Pair.{u})).map (orbit φ) ≫ θ.step adj γ e := by
  rw [step, ← move_natural, orbit_evalBase]

/-- The endomorphism by which a function acts when one point moves along `γ`. -/
def coordAction (γ : Γ) (e : E) : O →ₗ[k] Module.End k (R.obj e).module :=
  TensorProduct.curry ((θ.step adj γ e).hom : O ⊗[k] (R.obj e).module →ₗ[k] (R.obj e).module)

theorem coordAction_apply (γ : Γ) (e : E) (o : O) (v : (R.obj e).module) :
    θ.coordAction adj γ e o v = (θ.step adj γ e).hom (o ⊗ₜ[k] v) :=
  rfl

/-- Maps out of functions with values agree if they agree on products. -/
theorem functions_ext {P Q : AlgebraicRep (affineGroupPoints k O)}
    {f g : (restrict (powerDiag _ Pair.{u})).obj (functions P) ⟶ Q}
    (h : ∀ (o : O) (v : P.module), f.hom (o ⊗ₜ[k] v) = g.hom (o ⊗ₜ[k] v)) : f = g :=
  AlgebraicRep.hom_ext (TensorProduct.ext' h)

theorem evalBase_hom (P : AlgebraicRep (affineGroupPoints k O)) (o : O) (v : P.module) :
    (evalBase P).hom (o ⊗ₜ[k] v) = Coalgebra.counit (R := k) o • v :=
  evalOneLinear_tmul _ o v

theorem coordAction_map (γ : Γ) {e e' : E} (f : e ⟶ e') (o : O) (v : (R.obj e).module) :
    (R.map f).hom (θ.coordAction adj γ e o v) = θ.coordAction adj γ e' o ((R.map f).hom v) := by
  let g : functions (R.obj e) ⟶ functions (R.obj e') :=
    tensorMap (𝟙 _) ((restrict (powerEval _ _ none)).map (R.map f))
  have h : evalBase (R.obj e) ≫ R.map f =
      (restrict (powerDiag _ Pair.{u})).map g ≫ evalBase (R.obj e') :=
    functions_ext fun o v ↦ by
      show (R.map f).hom ((evalBase (R.obj e)).hom (o ⊗ₜ[k] v)) =
        (evalBase (R.obj e')).hom (o ⊗ₜ[k] (R.map f).hom v)
      rw [evalBase_hom, evalBase_hom, map_smul]
  have := congrArg (θ.move adj (single γ)) h
  rw [move_comp_map, move_natural] at this
  exact LinearMap.congr_fun (congrArg AlgebraicRep.Hom.hom this) (o ⊗ₜ[k] v)

theorem coordAction_one_point (e : E) (o : O) (v : (R.obj e).module) :
    θ.coordAction adj 1 e o v = Coalgebra.counit (R := k) o • v := by
  rw [coordAction_apply, step, single_one, move_one]
  exact evalOneLinear_tmul _ o v

/-- The index type of a fixed copy and two moving ones. -/
abbrev Triple : Type u := Option (ULift.{u} Bool)

/-- The families on three indices, neutral at the fixed one. -/
def double (γ δ : Γ) : Triple.{u} → Γ :=
  fun i ↦ i.elim 1 fun b ↦ bif b.down then δ else γ

/-- Identify the two moving copies. -/
def mergeMoving : Triple.{u} → Pair.{u} :=
  fun i ↦ i.elim none fun _ ↦ some PUnit.unit

/-- Identify the first moving copy with the fixed one. -/
def mergeFirst : Triple.{u} → Pair.{u} :=
  fun i ↦ i.elim none fun b ↦ bif b.down then some PUnit.unit else none

/-- Identify the second moving copy with the fixed one. -/
def mergeSecond : Triple.{u} → Pair.{u} :=
  fun i ↦ i.elim none fun b ↦ bif b.down then none else some PUnit.unit

theorem double_self (γ : Γ) : double γ γ = single γ ∘ mergeMoving :=
  funext fun i ↦ by cases i with
    | none => rfl
    | some b => rcases b with ⟨_ | _⟩ <;> rfl

theorem double_left (γ : Γ) : double γ 1 = single γ ∘ mergeSecond :=
  funext fun i ↦ by cases i with
    | none => rfl
    | some b => rcases b with ⟨_ | _⟩ <;> rfl

theorem double_right (δ : Γ) : double 1 δ = single δ ∘ mergeFirst :=
  funext fun i ↦ by cases i with
    | none => rfl
    | some b => rcases b with ⟨_ | _⟩ <;> rfl

theorem double_mul (γ δ γ' δ' : Γ) : double γ δ * double γ' δ' = double (γ * γ') (δ * δ') :=
  funext fun i ↦ by cases i with
    | none => exact one_mul 1
    | some b => rcases b with ⟨_ | _⟩ <;> rfl

/-- Functions of two moving points with values in a representation. -/
abbrev functions₂ (P : AlgebraicRep (affineGroupPoints k O)) :
    AlgebraicRep (groupFunctorPi k (affineGroupPoints k O) Triple.{u}) :=
  tensor (regularPi O none (some ⟨false⟩))
    (tensor (regularPi O none (some ⟨true⟩)) ((restrict (powerEval _ _ none)).obj P))

/-- Evaluation at the two neutral points. -/
def evalBase₂ (P : AlgebraicRep (affineGroupPoints k O)) :
    (restrict (powerDiag _ Triple.{u})).obj (functions₂ P) ⟶ P :=
  evalOne (𝟙 _) (tensor (regular O (𝟙 _) (𝟙 _)) P) ≫ evalOne (𝟙 _) P

/-- Maps out of functions of two points agree if they agree on products. -/
theorem functions₂_ext {P Q : AlgebraicRep (affineGroupPoints k O)}
    {f g : (restrict (powerDiag _ Triple.{u})).obj (functions₂ P) ⟶ Q}
    (h : ∀ (o o' : O) (v : P.module),
      f.hom (o ⊗ₜ[k] (o' ⊗ₜ[k] v)) = g.hom (o ⊗ₜ[k] (o' ⊗ₜ[k] v))) : f = g :=
  AlgebraicRep.hom_ext (TensorProduct.ext' fun o z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => exact (congrArg f.hom (tmul_zero _ _)).trans ((map_zero f.hom).trans
        ((congrArg g.hom (tmul_zero _ _)).trans (map_zero g.hom)).symm)
    | add z z' hz hz' => exact (congrArg f.hom (tmul_add _ _ _)).trans ((map_add f.hom _ _).trans
        ((congrArg₂ (· + ·) hz hz').trans ((map_add g.hom _ _).symm.trans
          (congrArg g.hom (tmul_add _ _ _)).symm)))
    | tmul o' v => exact h o o' v)

theorem evalBase₂_hom (P : AlgebraicRep (affineGroupPoints k O)) (o o' : O) (v : P.module) :
    (evalBase₂ P).hom (o ⊗ₜ[k] (o' ⊗ₜ[k] v)) =
      Coalgebra.counit (R := k) o • Coalgebra.counit (R := k) o' • v := by
  show evalOneLinear O P (evalOneLinear O (tensor (regular O (𝟙 _) (𝟙 _)) P)
    (o ⊗ₜ[k] (o' ⊗ₜ[k] v : O ⊗[k] P.module))) = _
  exact ((congrArg (evalOneLinear O P) (evalOneLinear_tmul _ o _)).trans
    (map_smul (evalOneLinear O P) _ _)).trans (congrArg _ (evalOneLinear_tmul P o' v))

/-- Moving both points alike is the action of the product of the functions. -/
theorem move_double_self (γ : Γ) (e : E) (o o' : O) (v : (R.obj e).module) :
    (θ.move adj (double γ γ) (evalBase₂ (R.obj e))).hom (o ⊗ₜ[k] (o' ⊗ₜ[k] v)) =
      θ.coordAction adj γ e (o * o') v := by
  let m : (restrict (groupFunctorPiMap _ mergeMoving)).obj (functions₂ (R.obj e)) ⟶
      functions (R.obj e) :=
    mulFunctions (powerEval _ _ none) ((restrict (powerEval _ _ none)).obj (R.obj e))
      (powerEval _ _ (some PUnit.unit))
  have h : evalBase₂ (R.obj e) = (restrict (powerDiag _ Pair.{u})).map m ≫ evalBase (R.obj e) :=
    functions₂_ext fun o o' v ↦ by
      show _ = (evalBase (R.obj e)).hom ((o * o') ⊗ₜ[k] v)
      rw [evalBase₂_hom, evalBase_hom, smul_smul, Bialgebra.counit_mul]
  refine (congrArg (fun φ : (restrict (powerDiag _ Triple.{u})).obj (functions₂ (R.obj e)) ⟶ _ ↦
    φ.hom (o ⊗ₜ[k] (o' ⊗ₜ[k] v))) ?_ :
    _ = ((restrict (powerDiag _ Pair.{u})).map m ≫ θ.step adj γ e).hom (o ⊗ₜ[k] (o' ⊗ₜ[k] v)))
  rw [double_self]
  exact (θ.move_comp adj mergeMoving (single γ) _).trans
    ((congrArg (θ.move adj (single γ)) h).trans (θ.move_natural adj (single γ) m _))

/-- Moving the first point after the second is the composite of their actions. -/
theorem move_double_left (γ δ : Γ) (e : E) (o o' : O) (v : (R.obj e).module) :
    (θ.move adj (double γ δ) (evalBase₂ (R.obj e))).hom (o ⊗ₜ[k] (o' ⊗ₜ[k] v)) =
      θ.coordAction adj γ e o (θ.coordAction adj δ e o' v) := by
  -- where the first point rests, and where the second is already moved
  let q : (restrict (groupFunctorPiMap _ mergeFirst)).obj (functions₂ (R.obj e)) ⟶
      functions (R.obj e) :=
    evalOne (powerEval _ _ none) (functions (R.obj e))
  let r : (restrict (groupFunctorPiMap _ mergeSecond)).obj (functions₂ (R.obj e)) ⟶
      functions (R.obj e) :=
    tensorMap (𝟙 (regularPi O none (some PUnit.unit)))
      ((restrict (powerEval _ _ none)).map (θ.step adj δ e))
  have h₁ : evalBase₂ (R.obj e) = (restrict (powerDiag _ Pair.{u})).map q ≫ evalBase (R.obj e) :=
    rfl
  let ε' : (restrict (powerDiag _ Triple.{u})).obj (functions₂ (R.obj e)) ⟶ R.obj e :=
    (restrict (powerDiag _ Pair.{u})).map q ≫ θ.step adj δ e
  have h₂ : ε' =
      (restrict (powerDiag _ Pair.{u})).map r ≫ evalBase (R.obj e) :=
    functions₂_ext fun o o' v ↦ by
      show (θ.step adj δ e).hom (evalOneLinear O (functions (R.obj e))
          (o ⊗ₜ[k] (o' ⊗ₜ[k] v : O ⊗[k] (R.obj e).module))) =
        (evalBase (R.obj e)).hom (o ⊗ₜ[k] (θ.step adj δ e).hom (o' ⊗ₜ[k] v))
      erw [evalOneLinear_tmul, evalBase_hom, map_smul]
      rfl
  have e₁ : θ.move adj (double 1 δ) (evalBase₂ (R.obj e)) =
      (restrict (powerDiag _ Pair.{u})).map q ≫ θ.step adj δ e := by
    rw [double_right]
    exact (θ.move_comp adj mergeFirst (single δ) _).trans
      ((congrArg (θ.move adj (single δ)) h₁).trans (θ.move_natural adj (single δ) q _))
  have e₂ : θ.move adj (double γ δ) (evalBase₂ (R.obj e)) =
      (restrict (powerDiag _ Pair.{u})).map r ≫ θ.step adj γ e := by
    rw [show double γ δ = double 1 δ * double γ 1 by rw [double_mul, one_mul, mul_one],
      move_mul, e₁, double_left]
    exact ((congrArg (θ.move adj (single γ ∘ mergeSecond)) h₂).trans
      (θ.move_comp adj mergeSecond (single γ) _)).trans (θ.move_natural adj (single γ) r _)
  rw [e₂]
  rfl

/-- Moving the second point after the first is the composite of their actions. -/
theorem move_double_right (γ δ : Γ) (e : E) (o o' : O) (v : (R.obj e).module) :
    (θ.move adj (double γ δ) (evalBase₂ (R.obj e))).hom (o ⊗ₜ[k] (o' ⊗ₜ[k] v)) =
      θ.coordAction adj δ e o' (θ.coordAction adj γ e o v) := by
  -- where the second point rests, and where the first is already moved
  let q : (restrict (groupFunctorPiMap _ mergeSecond)).obj (functions₂ (R.obj e)) ⟶
      functions (R.obj e) :=
    tensorMap (𝟙 (regularPi O none (some PUnit.unit)))
      (evalOne (powerEval _ _ none) ((restrict (powerEval _ _ none)).obj (R.obj e)))
  let r : (restrict (groupFunctorPiMap _ mergeFirst)).obj (functions₂ (R.obj e)) ⟶
      functions (R.obj e) :=
    (swapFunctions ((restrict (powerEval _ _ none)).obj (R.obj e)) (regularPi O none none)
        (regularPi O none (some PUnit.unit))).hom ≫
      tensorMap (𝟙 (regularPi O none (some PUnit.unit)))
        ((restrict (powerEval _ _ none)).map (θ.step adj γ e))
  have h₁ : evalBase₂ (R.obj e) = (restrict (powerDiag _ Pair.{u})).map q ≫ evalBase (R.obj e) :=
    functions₂_ext fun o o' v ↦ by
      show _ = (evalBase (R.obj e)).hom (o ⊗ₜ[k] evalOneLinear O (R.obj e) (o' ⊗ₜ[k] v))
      rw [evalBase₂_hom, evalBase_hom, evalOneLinear_tmul]
  let ε' : (restrict (powerDiag _ Triple.{u})).obj (functions₂ (R.obj e)) ⟶ R.obj e :=
    (restrict (powerDiag _ Pair.{u})).map q ≫ θ.step adj γ e
  have h₂ : ε' =
      (restrict (powerDiag _ Pair.{u})).map r ≫ evalBase (R.obj e) :=
    functions₂_ext fun o o' v ↦ by
      show (θ.step adj γ e).hom (o ⊗ₜ[k] evalOneLinear O (R.obj e) (o' ⊗ₜ[k] v)) =
        (evalBase (R.obj e)).hom (o' ⊗ₜ[k] (θ.step adj γ e).hom (o ⊗ₜ[k] v))
      rw [evalOneLinear_tmul, evalBase_hom]
      exact LinearMap.map_smul
        (θ.coordAction adj γ e o : (R.obj e).module →ₗ[k] (R.obj e).module) _ _
  have e₁ : θ.move adj (double γ 1) (evalBase₂ (R.obj e)) =
      (restrict (powerDiag _ Pair.{u})).map q ≫ θ.step adj γ e := by
    rw [double_left]
    exact (θ.move_comp adj mergeSecond (single γ) _).trans
      ((congrArg (θ.move adj (single γ)) h₁).trans (θ.move_natural adj (single γ) q _))
  have e₂ : θ.move adj (double γ δ) (evalBase₂ (R.obj e)) =
      (restrict (powerDiag _ Pair.{u})).map r ≫ θ.step adj δ e := by
    rw [show double γ δ = double γ 1 * double 1 δ by rw [double_mul, one_mul, mul_one],
      move_mul, e₁, double_right]
    exact ((congrArg (θ.move adj (single δ ∘ mergeFirst)) h₂).trans
      (θ.move_comp adj mergeFirst (single δ) _)).trans (θ.move_natural adj (single δ) r _)
  rw [e₂]
  rfl

/-- A function and a product of functions act compatibly. -/
theorem coordAction_mul (γ : Γ) (e : E) (o o' : O) :
    θ.coordAction adj γ e (o * o') = θ.coordAction adj γ e o * θ.coordAction adj γ e o' :=
  LinearMap.ext fun v ↦
    (θ.move_double_self adj γ e o o' v).symm.trans (θ.move_double_left adj γ γ e o o' v)

/-- The actions along two elements commute. -/
theorem coordAction_commute (γ δ : Γ) (e : E) (o o' : O) :
    Commute (θ.coordAction adj γ e o) (θ.coordAction adj δ e o') :=
  LinearMap.ext fun v ↦
    (θ.move_double_left adj γ δ e o o' v).symm.trans (θ.move_double_right adj γ δ e o o' v)

end Canon.RepMonodromy

end
