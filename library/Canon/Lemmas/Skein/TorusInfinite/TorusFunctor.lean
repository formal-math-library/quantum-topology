import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.QuantumGroup.LusztigRep.Examples
import Canon.Lemmas.Skein.TorusInfinite.GradedRep
import Canon.Lemmas.Skein.TorusInfinite.HomogeneousBasis
import Canon.Lemmas.Skein.TorusInfinite.LiftAlong
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.StandardForms.SkeinBaseChange.ExtendScalars

/-!
# Weights modulo a subgroup, as a functor to graded spaces

Let `R → K` be a homomorphism from a commutative ring to a field, `φ` a homomorphism from the
weight lattice to a finite abelian group `Γ` and `β` a bicharacter of `Γ`. Extension of scalars,
with the classes of the weights for degrees, is a monoidal functor from the objects of `Rep_q(G)`
that are free of finite rank to the spaces of finite dimension graded by `Γ` with the braiding of
`β`. For a torus whose braiding exchanges the factors it is braided if `β` is trivial on the
classes of the weights.

## Main definitions

* `QuantumGroup.FreeLusztigRep.ClassSpace`: the graded spaces with the braiding of `β`.
* `QuantumGroup.FreeLusztigRep.classFunctor`: the functor.
* `QuantumGroup.FreeLusztigRep.classFunctorBraided`: it is braided.
* `QuantumGroup.FreeLusztigRep.line`: the object of rank one of a weight of a torus.

## Main results

* `QuantumGroup.FreeLusztigRep.classFunctor_map_smul`: the functor is semilinear.
* `QuantumGroup.FreeLusztigRep.twist_classFunctor_obj`: the twist is trivial on its values.
* `QuantumGroup.FreeLusztigRep.classFunctor_obj_line`: the line of a weight goes to the line of
  its class.
-/

open CategoryTheory MonoidalCategory TensorProduct TensorCat TensorCat.VecG
open StandardForms.SkeinBaseChange groupCohomology

noncomputable section

namespace QuantumGroup.FreeLusztigRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {R : Type} [CommRing R] {q : Rˣ}
  (K : Type) [Field K] [Algebra R K] {Γ : Type} [CommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  (φ : Multiplicative Λ →* Γ)

/-! ### Graded modules -/

variable (G q) in
/-- Extension of scalars, with the classes of the weights for degrees. -/
abbrev extendGraded : FreeLusztigRep G R q ⥤ GradedModules K Γ :=
  extendScalars G q K ⋙ toGraded φ

instance (X : FreeLusztigRep G R q) : Module.Finite K ((extendGraded G q K φ).obj X).obj :=
  ((extendScalars G q K).obj X).property.1

theorem extendGraded_proj {X : FreeLusztigRep G R q} {x : Λ} {v : X.obj.V}
    (hv : v ∈ X.obj.weight x) : (((extendGraded G q K φ).obj X).proj (weightClass φ x)).hom
      ((1 : K) ⊗ₜ[R] v : K ⊗[R] X.obj.V) = (1 : K) ⊗ₜ[R] v :=
  gradedObj_proj_self φ (Submodule.tmul_mem_baseChange_of_mem 1 hv)

theorem extendGraded_μ_tmul {X Y : FreeLusztigRep G R q} (v : X.obj.V) (w : Y.obj.V) :
    (Functor.LaxMonoidal.μ (extendGraded G q K φ) X Y).val.hom
      (((1 : K) ⊗ₜ[R] v : K ⊗[R] X.obj.V) ⊗ₜ[K] ((1 : K) ⊗ₜ[R] w : K ⊗[R] Y.obj.V)) =
        ((1 : K) ⊗ₜ[R] (v ⊗ₜ[R] w) : K ⊗[R] (X.obj.V ⊗[R] Y.obj.V)) :=
  (AlgebraTensorModule.distribBaseChange_symm_tmul R K v w 1 1).trans
    (congrArg (· ⊗ₜ[R] (v ⊗ₜ[R] w)) (mul_one 1))

/-- Linear maps out of a tensor product of extended modules agree if they do on the tensors of
weight vectors. -/
theorem extend_tensor_ext {X Y : LusztigRep G R q} {P : Type*} [AddCommGroup P] [Module K P]
    {f g : (K ⊗[R] X.V) ⊗[K] (K ⊗[R] Y.V) →ₗ[K] P}
    (h : ∀ x y, ∀ v ∈ X.weight x, ∀ w ∈ Y.weight y,
      f ((1 ⊗ₜ v) ⊗ₜ (1 ⊗ₜ w)) = g ((1 ⊗ₜ v) ⊗ₜ (1 ⊗ₜ w))) : f = g := by
  have h1 : ∀ v w, f ((1 ⊗ₜ v) ⊗ₜ (1 ⊗ₜ w)) = g ((1 ⊗ₜ v) ⊗ₜ (1 ⊗ₜ w)) := fun v w => by
    have hv : v ∈ ⨆ x, X.weight x := X.iSup_weight ▸ Submodule.mem_top
    have hw : w ∈ ⨆ y, Y.weight y := Y.iSup_weight ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | zero => simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero]
    | add v v' _ _ hv hv' => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add,
        hv, hv']
    | mem x v hv =>
      induction hw using Submodule.iSup_induction' with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add w w' _ _ hw hw' => simp only [TensorProduct.tmul_add, map_add, hw, hw']
      | mem y w hw => exact h x y v hv w hw
  refine TensorProduct.ext' fun s t => ?_
  induction s using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | add s s' hs hs' => simp only [TensorProduct.add_tmul, map_add, hs, hs']
  | tmul a v =>
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add t t' ht ht' => simp only [TensorProduct.tmul_add, map_add, ht, ht']
    | tmul b w =>
      rw [TensorProduct.tmul_eq_smul_one_tmul a, TensorProduct.tmul_eq_smul_one_tmul b,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul, map_smul,
        map_smul, h1]

variable {K} (β : Γ →* Γ →* Kˣ)

/-- The braiding of graded modules with the scalars of `β`. -/
@[reducible]
def scalarBraided : BraidedCategory (GradedModules K Γ) :=
  gradedBraided (fun a b => β a b) (fun a b c => map_mul (β a) b c) fun a b c => by
    rw [map_mul, MonoidHom.mul_apply]

/-- If the braiding exchanges the factors and `β` is trivial on the classes of the weights, the
functor to graded modules is braided. -/
@[reducible]
def extendGradedBraided (hβ : ∀ a b, β (φ a) (φ b) = 1) [BraidedCategory (FreeLusztigRep G R q)]
    (h : ∀ X Y : FreeLusztigRep G R q,
      (β_ X Y).hom.hom.1 = (TensorProduct.comm R X.obj.V Y.obj.V).toLinearMap) :
    letI := scalarBraided β
    (extendGraded G q K φ).Braided :=
  letI := scalarBraided β
  { braided := fun X Y => GroupGradedObj.hom_ext (ModuleCat.hom_ext
      (extend_tensor_ext K fun x y v hv w hw => by
        have h1 := gradedBraiding_hom_tmul (fun a b => β a b) (extendGraded_proj K φ hv)
          (extendGraded_proj K φ hw)
        rw [hβ] at h1
        refine (congrArg ((extendGraded G q K φ).map (β_ X Y).hom).val.hom
          (extendGraded_μ_tmul K φ v w)).trans (Eq.symm ?_)
        refine (congrArg (Functor.LaxMonoidal.μ (extendGraded G q K φ) Y X).val.hom
          (h1.trans (one_smul K _))).trans ((extendGraded_μ_tmul K φ w v).trans ?_)
        exact congrArg ((1 : K) ⊗ₜ[R] ·) (LinearMap.congr_fun (h X Y) (v ⊗ₜ w)).symm)) }

/-! ### Graded spaces of finite dimension -/

/-- The abelian cocycle of the bicharacter `β`. -/
def classCocycle : mulAbelianCocycles₃ Γ Kˣ :=
  mulAbelianCocycles₃.ofBicharacter (fun a b => β a b)
    (fun a b c => by rw [map_mul, MonoidHom.mul_apply]) fun a b c => map_mul (β a) b c

/-- Spaces of finite dimension graded by `Γ`, with the braiding of the bicharacter `β`. -/
abbrev ClassSpace : Type 1 :=
  VecG K (mulAbelianCocycles₃.toCocycle (classCocycle β))

/-- Graded spaces of finite dimension are braided as graded modules are. -/
@[reducible]
def gradedModulesBraided :
    letI := scalarBraided β
    (gradedModules : ClassSpace β ⥤ GradedModules K Γ).Braided :=
  letI := scalarBraided β
  letI := gradedModulesMonoidal (k := K)
    (ω := mulAbelianCocycles₃.toCocycle (classCocycle β)) fun _ _ _ => rfl
  { braided := fun X Y => gradedModulesμ_comp_map_braiding (classCocycle β) X Y }

/-- A homogeneous basis of the extended module, the standard one if the module is a line. -/
theorem exists_classObj (X : FreeLusztigRep G R q) : ∃ Y : ClassSpace β,
    Nonempty (gradedModules.obj Y ≅ (extendGraded G q K φ).obj X) ∧
      ∀ g, Nonempty (gradedModules.obj (single K _ g : ClassSpace β) ≅
        (extendGraded G q K φ).obj X) → Y = single K _ g := by
  by_cases h : ∃ g, Nonempty (gradedModules.obj (single K _ g : ClassSpace β) ≅
      (extendGraded G q K φ).obj X)
  · obtain ⟨g, ⟨e⟩⟩ := h
    refine ⟨_, ⟨e⟩, fun g' ⟨e'⟩ => ?_⟩
    rw [single_iso_iff.1 ⟨gradedModules.preimageIso (e ≪≫ e'.symm)⟩]
  · obtain ⟨Y, hY⟩ := exists_gradedModules_iso ((extendGraded G q K φ).obj X)
    exact ⟨Y, hY, fun g hg => absurd ⟨g, hg⟩ h⟩

variable (G q) in
/-- **Weights modulo a subgroup**: extension of scalars, with the classes of the weights for
degrees, in homogeneous bases. -/
def classFunctor : FreeLusztigRep G R q ⥤ ClassSpace β :=
  Functor.liftAlong gradedModules (extendGraded G q K φ)
    fun X => (exists_classObj φ β X).choose_spec.1.some

/-- The functor is monoidal. -/
instance classFunctorMonoidal : (classFunctor G q φ β).Monoidal :=
  letI := gradedModulesMonoidal (k := K)
    (ω := mulAbelianCocycles₃.toCocycle (classCocycle β)) fun _ _ _ => rfl
  Functor.liftAlongMonoidal gradedModules (extendGraded G q K φ) _

variable {β} in
/-- The functor is braided if the braiding exchanges the factors and `β` is trivial on the classes
of the weights. -/
@[reducible]
def classFunctorBraided (hβ : ∀ a b, β (φ a) (φ b) = 1) [BraidedCategory (FreeLusztigRep G R q)]
    (h : ∀ X Y : FreeLusztigRep G R q,
      (β_ X Y).hom.hom.1 = (TensorProduct.comm R X.obj.V Y.obj.V).toLinearMap) :
    (classFunctor G q φ β).Braided where
  braided :=
    letI := scalarBraided β
    letI := gradedModulesBraided β
    letI := extendGradedBraided φ β hβ h
    (Functor.liftAlongBraided gradedModules (extendGraded G q K φ) _).braided

instance : (classFunctor G q φ β).Additive where
  map_add {X Y f g} := gradedModules.map_injective (by
    have h : (extendGraded G q K φ).map (f + g) =
        (extendGraded G q K φ).map f + (extendGraded G q K φ).map g :=
      GroupGradedObj.hom_ext (ModuleCat.hom_ext (LinearMap.baseChange_add f.hom.1 g.hom.1))
    rw [gradedModules.map_add]
    simp only [classFunctor, Functor.liftAlong, Functor.map_liftMap]
    rw [h, Preadditive.add_comp, Preadditive.comp_add]
    rfl)

/-- The functor is semilinear. -/
theorem classFunctor_map_smul {X Y : FreeLusztigRep G R q} (a : R) (f : X ⟶ Y) :
    (classFunctor G q φ β).map (a • f) = algebraMap R K a • (classFunctor G q φ β).map f :=
  gradedModules.map_injective (by
    have h1 : (extendGraded G q K φ).map (a • f) =
        algebraMap R K a • (extendGraded G q K φ).map f :=
      GroupGradedObj.hom_ext (ModuleCat.hom_ext ((LinearMap.baseChange_smul a f.hom.1).trans
        (algebraMap_smul K a (f.hom.1.baseChange K)).symm))
    have h2 (c : K) {X Y : ClassSpace β} (g : X ⟶ Y) :
        gradedModules.map (c • g) = c • gradedModules.map g :=
      GroupGradedObj.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun v =>
        Matrix.vecMul_smul v c (mat g)))
    rw [h2]
    simp only [classFunctor, Functor.liftAlong, Functor.map_liftMap]
    rw [h1, Linear.smul_comp, Linear.comp_smul]
    rfl)

/-- The degrees of the values of the functor are classes of weights. -/
theorem exists_deg_classFunctor_obj (X : FreeLusztigRep G R q)
    (i : ((classFunctor G q φ β).obj X).ι) :
    ∃ x, ((classFunctor G q φ β).obj X).deg i = weightClass φ x := by
  by_contra! h
  let e : gradedModules.obj ((classFunctor G q φ β).obj X) ≅ (extendGraded G q K φ).obj X :=
    (exists_classObj φ β X).choose_spec.1.some
  have h0 : ((extendGraded G q K φ).obj X).proj (((classFunctor G q φ β).obj X).deg i) = 0 :=
    ModuleCat.hom_ext (((extendScalars G q K).obj X).obj.linearMap_ext fun x v hv =>
      (gradedObj_proj_of_mem φ hv _).trans (if_neg (h x).symm))
  have h2 := e.hom.comm (((classFunctor G q φ β).obj X).deg i)
  have h3 : e.hom.val ≫ e.inv.val = 𝟙 _ := congrArg GroupGradedObj.Hom.val e.hom_inv_id
  rw [h0, Limits.comp_zero] at h2
  have h1 : degreeProj _ (((classFunctor G q φ β).obj X).deg i) (Pi.single i (1 : K)) = 0 :=
    congrArg (fun T : (gradedModules.obj _).obj ⟶ (gradedModules.obj _).obj =>
      T.hom (Pi.single i (1 : K))) ((Category.comp_id _).symm.trans ((congrArg _ h3.symm).trans
        (((reassoc_of% h2) e.inv.val).trans Limits.zero_comp)))
  rw [degreeProj_piSingle, if_pos rfl] at h1
  exact one_ne_zero ((Pi.single_eq_same (M := fun _ => K) i 1).symm.trans (congrFun h1 i))

variable {β} in
/-- The twist is trivial on the values of the functor if `β` is trivial on the classes of the
weights. -/
theorem twist_classFunctor_obj (hβ : ∀ a b, β (φ a) (φ b) = 1) (X : FreeLusztigRep G R q) :
    (twist (classCocycle β)).hom.app ((classFunctor G q φ β).obj X) = 𝟙 _ :=
  (mono_refl_eq_id_iff _ _).2 fun i => by
    obtain ⟨x, hx⟩ := exists_deg_classFunctor_obj φ β X i
    exact congrArg Units.val ((congrArg₂ (fun a b => β a b) hx hx).trans (hβ _ _))

/-! ### The lines of a torus -/

variable [IsEmpty I]

variable (G q) in
/-- The object of rank one of a weight of a torus. -/
def line (x : Λ) : FreeLusztigRep G R q :=
  ⟨LusztigRep.ofCharacter G R q (x := x) (fun i => isEmptyElim i) R,
    inferInstanceAs (Module.Finite R R), inferInstanceAs (Module.Free R R)⟩

/-- The line of a weight goes to the line of its class. -/
theorem classFunctor_obj_line (x : Λ) :
    (classFunctor G q φ β).obj (line G q x) = single K _ (weightClass φ x) :=
  (exists_classObj φ β (line G q x)).choose_spec.2 _ ⟨gradedModulesIso _ _
    ((Module.Basis.singleton PUnit K).map (AlgebraTensorModule.rid R K K).symm) fun i => by
      have h1 : (1 : R) ∈ (line G q x).obj.weight x :=
        (singleDegree_self R R x).ge Submodule.mem_top
      have h2 : (Module.Basis.singleton PUnit K).map (AlgebraTensorModule.rid R K K).symm i =
          (1 : K) ⊗ₜ[R] (1 : R) := by
        rw [Module.Basis.map_apply, Module.Basis.singleton_apply]
        rfl
      exact (congrArg _ h2).trans ((extendGraded_proj K φ h1).trans h2.symm)⟩

end QuantumGroup.FreeLusztigRep
