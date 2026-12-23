/-
The internal hom of modules over a Hopf algebra and classes out of a tensor product.
-/
import Canon.Lemmas.Algebra.Homology.ExtNaturality
import Canon.RingTheory.Bialgebra.ExtAlgebra
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The internal hom of modules over a Hopf algebra

For modules `M`, `N` of a Hopf algebra `H` over a field the linear maps `M → N` form an
`H`-module, `(h • f) m = ∑ h₁ • f (S h₂ • m)`, with an evaluation `Hom(M, N) ⊗ M ⟶ N` through
which every map, and every extension class, out of `X ⊗ M` factors.

## Main definitions

* `Bialgebra.homObj k M N`: the module of linear maps.
* `Bialgebra.evalHom k M N`: the evaluation.
* `Bialgebra.extUncurry`: a class from `X` to `Hom(M, N)` gives one from `X ⊗ M` to `N`.

## Main results

* `Bialgebra.extUncurry_surjective`: every class out of `X ⊗ M` comes from one out of `X`.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits
open Coalgebra (counit comul)
open HopfAlgebra (antipode)
open scoped TensorProduct ModuleCat

namespace Bialgebra

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

/-- The linear maps `b ⊗ c ↦ (f ↦ b • f (S c • -))`. -/
def homTwist (M N : ModuleCat.{u} H) : H ⊗[k] H →ₗ[k] Module.End k (M →ₗ[k] N) :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun b c => LinearMap.llcomp k M N N (moduleRep N b) ∘ₗ
      LinearMap.lcomp k N (moduleRep M (antipode k c)))
    (fun b b' c => by ext f m; simp)
    (fun r b c => by ext f m; simp)
    (fun b c c' => by ext f m; simp)
    (fun r b c => by ext f m; simp))

/-- The value of `homTwist`. -/
theorem homTwist_tmul_apply (M N : ModuleCat.{u} H) (b c : H) (f : M →ₗ[k] N) (m : M) :
    homTwist M N (b ⊗ₜ c) f m = b • f (antipode k c • m) :=
  rfl

/-- `homTwist` is multiplicative. -/
theorem homTwist_mul (M N : ModuleCat.{u} H) (s t : H ⊗[k] H) :
    homTwist M N (s * t) = homTwist M N s * homTwist M N t := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp [add_mul, hs, hs']
  | tmul b c =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp [mul_add, ht, ht']
    | tmul b' c' =>
      refine LinearMap.ext fun f => LinearMap.ext fun m => ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, Module.End.mul_apply, homTwist_tmul_apply,
        homTwist_tmul_apply, homTwist_tmul_apply, HopfAlgebra.antipode_mul_antidistrib, mul_smul,
        mul_smul]

variable (k) in
/-- The action of `H` on the linear maps between two modules. -/
def homRep (M N : ModuleCat.{u} H) : H →ₐ[k] Module.End k (M →ₗ[k] N) :=
  AlgHom.ofLinearMap (homTwist M N ∘ₗ comul)
    (by
      refine LinearMap.ext fun f => LinearMap.ext fun m => ?_
      rw [LinearMap.comp_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
        homTwist_tmul_apply, HopfAlgebra.antipode_one, one_smul, one_smul, Module.End.one_apply])
    (fun a b => by
      rw [LinearMap.comp_apply, Bialgebra.comul_mul, homTwist_mul]
      rfl)

variable (k) in
/-- The carrier of the internal hom. -/
def HomCarrier (M N : ModuleCat.{u} H) : Type u :=
  M →ₗ[k] N

instance (M N : ModuleCat.{u} H) : AddCommGroup (HomCarrier k M N) :=
  inferInstanceAs (AddCommGroup (M →ₗ[k] N))

/-- `H` acts on linear maps by `(h • f) m = ∑ h₁ • f (S h₂ • m)`. -/
instance (M N : ModuleCat.{u} H) : Module H (HomCarrier k M N) :=
  Module.compHom (M →ₗ[k] N) (homRep k M N).toRingHom

variable (k) in
/-- The module of linear maps `M → N`. -/
def homObj (M N : ModuleCat.{u} H) : ModuleCat.{u} H :=
  ModuleCat.of H (HomCarrier k M N)

/-- An element of the internal hom as a linear map. -/
def homObjEquiv (M N : ModuleCat.{u} H) : homObj k M N ≃ₗ[k] (M →ₗ[k] N) where
  toFun f := f
  invFun f := f
  map_add' _ _ := rfl
  map_smul' r f := by
    show homRep k M N (algebraMap k H r) (show M →ₗ[k] N from f) = r • (show M →ₗ[k] N from f)
    rw [AlgHom.commutes]
    rfl

/-- The internal hom of finite-dimensional modules is finite-dimensional. -/
instance (M N : ModuleCat.{u} H) [FiniteDimensional k M] [FiniteDimensional k N] :
    FiniteDimensional k (homObj k M N) :=
  (homObjEquiv M N).symm.finiteDimensional

/-- The action on the internal hom. -/
theorem homObjEquiv_smul (M N : ModuleCat.{u} H) (a : H) (f : homObj k M N) :
    homObjEquiv M N (a • f) = homTwist M N (comul a) (homObjEquiv M N f) :=
  rfl

/-- The antipode identity `∑ h₁ ⊗ S(h₂) h₃ = h ⊗ 1`. -/
theorem lTensor_antipode_mul_comul (h : H) :
    (LinearMap.mul' k H ∘ₗ (antipode k).rTensor H).lTensor H
      (_root_.TensorProduct.assoc k H H H ((comul (R := k)).rTensor H (comul h))) = h ⊗ₜ[k] 1 := by
  rw [Coalgebra.coassoc_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    LinearMap.comp_assoc, HopfAlgebra.mul_antipode_rTensor_comul, LinearMap.lTensor_comp,
    LinearMap.comp_apply, Coalgebra.lTensor_counit_comul]
  simp

/-- The antipode identity `∑ h₁ ⊗ h₂ S(h₃) = h ⊗ 1`. -/
theorem lTensor_mul_antipode_comul (h : H) :
    (LinearMap.mul' k H ∘ₗ (antipode k).lTensor H).lTensor H
      (_root_.TensorProduct.assoc k H H H ((comul (R := k)).rTensor H (comul h))) = h ⊗ₜ[k] 1 := by
  rw [Coalgebra.coassoc_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    LinearMap.comp_assoc, HopfAlgebra.mul_antipode_lTensor_comul, LinearMap.lTensor_comp,
    LinearMap.comp_apply, Coalgebra.lTensor_counit_comul]
  simp

/-- The underlying linear map of the evaluation. -/
abbrev evalLinear (M N : ModuleCat.{u} H) : homObj k M N ⊗[k] M →ₗ[k] N :=
  TensorProduct.lift (homObjEquiv (k := k) M N).toLinearMap

/-- The evaluation commutes with the action, by the antipode law. -/
theorem evalLinear_tensorRep (M N : ModuleCat.{u} H) (a : H) :
    evalLinear (k := k) M N ∘ₗ Hopf.tensorRep (moduleRep (homObj k M N)) (moduleRep M) a =
      moduleRep N a ∘ₗ evalLinear M N := by
  refine TensorProduct.ext' fun f m => ?_
  set g := homObjEquiv M N f with hg
  let Φ : (H ⊗[k] H) ⊗[k] H →ₗ[k] N :=
    TensorProduct.lift (LinearMap.mk₂ k (fun t d => homTwist M N t g (d • m))
      (fun t t' d => by simp) (fun r t d => by simp) (fun t d d' => by simp [add_smul])
      (fun r t d => by simp [smul_assoc]))
  let Ψ : H ⊗[k] H →ₗ[k] N :=
    TensorProduct.lift (LinearMap.mk₂ k (fun b d => b • g (d • m))
      (fun b b' d => by simp [add_smul]) (fun r b d => by simp [smul_assoc])
      (fun b d d' => by simp [add_smul]) (fun r b d => by simp [smul_assoc, smul_comm b]))
  have key : ∀ t : H ⊗[k] H, evalLinear (k := k) M N
        (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := homObj k M N) (N := M)
          (Algebra.TensorProduct.map (moduleRep (homObj k M N)) (moduleRep M) t) (f ⊗ₜ m)) =
      Φ ((comul (R := k)).rTensor H t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [moduleRep, Module.endTensorEndAlgHom_apply, Φ, hg, homObjEquiv_smul]
    | add t t' h h' => simp [h, h']
  have hΦ : ∀ s, Φ s = Ψ ((LinearMap.mul' k H ∘ₗ (antipode k).rTensor H).lTensor H
      (_root_.TensorProduct.assoc k H H H s)) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s s' h h' => simp [h, h']
    | tmul t d =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' h h' => simp [TensorProduct.add_tmul, h, h']
      | tmul b c => simp [Φ, Ψ, homTwist_tmul_apply, mul_smul]
  refine (key (comul a)).trans ?_
  rw [hΦ, lTensor_antipode_mul_comul]
  simp [Ψ, evalLinear, hg]

variable (k) in
/-- The evaluation `Hom(M, N) ⊗ M ⟶ N`. -/
def evalHom (M N : ModuleCat.{u} H) : (tensorRightFunctor k M).obj (homObj k M N) ⟶ N :=
  ModuleCat.ofHom (X := TensorCarrier k (homObj k M N) M) (Y := N)
    { toFun := evalLinear (k := k) M N
      map_add' := map_add (evalLinear (k := k) M N)
      map_smul' := fun a x => LinearMap.congr_fun (evalLinear_tensorRep (k := k) M N a) x }

/-- Every map out of `X ⊗ M` factors through the evaluation. -/
theorem exists_map_comp_evalHom {X M N : ModuleCat.{u} H}
    (φ : (tensorRightFunctor k M).obj X ⟶ N) :
    ∃ f : X ⟶ homObj k M N, (tensorRightFunctor k M).map f ≫ evalHom k M N = φ := by
  let φ₀ : X ⊗[k] M →ₗ[k] N :=
    { toFun := fun x => φ.hom x
      map_add' := fun x y => map_add φ.hom x y
      map_smul' := fun r x => by
        have h : (show TensorCarrier k X M from r • x) =
            algebraMap k H r • (show TensorCarrier k X M from x) := by
          show r • x = Hopf.tensorRep (moduleRep X) (moduleRep M) (algebraMap k H r) x
          rw [tensorRep_algebraMap]
          rfl
        refine (congrArg φ.hom h).trans ((φ.hom.map_smul _ _).trans ?_)
        rw [algebraMap_smul]
        rfl }
  have hφ₀ : ∀ (a : H) (z : X ⊗[k] M),
      φ₀ (Hopf.tensorRep (moduleRep X) (moduleRep M) a z) = a • φ₀ z := fun a z =>
    φ.hom.map_smul a z
  let F : X →ₗ[k] homObj k M N :=
    (homObjEquiv M N).symm.toLinearMap ∘ₗ TensorProduct.curry φ₀
  have hF : ∀ (a : H) (x : X), F (a • x) = a • F x := by
    intro a x
    refine (homObjEquiv M N).injective (LinearMap.ext fun m => ?_)
    show φ₀ ((a • x) ⊗ₜ m) = homObjEquiv M N (a • F x) m
    rw [homObjEquiv_smul]
    let Φ : (H ⊗[k] H) ⊗[k] H →ₗ[k] X ⊗[k] M :=
      TensorProduct.lift (LinearMap.mk₂ k
        (fun t d => Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := X) (N := M)
          (Algebra.TensorProduct.map (moduleRep X) (moduleRep M) t)
          (x ⊗ₜ (antipode k d • m)))
        (fun t t' d => by simp) (fun r t d => by simp)
        (fun t d d' => by simp [add_smul, TensorProduct.tmul_add])
        (fun r t d => by simp [smul_assoc]))
    let Ψ : H ⊗[k] H →ₗ[k] X ⊗[k] M :=
      TensorProduct.lift (LinearMap.mk₂ k (fun b d => (b • x) ⊗ₜ[k] (d • m))
        (fun b b' d => by simp [add_smul, TensorProduct.add_tmul])
        (fun r b d => by simp [smul_assoc, TensorProduct.smul_tmul'])
        (fun b d d' => by simp [add_smul, TensorProduct.tmul_add])
        (fun r b d => by simp [smul_assoc]))
    have key : ∀ t : H ⊗[k] H, homTwist M N t (homObjEquiv M N (F x)) m =
        φ₀ (Φ ((comul (R := k)).rTensor H t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul b c =>
        rw [homTwist_tmul_apply]
        exact (hφ₀ b (x ⊗ₜ (antipode k c • m))).symm
      | add t t' h h' => simp [h, h']
    have hΦ : ∀ s, Φ s = Ψ ((LinearMap.mul' k H ∘ₗ (antipode k).lTensor H).lTensor H
        (_root_.TensorProduct.assoc k H H H s)) := by
      intro s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add s s' h h' => simp [h, h']
      | tmul t d =>
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add t t' h h' => simp [TensorProduct.add_tmul, h, h']
        | tmul b c =>
          simp [Φ, Ψ, moduleRep, Module.endTensorEndAlgHom_apply]
          exact congrArg ((b • x) ⊗ₜ[k] ·) (mul_smul c _ m).symm
    rw [key, hΦ, lTensor_mul_antipode_comul]
    simp [Ψ]
    exact congrArg φ₀ (congrArg ((a • x) ⊗ₜ[k] ·) (one_smul H m).symm)
  refine ⟨ModuleCat.ofHom { toFun := F, map_add' := map_add F, map_smul' := hF },
    ModuleCat.hom_ext (LinearMap.ext fun z => ?_)⟩
  have h : evalLinear (k := k) M N ∘ₗ rTensorHom (k := k)
      (ModuleCat.ofHom { toFun := F, map_add' := map_add F, map_smul' := hF }) M = φ₀ := by
    refine TensorProduct.ext' fun x m => ?_
    simp [rTensorHom, evalLinear, F]
  exact LinearMap.congr_fun h z

/-- The tensor product of a projective module with any module is projective. -/
theorem projective_tensorRightFunctor_obj (P M : ModuleCat.{u} H) [Projective P] :
    Projective ((tensorRightFunctor k M).obj P) where
  factors {E Y} φ p _ := by
    obtain ⟨f, hf⟩ := exists_map_comp_evalHom φ
    let q : homObj k M E →ₗ[H] homObj k M Y :=
      { toFun := fun g => (homObjEquiv M Y).symm
          ((p.hom.restrictScalars k) ∘ₗ homObjEquiv (k := k) M E g)
        map_add' := fun g g' => by simp [LinearMap.comp_add]
        map_smul' := fun a g => by
          refine (homObjEquiv M Y).injective (LinearMap.ext fun m => ?_)
          have key : ∀ t : H ⊗[k] H, p.hom (homTwist M E t (homObjEquiv M E g) m) =
              homTwist M Y t ((p.hom.restrictScalars k) ∘ₗ homObjEquiv (k := k) M E g) m := by
            intro t
            induction t using TensorProduct.induction_on with
            | zero => simp
            | tmul b c => simp [homTwist_tmul_apply]
            | add t t' h h' => simp [h, h']
          simpa [homObjEquiv_smul] using key (comul a) }
    let Q : homObj k M E ⟶ homObj k M Y := ModuleCat.ofHom q
    have : Epi Q := by
      rw [ModuleCat.epi_iff_surjective]
      intro g
      obtain ⟨s, hs⟩ := (p.hom.restrictScalars k).exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective p).1 inferInstance))
      refine ⟨(homObjEquiv M E).symm (s ∘ₗ homObjEquiv (k := k) M Y g),
        (homObjEquiv M Y).injective (LinearMap.ext fun m => ?_)⟩
      exact LinearMap.congr_fun hs (homObjEquiv M Y g m)
    refine ⟨(tensorRightFunctor k M).map (Projective.factorThru f Q) ≫
      evalHom k M E, ?_⟩
    have hnat : evalHom k M E ≫ p =
        (tensorRightFunctor k M).map Q ≫ evalHom k M Y := by
      refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
      have h : (p.hom.restrictScalars k) ∘ₗ evalLinear (k := k) M E =
          evalLinear M Y ∘ₗ rTensorHom Q M := by
        refine TensorProduct.ext' fun g m => ?_
        simp [rTensorHom, evalLinear]
        rfl
      exact LinearMap.congr_fun h z
    rw [Category.assoc, hnat, ← Category.assoc, ← Functor.map_comp, Projective.factorThru_comp,
      hf]

/-- A class from `X` to `Hom(M, N)` gives one from `X ⊗ M` to `N`. -/
def extUncurry {X M N : ModuleCat.{u} H} {n : ℕ} (y : Ext X (homObj k M N) n) :
    Ext ((tensorRightFunctor k M).obj X) N n :=
  (y.mapExactFunctor (tensorRightFunctor k M)).comp (Ext.mk₀ (evalHom k M N)) (add_zero n)

/-- **Every class out of `X ⊗ M` comes from one out of `X` with values in `Hom(M, N)`.** -/
theorem extUncurry_surjective {X M N : ModuleCat.{u} H} {n : ℕ} :
    Function.Surjective (extUncurry (k := k) (X := X) (M := M) (N := N) (n := n)) := by
  induction n generalizing X with
  | zero =>
    intro z
    obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
    obtain ⟨f, rfl⟩ := exists_map_comp_evalHom φ
    exact ⟨Ext.mk₀ f, by rw [extUncurry, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]⟩
  | succ n ih =>
    intro z
    let g := Projective.π X
    have hT : (ShortComplex.mk (kernel.ι g) g (kernel.condition g)).ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel g)
        mono_f := inferInstance
        epi_g := inferInstance }
    have := projective_tensorRightFunctor_obj (k := k) (Projective.over X) M
    obtain ⟨z', hz'⟩ := Ext.contravariant_sequence_exact₃
      (hT.map_of_exact (tensorRightFunctor k M)) N z
      (((Ext.mk₀ ((tensorRightFunctor k M).map g)).comp z
        (zero_add (n + 1))).eq_zero_of_projective) (add_comm 1 n)
    obtain ⟨y, rfl⟩ := ih z'
    refine ⟨hT.extClass.comp y (add_comm 1 n), ?_⟩
    rw [← hz', extUncurry, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
    exact Ext.comp_assoc_of_third_deg_zero _ _ _ _

end Bialgebra
