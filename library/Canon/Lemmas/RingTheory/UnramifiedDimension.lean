import Canon.Lemmas.FloerLinks.Webster.StandardDimension
import Mathlib.RingTheory.Flat.IsBaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.RingTheory.Unramified.Finite

/-!
# Projective dimension and étale base change

Let `Λ` be an algebra, not necessarily commutative, over a commutative ring `A`, and `A'` a flat
`A`-algebra. Base change takes a `Λ`-module to an `A' ⊗ Λ`-module of no larger projective
dimension. When `A'` is moreover formally unramified and essentially of finite type, every
`A' ⊗ Λ`-module is a retract of the base change of its restriction to `Λ`, so its projective
dimension is at most that of the restriction.

## Main results

* `Algebra.hasProjectiveDimensionLT_of_isBaseChange`
* `Algebra.hasProjectiveDimensionLT_of_formallyUnramified`
-/

universe u

open CategoryTheory TensorProduct

namespace Algebra

variable {A A' Λ : Type u} [CommRing A] [CommRing A'] [Algebra A A'] [Ring Λ] [Algebra A Λ]

/-- A map that is linear over both factors of a tensor product of algebras is linear over it. -/
private theorem map_smul_of_right {P Q : Type*} [AddCommGroup P] [Module A' P]
    [Module (A' ⊗[A] Λ) P] [IsScalarTower A' (A' ⊗[A] Λ) P] [AddCommGroup Q] [Module A' Q]
    [Module (A' ⊗[A] Λ) Q] [IsScalarTower A' (A' ⊗[A] Λ) Q] (g : P →ₗ[A'] Q)
    (hg : ∀ (b : Λ) x, g ((1 ⊗ₜ b : A' ⊗[A] Λ) • x) = (1 ⊗ₜ b : A' ⊗[A] Λ) • g x)
    (c : A' ⊗[A] Λ) (x : P) : g (c • x) = c • g x := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add c d hc hd => rw [add_smul, add_smul, map_add, hc, hd]
  | tmul a b =>
    have e : (a ⊗ₜ b : A' ⊗[A] Λ) = a • (1 ⊗ₜ b : A' ⊗[A] Λ) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e, smul_assoc, smul_assoc, map_smul, hg]

section

variable {M M' : Type u} [AddCommGroup M] [Module A M] [Module Λ M] [AddCommGroup M']
  [Module A M'] [Module A' M'] [IsScalarTower A A' M'] [Module (A' ⊗[A] Λ) M']
  [IsScalarTower A' (A' ⊗[A] Λ) M'] {f : M →ₗ[A] M'}

/-- A map out of a base change is linear over the larger algebra when it is so on the module that
is changed. -/
private theorem map_smul_of_isBaseChange (hf : IsBaseChange A' f)
    (h : ∀ (b : Λ) m, f (b • m) = (1 ⊗ₜ b : A' ⊗[A] Λ) • f m) {N : Type*} [AddCommGroup N]
    [Module A' N] [Module (A' ⊗[A] Λ) N] [IsScalarTower A' (A' ⊗[A] Λ) N] (g : M' →ₗ[A'] N)
    (hg : ∀ (b : Λ) m, g (f (b • m)) = (1 ⊗ₜ b : A' ⊗[A] Λ) • g (f m)) (c : A' ⊗[A] Λ) (x : M') :
    g (c • x) = c • g x := by
  refine map_smul_of_right g (fun b x => ?_) c x
  induction x using hf.inductionOn with
  | zero => simp
  | tmul m => rw [← h, hg]
  | smul s y hy => rw [smul_comm, map_smul, hy, map_smul, smul_comm]
  | add y z hy hz => rw [smul_add, map_add, map_add, smul_add, hy, hz]

omit [Module A' M'] [IsScalarTower A A' M'] [IsScalarTower A' (A' ⊗[A] Λ) M'] in
/-- The free covers of a module and of its base change. -/
private theorem exists_cover (h : ∀ (b : Λ) m, f (b • m) = (1 ⊗ₜ b : A' ⊗[A] Λ) • f m) :
    ∃ g : (M →₀ Λ) →ₗ[A] (M →₀ A' ⊗[A] Λ), IsBaseChange A' g ∧
      (∀ (b : Λ) x, g (b • x) = (1 ⊗ₜ b : A' ⊗[A] Λ) • g x) ∧
      ∀ x, f (Finsupp.linearCombination Λ _root_.id x) =
        Finsupp.linearCombination (A' ⊗[A] Λ) f (g x) := by
  refine ⟨Finsupp.mapRange.linearMap (TensorProduct.mk A A' Λ 1),
    (TensorProduct.isBaseChange A Λ A').finsuppPow M, fun b x => by ext m; simp, fun x => ?_⟩
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m b => simp [h]

variable [Module.Flat A A'] [IsScalarTower A Λ M]

/-- Base change takes the kernel of a map to the kernel of the changed map. -/
private theorem exists_isBaseChange_ker {F F' : Type u} [AddCommGroup F] [Module A F] [Module Λ F]
    [IsScalarTower A Λ F] [AddCommGroup F'] [Module A F'] [Module A' F'] [IsScalarTower A A' F']
    [Module (A' ⊗[A] Λ) F'] [IsScalarTower A (A' ⊗[A] Λ) F'] [IsScalarTower A' (A' ⊗[A] Λ) F']
    {g : F →ₗ[A] F'} (hf : IsBaseChange A' f) (hg : IsBaseChange A' g) (p : F →ₗ[Λ] M)
    (p' : F' →ₗ[A' ⊗[A] Λ] M') (hpg : ∀ x, f (p x) = p' (g x)) :
    ∃ k : LinearMap.ker p →ₗ[A] LinearMap.ker p', IsBaseChange A' k ∧ ∀ x, (k x : F') = g x := by
  let k : LinearMap.ker p →ₗ[A] LinearMap.ker p' :=
    { toFun := fun x => ⟨g x, by rw [LinearMap.mem_ker, ← hpg, x.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add g _ _)
      map_smul' := fun a x => Subtype.ext (map_smul g a _) }
  exact ⟨k, IsBaseChange.of_left_exact A' k g f (f := (LinearMap.ker p).subtype.restrictScalars A)
    (g := p.restrictScalars A) (f' := (LinearMap.ker p').subtype.restrictScalars A')
    (g' := p'.restrictScalars A') rfl (LinearMap.ext hpg) hg hf (LinearMap.exact_subtype_ker_map p)
    (LinearMap.ker p).subtype_injective (LinearMap.exact_subtype_ker_map p')
    (LinearMap.ker p').subtype_injective, fun x => rfl⟩

/-- **Flat base change** does not raise projective dimensions. -/
theorem hasProjectiveDimensionLT_of_isBaseChange (hf : IsBaseChange A' f)
    (h : ∀ (b : Λ) m, f (b • m) = (1 ⊗ₜ b : A' ⊗[A] Λ) • f m)
    {n : ℕ} (hM : HasProjectiveDimensionLT (ModuleCat.of Λ M) (n + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of (A' ⊗[A] Λ) M') (n + 1) := by
  induction n generalizing M M' with
  | zero =>
    obtain ⟨g, -, hgb, hgf⟩ := exists_cover h
    obtain ⟨s, hs⟩ := Module.projective_def'.1 ((IsProjective.iff_projective (R := Λ) M).2
      (projective_iff_hasProjectiveDimensionLT_one.2 hM))
    let s' : M' →ₗ[A'] (M →₀ A' ⊗[A] Λ) := hf.lift (g ∘ₗ s.restrictScalars A)
    have hs' (m) : s' (f m) = g (s m) := hf.lift_eq _ m
    let t : M' →ₗ[A' ⊗[A] Λ] (M →₀ A' ⊗[A] Λ) :=
      { toFun := s'
        map_add' := map_add s'
        map_smul' := map_smul_of_isBaseChange hf h s' fun b m => by rw [hs', hs', map_smul, hgb] }
    refine projective_iff_hasProjectiveDimensionLT_one.1
      ((IsProjective.iff_projective (R := A' ⊗[A] Λ) M').1 (Module.Projective.of_split t
        (Finsupp.linearCombination (A' ⊗[A] Λ) f) (LinearMap.restrictScalars_injective A'
          (hf.algHom_ext _ _ fun m => ?_))))
    change Finsupp.linearCombination (A' ⊗[A] Λ) f (s' (f m)) = f m
    rw [hs', ← hgf]
    exact congr_arg f (LinearMap.congr_fun hs m)
  | succ n ih =>
    obtain ⟨g, hg, hgb, hgf⟩ := exists_cover h
    have hp' : Function.Surjective (Finsupp.linearCombination (A' ⊗[A] Λ) f) := fun x => by
      induction x using hf.inductionOn with
      | zero => exact ⟨0, map_zero _⟩
      | tmul m => exact ⟨Finsupp.single m 1, by simp⟩
      | smul s y hy =>
        obtain ⟨z, rfl⟩ := hy
        exact ⟨s • z, ((Finsupp.linearCombination (A' ⊗[A] Λ) f).restrictScalars A').map_smul s z⟩
      | add y z hy hz =>
        obtain ⟨y, rfl⟩ := hy
        obtain ⟨z, rfl⟩ := hz
        exact ⟨y + z, map_add _ _ _⟩
    obtain ⟨k, hk, hkg⟩ := exists_isBaseChange_ker hf hg _ _ hgf
    have hF : Projective (ModuleCat.of Λ (M →₀ Λ)) :=
      (IsProjective.iff_projective (R := Λ) (M →₀ Λ)).1 inferInstance
    have hF' : Projective (ModuleCat.of (A' ⊗[A] Λ) (M →₀ A' ⊗[A] Λ)) :=
      (IsProjective.iff_projective (R := A' ⊗[A] Λ) (M →₀ A' ⊗[A] Λ)).1 inferInstance
    refine ((LinearMap.shortExact_shortComplexKer hp').hasProjectiveDimensionLT_X₃_iff n hF').2
      (ih hk (fun b x => Subtype.ext ?_) (((LinearMap.shortExact_shortComplexKer
        (Finsupp.linearCombination_id_surjective Λ M)).hasProjectiveDimensionLT_X₃_iff n hF).1 hM))
    rw [hkg]
    change g (b • x.1) = (1 ⊗ₜ b : A' ⊗[A] Λ) • (k x : M →₀ A' ⊗[A] Λ)
    rw [hkg, hgb]

end

/-- The section of an unramified base change is natural. -/
private theorem sec_map [FormallyUnramified A A'] [EssFiniteType A A'] {M : Type u}
    [AddCommGroup M] [Module A M] [Module A' M] [IsScalarTower A A' M] (g : M →ₗ[A] M)
    (hg : ∀ (a : A') m, g (a • m) = a • g m) (m : M) :
    FormallyUnramified.sec A A' M (g m) = g.lTensor A' (FormallyUnramified.sec A A' M m) := by
  simp only [FormallyUnramified.sec, LinearMap.coe_mk, LinearMap.coe_toAddHom, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.flip_apply]
  induction FormallyUnramified.elem A A' using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [hg]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The base change of a module over an algebra is a module over the base change of the algebra. -/
private theorem exists_module {M : Type u} [AddCommGroup M] [Module A M] [Module Λ M]
    [IsScalarTower A Λ M] :
    ∃ _ : Module (A' ⊗[A] Λ) (A' ⊗[A] M), IsScalarTower A' (A' ⊗[A] Λ) (A' ⊗[A] M) ∧
      ∀ (b : Λ) (y : A' ⊗[A] M),
        (1 ⊗ₜ b : A' ⊗[A] Λ) • y = (Algebra.lsmul A A M b).lTensor A' y := by
  let φ : A' ⊗[A] Λ →ₐ[A] Module.End A (A' ⊗[A] M) :=
    TensorProduct.lift (Algebra.lsmul A A (A' ⊗[A] M))
      ((Module.End.lTensorAlgHom A M A').comp (Algebra.lsmul A A M)) fun a b =>
        (commute_iff_eq _ _).2 (_root_.TensorProduct.ext' fun x m => rfl)
  let i : Module (A' ⊗[A] Λ) (A' ⊗[A] M) := Module.compHom _ φ.toRingHom
  refine ⟨i, ⟨fun a c y => ?_⟩, fun b y => ?_⟩
  · change φ (a • c) y = a • φ c y
    rw [Algebra.smul_def, map_mul, TensorProduct.algebraMap_apply, TensorProduct.lift_tmul,
      map_one, mul_one]
    rfl
  · change φ (1 ⊗ₜ b) y = _
    rw [TensorProduct.lift_tmul, map_one, one_mul]
    rfl

variable [Module.Flat A A']

/-- The bound for unramified base change, with the actions of all rings in view. -/
private theorem hasProjectiveDimensionLT_of_actions [FormallyUnramified A A']
    [EssFiniteType A A'] {M : Type u} [AddCommGroup M] [Module A M] [Module A' M] [Module Λ M]
    [Module (A' ⊗[A] Λ) M] [IsScalarTower A A' M] [IsScalarTower A Λ M]
    [IsScalarTower A' (A' ⊗[A] Λ) M]
    (hM : ∀ (b : Λ) (m : M), (1 ⊗ₜ b : A' ⊗[A] Λ) • m = b • m) {n : ℕ}
    (h : HasProjectiveDimensionLT (ModuleCat.of Λ M) (n + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of (A' ⊗[A] Λ) M) (n + 1) := by
  obtain ⟨i, _, hi⟩ := exists_module (A := A) (A' := A') (Λ := Λ) (M := M)
  have hf := TensorProduct.isBaseChange A M A'
  have hb (b : Λ) (m : M) : TensorProduct.mk A A' M 1 (b • m) =
      (1 ⊗ₜ b : A' ⊗[A] Λ) • TensorProduct.mk A A' M 1 m := by
    rw [hi]
    rfl
  have hN := hasProjectiveDimensionLT_of_isBaseChange hf hb h
  let r : A' ⊗[A] M →ₗ[A'] M := TensorProduct.AlgebraTensorModule.lift
    ((Algebra.lsmul A' A' M).toLinearMap.flip.restrictScalars A).flip
  have hr (m : M) : r (TensorProduct.mk A A' M 1 m) = m := one_smul A' m
  have hs := map_smul_of_right (FormallyUnramified.sec A A' M) (Λ := Λ) fun b m => by
    rw [hi, hM]
    exact sec_map (Algebra.lsmul A A M b) (fun a m => by
      change b • a • m = a • b • m
      rw [← hM, smul_comm, hM]) m
  have hr' := map_smul_of_isBaseChange hf hb r fun b m => by rw [hr, hr, hM]
  exact FloerLinks.Webster.hasProjectiveDimensionLT_of_retract
    { toFun := FormallyUnramified.sec A A' M, map_add' := map_add _, map_smul' := hs }
    { toFun := r, map_add' := map_add r, map_smul' := hr' }
    (LinearMap.congr_fun (FormallyUnramified.comp_sec A A' M)) (n + 1) hN

/-- **Étale base change** does not raise projective dimensions, for all modules over the larger
algebra. -/
theorem hasProjectiveDimensionLT_of_formallyUnramified [FormallyUnramified A A']
    [EssFiniteType A A'] {n : ℕ} (M : ModuleCat.{u} (A' ⊗[A] Λ))
    (h : HasProjectiveDimensionLT ((ModuleCat.restrictScalars
      (TensorProduct.includeRight : Λ →ₐ[A] A' ⊗[A] Λ).toRingHom).obj M) (n + 1)) :
    HasProjectiveDimensionLT M (n + 1) := by
  let : Module A' M := Module.compHom M (algebraMap A' (A' ⊗[A] Λ))
  let : Module A M := Module.compHom M (algebraMap A (A' ⊗[A] Λ))
  let : Module Λ M := Module.compHom M
    (TensorProduct.includeRight : Λ →ₐ[A] A' ⊗[A] Λ).toRingHom
  have : IsScalarTower A' (A' ⊗[A] Λ) M := ⟨fun a b m => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  have : IsScalarTower A A' M := ⟨fun a b m => by
    change algebraMap A' (A' ⊗[A] Λ) (a • b) • m =
      algebraMap A (A' ⊗[A] Λ) a • algebraMap A' (A' ⊗[A] Λ) b • m
    rw [Algebra.smul_def, map_mul, mul_smul, ← IsScalarTower.algebraMap_apply]⟩
  have : IsScalarTower A Λ M := ⟨fun a b m => by
    change (1 ⊗ₜ (a • b) : A' ⊗[A] Λ) • m =
      algebraMap A (A' ⊗[A] Λ) a • (1 ⊗ₜ b : A' ⊗[A] Λ) • m
    rw [TensorProduct.tmul_smul, Algebra.smul_def, mul_smul]⟩
  exact hasProjectiveDimensionLT_of_actions (fun b m => rfl) h

end Algebra
