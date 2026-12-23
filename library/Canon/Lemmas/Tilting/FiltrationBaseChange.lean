/-
Base change of a filtration whose steps split over the base ring.
-/
import Canon.Lemmas.Tilting.BaseChange
import Canon.Lemmas.Tilting.TensorFiltration
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Base change of a filtration

Let `A → B` be a map of commutative rings and `S` an `A`-algebra.  The base change `B ⊗_A M` of an
`S`-module `M` is a module over `B ⊗_A S` (`Tilting.baseChangeAction`).  A filtration of an
`S`-module `V` with subquotients in a family `W` gives a filtration of `B ⊗_A V` with subquotients
in the family of the `B ⊗_A W i`, as soon as the steps of the filtration split over `A`, for
instance when every `W i` is projective over `A`.

## Main definitions

* `Tilting.baseChangeModule A B S M`: the module structure of `B ⊗_A S` on `B ⊗_A M`.
* `Tilting.baseChangeMap A B S f`: the base change of an `S`-linear map `f`, linear over
  `B ⊗_A S`.

## Main results

* `Tilting.HasFiltration.of_ringHom`: restriction of scalars of a filtration along a ring
  homomorphism.
* `Tilting.HasFiltration.baseChange_of_split`: base change of a filtration whose steps split
  over `A`.
* `Tilting.HasFiltration.baseChange`: base change of a filtration with subquotients that are
  projective over `A`.
-/

namespace Tilting

open TensorProduct

section RingHom

variable {S₁ S₂ : Type*} [Ring S₁] [Ring S₂] (φ : S₁ →+* S₂) {ι : Type*} {W : ι → Type*}
  [∀ i, AddCommGroup (W i)] [∀ i, Module S₁ (W i)] [∀ i, Module S₂ (W i)] {V : Type*}
  [AddCommGroup V] [Module S₁ V] [Module S₂ V]

/-- **Restriction of scalars of a filtration.**  Let `φ : S₁ → S₂` be a ring homomorphism, and
let `V` and the `W i` be modules over `S₂` on which `S₁` acts through `φ`.  A filtration of `V`
over `S₂` with subquotients in the family `W` is a filtration of `V` over `S₁` with subquotients
in the family `W`. -/
theorem HasFiltration.of_ringHom (hV : ∀ (s : S₁) (v : V), s • v = φ s • v)
    (hW : ∀ (i : ι) (s : S₁) (w : W i), s • w = φ s • w) (h : HasFiltration S₂ W V) :
    HasFiltration S₁ W V := by
  -- a submodule over `S₂` is a submodule over `S₁`
  let R : Submodule S₂ V → Submodule S₁ V := fun N =>
    { carrier := N
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun s v hv => by
        rw [hV]
        exact N.smul_mem _ hv }
  have key : HasFiltration S₁ W (R ⊤) := by
    refine h.submodule_induction (P := fun N => HasFiltration S₁ W (R N)) ?_ ?_
    · have : Subsingleton (R ⊥) :=
        ⟨fun x y => Subtype.ext (((Submodule.mem_bot S₂).1 x.2).trans
          ((Submodule.mem_bot S₂).1 y.2).symm)⟩
      exact hasFiltration_of_subsingleton W
    · intro N N' hle i g hg hex ih
      let f₁ : R N →ₗ[S₁] R N' :=
        { toFun := fun x => ⟨x.1, hle x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let g₁ : R N' →ₗ[S₁] W i :=
        { toFun := fun x => g ⟨x.1, x.2⟩
          map_add' := fun x y => map_add g ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
          map_smul' := fun s x => by
            rw [RingHom.id_apply, hW, ← map_smul]
            exact congrArg g (Subtype.ext (hV s x.1)) }
      refine HasFiltration.of_exact f₁ g₁ ?_ ?_ ?_ ih (hasFiltration_apply W i)
      · intro x y hxy
        exact Subtype.ext (congrArg (fun z : R N' => (z : V)) hxy)
      · intro w
        obtain ⟨x, rfl⟩ := hg w
        exact ⟨⟨x.1, x.2⟩, rfl⟩
      · intro y
        constructor
        · intro hy
          obtain ⟨x, hx⟩ := (hex ⟨y.1, y.2⟩).1 hy
          exact ⟨⟨x.1, x.2⟩, Subtype.ext (congrArg (fun z : N' => (z : V)) hx)⟩
        · rintro ⟨x, rfl⟩
          exact (hex ⟨x.1, hle x.2⟩).2 ⟨⟨x.1, x.2⟩, rfl⟩
  let e : R ⊤ ≃ₗ[S₁] V :=
    { toFun := fun x => x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => ⟨v, Submodule.mem_top⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact key.of_linearEquiv e

end RingHom

section BaseChange

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] (S : Type*) [Ring S] [Algebra A S]

/-- The module structure of the base change `B ⊗_A S` of an `A`-algebra `S` on the base change
`B ⊗_A M` of an `S`-module `M`: the element `b ⊗ s` sends `c ⊗ m` to `b c ⊗ s m`. -/
@[reducible] noncomputable def baseChangeModule (M : Type*) [AddCommGroup M] [Module A M]
    [Module S M] [IsScalarTower A S M] : Module (B ⊗[A] S) (B ⊗[A] M) :=
  Module.compHom _ (baseChangeAction A B S M).toRingHom

variable {M M' : Type*} [AddCommGroup M] [Module A M] [Module S M] [IsScalarTower A S M]
  [AddCommGroup M'] [Module A M'] [Module S M'] [IsScalarTower A S M']

/-- The base change of an `S`-linear map `f : M → M'`, as a map `B ⊗_A M → B ⊗_A M'` that is
linear over `B ⊗_A S`: it sends `b ⊗ m` to `b ⊗ f m`. -/
noncomputable def baseChangeMap (f : M →ₗ[S] M') :
    letI := baseChangeModule A B S M
    letI := baseChangeModule A B S M'
    B ⊗[A] M →ₗ[B ⊗[A] S] B ⊗[A] M' :=
  letI := baseChangeModule A B S M
  letI := baseChangeModule A B S M'
  { toFun := LinearMap.baseChange B (f.restrictScalars A)
    map_add' := map_add _
    map_smul' := fun u x => by
      change LinearMap.baseChange B (f.restrictScalars A) (baseChangeAction A B S M u x) =
        baseChangeAction A B S M' u (LinearMap.baseChange B (f.restrictScalars A) x)
      induction u using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
      | tmul b s =>
        induction x using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero, map_zero]
        | tmul c m =>
          rw [baseChangeAction_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
            baseChangeAction_tmul, LinearMap.restrictScalars_apply,
            LinearMap.restrictScalars_apply, map_smul]
        | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
      | add u v hu hv =>
        rw [map_add, LinearMap.add_apply, map_add, hu, hv, map_add, LinearMap.add_apply] }

theorem baseChangeMap_tmul (f : M →ₗ[S] M') (b : B) (m : M) :
    baseChangeMap A B S f (b ⊗ₜ[A] m) = b ⊗ₜ[A] f m :=
  LinearMap.baseChange_tmul (f.restrictScalars A) b m

variable {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module A (W i)]
  [∀ i, Module S (W i)] [∀ i, IsScalarTower A S (W i)] {V : Type*} [AddCommGroup V] [Module A V]
  [Module S V] [IsScalarTower A S V]

/-- **Base change of a filtration whose steps split.**  Let `V` have a filtration over `S` with
subquotients in the family `W`, and suppose that every `S`-linear surjection of a submodule of
`V` onto a member `W i` of the family has an `A`-linear section.  Then `B ⊗_A V` has a
filtration over `B ⊗_A S` with subquotients in the family of the `B ⊗_A W i`: every step
`N ≤ N'` of the filtration is split over `A`, so `B ⊗_A N → B ⊗_A N'` is injective with
cokernel `B ⊗_A W i`. -/
theorem HasFiltration.baseChange_of_split
    (hsplit : ∀ (i : ι) (N : Submodule S V) (g : N →ₗ[S] W i), Function.Surjective g →
      ∃ σ : W i →ₗ[A] N, ∀ w, g (σ w) = w)
    (h : HasFiltration S W V) :
    letI : ∀ i, Module (B ⊗[A] S) (B ⊗[A] W i) := fun i => baseChangeModule A B S (W i)
    letI : Module (B ⊗[A] S) (B ⊗[A] V) := baseChangeModule A B S V
    HasFiltration (B ⊗[A] S) (fun i => B ⊗[A] W i) (B ⊗[A] V) := by
  let _ : ∀ i, Module (B ⊗[A] S) (B ⊗[A] W i) := fun i => baseChangeModule A B S (W i)
  let _ : Module (B ⊗[A] S) (B ⊗[A] V) := baseChangeModule A B S V
  let _ : ∀ N : Submodule S V, Module (B ⊗[A] S) (B ⊗[A] N) :=
    fun N => baseChangeModule A B S N
  have key : HasFiltration (B ⊗[A] S) (fun i => B ⊗[A] W i) (B ⊗[A] (⊤ : Submodule S V)) := by
    refine h.submodule_induction
      (P := fun N => HasFiltration (B ⊗[A] S) (fun i => B ⊗[A] W i) (B ⊗[A] N)) ?_ ?_
    · have hb : ∀ x : B ⊗[A] (⊥ : Submodule S V), x = 0 := by
        intro x
        induction x using TensorProduct.induction_on with
        | zero => rfl
        | tmul b n =>
          rw [Subsingleton.elim n 0, tmul_zero]
        | add x y hx hy => rw [hx, hy, add_zero]
      have : Subsingleton (B ⊗[A] (⊥ : Submodule S V)) :=
        ⟨fun x y => (hb x).trans (hb y).symm⟩
      exact hasFiltration_of_subsingleton _
    · intro N N' hle i g hg hex ih
      obtain ⟨σ, hσ⟩ := hsplit i N' g hg
      -- the retraction of `N'` onto `N` along the section
      have hmem : ∀ x : N', ((x : V) - ((σ (g x) : N') : V)) ∈ N := by
        intro x
        obtain ⟨y, hy⟩ := (hex (x - σ (g x))).1 (by rw [map_sub, hσ, sub_self])
        have hy' := congrArg (fun z : N' => (z : V)) hy
        simp only [Submodule.coe_inclusion, Submodule.coe_sub] at hy'
        rw [← hy']
        exact y.2
      let r : N' →ₗ[A] N :=
        { toFun := fun x => ⟨(x : V) - ((σ (g x) : N') : V), hmem x⟩
          map_add' := fun x y => by
            apply Subtype.ext
            simp only [Submodule.coe_add, map_add]
            abel
          map_smul' := fun a x => by
            apply Subtype.ext
            simp only [Submodule.coe_smul_of_tower, map_smul, RingHom.id_apply, smul_sub,
              LinearMap.map_smul_of_tower] }
      have hr : ∀ x : N, r (Submodule.inclusion hle x) = x := by
        intro x
        apply Subtype.ext
        change ((Submodule.inclusion hle x : N') : V) -
          ((σ (g (Submodule.inclusion hle x)) : N') : V) = x
        rw [hex.apply_apply_eq_zero, map_zero, Submodule.coe_zero, sub_zero,
          Submodule.coe_inclusion]
      refine HasFiltration.of_exact (baseChangeMap A B S (Submodule.inclusion hle))
        (baseChangeMap A B S g) ?_ ?_ ?_ ih (hasFiltration_apply _ i)
      · have hleft : Function.LeftInverse (LinearMap.baseChange B r)
            (baseChangeMap A B S (Submodule.inclusion hle)) := by
          intro x
          induction x using TensorProduct.induction_on with
          | zero => rw [map_zero, map_zero]
          | tmul b n => rw [baseChangeMap_tmul, LinearMap.baseChange_tmul, hr]
          | add x y hx hy => rw [map_add, map_add, hx, hy]
        exact hleft.injective
      · intro z
        induction z using TensorProduct.induction_on with
        | zero => exact ⟨0, map_zero _⟩
        | tmul b w =>
          obtain ⟨x, rfl⟩ := hg w
          exact ⟨b ⊗ₜ[A] x, baseChangeMap_tmul A B S g b x⟩
        | add z z' hz hz' =>
          obtain ⟨x, rfl⟩ := hz
          obtain ⟨x', rfl⟩ := hz'
          exact ⟨x + x', map_add _ x x'⟩
      · have hexA : Function.Exact ((Submodule.inclusion hle).restrictScalars A)
            (g.restrictScalars A) := hex
        have hgA : Function.Surjective (g.restrictScalars A) := hg
        have h3 := lTensor_exact B hexA hgA
        rw [← LinearMap.baseChange_eq_ltensor, ← LinearMap.baseChange_eq_ltensor] at h3
        exact h3
  let e : (⊤ : Submodule S V) ≃ₗ[S] V := Submodule.topEquiv
  have hbij : Function.Bijective (baseChangeMap A B S e.toLinearMap) := by
    refine Function.bijective_iff_has_inverse.2 ⟨baseChangeMap A B S e.symm.toLinearMap, ?_, ?_⟩
    · intro x
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | tmul b n =>
        rw [baseChangeMap_tmul, baseChangeMap_tmul, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    · intro x
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | tmul b n =>
        rw [baseChangeMap_tmul, baseChangeMap_tmul, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
  exact key.of_linearEquiv (LinearEquiv.ofBijective (baseChangeMap A B S e.toLinearMap) hbij)

/-- **Base change of a filtration with projective subquotients.**  If `V` has a filtration over
`S` with subquotients in a family `W` of modules that are projective over `A`, then `B ⊗_A V`
has a filtration over `B ⊗_A S` with subquotients in the family of the `B ⊗_A W i`. -/
theorem HasFiltration.baseChange [∀ i, Module.Projective A (W i)] (h : HasFiltration S W V) :
    letI : ∀ i, Module (B ⊗[A] S) (B ⊗[A] W i) := fun i => baseChangeModule A B S (W i)
    letI : Module (B ⊗[A] S) (B ⊗[A] V) := baseChangeModule A B S V
    HasFiltration (B ⊗[A] S) (fun i => B ⊗[A] W i) (B ⊗[A] V) :=
  h.baseChange_of_split A B S fun i N g hg => by
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (g.restrictScalars A)
      (LinearMap.id : W i →ₗ[A] W i) hg
    exact ⟨σ, fun w => LinearMap.congr_fun hσ w⟩

end BaseChange

end Tilting
