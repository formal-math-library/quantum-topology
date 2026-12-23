import Canon.Lemmas.PrTensor.TwistedRep
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Representations of a cyclic group with the braiding of a primitive character

Let `χ` be a primitive additive character of `ZMod n` with values in a field `k` in which `n` is
invertible. On a representation of the cyclic group of order `n`, the vectors on which every `i`
acts as `χ (i * a)` form the part of degree `a`, and the representation is the direct sum of these
parts. The braiding `x ⊗ y ↦ χ (a * b) • y ⊗ x` for `x` of degree `a` and `y` of degree `b` makes
the representations a braided tensor category. For `n = 3` it is not equivalent to its braiding
reverse, so that it tells a braiding from the reversed one.

## Main definitions

* `Supplements.CyclicBraiding.proj χ ρ a`: the projection on the part of degree `a`.
* `Supplements.CyclicBraiding.braiding hχ`: the braiding of a primitive character `χ`.

## Main results

* `Supplements.CyclicBraiding.isEmpty_braided_reverseBraiding`: for `n = 3` no linear braided
  equivalence leads from the representations to the same category with the reversed braiding.
-/

open TensorProduct

universe u

noncomputable section

namespace Supplements.CyclicBraiding

section Linear

variable {k : Type*} [Field k] {n : ℕ} [NeZero n] (χ : AddChar (ZMod n) k)
variable {M N P M' N' : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [AddCommGroup P] [Module k P] [AddCommGroup M'] [Module k M'] [AddCommGroup N'] [Module k N']

/-- A vector has degree `a` if every element `i` of the cyclic group acts on it as `χ (i * a)`. -/
def HasDegree (ρ : ZMod n → M →ₗ[k] M) (a : ZMod n) (x : M) : Prop :=
  ∀ i, ρ i x = χ (i * a) • x

/-- The projection of a representation `ρ` of the cyclic group of order `n` on its part of
degree `a`. -/
def proj (ρ : ZMod n → M →ₗ[k] M) (a : ZMod n) : M →ₗ[k] M :=
  (n : k)⁻¹ • ∑ i, χ (-(i * a)) • ρ i

variable {χ}

/-- The projection on the part of degree `a`, on a vector. -/
theorem proj_apply (ρ : ZMod n → M →ₗ[k] M) (a : ZMod n) (x : M) :
    proj χ ρ a x = (n : k)⁻¹ • ∑ i, χ (-(i * a)) • ρ i x := by
  simp [proj, LinearMap.sum_apply]

/-- The projection on the part of degree `a` has values of degree `a`. -/
theorem hasDegree_proj {ρ : ZMod n → M →ₗ[k] M} (hρ : ∀ i j, ρ (i + j) = ρ i ∘ₗ ρ j) (a : ZMod n)
    (x : M) : HasDegree χ ρ a (proj χ ρ a x) := fun j ↦ by
  have h : ρ j (∑ i, χ (-(i * a)) • ρ i x) = χ (j * a) • ∑ i, χ (-(i * a)) • ρ i x := by
    rw [map_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft j) _ _ fun i ↦ ?_
    rw [map_smul, Equiv.coe_addLeft, hρ, LinearMap.comp_apply, smul_smul,
      ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [proj_apply, map_smul, h, smul_comm]

omit [NeZero n] in
/-- Tensor products of homogeneous vectors are homogeneous, and the degrees add up. -/
theorem HasDegree.tmul {ρ : ZMod n → M →ₗ[k] M} {σ : ZMod n → N →ₗ[k] N} {a b : ZMod n} {x : M}
    {y : N} (hx : HasDegree χ ρ a x) (hy : HasDegree χ σ b y) :
    HasDegree χ (fun i ↦ TensorProduct.map (ρ i) (σ i)) (a + b) (x ⊗ₜ[k] y) := fun i ↦ by
  rw [TensorProduct.map_tmul, hx, hy, TensorProduct.smul_tmul_smul, ← AddChar.map_add_eq_mul,
    mul_add]

variable (hχ : χ.IsPrimitive) [NeZero (n : k)]

include hχ

omit [NeZero (n : k)] in
/-- The sum of the values of the character at the multiples of `b`. -/
theorem sum_char (b : ZMod n) : ∑ a, χ (-(b * a)) = if b = 0 then (n : k) else 0 := by
  have h := AddChar.sum_mulShift (-b) hχ
  simp only [neg_eq_zero, ZMod.card, Nat.cast_ite, Nat.cast_zero] at h
  rw [← h]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_comm a, neg_mul]

/-- A representation is the sum of its parts. -/
theorem sum_proj {ρ : ZMod n → M →ₗ[k] M} (h₀ : ρ 0 = LinearMap.id) (x : M) :
    ∑ a, proj χ ρ a x = x := by
  simp only [proj_apply, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_char hχ, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, h₀, LinearMap.id_apply]
  rw [inv_smul_smul₀ (NeZero.ne _)]

/-- The projections of a homogeneous vector. -/
theorem HasDegree.proj_apply {ρ : ZMod n → M →ₗ[k] M} {a : ZMod n} {x : M}
    (hx : HasDegree χ ρ a x) (b : ZMod n) : proj χ ρ b x = if a = b then x else 0 := by
  have h (i : ZMod n) : χ (-(i * b)) • ρ i x = χ (-((b - a) * i)) • x := by
    rw [hx, smul_smul, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [CyclicBraiding.proj_apply, Finset.sum_congr rfl fun i _ ↦ h i, ← Finset.sum_smul,
    sum_char hχ]
  split_ifs with h₁ h₂ h₂
  · exact inv_smul_smul₀ (NeZero.ne _) x
  · exact absurd (sub_eq_zero.1 h₁).symm h₂
  · exact absurd (sub_eq_zero.2 h₂.symm) h₁
  · rw [zero_smul, smul_zero]

/-- Linear maps that agree on homogeneous vectors are equal. -/
theorem ext_hasDegree {ρ : ZMod n → M →ₗ[k] M} (h₀ : ρ 0 = LinearMap.id)
    (hρ : ∀ i j, ρ (i + j) = ρ i ∘ₗ ρ j) {f g : M →ₗ[k] P}
    (h : ∀ a x, HasDegree χ ρ a x → f x = g x) : f = g := by
  refine LinearMap.ext fun x ↦ ?_
  rw [← sum_proj hχ h₀ x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ h a _ (hasDegree_proj hρ a x)

variable (χ) in
omit hχ [NeZero (n : k)] in
/-- The flip with the scalar `χ (a * b)` on vectors of degrees `a` and `b`. -/
def flipₗ (ρ : ZMod n → M →ₗ[k] M) (σ : ZMod n → N →ₗ[k] N) : M ⊗[k] N →ₗ[k] N ⊗[k] M :=
  ∑ a, (TensorProduct.comm k M N).toLinearMap ∘ₗ TensorProduct.map (proj χ ρ a) (σ a)

variable (χ) in
omit hχ [NeZero (n : k)] in
/-- The inverse of `flipₗ χ ρ σ`. -/
def flipInvₗ (ρ : ZMod n → M →ₗ[k] M) (σ : ZMod n → N →ₗ[k] N) : N ⊗[k] M →ₗ[k] M ⊗[k] N :=
  ∑ a, TensorProduct.map (proj χ ρ a) (σ (-a)) ∘ₗ (TensorProduct.comm k N M).toLinearMap

/-- The flip on a homogeneous vector `x` of degree `a` and a vector `y`. -/
theorem HasDegree.flipₗ_tmul {ρ : ZMod n → M →ₗ[k] M} {a : ZMod n} {x : M}
    (hx : HasDegree χ ρ a x) (σ : ZMod n → N →ₗ[k] N) (y : N) :
    flipₗ χ ρ σ (x ⊗ₜ[k] y) = σ a y ⊗ₜ[k] x := by
  simp [flipₗ, LinearMap.sum_apply, hx.proj_apply hχ, TensorProduct.tmul_ite]

/-- The inverse of the flip on a vector `y` and a homogeneous vector `x` of degree `a`. -/
theorem HasDegree.flipInvₗ_tmul {ρ : ZMod n → M →ₗ[k] M} {a : ZMod n} {x : M}
    (hx : HasDegree χ ρ a x) (σ : ZMod n → N →ₗ[k] N) (y : N) :
    flipInvₗ χ ρ σ (y ⊗ₜ[k] x) = x ⊗ₜ[k] σ (-a) y := by
  simp [flipInvₗ, LinearMap.sum_apply, hx.proj_apply hχ, TensorProduct.ite_tmul]

/-- The double braiding of vectors of degrees `a` and `b` is `χ (2 * a * b)`. -/
theorem HasDegree.flipₗ_flipₗ {ρ : ZMod n → M →ₗ[k] M} {σ : ZMod n → N →ₗ[k] N} {a b : ZMod n}
    {x : M} {y : N} (hx : HasDegree χ ρ a x) (hy : HasDegree χ σ b y) :
    flipₗ χ σ ρ (flipₗ χ ρ σ (x ⊗ₜ[k] y)) = χ (2 * a * b) • x ⊗ₜ[k] y := by
  rw [hx.flipₗ_tmul hχ, hy, ← TensorProduct.smul_tmul', map_smul, hy.flipₗ_tmul hχ, hx,
    ← TensorProduct.smul_tmul', smul_smul, ← AddChar.map_add_eq_mul]
  congr 2
  ring

/-- Linear maps on a tensor product that agree on `x ⊗ y` for `x` homogeneous are equal. -/
theorem ext_tmul {ρ : ZMod n → M →ₗ[k] M} (h₀ : ρ 0 = LinearMap.id)
    (hρ : ∀ i j, ρ (i + j) = ρ i ∘ₗ ρ j) {f g : M ⊗[k] N →ₗ[k] P}
    (h : ∀ a x, HasDegree χ ρ a x → ∀ y, f (x ⊗ₜ[k] y) = g (x ⊗ₜ[k] y)) : f = g :=
  TensorProduct.ext (ext_hasDegree hχ h₀ hρ fun a x hx ↦ LinearMap.ext fun y ↦ h a x hx y)

/-- The flip is natural in maps of representations. -/
theorem flipₗ_naturality {ρ : ZMod n → M →ₗ[k] M} {ρ' : ZMod n → M' →ₗ[k] M'}
    {σ : ZMod n → N →ₗ[k] N} {σ' : ZMod n → N' →ₗ[k] N'} (h₀ : ρ 0 = LinearMap.id)
    (hρ : ∀ i j, ρ (i + j) = ρ i ∘ₗ ρ j) (f : M →ₗ[k] M') (g : N →ₗ[k] N')
    (hf : ∀ i, f ∘ₗ ρ i = ρ' i ∘ₗ f) (hg : ∀ i, g ∘ₗ σ i = σ' i ∘ₗ g) :
    flipₗ χ ρ' σ' ∘ₗ TensorProduct.map f g = TensorProduct.map g f ∘ₗ flipₗ χ ρ σ := by
  refine ext_tmul hχ h₀ hρ fun a x hx y ↦ ?_
  have hx' : HasDegree χ ρ' a (f x) := fun i ↦ by
    rw [← LinearMap.comp_apply, ← hf, LinearMap.comp_apply, hx, map_smul]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, hx'.flipₗ_tmul hχ,
    hx.flipₗ_tmul hχ, TensorProduct.map_tmul, ← LinearMap.comp_apply, ← hg, LinearMap.comp_apply]

/-- `flipInvₗ` is a left inverse of the flip. -/
theorem flipInvₗ_comp_flipₗ {ρ : ZMod n → M →ₗ[k] M} {σ : ZMod n → N →ₗ[k] N}
    (h₀ : ρ 0 = LinearMap.id) (hρ : ∀ i j, ρ (i + j) = ρ i ∘ₗ ρ j) (h₀' : σ 0 = LinearMap.id)
    (hσ : ∀ i j, σ (i + j) = σ i ∘ₗ σ j) : flipInvₗ χ ρ σ ∘ₗ flipₗ χ ρ σ = LinearMap.id :=
  ext_tmul hχ h₀ hρ fun a x hx y ↦ by
    rw [LinearMap.comp_apply, hx.flipₗ_tmul hχ, hx.flipInvₗ_tmul hχ, ← LinearMap.comp_apply, ← hσ,
      neg_add_cancel, h₀', LinearMap.id_apply, LinearMap.id_apply]

/-- `flipInvₗ` is a right inverse of the flip. -/
theorem flipₗ_comp_flipInvₗ {ρ : ZMod n → M →ₗ[k] M} {σ : ZMod n → N →ₗ[k] N}
    (h₀ : ρ 0 = LinearMap.id) (hρ : ∀ i j, ρ (i + j) = ρ i ∘ₗ ρ j) (h₀' : σ 0 = LinearMap.id)
    (hσ : ∀ i j, σ (i + j) = σ i ∘ₗ σ j) : flipₗ χ ρ σ ∘ₗ flipInvₗ χ ρ σ = LinearMap.id := by
  have h : (flipₗ χ ρ σ ∘ₗ flipInvₗ χ ρ σ) ∘ₗ (TensorProduct.comm k M N).toLinearMap =
      (TensorProduct.comm k M N).toLinearMap := ext_tmul hχ h₀ hρ fun a x hx y ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      hx.flipInvₗ_tmul hχ, hx.flipₗ_tmul hχ, ← LinearMap.comp_apply, ← hσ, add_neg_cancel, h₀',
      LinearMap.id_apply]
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨z, rfl⟩ := (TensorProduct.comm k M N).surjective z
  exact LinearMap.congr_fun h z

/-- The first hexagon identity for the flip. -/
theorem flipₗ_hexagon_forward {ρ : ZMod n → M →ₗ[k] M} (σ : ZMod n → N →ₗ[k] N)
    (θ : ZMod n → P →ₗ[k] P) (h₀ : ρ 0 = LinearMap.id) (hρ : ∀ i j, ρ (i + j) = ρ i ∘ₗ ρ j) :
    (TensorProduct.assoc k N P M).toLinearMap ∘ₗ
        flipₗ χ ρ (fun i ↦ TensorProduct.map (σ i) (θ i)) ∘ₗ
        (TensorProduct.assoc k M N P).toLinearMap =
      (flipₗ χ ρ θ).lTensor N ∘ₗ (TensorProduct.assoc k N M P).toLinearMap ∘ₗ
        (flipₗ χ ρ σ).rTensor P := by
  refine TensorProduct.ext (ext_tmul hχ h₀ hρ fun a x hx y ↦ LinearMap.ext fun z ↦ ?_)
  change TensorProduct.assoc k N P M (flipₗ χ ρ _ (TensorProduct.assoc k M N P ((x ⊗ₜ y) ⊗ₜ z))) =
    (flipₗ χ ρ θ).lTensor N (TensorProduct.assoc k N M P
      ((flipₗ χ ρ σ).rTensor P ((x ⊗ₜ y) ⊗ₜ z)))
  simp only [TensorProduct.assoc_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    hx.flipₗ_tmul hχ, TensorProduct.map_tmul]

/-- The second hexagon identity for the flip. -/
theorem flipₗ_hexagon_reverse {ρ : ZMod n → M →ₗ[k] M} {σ : ZMod n → N →ₗ[k] N}
    {θ : ZMod n → P →ₗ[k] P} (h₀ : ρ 0 = LinearMap.id) (hρ : ∀ i j, ρ (i + j) = ρ i ∘ₗ ρ j)
    (h₀' : σ 0 = LinearMap.id) (hσ : ∀ i j, σ (i + j) = σ i ∘ₗ σ j)
    (hθ : ∀ i j, θ (i + j) = θ i ∘ₗ θ j) :
    (TensorProduct.assoc k P M N).symm.toLinearMap ∘ₗ
        flipₗ χ (fun i ↦ TensorProduct.map (ρ i) (σ i)) θ ∘ₗ
        (TensorProduct.assoc k M N P).symm.toLinearMap =
      (flipₗ χ ρ θ).rTensor N ∘ₗ (TensorProduct.assoc k M P N).symm.toLinearMap ∘ₗ
        (flipₗ χ σ θ).lTensor M := by
  refine ext_tmul hχ h₀ hρ fun a x hx t ↦ ?_
  have h := ext_tmul (N := P) hχ h₀' hσ (f := ((TensorProduct.assoc k P M N).symm.toLinearMap ∘ₗ
    flipₗ χ (fun i ↦ TensorProduct.map (ρ i) (σ i)) θ ∘ₗ
      (TensorProduct.assoc k M N P).symm.toLinearMap) ∘ₗ TensorProduct.mk k M _ x)
    (g := ((flipₗ χ ρ θ).rTensor N ∘ₗ (TensorProduct.assoc k M P N).symm.toLinearMap ∘ₗ
      (flipₗ χ σ θ).lTensor M) ∘ₗ TensorProduct.mk k M _ x) fun b y hy z ↦ by
    simp only [TensorProduct.mk_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      hx.flipₗ_tmul hχ, hy.flipₗ_tmul hχ, (hx.tmul hy).flipₗ_tmul hχ, hθ]
  exact LinearMap.congr_fun h t

end Linear

section Functor

open CategoryTheory MonoidalCategory

/-- Braided linear functors keep the self-braidings that are scalars. -/
theorem braiding_obj_self_eq_smul {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] [MonoidalCategory C]
    [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Linear k]
    [F.Braided] {X : C} {c : k} (h : (β_ X X).hom = c • 𝟙 (X ⊗ X)) :
    (β_ (F.obj X) (F.obj X)).hom = c • 𝟙 (F.obj X ⊗ F.obj X) := by
  have h₁ := Functor.LaxBraided.braided (F := F) X X
  rw [h, F.map_smul, F.map_id, Linear.comp_smul, Category.comp_id] at h₁
  rw [← cancel_mono (Functor.LaxMonoidal.μ F X X), ← h₁, Linear.smul_comp, Category.id_comp]

end Functor

section Action

open CategoryTheory MonoidalCategory

variable {k : Type u} [Field k] {n : ℕ}

/-- The action of the cyclic group on a representation, by linear maps. -/
def act (X : Action (ModuleCat.{u} k) (Multiplicative (ZMod n))) (i : ZMod n) : X.V →ₗ[k] X.V :=
  (X.ρ (.ofAdd i)).hom

variable (X Y Z : Action (ModuleCat.{u} k) (Multiplicative (ZMod n)))

/-- The neutral element acts as the identity. -/
theorem act_zero : act X 0 = LinearMap.id :=
  congrArg ModuleCat.Hom.hom X.ρ.map_one

/-- Sums act as composites. -/
theorem act_add (i j : ZMod n) : act X (i + j) = act X i ∘ₗ act X j :=
  congrArg ModuleCat.Hom.hom (X.ρ.map_mul (.ofAdd i) (.ofAdd j))

variable {χ : AddChar (ZMod n) k} (hχ : χ.IsPrimitive) [NeZero n] [NeZero (n : k)]

/-- The isomorphism `X ⊗ Y ≅ Y ⊗ X` of representations that sends `x ⊗ y` to `χ (a * b) • y ⊗ x`
for `x` of degree `a` and `y` of degree `b`. -/
def braid : X ⊗ Y ≅ Y ⊗ X :=
  Action.mkIso
    { hom := ModuleCat.ofHom (flipₗ χ (act X) (act Y))
      inv := ModuleCat.ofHom (flipInvₗ χ (act X) (act Y))
      hom_inv_id := ModuleCat.hom_ext
        (flipInvₗ_comp_flipₗ hχ (act_zero X) (act_add X) (act_zero Y) (act_add Y))
      inv_hom_id := ModuleCat.hom_ext
        (flipₗ_comp_flipInvₗ hχ (act_zero X) (act_add X) (act_zero Y) (act_add Y)) }
    fun i ↦ ModuleCat.hom_ext (flipₗ_naturality hχ (act_zero X) (act_add X) (act X i.toAdd)
      (act Y i.toAdd) (fun j ↦ by rw [← act_add, ← act_add, add_comm])
      fun j ↦ by rw [← act_add, ← act_add, add_comm])

/-- The braiding of a primitive character on the representations of a cyclic group. -/
@[instance_reducible]
def braiding : BraidedCategory (Action (ModuleCat.{u} k) (Multiplicative (ZMod n))) where
  braiding X Y := braid X Y hχ
  braiding_naturality_right X {Y Z} f := Action.Hom.ext <| ModuleCat.hom_ext <|
    flipₗ_naturality hχ (act_zero X) (act_add X) LinearMap.id f.hom.hom (fun _ ↦ rfl)
      fun i ↦ congrArg ModuleCat.Hom.hom (f.comm (.ofAdd i))
  braiding_naturality_left {X Y} f Z := Action.Hom.ext <| ModuleCat.hom_ext <|
    flipₗ_naturality hχ (act_zero X) (act_add X) f.hom.hom LinearMap.id
      (fun i ↦ congrArg ModuleCat.Hom.hom (f.comm (.ofAdd i))) fun _ ↦ rfl
  hexagon_forward X Y Z := by
    ext : 1
    simp only [Action.comp_hom, Action.associator_hom_hom, Action.whiskerLeft_hom,
      Action.whiskerRight_hom]
    exact ModuleCat.hom_ext (flipₗ_hexagon_forward hχ (act Y) (act Z) (act_zero X) (act_add X))
  hexagon_reverse X Y Z := by
    ext : 1
    simp only [Action.comp_hom, Action.associator_inv_hom, Action.whiskerLeft_hom,
      Action.whiskerRight_hom]
    exact ModuleCat.hom_ext (flipₗ_hexagon_reverse hχ (act_zero X) (act_add X) (act_zero Y)
      (act_add Y) (act_add Z))

/-- The self-braiding of a representation that is not zero is not the scalar `c`, unless `c` is the
value of the character at a square. -/
theorem exists_of_braid_self {W : Action (ModuleCat.{u} k) (Multiplicative (ZMod n))}
    (hW : 𝟙 W ≠ 0) {c : k} (h : (braid W W hχ).hom = c • 𝟙 (W ⊗ W)) : ∃ a, χ (a * a) = c := by
  obtain ⟨a, x, hx, hx₀⟩ : ∃ a x, HasDegree χ (act W) a x ∧ x ≠ 0 := by
    by_contra! H
    exact hW (Action.Hom.ext (ModuleCat.hom_ext (ext_hasDegree hχ (act_zero W) (act_add W)
      fun a x hx ↦ by rw [H a x hx, map_zero, map_zero])))
  have h₁ : flipₗ χ (act W) (act W) (x ⊗ₜ[k] x) = c • x ⊗ₜ[k] x :=
    LinearMap.congr_fun congr(ModuleCat.Hom.hom (Action.Hom.hom $h)) (x ⊗ₜ[k] x)
  rw [hx.flipₗ_tmul hχ, hx, ← TensorProduct.smul_tmul'] at h₁
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k hx₀
  have h₂ := congrArg ((TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map f f) h₁
  simp only [map_smul, LinearMap.comp_apply, TensorProduct.map_tmul] at h₂
  refine ⟨a, ?_⟩
  simpa [hf] using h₂

/-- The self-braiding of a one-dimensional representation of degree one. -/
theorem braid_charRep : (braid (PrTensorLemmas.charRep χ.toMonoidHom)
    (PrTensorLemmas.charRep χ.toMonoidHom) hχ).hom = χ 1 • 𝟙 _ :=
  Action.Hom.ext (ModuleCat.hom_ext (TensorProduct.ext' fun (x : k) (y : k) ↦ by
    have hx : HasDegree χ (act (PrTensorLemmas.charRep χ.toMonoidHom)) 1 x := fun i ↦ by
      rw [mul_one]
      rfl
    refine (hx.flipₗ_tmul hχ _ y).trans ?_
    change (χ 1 * y) ⊗ₜ[k] x = χ 1 • x ⊗ₜ[k] y
    have hy : (y • (1 : k)) ⊗ₜ[k] x = (x • (1 : k)) ⊗ₜ[k] y := by
      rw [smul_tmul, smul_tmul, smul_eq_mul, smul_eq_mul, mul_comm]
    rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hy
    rw [← smul_eq_mul, ← smul_tmul', hy]))

/-- **A braided category that is not equivalent to its braiding reverse**: for `n = 3` no faithful
linear functor, so no linear equivalence, is braided from the representations of the cyclic group
with the braiding of a primitive character to the same category with the reversed braiding. -/
theorem isEmpty_braided_reverseBraiding {χ : AddChar (ZMod 3) k} (hχ : χ.IsPrimitive)
    [NeZero ((3 : ℕ) : k)] (F : Action (ModuleCat.{u} k) (Multiplicative (ZMod 3)) ⥤
      Action (ModuleCat.{u} k) (Multiplicative (ZMod 3))) [F.Faithful] [F.Additive] [F.Linear k] :
    IsEmpty (@Functor.Braided _ _ _ (braiding hχ) _ _ _ (@reverseBraiding _ _ _ (braiding hχ)) F) :=
  ⟨fun hF ↦ by
    let X : Action (ModuleCat.{u} k) (Multiplicative (ZMod 3)) :=
      PrTensorLemmas.charRep χ.toMonoidHom
    let W := F.obj X
    have h : (braid W W hχ).inv = χ 1 • 𝟙 (W ⊗ W) :=
      @braiding_obj_self_eq_smul k _ _ _ _ _ _ _ _ _ _ _ (braiding hχ)
        (@reverseBraiding _ _ _ (braiding hχ)) F _ hF X _ (braid_charRep hχ)
    have hW : (braid W W hχ).hom = (χ 1)⁻¹ • 𝟙 (W ⊗ W) := by
      have h₁ := (braid W W hχ).inv_hom_id
      rw [h, Linear.smul_comp, Category.id_comp] at h₁
      rw [← h₁, inv_smul_smul₀ (AddChar.val_isUnit χ 1).ne_zero]
    have hX : 𝟙 W ≠ 0 := fun h₀ ↦ by
      have h₁ : 𝟙 X = 0 := F.map_injective ((F.map_id X).trans (h₀.trans (F.map_zero X X).symm))
      exact one_ne_zero (LinearMap.congr_fun congr(ModuleCat.Hom.hom (Action.Hom.hom $h₁)) (1 : k))
    obtain ⟨a, ha⟩ := exists_of_braid_self hχ hX hW
    rw [← AddChar.map_neg_eq_inv] at ha
    have ha' := AddChar.injective_iff.2 (fun x hx ↦ (hχ.zmod_char_eq_one_iff 3 x).1 hx) ha
    exact absurd ha' ((by decide : ∀ a : ZMod 3, a * a ≠ -1) a)⟩

end Action

end Supplements.CyclicBraiding
