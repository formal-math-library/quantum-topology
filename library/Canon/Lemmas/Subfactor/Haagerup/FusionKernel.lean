import Canon.Subfactor.EvenPartAlgebra
import Canon.Lemmas.Subfactor.BimodCatTwist

/-!
# The kernel of a conditional expectation as a bimodule, and its twist

Let `N` be a subalgebra of a complex algebra `M` and `E : M → N` a conditional expectation: a
linear map which is the identity on `N` and a map of bimodules over `N`. Let `θ` be an
automorphism of `N`, and let `u`, `v`, `t` be finite families in `M` such that
`y = ∑ i, E (y u_i) v_i` on the kernel of `E`. The twist `T y = ∑ l, θ (E (y u_l)) t_l` is then
`θ`-linear on the left, and under the hypotheses of `Subfactor.exists_fusion_of_twist` it maps
the kernel into itself, is `θ⁻¹`-linear on the right there and of order three.

The kernel of `E` with the right action twisted by an endomorphism `ρ` of `N` is a bimodule over
`N`, `Subfactor.kerBimod N E hEl hEr ρ`. Tensoring the kernel with a twisted regular bimodule on
the right twists its right action; tensoring on the left with the regular bimodule twisted by
`σ` gives the kernel with the right action twisted by `ρ` as soon as an invertible map of the
kernel twists the left action by `σ` and the right action by `ρ`.

## Main definitions

* `Subfactor.fusionTwist`, `Subfactor.fusionPairing`: the twist and the three pairings of the
  kernel of `E`.
* `Subfactor.kerBimod`: the kernel of `E` with the right action twisted by `ρ`.
* `Subfactor.IsKerTwist`: a linear map of `M` that preserves the kernel of `E` and twists its
  two actions.

## Main results

* `Subfactor.fusionTwist_mul_left`, `Subfactor.fusionTwist_mul_right`,
  `Subfactor.fusionTwist_fusionTwist_fusionTwist`, `Subfactor.isKerTwist_fusionTwistₗ`: the laws
  of the twist.
* `Subfactor.kerBimod.nonempty_tensor_twisted_iso`,
  `Subfactor.kerBimod.nonempty_twisted_tensor_iso`: tensor products of the kernel with twisted
  regular bimodules.
* `Subfactor.kerBimod.nonempty_inclusionBimodule_iso`: `M` is the direct sum of `N` and of the
  kernel of `E`.
-/

open CategoryTheory MonoidalCategory Limits TensorProduct MulOpposite ModuleCat.Algebra

namespace Subfactor

universe u

variable {M : Type u} [Ring M] [Algebra ℂ M]

/-- The twist of the kernel of a conditional expectation `E` onto `N` along an automorphism `θ`
of `N`, in a finite left basis: `y ↦ ∑ l, θ (E (y u_l)) t_l`. -/
noncomputable def fusionTwist (N : Subalgebra ℂ M) (E : M →ₗ[ℂ] M) (hEN : ∀ x, E x ∈ N)
    (θ : ↥N ≃ₐ[ℂ] ↥N) {ι : Type} [Fintype ι] (u t : ι → M) (y : M) : M :=
  ∑ l, ((θ ⟨E (y * u l), hEN _⟩ : ↥N) : M) * t l

/-- The three pairings on the kernel of `E`: `G 0 y y' = y y'`, and for `g = 1, 2` the part
outside `N` of `T^g y * T^{-g} y'`, carried back by `T^{-g}` (`T` of order three). -/
noncomputable def fusionPairing (N : Subalgebra ℂ M) (E : M →ₗ[ℂ] M) (hEN : ∀ x, E x ∈ N)
    (θ : ↥N ≃ₐ[ℂ] ↥N) {ι : Type} [Fintype ι] (u t : ι → M) : Fin 3 → M → M → M :=
  let T := fusionTwist N E hEN θ u t
  ![fun y y' => y * y',
    fun y y' => T (T (T y * T (T y') - E (T y * T (T y')))),
    fun y y' => T (T (T y) * T y' - E (T (T y) * T y'))]

section Twist

variable (N : Subalgebra ℂ M) (E : M →ₗ[ℂ] M) (hEN : ∀ x, E x ∈ N)

/-- A linear map `E` with values in the subalgebra `N`, as a map into `N`. -/
noncomputable def expectationCod : M →ₗ[ℂ] ↥N where
  toFun x := ⟨E x, hEN x⟩
  map_add' x y := Subtype.ext (map_add E x y)
  map_smul' c x := Subtype.ext (map_smul E c x)

/-- The expectation with values in `N` agrees with `E`. -/
@[simp] theorem coe_expectationCod (x : M) : (expectationCod N E hEN x : M) = E x := rfl

variable {N E}

/-- The expectation with values in `N` is linear for left multiplication by `N`. -/
theorem expectationCod_mul_left (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x) (a : ↥N) (x : M) :
    expectationCod N E hEN (a * x) = a * expectationCod N E hEN x :=
  Subtype.ext (hEl a a.2 x)

variable (N E)

/-- The twist `Subfactor.fusionTwist`, as a linear map. -/
noncomputable def fusionTwistₗ (θ : ↥N ≃ₐ[ℂ] ↥N) {ι : Type} [Fintype ι] (u t : ι → M) :
    M →ₗ[ℂ] M :=
  ∑ l, LinearMap.mulRight ℂ (t l) ∘ₗ N.val.toLinearMap ∘ₗ θ.toLinearMap ∘ₗ
    expectationCod N E hEN ∘ₗ LinearMap.mulRight ℂ (u l)

variable {N E} (θ : ↥N ≃ₐ[ℂ] ↥N) {ι : Type} [Fintype ι] (u t : ι → M)

/-- The linear map `fusionTwistₗ` is the function `fusionTwist`. -/
theorem fusionTwistₗ_apply (y : M) :
    fusionTwistₗ N E hEN θ u t y = fusionTwist N E hEN θ u t y := by
  simp [fusionTwistₗ, fusionTwist, expectationCod, LinearMap.sum_apply]

/-- The twist `fusionTwist` of `y` is `∑ l, θ (E (y * u l)) * t l`. -/
theorem fusionTwist_eq_sum (y : M) :
    fusionTwist N E hEN θ u t y = ∑ l, (θ (expectationCod N E hEN (y * u l)) : M) * t l := rfl

/-- The twist turns left multiplication by `a` in `N` into left multiplication by `θ a`. -/
theorem fusionTwist_mul_left (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x) (a : ↥N) (y : M) :
    fusionTwist N E hEN θ u t (a * y) = (θ a : ↥N) * fusionTwist N E hEN θ u t y := by
  rw [fusionTwist_eq_sum, fusionTwist_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, expectationCod_mul_left hEN hEl, map_mul, Subalgebra.coe_mul, mul_assoc]

/-- The twist takes values in the kernel of `E` when the elements `t i` lie in it. -/
theorem map_fusionTwist (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x) (ht : ∀ i, E (t i) = 0)
    (y : M) : E (fusionTwist N E hEN θ u t y) = 0 := by
  rw [fusionTwist_eq_sum, map_sum]
  exact Finset.sum_eq_zero fun l _ => by rw [hEl _ (θ _).2, ht, mul_zero]

variable {θ u t} {v : ι → M}

/-- On the kernel of `E`, the twist turns right multiplication by `n` in `N` into right
multiplication by `θ.symm n`, once this holds on the elements `v k * n`. -/
theorem fusionTwist_mul_right (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
    (hbasis : ∀ y, E y = 0 → ∑ i, E (y * u i) * v i = y)
    (hT2 : ∀ k, ∀ n : ↥N, fusionTwist N E hEN θ u t (v k * n) = t k * (θ.symm n : ↥N))
    {y : M} (hy : E y = 0) (n : ↥N) :
    fusionTwist N E hEN θ u t (y * n) = fusionTwist N E hEN θ u t y * (θ.symm n : ↥N) := by
  have h1 : y * n = ∑ i, (expectationCod N E hEN (y * u i) : M) * (v i * n) := by
    conv_lhs => rw [← hbasis y hy]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, coe_expectationCod]
  rw [h1, ← fusionTwistₗ_apply, map_sum, fusionTwist_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fusionTwistₗ_apply, fusionTwist_mul_left hEN θ u t hEl, hT2, mul_assoc]

/-- On the kernel of `E` the third power of the twist is the identity, when `θ` has order three and
the square of the twist sends `t k` to `v k`. -/
theorem fusionTwist_fusionTwist_fusionTwist (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
    (hθ : ∀ n, θ (θ (θ n)) = n) (hbasis : ∀ y, E y = 0 → ∑ i, E (y * u i) * v i = y)
    (hT3 : ∀ k, fusionTwist N E hEN θ u t (fusionTwist N E hEN θ u t (t k)) = v k)
    {y : M} (hy : E y = 0) :
    fusionTwist N E hEN θ u t (fusionTwist N E hEN θ u t (fusionTwist N E hEN θ u t y)) = y := by
  conv_rhs => rw [← hbasis y hy]
  rw [fusionTwist_eq_sum hEN θ u t y, ← fusionTwistₗ_apply, ← fusionTwistₗ_apply, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fusionTwistₗ_apply, fusionTwistₗ_apply, fusionTwist_mul_left hEN θ u t hEl,
    fusionTwist_mul_left hEN θ u t hEl, hT3, hθ, coe_expectationCod]

end Twist

section KerBimod

variable (N : Subalgebra ℂ M) (E : M →ₗ[ℂ] M) (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
  (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a)

include hEl hEr in
/-- The kernel of a map `E` of bimodules over `N`, inside the bimodule `M` whose right action is
twisted by the endomorphism `ρ` of `N`. -/
noncomputable def kerSubmodule (ρ : ↥N →ₐ[ℂ] ↥N) :
    Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (algBimod N.val (N.val.comp ρ)) where
  carrier := {x | E ((algBimod.equiv N.val (N.val.comp ρ)).symm x) = 0}
  add_mem' := fun {x y} (hx : E _ = 0) (hy : E _ = 0) => by
    show E _ = 0
    rw [map_add, map_add, hx, hy, add_zero]
  zero_mem' := by
    show E _ = 0
    rw [map_zero, map_zero]
  smul_mem' := fun r x (hx : E _ = 0) => by
    show E _ = 0
    induction r using TensorProduct.induction_on with
    | zero => rw [zero_smul (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) x, map_zero, map_zero]
    | tmul a b =>
      rw [algBimod.equiv_symm_smul]
      show E ((a : M) * _ * ((ρ b.unop : ↥N) : M)) = 0
      rw [hEr _ (ρ b.unop).2, hEl _ a.2, hx, mul_zero, zero_mul]
    | add r s hr hs => rw [add_smul, map_add, map_add, hr, hs, add_zero]

/-- The kernel of a map `E` of bimodules over `N`, as a bimodule over `N` with the right action
twisted by the endomorphism `ρ` of `N`: the element `a ⊗ₜ op b` acts as `y ↦ a * y * ρ b`. -/
noncomputable def kerBimod (ρ : ↥N →ₐ[ℂ] ↥N) : ModuleCat.{u} (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) :=
  ModuleCat.of (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (kerSubmodule N E hEl hEr ρ)

namespace kerBimod

variable {N E hEl hEr} (ρ : ↥N →ₐ[ℂ] ↥N)

/-- The element of `M` underlying an element of the kernel bimodule. -/
noncomputable def val : kerBimod N E hEl hEr ρ →ₗ[ℂ] M where
  toFun z := (algBimod.equiv N.val (N.val.comp ρ)).symm
    (z : kerSubmodule N E hEl hEr ρ).1
  map_add' _ _ := map_add (algBimod.equiv N.val (N.val.comp ρ)).symm _ _
  map_smul' c _ := algBimod.equiv_symm_base_smul N.val (N.val.comp ρ) c _

/-- The element of `M` underlying a member of the kernel bimodule is killed by `E`. -/
theorem map_val (z : kerBimod N E hEl hEr ρ) : E (val ρ z) = 0 :=
  (z : kerSubmodule N E hEl hEr ρ).2

/-- A member of the kernel bimodule is determined by its underlying element of `M`. -/
theorem val_injective : Function.Injective (val (hEl := hEl) (hEr := hEr) ρ) := fun _ _ h =>
  Subtype.ext ((algBimod.equiv N.val (N.val.comp ρ)).symm.injective h)

/-- The two actions on the kernel bimodule: `a` acts by left multiplication and `b` by right
multiplication with `ρ b`. -/
theorem val_smul (a : ↥N) (b : (↥N)ᵐᵒᵖ) (z : kerBimod N E hEl hEr ρ) :
    val ρ ((a ⊗ₜ[ℂ] b) • z) = a * val ρ z * (ρ b.unop : ↥N) :=
  algBimod.equiv_symm_smul N.val (N.val.comp ρ) a b _

/-- The element of the kernel bimodule given by an element of the kernel of `E`. -/
noncomputable def mk (y : M) (hy : E y = 0) : kerBimod N E hEl hEr ρ :=
  (⟨algBimod.equiv N.val (N.val.comp ρ) y, hy⟩ : kerSubmodule N E hEl hEr ρ)

/-- The element of `M` underlying `mk ρ y hy` is `y`. -/
@[simp] theorem val_mk (y : M) (hy : E y = 0) :
    val ρ (mk (hEl := hEl) (hEr := hEr) ρ y hy) = y := rfl

/-- An additive map into `M` with values in the kernel of `E` which carries the action of
`a ⊗ₜ op b` to `y ↦ a * y * ρ b`, as a morphism into the kernel bimodule. -/
noncomputable def homMk {X : ModuleCat.{u} (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)} (f : X →+ M)
    (hf : ∀ x, E (f x) = 0)
    (hsmul : ∀ (a : ↥N) (b : (↥N)ᵐᵒᵖ) (x : X),
      f ((a ⊗ₜ[ℂ] b) • x) = a * f x * (ρ b.unop : ↥N)) :
    X ⟶ kerBimod N E hEl hEr ρ :=
  bimodTensor.homOfPure
    (AddMonoidHom.mk' (fun x => mk ρ (f x) (hf x)) (fun x y => val_injective ρ (by
      rw [map_add (val ρ), val_mk, val_mk, val_mk, map_add])))
    (fun a b x => val_injective ρ (by
      show val ρ (mk ρ (f ((a ⊗ₜ[ℂ] b) • x)) _) = val ρ ((a ⊗ₜ[ℂ] b) • mk ρ (f x) _)
      rw [val_mk, val_smul, val_mk, hsmul]))

/-- A balanced bilinear map into `M` with values in the kernel of `E` which carries the left
action of `a` and the right action of `c` to `y ↦ a * y * ρ c`, as a morphism from the tensor
product over `N` into the kernel bimodule. -/
noncomputable def tensorHomMk {X Y : ModuleCat.{u} (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)} (f : X →ₗ[ℂ] Y →ₗ[ℂ] M)
    (hbal : ∀ (x : X) (b : ↥N) (y : Y),
      f (((1 : ↥N) ⊗ₜ[ℂ] op b) • x) y = f x ((b ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • y))
    (hf : ∀ x y, E (f x y) = 0)
    (hsmul : ∀ (a : ↥N) (c : (↥N)ᵐᵒᵖ) (x : X) (y : Y),
      f ((a ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • x) (((1 : ↥N) ⊗ₜ[ℂ] c) • y) =
        a * f x y * (ρ c.unop : ↥N)) :
    bimodTensor X Y ⟶ kerBimod N E hEl hEr ρ :=
  homMk ρ (bimodTensor.liftK f hbal).toAddMonoidHom
    (fun w => by
      refine bimodTensor.induction (p := fun w => E (bimodTensor.liftK f hbal w) = 0)
        (fun x y => ?_) (fun s t hs ht => ?_) w
      · exact (congrArg E (bimodTensor.liftK_tmul f hbal x y)).trans (hf x y)
      · rw [map_add, map_add, hs, ht, add_zero])
    (fun a c w => by
      refine bimodTensor.induction (p := fun w => bimodTensor.liftK f hbal ((a ⊗ₜ[ℂ] c) • w) =
          a * bimodTensor.liftK f hbal w * (ρ c.unop : ↥N))
        (fun x y => ?_) (fun s t hs ht => ?_) w
      · rw [bimodTensor.smul_tmul]
        exact (bimodTensor.liftK_tmul f hbal _ _).trans ((hsmul a c x y).trans
          (by rw [← bimodTensor.liftK_tmul f hbal x y]))
      · rw [smul_add, map_add, hs, ht, map_add, mul_add, add_mul])

/-- On a pure tensor of `x` and `y`, the morphism `tensorHomMk ρ f` into the kernel bimodule has
underlying element `f x y`. -/
theorem val_tensorHomMk_tmul {X Y : ModuleCat.{u} (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)}
    (f : X →ₗ[ℂ] Y →ₗ[ℂ] M)
    (hbal : ∀ (x : X) (b : ↥N) (y : Y),
      f (((1 : ↥N) ⊗ₜ[ℂ] op b) • x) y = f x ((b ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • y))
    (hf : ∀ x y, E (f x y) = 0)
    (hsmul : ∀ (a : ↥N) (c : (↥N)ᵐᵒᵖ) (x : X) (y : Y),
      f ((a ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • x) (((1 : ↥N) ⊗ₜ[ℂ] c) • y) =
        a * f x y * (ρ c.unop : ↥N)) (x : X) (y : Y) :
    val ρ ((tensorHomMk (hEl := hEl) (hEr := hEr) ρ f hbal hf hsmul).hom
      (bimodTensor.tmul x y)) = f x y :=
  bimodTensor.liftK_tmul f hbal x y

end kerBimod

/-- Every element of the tensor product of the kernel bimodule with a twisted regular bimodule
is the class of some `y ⊗ 1`. -/
theorem kerBimod.exists_eq_tmul_one (ρ : ↥N →ₐ[ℂ] ↥N)
    (w : bimodTensor (kerBimod N E hEl hEr (AlgHom.id ℂ ↥N)) (algBimod (AlgHom.id ℂ ↥N) ρ)) :
    ∃ y : kerBimod N E hEl hEr (AlgHom.id ℂ ↥N),
      w = bimodTensor.tmul y (algBimod.equiv (AlgHom.id ℂ ↥N) ρ 1) := by
  refine bimodTensor.induction (p := fun w => ∃ y : kerBimod N E hEl hEr (AlgHom.id ℂ ↥N),
    w = bimodTensor.tmul y (algBimod.equiv (AlgHom.id ℂ ↥N) ρ 1)) (fun y s => ?_)
    (fun s t hs ht => ?_) w
  · obtain ⟨s, rfl⟩ := (algBimod.equiv (AlgHom.id ℂ ↥N) ρ).surjective s
    refine ⟨((1 : ↥N) ⊗ₜ[ℂ] op s) • y, ?_⟩
    rw [bimodTensor.tmul_balanced, algBimod.smul_equiv, MulOpposite.unop_one, map_one, mul_one,
      mul_one, AlgHom.id_apply]
  · obtain ⟨y, rfl⟩ := hs
    obtain ⟨y', rfl⟩ := ht
    exact ⟨y + y', (bimodTensor.add_tmul y y' _).symm⟩

/-- The tensor product of the kernel bimodule with the regular bimodule twisted by `ρ` is the
kernel bimodule twisted by `ρ`: `y ⊗ s ↦ y * s`. -/
theorem kerBimod.nonempty_tensor_twisted_iso (ρ : ↥N →ₐ[ℂ] ↥N) :
    Nonempty (bimodTensor (kerBimod N E hEl hEr (AlgHom.id ℂ ↥N))
      (algBimod (AlgHom.id ℂ ↥N) ρ) ≅ kerBimod N E hEl hEr ρ) := by
  let f : kerBimod N E hEl hEr (AlgHom.id ℂ ↥N) →ₗ[ℂ] algBimod (AlgHom.id ℂ ↥N) ρ →ₗ[ℂ] M :=
    LinearMap.mk₂ ℂ (fun y s => kerBimod.val (AlgHom.id ℂ ↥N) y *
        ((algBimod.equiv (AlgHom.id ℂ ↥N) ρ).symm s : ↥N))
      (fun y y' s => by rw [map_add, add_mul])
      (fun c y s => by rw [map_smul, smul_mul_assoc])
      (fun y s s' => by rw [map_add, Subalgebra.coe_add, mul_add])
      (fun c y s => by rw [algBimod.equiv_symm_base_smul, Subalgebra.coe_smul, mul_smul_comm])
  have hf : ∀ y s, f y s = kerBimod.val (AlgHom.id ℂ ↥N) y *
      ((algBimod.equiv (AlgHom.id ℂ ↥N) ρ).symm s : ↥N) := fun _ _ => rfl
  let g := kerBimod.tensorHomMk (hEl := hEl) (hEr := hEr) ρ f
    (fun y b s => by
      rw [hf, hf, kerBimod.val_smul, algBimod.equiv_symm_smul]
      simp [mul_assoc])
    (fun y s => by rw [hf, hEr _ (SetLike.coe_mem _), kerBimod.map_val, zero_mul])
    (fun a c y s => by
      rw [hf, hf, kerBimod.val_smul, algBimod.equiv_symm_smul]
      simp [mul_assoc])
  have hbij : Function.Bijective g.hom := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro w hw
      obtain ⟨y, rfl⟩ := kerBimod.exists_eq_tmul_one N E hEl hEr ρ w
      have h := congrArg (kerBimod.val ρ) hw
      rw [kerBimod.val_tensorHomMk_tmul, hf, AddEquiv.symm_apply_apply, OneMemClass.coe_one,
        mul_one, map_zero] at h
      rw [kerBimod.val_injective _ (h.trans (map_zero _).symm), bimodTensor.zero_tmul]
    · intro z
      refine ⟨bimodTensor.tmul (kerBimod.mk (AlgHom.id ℂ ↥N) (kerBimod.val ρ z)
        (kerBimod.map_val ρ z)) (algBimod.equiv (AlgHom.id ℂ ↥N) ρ 1), kerBimod.val_injective ρ ?_⟩
      rw [kerBimod.val_tensorHomMk_tmul, hf, AddEquiv.symm_apply_apply, OneMemClass.coe_one,
        mul_one, kerBimod.val_mk]
  exact ⟨(LinearEquiv.ofBijective g.hom hbij).toModuleIso⟩

/-- The linear map `F` of `M` maps the kernel of `E` into itself, and on this kernel it twists
the left action of `N` by `σ` and the right action by `ρ`. -/
structure IsKerTwist (σ ρ : ↥N →ₐ[ℂ] ↥N) (F : M →ₗ[ℂ] M) : Prop where
  /-- The kernel of `E` is mapped into itself. -/
  map_ker : ∀ y, E y = 0 → E (F y) = 0
  /-- The left action is twisted by `σ`. -/
  map_mul_left : ∀ (a : ↥N) (y : M), E y = 0 → F (a * y) = (σ a : ↥N) * F y
  /-- The right action is twisted by `ρ`. -/
  map_mul_right : ∀ (y : M), E y = 0 → ∀ n : ↥N, F (y * n) = F y * (ρ n : ↥N)

variable {N E}

/-- Kernel twists compose: the composite of two of them is one for the composite endomorphisms. -/
theorem IsKerTwist.comp {σ ρ σ' ρ' : ↥N →ₐ[ℂ] ↥N} {F F' : M →ₗ[ℂ] M}
    (h : IsKerTwist N E σ ρ F) (h' : IsKerTwist N E σ' ρ' F') :
    IsKerTwist N E (σ'.comp σ) (ρ'.comp ρ) (F' ∘ₗ F) where
  map_ker y hy := h'.map_ker _ (h.map_ker y hy)
  map_mul_left a y hy := by
    rw [LinearMap.comp_apply, h.map_mul_left a y hy, h'.map_mul_left _ _ (h.map_ker y hy)]
    rfl
  map_mul_right y hy n := by
    rw [LinearMap.comp_apply, h.map_mul_right y hy, h'.map_mul_right _ (h.map_ker y hy)]
    rfl

variable (N E)

/-- Every element of the tensor product of a regular bimodule twisted by a surjective
endomorphism with the kernel bimodule is the class of some `1 ⊗ y`. -/
theorem kerBimod.exists_eq_one_tmul {σ : ↥N →ₐ[ℂ] ↥N} (hσ : Function.Surjective σ)
    (w : bimodTensor (algBimod (AlgHom.id ℂ ↥N) σ) (kerBimod N E hEl hEr (AlgHom.id ℂ ↥N))) :
    ∃ y : kerBimod N E hEl hEr (AlgHom.id ℂ ↥N),
      w = bimodTensor.tmul (algBimod.equiv (AlgHom.id ℂ ↥N) σ 1) y := by
  refine bimodTensor.induction (p := fun w => ∃ y : kerBimod N E hEl hEr (AlgHom.id ℂ ↥N),
    w = bimodTensor.tmul (algBimod.equiv (AlgHom.id ℂ ↥N) σ 1) y) (fun s y => ?_)
    (fun s t hs ht => ?_) w
  · obtain ⟨s, rfl⟩ := (algBimod.equiv (AlgHom.id ℂ ↥N) σ).surjective s
    obtain ⟨c, rfl⟩ := hσ s
    refine ⟨(c ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • y, ?_⟩
    rw [← bimodTensor.tmul_balanced, algBimod.smul_equiv, MulOpposite.unop_op, map_one, one_mul,
      one_mul]
  · obtain ⟨y, rfl⟩ := hs
    obtain ⟨y', rfl⟩ := ht
    exact ⟨y + y', (bimodTensor.tmul_add _ y y').symm⟩

/-- The tensor product of the regular bimodule twisted by `σ` with the kernel bimodule is the
kernel bimodule twisted by `ρ`, when an invertible map `F` of the kernel twists the left action
by `σ` and the right action by `ρ`: `s ⊗ y ↦ s * F y`. -/
theorem kerBimod.nonempty_twisted_tensor_iso {σ ρ : ↥N →ₐ[ℂ] ↥N} {F F' : M →ₗ[ℂ] M}
    (hF : IsKerTwist N E σ ρ F) (hσ : Function.Surjective σ)
    (hF' : ∀ y, E y = 0 → E (F' y) = 0) (h1 : ∀ y, E y = 0 → F' (F y) = y)
    (h2 : ∀ y, E y = 0 → F (F' y) = y) :
    Nonempty (bimodTensor (algBimod (AlgHom.id ℂ ↥N) σ)
      (kerBimod N E hEl hEr (AlgHom.id ℂ ↥N)) ≅ kerBimod N E hEl hEr ρ) := by
  let f : algBimod (AlgHom.id ℂ ↥N) σ →ₗ[ℂ] kerBimod N E hEl hEr (AlgHom.id ℂ ↥N) →ₗ[ℂ] M :=
    LinearMap.mk₂ ℂ (fun s y => ((algBimod.equiv (AlgHom.id ℂ ↥N) σ).symm s : ↥N) *
        F (kerBimod.val (AlgHom.id ℂ ↥N) y))
      (fun s s' y => by rw [map_add, Subalgebra.coe_add, add_mul])
      (fun c s y => by rw [algBimod.equiv_symm_base_smul, Subalgebra.coe_smul, smul_mul_assoc])
      (fun s y y' => by rw [map_add, map_add, mul_add])
      (fun c s y => by rw [map_smul, map_smul, mul_smul_comm])
  have hf : ∀ s y, f s y = ((algBimod.equiv (AlgHom.id ℂ ↥N) σ).symm s : ↥N) *
      F (kerBimod.val (AlgHom.id ℂ ↥N) y) := fun _ _ => rfl
  let g := kerBimod.tensorHomMk (hEl := hEl) (hEr := hEr) ρ f
    (fun s b y => by
      rw [hf, hf, kerBimod.val_smul, algBimod.equiv_symm_smul, MulOpposite.unop_one, map_one,
        OneMemClass.coe_one, mul_one, hF.map_mul_left _ _ (kerBimod.map_val _ y)]
      simp [mul_assoc])
    (fun s y => by
      rw [hf, hEl _ (SetLike.coe_mem _), hF.map_ker _ (kerBimod.map_val _ y), mul_zero])
    (fun a c s y => by
      rw [hf, hf, kerBimod.val_smul, algBimod.equiv_symm_smul, OneMemClass.coe_one, one_mul,
        AlgHom.id_apply, AlgHom.id_apply, hF.map_mul_right _ (kerBimod.map_val _ y),
        MulOpposite.unop_one, map_one σ, mul_one, Subalgebra.coe_mul]
      simp only [mul_assoc])
  have hbij : Function.Bijective g.hom := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro w hw
      obtain ⟨y, rfl⟩ := kerBimod.exists_eq_one_tmul N E hEl hEr hσ w
      have h := congrArg (kerBimod.val ρ) hw
      rw [kerBimod.val_tensorHomMk_tmul, hf, AddEquiv.symm_apply_apply, OneMemClass.coe_one,
        one_mul, map_zero] at h
      have h0 : kerBimod.val (AlgHom.id ℂ ↥N) y = 0 := by
        rw [← h1 _ (kerBimod.map_val _ y), h, map_zero]
      rw [kerBimod.val_injective _ (h0.trans (map_zero _).symm), bimodTensor.tmul_zero]
    · intro z
      refine ⟨bimodTensor.tmul (algBimod.equiv (AlgHom.id ℂ ↥N) σ 1)
        (kerBimod.mk (AlgHom.id ℂ ↥N) (F' (kerBimod.val ρ z)) (hF' _ (kerBimod.map_val ρ z))),
        kerBimod.val_injective ρ ?_⟩
      rw [kerBimod.val_tensorHomMk_tmul, hf, AddEquiv.symm_apply_apply, OneMemClass.coe_one,
        one_mul, kerBimod.val_mk, h2 _ (kerBimod.map_val ρ z)]
  exact ⟨(LinearEquiv.ofBijective g.hom hbij).toModuleIso⟩

/-- The bimodule `M` over `N` is the direct sum of `N` and of the kernel of a conditional
expectation onto `N`. -/
theorem kerBimod.nonempty_inclusionBimodule_iso (hEN : ∀ x, E x ∈ N) (hE1 : ∀ a ∈ N, E a = a) :
    Nonempty ((inclusionBimodule N).toModuleCat ≅ ModuleCat.of (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)
      (regularBimod ℂ ↥N × kerBimod N E hEl hEr (AlgHom.id ℂ ↥N))) := by
  let g : ModuleCat.of (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)
      (regularBimod ℂ ↥N × kerBimod N E hEl hEr (AlgHom.id ℂ ↥N)) ⟶
      (inclusionBimodule N).toModuleCat :=
    bimodTensor.homOfPure
      (AddMonoidHom.mk' (fun p => inclusionBimodule.equiv N
          ((((regularBimod.equiv ℂ ↥N).symm p.1 : ↥N) : M) +
            kerBimod.val (AlgHom.id ℂ ↥N) p.2))
        (fun p q => by
          rw [← map_add]
          congr 1
          rw [Prod.fst_add, Prod.snd_add, map_add, map_add, Subalgebra.coe_add]
          abel))
      (fun a b p => by
        simp only [AddMonoidHom.mk'_apply]
        rw [Prod.smul_fst, Prod.smul_snd, regularBimod.equiv_symm_smul, kerBimod.val_smul,
          inclusionBimodule.smul_equiv, AlgHom.id_apply, Subalgebra.coe_mul, Subalgebra.coe_mul,
          mul_add, add_mul])
  have hg : ∀ p, g.hom p = inclusionBimodule.equiv N
      ((((regularBimod.equiv ℂ ↥N).symm p.1 : ↥N) : M) +
        kerBimod.val (AlgHom.id ℂ ↥N) p.2) := fun _ => rfl
  have hbij : Function.Bijective g.hom := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro p hp
      rw [hg] at hp
      have hp' := (inclusionBimodule.equiv N).injective (hp.trans (map_zero _).symm)
      have h1 : (((regularBimod.equiv ℂ ↥N).symm p.1 : ↥N) : M) = 0 := by
        have h := congrArg E hp'
        rwa [map_add, kerBimod.map_val, add_zero, hE1 _ (SetLike.coe_mem _), map_zero] at h
      rw [h1, zero_add] at hp'
      exact Prod.ext ((AddEquiv.map_eq_zero_iff _).1 (Subtype.ext h1))
        (kerBimod.val_injective _ (hp'.trans (map_zero _).symm))
    · intro m
      obtain ⟨m, rfl⟩ := (inclusionBimodule.equiv N).surjective m
      refine ⟨(regularBimod.equiv ℂ ↥N ⟨E m, hEN m⟩, kerBimod.mk (AlgHom.id ℂ ↥N) (m - E m)
        (by rw [map_sub, hE1 _ (hEN m), sub_self])), ?_⟩
      rw [hg, AddEquiv.symm_apply_apply, kerBimod.val_mk, add_sub_cancel]
  exact ⟨(LinearEquiv.ofBijective g.hom hbij).toModuleIso.symm⟩

end KerBimod

section TwistLaws

variable {N : Subalgebra ℂ M} {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N) {θ : ↥N ≃ₐ[ℂ] ↥N}
  {ι : Type} [Fintype ι] {u v t : ι → M}

/-- The twist maps the kernel of `E` into itself, twisting the left action of `N` by `θ` and the
right action by the inverse of `θ`. -/
theorem isKerTwist_fusionTwistₗ (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
    (ht : ∀ i, E (t i) = 0) (hbasis : ∀ y, E y = 0 → ∑ i, E (y * u i) * v i = y)
    (hT2 : ∀ k, ∀ n : ↥N, fusionTwist N E hEN θ u t (v k * n) = t k * (θ.symm n : ↥N)) :
    IsKerTwist N E (θ : ↥N →ₐ[ℂ] ↥N) (θ.symm : ↥N →ₐ[ℂ] ↥N) (fusionTwistₗ N E hEN θ u t) where
  map_ker y _ := by rw [fusionTwistₗ_apply, map_fusionTwist hEN θ u t hEl ht]
  map_mul_left a y _ := by
    rw [fusionTwistₗ_apply, fusionTwistₗ_apply, fusionTwist_mul_left hEN θ u t hEl]
    rfl
  map_mul_right y hy n := by
    rw [fusionTwistₗ_apply, fusionTwistₗ_apply, fusionTwist_mul_right hEN hEl hbasis hT2 hy]
    rfl

end TwistLaws

end Subfactor
