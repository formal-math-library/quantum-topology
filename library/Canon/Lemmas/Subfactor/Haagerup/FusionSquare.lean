import Canon.Subfactor.BimodCat
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Data.Complex.Basic

/-!
# The tensor square of the kernel of a conditional expectation

Let `E` be a conditional expectation of a complex algebra `M` onto a subalgebra `N`, and let `Y`
be the kernel of `E`, a bimodule over `N`. A pairing `P` on the kernel with values in the kernel
that is balanced over `N`, linear over `N` on the left and twisted by a map `ρ` of `N` on the
right is a morphism of bimodules from `Y ⊗ Y` to the kernel with its right action twisted by `ρ`.
When `Y` has a finite left basis over `N`, three such pairings together with `y ⊗ y' ↦ E (y y')`
decompose `Y ⊗ Y` into the unit object and three twisted copies of the kernel, as soon as finitely
many elements invert them on the generators `v_k ⊗ v_l`.

## Main results

* `Subfactor.bimodTensor.homOfBalanced`: the morphism of bimodules out of a tensor product
  induced by a balanced biadditive map that respects the two outer actions.
* `Subfactor.nonempty_iso_biprod_biprod_of_bijective`: a module with four jointly bijective
  linear maps is the direct sum of their targets.
* `Subfactor.exists_tensor_hom_unit_of_expectation`, `Subfactor.exists_tensor_hom_of_pairing`:
  the morphisms out of `Y ⊗ Y` given by `E (y y')` and by a twisted pairing.
* `Subfactor.tensor_kernel_induction`: `Y ⊗ Y` is generated over `N` on the left by the classes
  `v_k ⊗ v_l` of a finite left basis.
* `Subfactor.tensor_kernel_bijective`, `Subfactor.nonempty_tensor_iso_of_pairings`: the
  decomposition of `Y ⊗ Y`.
-/

open CategoryTheory MonoidalCategory Limits TensorProduct MulOpposite ModuleCat.Algebra

namespace Subfactor

universe w u

section Balanced

variable {k : Type w} [CommRing k] {A B C : Type u} [Ring A] [Ring B] [Ring C]
  [Algebra k A] [Algebra k B] [Algebra k C]
  {X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)} {Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)}
  {Z : ModuleCat.{u} (A ⊗[k] Cᵐᵒᵖ)}

/-- A biadditive map on `X × Y` that is balanced over `B` is balanced over the ground ring. -/
theorem bimodTensor.base_smul_balanced {P : Type u} [AddCommGroup P] (f : X →+ Y →+ P)
    (hf : ∀ (x : X) (b : B) (y : Y),
      f (((1 : A) ⊗ₜ[k] op b) • x) y = f x ((b ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • y))
    (c : k) (x : X) (y : Y) : f (c • x) y = f x (c • y) := by
  have h1 : c • x = ((1 : A) ⊗ₜ[k] op (algebraMap k B c)) • x := by
    rw [bimodTensor.base_smul_def, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
    rfl
  have h2 : c • y = (algebraMap k B c ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • y := by
    rw [bimodTensor.base_smul_def, Algebra.TensorProduct.algebraMap_apply]
  rw [h1, h2, hf]

/-- The morphism of bimodules out of `X ⊗_B Y` induced by a biadditive map that is balanced over
`B` and respects the left action of `A` and the right action of `C`. -/
noncomputable def bimodTensor.homOfBalanced (f : X →+ Y →+ Z)
    (hf : ∀ (x : X) (b : B) (y : Y),
      f (((1 : A) ⊗ₜ[k] op b) • x) y = f x ((b ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • y))
    (hact : ∀ (a : A) (c : Cᵐᵒᵖ) (x : X) (y : Y),
      f ((a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • x) (((1 : B) ⊗ₜ[k] c) • y) = (a ⊗ₜ[k] c) • f x y) :
    bimodTensor X Y ⟶ Z :=
  bimodTensor.homOfPure
    (bimodTensor.liftAddHom f (bimodTensor.base_smul_balanced f hf) hf)
    (fun a c t => by
      induction t using bimodTensor.induction with
      | h x y =>
        rw [bimodTensor.smul_tmul, bimodTensor.liftAddHom_tmul, bimodTensor.liftAddHom_tmul,
          hact]
      | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add])

/-- On a pure tensor of `x` and `y`, the morphism `bimodTensor.homOfBalanced f hf hact` is `f x y`.
-/
@[simp] theorem bimodTensor.homOfBalanced_tmul (f : X →+ Y →+ Z)
    (hf : ∀ (x : X) (b : B) (y : Y),
      f (((1 : A) ⊗ₜ[k] op b) • x) y = f x ((b ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • y))
    (hact : ∀ (a : A) (c : Cᵐᵒᵖ) (x : X) (y : Y),
      f ((a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • x) (((1 : B) ⊗ₜ[k] c) • y) = (a ⊗ₜ[k] c) • f x y)
    (x : X) (y : Y) :
    (bimodTensor.homOfBalanced f hf hact).hom (bimodTensor.tmul x y) = f x y :=
  bimodTensor.liftAddHom_tmul f (bimodTensor.base_smul_balanced f hf) hf x y

end Balanced

section Four

variable {R : Type w} [Ring R]

/-- A module with four linear maps that are jointly bijective is the direct sum of their
targets. -/
theorem nonempty_iso_biprod_biprod_of_bijective {W X₀ X₁ X₂ X₃ : ModuleCat.{u} R} (f₀ : W ⟶ X₀)
    (f₁ : W ⟶ X₁) (f₂ : W ⟶ X₂) (f₃ : W ⟶ X₃)
    (h : Function.Bijective fun w : W => ((f₀.hom w, f₁.hom w), (f₂.hom w, f₃.hom w))) :
    Nonempty (W ≅ (X₀ ⊞ X₁) ⊞ (X₂ ⊞ X₃)) := by
  let e : W ≃ₗ[R] (X₀ × X₁) × (X₂ × X₃) :=
    LinearEquiv.ofBijective ((f₀.hom.prod f₁.hom).prod (f₂.hom.prod f₃.hom)) h
  exact ⟨e.toModuleIso ≪≫
    (ModuleCat.biprodIsoProd (ModuleCat.of R (X₀ × X₁)) (ModuleCat.of R (X₂ × X₃))).symm ≪≫
    biprod.mapIso (ModuleCat.biprodIsoProd X₀ X₁).symm (ModuleCat.biprodIsoProd X₂ X₃).symm⟩

end Four

section Square

variable {M : Type u} [Ring M] [Algebra ℂ M]

/-- The morphism from the tensor square of the kernel of a conditional expectation `E` onto `N`
to the unit object: `y ⊗ y' ↦ E (y y')`. -/
theorem exists_tensor_hom_unit_of_expectation (N : Subalgebra ℂ M) (E : M →ₗ[ℂ] M)
    (hEN : ∀ x, E x ∈ N) (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
    (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a) {Y : BimodCatB ℂ ↥N}
    (j : Y ≃+ LinearMap.ker E)
    (hj : ∀ (a : ↥N) (b : (↥N)ᵐᵒᵖ) (y : Y),
      (j ((a ⊗ₜ[ℂ] b) • y) : M) = a * j y * (unop b : ↥N)) :
    ∃ Φ : Y ⊗ Y ⟶ 𝟙_ (BimodCatB ℂ ↥N), ∀ y y' : Y,
      (((regularBimod.equiv ℂ ↥N).symm (Φ.hom (bimodTensor.tmul y y')) : ↥N) : M) =
        E (j y * j y') := by
  let f : Y →+ Y →+ regularBimod ℂ ↥N :=
    AddMonoidHom.mk' (fun y => AddMonoidHom.mk'
      (fun y' => regularBimod.equiv ℂ ↥N ⟨E (j y * j y'), hEN _⟩)
      (fun y' y'' => by
        rw [← map_add]
        congr 1
        exact Subtype.ext (by simp [mul_add])))
      (fun y y'' => AddMonoidHom.ext fun y' => by
        show regularBimod.equiv ℂ ↥N _ = regularBimod.equiv ℂ ↥N _ + regularBimod.equiv ℂ ↥N _
        rw [← map_add]
        congr 1
        exact Subtype.ext (by simp [add_mul]))
  have hf : ∀ (x : Y) (b : ↥N) (y : Y),
      f (((1 : ↥N) ⊗ₜ[ℂ] op b) • x) y = f x ((b ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • y) := fun x b y => by
    show regularBimod.equiv ℂ ↥N _ = regularBimod.equiv ℂ ↥N _
    congr 1
    exact Subtype.ext (by simp [hj, mul_assoc])
  have hact : ∀ (a : ↥N) (c : (↥N)ᵐᵒᵖ) (x y : Y),
      f ((a ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • x) (((1 : ↥N) ⊗ₜ[ℂ] c) • y) = (a ⊗ₜ[ℂ] c) • f x y :=
    fun a c x y => by
      show regularBimod.equiv ℂ ↥N _ = (a ⊗ₜ[ℂ] c) • regularBimod.equiv ℂ ↥N _
      rw [regularBimod.smul_equiv]
      congr 1
      refine Subtype.ext ?_
      simp only [hj, unop_one, OneMemClass.coe_one, mul_one, one_mul, Subalgebra.coe_mul]
      rw [mul_assoc, hEl _ a.2, ← mul_assoc, hEr _ (unop c).2, mul_assoc]
  refine ⟨bimodTensor.homOfBalanced (k := ℂ) (A := ↥N) (B := ↥N) (C := ↥N) (X := Y) (Y := Y) f
    hf hact, fun y y' => ?_⟩
  exact (congrArg (fun z => (((regularBimod.equiv ℂ ↥N).symm z : ↥N) : M))
    (bimodTensor.homOfBalanced_tmul (k := ℂ) (A := ↥N) (B := ↥N) (C := ↥N) (X := Y) (Y := Y) f
      hf hact y y')).trans
    (congrArg Subtype.val (AddEquiv.symm_apply_apply (regularBimod.equiv ℂ ↥N) _))

/-- The morphism out of the tensor square of the kernel of a conditional expectation `E` onto
`N` induced by a pairing `P` on `M` with values in the kernel: biadditive, linear over `N` on the
left, balanced over `N`, and twisted by `ρ` on the right, with values in a bimodule `Z` on the
kernel whose right action is twisted by `ρ`. -/
theorem exists_tensor_hom_of_pairing (N : Subalgebra ℂ M) (E : M →ₗ[ℂ] M) {Y Z : BimodCatB ℂ ↥N}
    (j : Y ≃+ LinearMap.ker E)
    (hj : ∀ (a : ↥N) (b : (↥N)ᵐᵒᵖ) (y : Y),
      (j ((a ⊗ₜ[ℂ] b) • y) : M) = a * j y * (unop b : ↥N))
    (jZ : Z ≃+ LinearMap.ker E) (ρ : ↥N → ↥N)
    (hjZ : ∀ (a : ↥N) (b : (↥N)ᵐᵒᵖ) (z : Z),
      (jZ ((a ⊗ₜ[ℂ] b) • z) : M) = a * jZ z * (ρ (unop b) : ↥N))
    (P : M → M → M) (hPE : ∀ y y', E (P y y') = 0)
    (hPadd : ∀ x y y', P (x + y) y' = P x y' + P y y')
    (hPadd' : ∀ y x' y', P y (x' + y') = P y x' + P y y')
    (hPl : ∀ (n : ↥N) (y y' : M), P (n * y) y' = n * P y y')
    (hPb : ∀ (n : ↥N) (y y' : M), E y = 0 → P (y * n) y' = P y (n * y'))
    (hPr : ∀ (n : ↥N) (y y' : M), E y' = 0 → P y (y' * n) = P y y' * (ρ n : ↥N)) :
    ∃ Φ : Y ⊗ Y ⟶ Z, ∀ y y' : Y,
      (jZ (Φ.hom (bimodTensor.tmul y y')) : M) = P (j y) (j y') := by
  let f : Y →+ Y →+ Z :=
    AddMonoidHom.mk' (fun y => AddMonoidHom.mk'
      (fun y' => jZ.symm ⟨P (j y) (j y'), hPE _ _⟩)
      (fun y' y'' => by
        rw [← map_add]
        congr 1
        exact Subtype.ext (by simp [hPadd']))
      )
      (fun y y'' => AddMonoidHom.ext fun y' => by
        show jZ.symm _ = jZ.symm _ + jZ.symm _
        rw [← map_add]
        congr 1
        exact Subtype.ext (by simp [hPadd]))
  have hf : ∀ (x : Y) (b : ↥N) (y : Y),
      f (((1 : ↥N) ⊗ₜ[ℂ] op b) • x) y = f x ((b ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • y) := fun x b y => by
    show jZ.symm _ = jZ.symm _
    congr 1
    refine Subtype.ext ?_
    simp only [hj, unop_one, OneMemClass.coe_one, mul_one, one_mul, unop_op]
    exact hPb b _ _ (j x).2
  have hact : ∀ (a : ↥N) (c : (↥N)ᵐᵒᵖ) (x y : Y),
      f ((a ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • x) (((1 : ↥N) ⊗ₜ[ℂ] c) • y) = (a ⊗ₜ[ℂ] c) • f x y :=
    fun a c x y => by
      apply jZ.injective
      refine Subtype.ext ?_
      rw [hjZ]
      show ((jZ (jZ.symm _) : LinearMap.ker E) : M) =
        a * ((jZ (jZ.symm _) : LinearMap.ker E) : M) * _
      rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
      simp only [hj, unop_one, OneMemClass.coe_one, mul_one, one_mul]
      rw [hPl, hPr _ _ _ (j y).2, mul_assoc]
  refine ⟨bimodTensor.homOfBalanced (k := ℂ) (A := ↥N) (B := ↥N) (C := ↥N) (X := Y) (Y := Y) f
    hf hact, fun y y' => ?_⟩
  exact (congrArg (fun z => ((jZ z : LinearMap.ker E) : M))
    (bimodTensor.homOfBalanced_tmul (k := ℂ) (A := ↥N) (B := ↥N) (C := ↥N) (X := Y) (Y := Y) f
      hf hact y y')).trans
    (congrArg Subtype.val (AddEquiv.apply_symm_apply jZ _))

/-- An additive map of `M` onto a bimodule on the kernel of a conditional expectation `E` onto
`N`, `x ↦ x - E x`: it inverts the identification on the kernel and it is linear over `N` on both
sides. -/
theorem exists_addMonoidHom_kernel (N : Subalgebra ℂ M) (E : M →ₗ[ℂ] M) (hEN : ∀ x, E x ∈ N)
    (hE1 : ∀ a ∈ N, E a = a) (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
    (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a) {Y : BimodCatB ℂ ↥N} (j : Y ≃+ LinearMap.ker E)
    (hj : ∀ (a : ↥N) (b : (↥N)ᵐᵒᵖ) (y : Y),
      (j ((a ⊗ₜ[ℂ] b) • y) : M) = a * j y * (unop b : ↥N)) :
    ∃ ĵ : M →+ Y, (∀ x, E x = 0 → (j (ĵ x) : M) = x) ∧
      (∀ (n : ↥N) (x : M), ĵ (n * x) = (n ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • ĵ x) ∧
      ∀ (n : ↥N) (x : M), ĵ (x * n) = ((1 : ↥N) ⊗ₜ[ℂ] op n) • ĵ x := by
  have hEE : ∀ x, (LinearMap.id - E : M →ₗ[ℂ] M) x ∈ LinearMap.ker E := fun x => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hE1 _ (hEN x),
      sub_self]
  let ĵ : M →+ Y := j.symm.toAddMonoidHom.comp
    ((LinearMap.codRestrict (LinearMap.ker E) (LinearMap.id - E) hEE).toAddMonoidHom)
  have hĵ : ∀ x, ((j (ĵ x) : LinearMap.ker E) : M) = x - E x := fun x => by simp [ĵ]
  refine ⟨ĵ, fun x hx => by rw [hĵ, hx, sub_zero], fun n x => ?_, fun n x => ?_⟩
  · exact j.injective (Subtype.ext (by
      rw [hj, hĵ, hĵ, unop_one, OneMemClass.coe_one, mul_one, hEl _ n.2, mul_sub]))
  · exact j.injective (Subtype.ext (by
      rw [hj, hĵ, hĵ, unop_op, OneMemClass.coe_one, one_mul, hEr _ n.2, sub_mul]))

/-- The tensor square of the kernel of a conditional expectation `E` onto `N`, with a finite
left basis `v` of the kernel over `N`, is generated over `N` on the left by the classes
`v_k ⊗ v_l`. -/
theorem tensor_kernel_induction (N : Subalgebra ℂ M) (E : M →ₗ[ℂ] M) (hEN : ∀ x, E x ∈ N)
    (hE1 : ∀ a ∈ N, E a = a) (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
    (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a) {ι : Type} [Fintype ι] (u v : ι → M)
    (hv : ∀ i, E (v i) = 0) (hbasis : ∀ y, E y = 0 → ∑ i, E (y * u i) * v i = y)
    {Y : BimodCatB ℂ ↥N} (j : Y ≃+ LinearMap.ker E)
    (hj : ∀ (a : ↥N) (b : (↥N)ᵐᵒᵖ) (y : Y),
      (j ((a ⊗ₜ[ℂ] b) • y) : M) = a * j y * (unop b : ↥N))
    {p : bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) Y.toModuleCat Y.toModuleCat → Prop}
    (hp : ∀ k l, p (bimodTensor.tmul (j.symm ⟨v k, hv k⟩) (j.symm ⟨v l, hv l⟩))) (h0 : p 0)
    (hadd : ∀ s t, p s → p t → p (s + t))
    (hsmul : ∀ (n : ↥N) t, p t → p ((n ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • t))
    (w : bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) Y.toModuleCat Y.toModuleCat) : p w := by
  obtain ⟨ĵ, hĵ, hĵl, hĵr⟩ := exists_addMonoidHom_kernel N E hEN hE1 hEl hEr j hj
  have hĵj : ∀ y : Y, ĵ (j y) = y := fun y => j.injective (Subtype.ext (hĵ _ (j y).2))
  have hĵv : ∀ k, ĵ (v k) = j.symm ⟨v k, hv k⟩ := fun k =>
    j.injective (Subtype.ext (by rw [AddEquiv.apply_symm_apply, hĵ _ (hv k)]))
  have hĵexp : ∀ x, E x = 0 →
      ĵ x = ∑ k, ((⟨E (x * u k), hEN _⟩ : ↥N) ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • ĵ (v k) := fun x hx => by
    conv_lhs => rw [← hbasis x hx]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => hĵl ⟨E (x * u k), hEN _⟩ (v k)
  have hsum : ∀ f : ι → bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) Y.toModuleCat Y.toModuleCat,
      (∀ i, p (f i)) → p (∑ i, f i) := fun f hf =>
    Finset.sum_induction f p hadd h0 fun i _ => hf i
  have htmul_sum : ∀ (x : Y) (s : ι → Y),
      bimodTensor.tmul (A := ↥N) (B := ↥N) (C := ↥N) x (∑ i, s i) =
        ∑ i, bimodTensor.tmul x (s i) := fun x s =>
    map_sum (AddMonoidHom.mk' (bimodTensor.tmul (A := ↥N) (B := ↥N) (C := ↥N) x)
      (bimodTensor.tmul_add x)) s Finset.univ
  have hsum_tmul : ∀ (s : ι → Y) (y : Y),
      bimodTensor.tmul (A := ↥N) (B := ↥N) (C := ↥N) (∑ i, s i) y =
        ∑ i, bimodTensor.tmul (s i) y := fun s y =>
    map_sum (AddMonoidHom.mk' (fun x => bimodTensor.tmul (A := ↥N) (B := ↥N) (C := ↥N) x y)
      (fun x x' => bimodTensor.add_tmul x x' y)) s Finset.univ
  have hvn : ∀ k (n : ↥N), E (v k * n) = 0 := fun k n => by rw [hEr _ n.2, hv, zero_mul]
  have h1 : ∀ k (n : ↥N) l, p (bimodTensor.tmul (ĵ (v k * n)) (ĵ (v l))) := fun k n l => by
    rw [hĵexp _ (hvn k n), hsum_tmul]
    refine hsum _ fun i => ?_
    rw [← bimodTensor.left_smul_tmul, hĵv, hĵv]
    exact hsmul _ _ (hp i l)
  have h2 : ∀ k (y' : Y), p (bimodTensor.tmul (ĵ (v k)) y') := fun k y' => by
    have e : bimodTensor.tmul (A := ↥N) (B := ↥N) (C := ↥N) (ĵ (v k)) y' =
        ∑ l, bimodTensor.tmul (ĵ (v k * ((⟨E (j y' * u l), hEN _⟩ : ↥N) : M))) (ĵ (v l)) := by
      conv_lhs => rw [← hĵj y', hĵexp _ (j y').2, htmul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [← bimodTensor.tmul_balanced, ← hĵr]
    rw [e]
    exact hsum _ fun l => h1 k _ l
  induction w using bimodTensor.induction with
  | h y y' =>
    have e : bimodTensor.tmul (A := ↥N) (B := ↥N) (C := ↥N) y y' =
        ∑ k, ((⟨E (j y * u k), hEN _⟩ : ↥N) ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) •
          bimodTensor.tmul (ĵ (v k)) y' := by
      conv_lhs => rw [← hĵj y, hĵexp _ (j y).2, hsum_tmul]
      exact Finset.sum_congr rfl fun k _ => (bimodTensor.left_smul_tmul _ _ _).symm
    rw [e]
    exact hsum _ fun k => hsmul _ _ (h2 k y')
  | hadd s t hs ht => exact hadd s t hs ht

/-- A pairing that is additive and linear over `N` in its first variable, on a combination with
coefficients in `N`. -/
private theorem sum_pairing_coeff (N : Subalgebra ℂ M) (Q : M → M → M)
    (hQadd : ∀ x y y', Q (x + y) y' = Q x y' + Q y y')
    (hQl : ∀ (n : ↥N) (y y' : M), Q (n * y) y' = n * Q y y')
    {ι : Type} [Fintype ι] (v a : ι → M) (b : Fin 3 → ι → ι → M) (n : ↥N)
    (m : Fin 3 → ι → ↥N) :
    ∑ i, Q (n * a i + ∑ g, ∑ l, m g l * b g l i) (v i) =
      n * ∑ i, Q (a i) (v i) + ∑ g, ∑ l, m g l * ∑ i, Q (b g l i) (v i) := by
  have hP : ∀ i, Q (n * a i + ∑ g, ∑ l, m g l * b g l i) (v i) =
      n * Q (a i) (v i) + ∑ g, ∑ l, m g l * Q (b g l i) (v i) := fun i => by
    let F : M →+ M := AddMonoidHom.mk' (fun x => Q x (v i)) (fun x y => hQadd x y (v i))
    have hF : ∀ x, F x = Q x (v i) := fun x => rfl
    rw [← hF, map_add, map_sum, hF, hQl]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => (hF _).trans (hQl _ _ _)
  simp only [hP, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => Finset.sum_comm

/-- The tensor square of the kernel `Y` of a conditional expectation `E` onto `N` is in
bijection with `N × Y × Y × Y` through `y ⊗ y' ↦ (E (y y'), P 0 y y', P 1 y y', P 2 y y')`, for
pairings `P g` and finite families `u`, `v`, `a`, `b` that give a left basis of the kernel and
invert this map on generators. -/
theorem tensor_kernel_bijective (N : Subalgebra ℂ M) (E : M →ₗ[ℂ] M) (hEN : ∀ x, E x ∈ N)
    (hE1 : ∀ a ∈ N, E a = a) (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
    (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a) (P : Fin 3 → M → M → M)
    (hPadd : ∀ g x y y', P g (x + y) y' = P g x y' + P g y y')
    (hPl : ∀ g (n : ↥N) (y y' : M), P g (n * y) y' = n * P g y y')
    {ι : Type} [Fintype ι] (u v a : ι → M) (b : Fin 3 → ι → ι → M)
    (hv : ∀ i, E (v i) = 0) (ha : ∀ i, E (a i) = 0) (hb : ∀ g l i, E (b g l i) = 0)
    (hbasis : ∀ y, E y = 0 → ∑ i, E (y * u i) * v i = y)
    (ha0 : ∑ i, E (a i * v i) = 1) (ha1 : ∀ g, ∑ i, P g (a i) (v i) = 0)
    (hb0 : ∀ g l, ∑ i, E (b g l i * v i) = 0)
    (hb1 : ∀ g l g', ∑ i, P g' (b g l i) (v i) = if g = g' then v l else 0)
    (hinv : ∀ k j i, E (v k * v j) * a i + ∑ g, ∑ l, E (P g (v k) (v j) * u l) * b g l i =
      v k * E (v j * u i))
    {Y : BimodCatB ℂ ↥N} (j : Y ≃+ LinearMap.ker E)
    (hj : ∀ (a : ↥N) (b : (↥N)ᵐᵒᵖ) (y : Y),
      (j ((a ⊗ₜ[ℂ] b) • y) : M) = a * j y * (unop b : ↥N))
    (ν : bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) Y.toModuleCat Y.toModuleCat →+ ↥N)
    (val : Fin 3 → bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) Y.toModuleCat Y.toModuleCat →+ M)
    (hν : ∀ y y' : Y, (ν (bimodTensor.tmul y y') : M) = E (j y * j y'))
    (hνl : ∀ (n : ↥N) w, ν ((n ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • w) = n * ν w)
    (hval : ∀ g (y y' : Y), val g (bimodTensor.tmul y y') = P g (j y) (j y'))
    (hvall : ∀ g (n : ↥N) w, val g ((n ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • w) = n * val g w) :
    (∀ w w', ν w = ν w' → (∀ g, val g w = val g w') → w = w') ∧
      ∀ (n : ↥N) (z : Fin 3 → M), (∀ g, E (z g) = 0) → ∃ w, ν w = n ∧ ∀ g, val g w = z g := by
  classical
  obtain ⟨ĵ, hĵ, hĵl, hĵr⟩ := exists_addMonoidHom_kernel N E hEN hE1 hEl hEr j hj
  have hĵv : ∀ k, j.symm ⟨v k, hv k⟩ = ĵ (v k) := fun k =>
    j.injective (Subtype.ext (by rw [AddEquiv.apply_symm_apply, hĵ _ (hv k)]))
  -- the inverse
  let c : ↥N → (Fin 3 → M) → ι → M :=
    fun n z i => n * a i + ∑ g, ∑ l, ((⟨E (z g * u l), hEN _⟩ : ↥N) : M) * b g l i
  have hcE : ∀ n z i, E (c n z i) = 0 := fun n z i => by
    simp only [c, map_add, map_sum]
    rw [hEl _ n.2, ha, mul_zero, zero_add]
    refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun l _ => ?_
    rw [hEl _ (hEN _), hb, mul_zero]
  let inv : ↥N → (Fin 3 → M) →
      bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) Y.toModuleCat Y.toModuleCat :=
    fun n z => ∑ i, bimodTensor.tmul (ĵ (c n z i)) (ĵ (v i))
  -- the components of the inverse
  have hA0 : ∀ n z, ν (inv n z) = n := fun n z => by
    refine Subtype.ext ?_
    show ((ν (∑ i, bimodTensor.tmul (ĵ (c n z i)) (ĵ (v i))) : ↥N) : M) = n
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    simp only [hν, hĵ _ (hcE n z _), hĵ _ (hv _)]
    rw [sum_pairing_coeff N (fun y y' => E (y * y')) (fun x y y' => by rw [add_mul, map_add])
      (fun n y y' => by rw [mul_assoc, hEl _ n.2]), ha0, mul_one]
    simp [hb0]
  have hA : ∀ n z, (∀ g, E (z g) = 0) → ∀ g', val g' (inv n z) = z g' := fun n z hz g' => by
    show val g' (∑ i, bimodTensor.tmul (ĵ (c n z i)) (ĵ (v i))) = z g'
    rw [map_sum]
    simp only [hval, hĵ _ (hcE n z _), hĵ _ (hv _)]
    rw [sum_pairing_coeff N (P g') (hPadd g') (hPl g'), ha1, mul_zero, zero_add]
    simp only [hb1, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact hbasis _ (hz g')
  -- the inverse is additive and linear over `N` on the left
  have hinv_add : ∀ n n' z z', inv (n + n') (z + z') = inv n z + inv n' z' := fun n n' z z' => by
    have hc : ∀ i, c (n + n') (z + z') i = c n z i + c n' z' i := fun i => by
      simp only [c, Pi.add_apply, Subalgebra.coe_add, add_mul, map_add, Finset.sum_add_distrib]
      abel
    simp only [inv, hc, map_add, bimodTensor.add_tmul, Finset.sum_add_distrib]
  have hinv_smul : ∀ (n' n : ↥N) z,
      inv (n' * n) (fun g => n' * z g) = (n' ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • inv n z := fun n' n z => by
    have hc : ∀ i, c (n' * n) (fun g => n' * z g) i = n' * c n z i := fun i => by
      simp only [c, Subalgebra.coe_mul, mul_add, Finset.mul_sum]
      congr 1
      · rw [mul_assoc]
      · refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun l _ => ?_
        rw [mul_assoc (n' : M), hEl _ n'.2, mul_assoc]
    simp only [inv, hc, hĵl, Finset.smul_sum, bimodTensor.left_smul_tmul]
  let K : bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) Y.toModuleCat Y.toModuleCat →+
      bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) Y.toModuleCat Y.toModuleCat :=
    AddMonoidHom.mk' (fun w => inv (ν w) (fun g => val g w)) (fun w w' => by
      rw [← hinv_add, map_add]
      congr 1
      funext g
      simp)
  have hK_smul : ∀ (n : ↥N) w, K ((n ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • w) =
      (n ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • K w := fun n w => by
    show inv (ν _) (fun g => val g _) = _ • inv (ν w) (fun g => val g w)
    rw [← hinv_smul, hνl]
    congr 1
    funext g
    exact hvall g n w
  -- the composite is the identity on generators, hence the identity
  have hK_gen : ∀ k l, K (bimodTensor.tmul (j.symm ⟨v k, hv k⟩) (j.symm ⟨v l, hv l⟩)) =
      bimodTensor.tmul (j.symm ⟨v k, hv k⟩) (j.symm ⟨v l, hv l⟩) := fun k l => by
    have hc : ∀ i, c (ν (bimodTensor.tmul (ĵ (v k)) (ĵ (v l))))
        (fun g => val g (bimodTensor.tmul (ĵ (v k)) (ĵ (v l)))) i = v k * E (v l * u i) :=
      fun i => by
        simp only [c, hval, hν, hĵ _ (hv _)]
        exact hinv k l i
    rw [hĵv, hĵv]
    show inv _ _ = _
    simp only [inv, hc]
    have hexp : ĵ (v l) =
        ∑ i, ((⟨E (v l * u i), hEN _⟩ : ↥N) ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • ĵ (v i) := by
      conv_lhs => rw [← hbasis (v l) (hv l)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => hĵl ⟨E (v l * u i), hEN _⟩ (v i)
    have htmul_sum : ∀ s : ι → Y,
        bimodTensor.tmul (A := ↥N) (B := ↥N) (C := ↥N) (ĵ (v k)) (∑ i, s i) =
          ∑ i, bimodTensor.tmul (ĵ (v k)) (s i) := fun s =>
      map_sum (AddMonoidHom.mk' (bimodTensor.tmul (A := ↥N) (B := ↥N) (C := ↥N) (ĵ (v k)))
        (bimodTensor.tmul_add _)) s Finset.univ
    conv_rhs => rw [hexp, htmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← bimodTensor.tmul_balanced]
    congr 1
    exact hĵr ⟨E (v l * u i), hEN _⟩ (v k)
  have hB : ∀ w, K w = w :=
    tensor_kernel_induction N E hEN hE1 hEl hEr u v hv hbasis j hj hK_gen (map_zero K)
      (fun s t hs ht => by rw [map_add, hs, ht]) (fun n t ht => by rw [hK_smul, ht])
  refine ⟨fun w w' h0 h => ?_, fun n z hz => ⟨inv n z, hA0 n z, hA n z hz⟩⟩
  rw [← hB w, ← hB w']
  show inv (ν w) (fun g => val g w) = inv (ν w') (fun g => val g w')
  rw [h0, funext h]

/-- **The tensor square of the kernel of a conditional expectation.** Let `E` be a conditional
expectation of `M` onto the subalgebra `N`, let `Y` be the kernel of `E` as a bimodule over `N`,
and let `Z₀`, `Z₁`, `Z₂` be bimodules on the kernel whose right actions are twisted by `ρ 0`,
`ρ 1`, `ρ 2`. Let `P 0`, `P 1`, `P 2` be pairings on `M` with values in the kernel, biadditive,
linear over `N` on the left, balanced over `N` and twisted by `ρ g` on the right. If finite
families `u`, `v`, `a`, `b` give a left basis of the kernel and invert
`y ⊗ y' ↦ (E (y y'), P 0 y y', P 1 y y', P 2 y y')` on generators, then `Y ⊗ Y` is the direct sum
of the unit object and of `Z₀`, `Z₁`, `Z₂`. -/
theorem nonempty_tensor_iso_of_pairings (N : Subalgebra ℂ M) (E : M →ₗ[ℂ] M) (hEN : ∀ x, E x ∈ N)
    (hE1 : ∀ a ∈ N, E a = a) (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
    (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a)
    (ρ : Fin 3 → ↥N → ↥N) (P : Fin 3 → M → M → M)
    (hPE : ∀ g y y', E (P g y y') = 0)
    (hPadd : ∀ g x y y', P g (x + y) y' = P g x y' + P g y y')
    (hPadd' : ∀ g y x' y', P g y (x' + y') = P g y x' + P g y y')
    (hPl : ∀ g (n : ↥N) (y y' : M), P g (n * y) y' = n * P g y y')
    (hPb : ∀ g (n : ↥N) (y y' : M), E y = 0 → P g (y * n) y' = P g y (n * y'))
    (hPr : ∀ g (n : ↥N) (y y' : M), E y' = 0 → P g y (y' * n) = P g y y' * (ρ g n : ↥N))
    {ι : Type} [Fintype ι] (u v a : ι → M) (b : Fin 3 → ι → ι → M)
    (hv : ∀ i, E (v i) = 0) (ha : ∀ i, E (a i) = 0) (hb : ∀ g l i, E (b g l i) = 0)
    (hbasis : ∀ y, E y = 0 → ∑ i, E (y * u i) * v i = y)
    (ha0 : ∑ i, E (a i * v i) = 1) (ha1 : ∀ g, ∑ i, P g (a i) (v i) = 0)
    (hb0 : ∀ g l, ∑ i, E (b g l i * v i) = 0)
    (hb1 : ∀ g l g', ∑ i, P g' (b g l i) (v i) = if g = g' then v l else 0)
    (hinv : ∀ k j i, E (v k * v j) * a i + ∑ g, ∑ l, E (P g (v k) (v j) * u l) * b g l i =
      v k * E (v j * u i))
    {Y Z₀ Z₁ Z₂ : BimodCatB ℂ ↥N} (j : Y ≃+ LinearMap.ker E)
    (hj : ∀ (a : ↥N) (b : (↥N)ᵐᵒᵖ) (y : Y),
      (j ((a ⊗ₜ[ℂ] b) • y) : M) = a * j y * (unop b : ↥N))
    (j₀ : Z₀ ≃+ LinearMap.ker E)
    (hj₀ : ∀ (a : ↥N) (b : (↥N)ᵐᵒᵖ) (z : Z₀),
      (j₀ ((a ⊗ₜ[ℂ] b) • z) : M) = a * j₀ z * (ρ 0 (unop b) : ↥N))
    (j₁ : Z₁ ≃+ LinearMap.ker E)
    (hj₁ : ∀ (a : ↥N) (b : (↥N)ᵐᵒᵖ) (z : Z₁),
      (j₁ ((a ⊗ₜ[ℂ] b) • z) : M) = a * j₁ z * (ρ 1 (unop b) : ↥N))
    (j₂ : Z₂ ≃+ LinearMap.ker E)
    (hj₂ : ∀ (a : ↥N) (b : (↥N)ᵐᵒᵖ) (z : Z₂),
      (j₂ ((a ⊗ₜ[ℂ] b) • z) : M) = a * j₂ z * (ρ 2 (unop b) : ↥N)) :
    Nonempty (Y ⊗ Y ≅ (𝟙_ (BimodCatB ℂ ↥N) ⊞ Z₀) ⊞ (Z₁ ⊞ Z₂)) := by
  obtain ⟨Φu, hΦu⟩ : ∃ Φ : bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) Y.toModuleCat
      Y.toModuleCat ⟶ regularBimod ℂ ↥N, ∀ y y' : Y,
      (((regularBimod.equiv ℂ ↥N).symm (Φ.hom (bimodTensor.tmul y y')) : ↥N) : M) =
        E (j y * j y') := exists_tensor_hom_unit_of_expectation N E hEN hEl hEr j hj
  obtain ⟨Φ₀, hΦ₀⟩ : ∃ Φ : bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) Y.toModuleCat
      Y.toModuleCat ⟶ Z₀.toModuleCat, ∀ y y' : Y,
      (j₀ (Φ.hom (bimodTensor.tmul y y')) : M) = P 0 (j y) (j y') :=
    exists_tensor_hom_of_pairing N E j hj j₀ (ρ 0) hj₀ (P 0) (hPE 0) (hPadd 0) (hPadd' 0) (hPl 0)
      (hPb 0) (hPr 0)
  obtain ⟨Φ₁, hΦ₁⟩ : ∃ Φ : bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) Y.toModuleCat
      Y.toModuleCat ⟶ Z₁.toModuleCat, ∀ y y' : Y,
      (j₁ (Φ.hom (bimodTensor.tmul y y')) : M) = P 1 (j y) (j y') :=
    exists_tensor_hom_of_pairing N E j hj j₁ (ρ 1) hj₁ (P 1) (hPE 1) (hPadd 1) (hPadd' 1) (hPl 1)
      (hPb 1) (hPr 1)
  obtain ⟨Φ₂, hΦ₂⟩ : ∃ Φ : bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) Y.toModuleCat
      Y.toModuleCat ⟶ Z₂.toModuleCat, ∀ y y' : Y,
      (j₂ (Φ.hom (bimodTensor.tmul y y')) : M) = P 2 (j y) (j y') :=
    exists_tensor_hom_of_pairing N E j hj j₂ (ρ 2) hj₂ (P 2) (hPE 2) (hPadd 2) (hPadd' 2) (hPl 2)
      (hPb 2) (hPr 2)
  -- the four components, with values in `N` and in `M`
  let ν : bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) Y.toModuleCat Y.toModuleCat →+ ↥N :=
    (regularBimod.equiv ℂ ↥N).symm.toAddMonoidHom.comp Φu.hom.toAddMonoidHom
  let val : Fin 3 →
      bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) Y.toModuleCat Y.toModuleCat →+ M :=
    ![(LinearMap.ker E).subtype.toAddMonoidHom.comp (j₀.toAddMonoidHom.comp Φ₀.hom.toAddMonoidHom),
      (LinearMap.ker E).subtype.toAddMonoidHom.comp (j₁.toAddMonoidHom.comp Φ₁.hom.toAddMonoidHom),
      (LinearMap.ker E).subtype.toAddMonoidHom.comp (j₂.toAddMonoidHom.comp Φ₂.hom.toAddMonoidHom)]
  have hνl : ∀ (n : ↥N) w, ν ((n ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • w) = n * ν w := fun n w => by
    show (regularBimod.equiv ℂ ↥N).symm (Φu.hom _) = n * (regularBimod.equiv ℂ ↥N).symm (Φu.hom w)
    rw [map_smul, regularBimod.equiv_symm_smul, unop_one, mul_one]
  have hval : ∀ g (y y' : Y), val g (bimodTensor.tmul y y') = P g (j y) (j y') := by
    intro g
    fin_cases g
    · exact hΦ₀
    · exact hΦ₁
    · exact hΦ₂
  have hone : ∀ {Z : BimodCatB ℂ ↥N} (jZ : Z ≃+ LinearMap.ker E) (ρ' : ↥N → ↥N)
      (_ : ∀ (a : ↥N) (b : (↥N)ᵐᵒᵖ) (z : Z),
        (jZ ((a ⊗ₜ[ℂ] b) • z) : M) = a * jZ z * (ρ' (unop b) : ↥N)) (n : ↥N) (z : Z),
      (jZ ((n ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • z) : M) = n * jZ z := by
    intro Z jZ ρ' hjZ n z
    have h1 := hjZ 1 1 z
    rw [← Algebra.TensorProduct.one_def, one_smul, OneMemClass.coe_one, one_mul] at h1
    rw [hjZ, mul_assoc, ← h1]
  have hvall : ∀ g (n : ↥N) w, val g ((n ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • w) = n * val g w := by
    intro g n w
    fin_cases g
    · show ((j₀ (Φ₀.hom _) : LinearMap.ker E) : M) = n * ((j₀ (Φ₀.hom w) : LinearMap.ker E) : M)
      rw [map_smul, hone j₀ (ρ 0) hj₀]
    · show ((j₁ (Φ₁.hom _) : LinearMap.ker E) : M) = n * ((j₁ (Φ₁.hom w) : LinearMap.ker E) : M)
      rw [map_smul, hone j₁ (ρ 1) hj₁]
    · show ((j₂ (Φ₂.hom _) : LinearMap.ker E) : M) = n * ((j₂ (Φ₂.hom w) : LinearMap.ker E) : M)
      rw [map_smul, hone j₂ (ρ 2) hj₂]
  obtain ⟨hinj, hsurj⟩ := tensor_kernel_bijective N E hEN hE1 hEl hEr P hPadd hPl u v a b hv ha hb
    hbasis ha0 ha1 hb0 hb1 hinv j hj ν val hΦu hνl hval hvall
  -- the four morphisms are jointly bijective
  refine nonempty_iso_biprod_biprod_of_bijective Φu Φ₀ Φ₁ Φ₂ ⟨fun w w' h => ?_, ?_⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
    refine hinj w w' (congrArg (regularBimod.equiv ℂ ↥N).symm h0) fun g => ?_
    fin_cases g
    · exact congrArg (fun z => ((j₀ z : LinearMap.ker E) : M)) h1
    · exact congrArg (fun z => ((j₁ z : LinearMap.ker E) : M)) h2
    · exact congrArg (fun z => ((j₂ z : LinearMap.ker E) : M)) h3
  · rintro ⟨⟨n, z₀⟩, z₁, z₂⟩
    obtain ⟨w, hw0, hw⟩ := hsurj ((regularBimod.equiv ℂ ↥N).symm n)
      ![((j₀ z₀ : LinearMap.ker E) : M), j₁ z₁, j₂ z₂] (by
        intro g
        fin_cases g
        · exact (j₀ z₀).2
        · exact (j₁ z₁).2
        · exact (j₂ z₂).2)
    refine ⟨w, Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)⟩
    · exact (regularBimod.equiv ℂ ↥N).symm.injective hw0
    · exact j₀.injective (Subtype.ext (hw 0))
    · exact j₁.injective (Subtype.ext (hw 1))
    · exact j₂.injective (Subtype.ext (hw 2))

end Square

end Subfactor
