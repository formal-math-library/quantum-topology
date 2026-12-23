/-
The action of the quantized enveloping algebra on a weight representation.
-/
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Canon.Lemmas.FurtherNotions.AdicTwist.Free
import Canon.Lemmas.QuantumGroup.HadicRankOne
import Canon.Lemmas.QuantumGroup.HadicWeightRep
import Canon.Lemmas.QuantumGroup.QuantizedEnvelopingUhBEquiv
import Canon.Lemmas.QuantumGroup.UhWeightVector

/-!
# The action of the quantized enveloping algebra on a weight representation

A weight representation of the h-adic quantum group, for a form `B` on the dual of `𝔥`, is a module
over the quantized enveloping algebra `U_h(𝔤)` of Drinfeld and Jimbo, for the form on `𝔥` that
belongs to `B`: an element `x` of `𝔥` acts as `H x`, the generator `X_i⁺` as `E i e^{-h H_i / 4}`,
and `X_i⁻` as `(1 - q_i ^ (-2)) / h` times `F i e^{h H_i / 4}`.

## Main definitions

* `QuantumGroup.HadicWeightRep.IsEnvelopingDatum`: the data of `U_h(𝔤)` that belong to `B`.
* `QuantumGroup.HadicWeightRep.envelopingAction`: the action of `U_h(𝔤)`.

## Main results

* `QuantumGroup.HadicWeightRep.envelopingAction_E`: the operator `E i` in terms of the action.
* `QuantumGroup.HadicWeightRep.envelopingAction_F`: the operator `F i` in terms of the action.
* `QuantumGroup.HadicWeightRep.comp_envelopingAction`: the maps of weight representations commute
  with the action.
-/

open PowerSeries QuantumGroup.quantizedEnveloping

noncomputable section

namespace QuantumGroup.quantizedEnveloping

attribute [local instance] FurtherNotions.AdicTwist.isAdicComplete_of_free

variable {𝔥 I : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {B : LinearMap.BilinForm ℂ 𝔥} {H : I → 𝔥}
  {A : Matrix I I ℤ} {V W : Type*} [AddCommGroup V] [Module ℂ⟦X⟧ V] [Module.Free ℂ⟦X⟧ V]
  [Module.Finite ℂ⟦X⟧ V] [AddCommGroup W] [Module ℂ⟦X⟧ W] [Module.Free ℂ⟦X⟧ W]
  [Module.Finite ℂ⟦X⟧ W]

/-- A linear map that commutes with the action of the generators of `U_h(𝔤)` commutes with the
action of `U_h(𝔤)`. -/
theorem comp_eq_comp (ρ : Carrier B H A →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ V)
    (σ : Carrier B H A →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ W) (f : V →ₗ[ℂ⟦X⟧] W)
    (hc : ∀ a, f ∘ₗ ρ (cartan B H A a) = σ (cartan B H A a) ∘ₗ f)
    (hp : ∀ i, f ∘ₗ ρ (pos B H A i) = σ (pos B H A i) ∘ₗ f)
    (hm : ∀ i, f ∘ₗ ρ (neg B H A i) = σ (neg B H A i) ∘ₗ f) (u : Carrier B H A) :
    f ∘ₗ ρ u = σ u ∘ₗ f := by
  let T : (V × W) ≃ₗ[ℂ⟦X⟧] V × W := (LinearEquiv.refl _ V).skewProd (LinearEquiv.refl _ W) f
  let φ : Carrier B H A →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ (V × W) :=
    (LinearMap.prodMapAlgHom ℂ⟦X⟧ V W).comp (ρ.prod σ)
  let ψ : Carrier B H A →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ (V × W) := (T.conjAlgEquiv ℂ⟦X⟧).toAlgHom.comp φ
  have key (u) : ψ u = φ u ↔ f ∘ₗ ρ u = σ u ∘ₗ f := by
    change (T : V × W →ₗ[ℂ⟦X⟧] V × W) ∘ₗ φ u ∘ₗ (T.symm : V × W →ₗ[ℂ⟦X⟧] V × W) = φ u ↔ _
    rw [← LinearMap.comp_assoc, LinearEquiv.comp_toLinearMap_symm_eq]
    refine ⟨fun h => LinearMap.ext fun v => ?_, fun h => LinearMap.ext fun v => Prod.ext rfl ?_⟩
    · have h1 : σ u 0 + f (ρ u v) = σ u (0 + f v) :=
        congrArg Prod.snd (LinearMap.congr_fun h (v, 0))
      rwa [map_zero, zero_add, zero_add] at h1
    · have h1 : f (ρ u v.1) = σ u (f v.1) := LinearMap.congr_fun h v.1
      change σ u v.2 + f (ρ u v.1) = σ u (v.2 + f v.1)
      rw [map_add, h1]
  exact (key u).1 (AlgHom.congr_fun (hom_ext (fun a => (key _).2 (hc a)) (fun i => (key _).2 (hp i))
    fun i => (key _).2 (hm i)) u)

end QuantumGroup.quantizedEnveloping

namespace QuantumGroup.HadicWeightRep

attribute [local instance] FurtherNotions.AdicTwist.isAdicComplete_of_free

section
variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {V : Type*} [AddCommGroup V] [Module ℂ⟦X⟧ V]
  [Module.Free ℂ⟦X⟧ V] [Module.Finite ℂ⟦X⟧ V]

/-- On a vector of weight `l` the exponential series `exp (s ħ x)` is `q ^ (s l(x))`. -/
theorem expEval_apply_of_mem {H : 𝔥 → Module.End ℂ⟦X⟧ V} {l : Module.Dual ℂ 𝔥} {v : V}
    (hv : v ∈ weightSpace H l) (s : ℂ) (x : 𝔥) :
    expEval s (H x) v = (hadicPow (s * l x) : ℂ⟦X⟧) • v := by
  have h := UhB.cartanEval_apply_eq_smul (AlgHom.id ℂ⟦X⟧ (Module.End ℂ⟦X⟧ V))
    (mem_weightSpace.1 hv x) ((exp (Polynomial ℂ)).subst (UhB.cartanArg ℂ (C s)))
  rw [← expEval_eq_cartanEval, ← expEval_eq_cartanEval] at h
  exact h.trans (congrArg (· • v) (expEval_algebraMap (R := ℂ⟦X⟧) s (l x)))

end

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  {b : LinearMap.BilinForm ℂ 𝔥} {h : ι → 𝔥} {A : Matrix ι ι ℤ}

/-- The data `(b, h, A)` of the quantized enveloping algebra `U_h(𝔤)` belong to the form `B` on the
dual of `𝔥` and the simple roots `α`: the root `α i` is `b (h i, ·)`, the form `2 B (α i, ·)` is the
evaluation at `h i`, and `A` is the Cartan matrix. -/
structure IsEnvelopingDatum (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥))
    (α : ι → Module.Dual ℂ 𝔥) (b : LinearMap.BilinForm ℂ 𝔥) (h : ι → 𝔥) (A : Matrix ι ι ℤ) :
    Prop where
  root_apply : ∀ i x, α i x = b (h i) x
  two_mul_form_root : ∀ i l, 2 * B (α i) l = l (h i)
  cartan_mul : ∀ i j, (A i j : ℂ) * b (h i) (h i) = 2 * b (h i) (h j)

/-- The power series `(1 - e^{-2 c h}) / h`. -/
def rootScalar (c : ℂ) : ℂ⟦X⟧ := PowerSeries.mk fun n => -coeff (n + 1) (hadicPow (-(2 * c)) : ℂ⟦X⟧)

/-- The operator `E i e^{-h H_i / 4}`, by which `X_i⁺` acts. -/
def posOperator (h : ι → 𝔥) (M : HadicWeightRep Λ B α) (i : ι) : Module.End ℂ⟦X⟧ M.M :=
  M.E i * expEval (-(1 / 4)) (M.H (h i))

/-- The operator `(1 - q_i ^ (-2)) / h` times `F i e^{h H_i / 4}`, by which `X_i⁻` acts. -/
def negOperator (h : ι → 𝔥) (M : HadicWeightRep Λ B α) (i : ι) : Module.End ℂ⟦X⟧ M.M :=
  rootScalar (B (α i) (α i) / 2) • (M.F i * expEval (1 / 4) (M.H (h i)))

section Operators

variable (M : HadicWeightRep Λ B α)

/-- The elements of `𝔥` act by commuting operators. -/
theorem H_mul_H (x y : 𝔥) : M.H x * M.H y = M.H y * M.H x := by
  refine ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => ?_
  simp only [Module.End.mul_apply]
  rw [mem_weightSpace.1 hv x, mem_weightSpace.1 hv y, map_smul, map_smul, mem_weightSpace.1 hv x,
    mem_weightSpace.1 hv y, smul_comm]

variable {M} in
/-- The element `K_i` acts as the exponential `e^{h H_i / 2}`. -/
theorem K_root_eq_expEval (hb : IsEnvelopingDatum B α b h A) (i : ι) :
    M.K (α i) = expEval (1 / 2) (M.H (h i)) := by
  refine ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => ?_
  rw [M.K_apply _ l v hv, expEval_apply_of_mem hv, pairing_comm, pairing]
  have h1 : B (α i) l = B l (α i) := (IsCartanForm.isSymm (B := B) (α := α)).eq _ _
  rw [← h1, add_self_div_two, ← hb.two_mul_form_root]
  congr 3
  ring

variable {M} in
/-- The inverse of `K_i` acts as the exponential `e^{-h H_i / 2}`. -/
theorem K_neg_root_eq_expEval (hb : IsEnvelopingDatum B α b h A) (i : ι) :
    M.K (-α i) = expEval (-(1 / 2)) (M.H (h i)) :=
  left_inv_eq_right_inv (by rw [← K_add, neg_add_cancel, K_zero])
    (by rw [K_root_eq_expEval hb, expEval_mul_neg])

/-- `e^{s h x} E_i = q ^ (s α_i(x)) E_i e^{s h x}`. -/
theorem expEval_H_mul_E (s : ℂ) (x : 𝔥) (i : ι) :
    expEval s (M.H x) * M.E i =
      (hadicPow (s * α i x) : ℂ⟦X⟧) • (M.E i * expEval s (M.H x)) :=
  expEval_mul_of_sub_eq_smul (M.lie_H_E x i) s

/-- `e^{s h x} F_i = q ^ (-s α_i(x)) F_i e^{s h x}`. -/
theorem expEval_H_mul_F (s : ℂ) (x : 𝔥) (i : ι) :
    expEval s (M.H x) * M.F i =
      (hadicPow (-(s * α i x)) : ℂ⟦X⟧) • (M.F i * expEval s (M.H x)) := by
  have h1 := expEval_mul_of_sub_eq_smul (c := -α i x)
    ((M.lie_H_F x i).trans (by rw [map_neg, neg_smul])) s
  rw [mul_neg] at h1
  exact h1

/-- Exponentials of elements of `𝔥` commute. -/
theorem expEval_H_mul_expEval_H (s t : ℂ) (x y : 𝔥) :
    expEval s (M.H x) * expEval t (M.H y) = expEval t (M.H y) * expEval s (M.H x) :=
  expEval_commute (expEval_commute (H_mul_H M y x) t).symm s

/-- The series `(1 - q ^ (-2 c)) / ħ` times `ħ`. -/
theorem X_mul_rootScalar (c : ℂ) :
    X * rootScalar c = 1 - (hadicPow (-(2 * c)) : ℂ⟦X⟧) := by
  ext n
  cases n with
  | zero =>
    have h1 : coeff 0 ((hadicPow (-(2 * c)) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) = 1 := by
      change coeff 0 (rescale (-(2 * c)) (exp ℂ)) = 1
      simp [coeff_rescale, coeff_exp]
    rw [coeff_zero_X_mul, map_sub, h1, coeff_zero_one, sub_self]
  | succ n =>
    rw [coeff_succ_X_mul, rootScalar, coeff_mk, map_sub, coeff_one, if_neg n.succ_ne_zero, zero_sub]

/-- `E_i` and `F_j` commute for `i ≠ j`. -/
theorem E_mul_F_of_ne {i j : ι} (hij : i ≠ j) : M.E i * M.F j = M.F j * M.E i := by
  have h1 := M.lie_E_F i j
  rw [if_neg hij] at h1
  exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left (qDiff_ne_zero (Λ := Λ) (B := B) i))

end Operators

/-- The operators satisfy the relations of `U_h(𝔤)`. -/
theorem preEval_operators (hb : IsEnvelopingDatum B α b h A) (M : HadicWeightRep Λ B α) :
    ∀ r ∈ relators b h A,
      quantizedEnveloping.preEval (fun x => M.H x) (posOperator h M) (negOperator h M) r = 0 := by
  have hsymm : ∀ i j, α i (h j) = α j (h i) := fun i j => by
    rw [← hb.two_mul_form_root, ← hb.two_mul_form_root]
    exact congrArg (2 * ·) ((IsCartanForm.isSymm (B := B) (α := α)).eq _ _)
  have hself : ∀ i, α i (h i) = 4 * (B (α i) (α i) / 2) := fun i => by
    rw [← hb.two_mul_form_root]
    ring
  have hserre : ∀ i j, i ≠ j → (((1 - A i j).toNat : ℕ) : ℂ) =
      1 - 2 * pairing B (α i) (α j) / B (α i) (α i) := fun i j hij => by
    obtain ⟨m, hm⟩ := IsCartanForm.cartan_nonpos (B := B) (α := α) i j hij
    have h0 := IsCartanForm.root_self_ne_zero (B := B) (α := α) i
    have h1 : (A i j : ℂ) = -m := by
      have h2 := hb.cartan_mul i j
      rw [← hb.root_apply, ← hb.root_apply, hself, hsymm, ← hb.two_mul_form_root] at h2
      rw [← hm, eq_div_iff h0]
      linear_combination h2 / 2
    have h3 : A i j = -(m : ℤ) := by exact_mod_cast h1
    have h4 : B (α j) (α i) = B (α i) (α j) := (IsCartanForm.isSymm (B := B) (α := α)).eq _ _
    rw [pairing, h4, add_self_div_two, hm, h3, sub_neg_eq_add, sub_neg_eq_add,
      show (1 + (m : ℤ)).toNat = 1 + m by omega]
    push_cast
    ring
  have hunit : ∀ i, expUnit (b (h i) (h i) / 4) = hadicPow (B (α i) (α i) / 2) := fun i => by
    rw [← hb.root_apply, hself, mul_div_cancel_left₀ _ (by norm_num : (4 : ℂ) ≠ 0)]
    rfl
  refine preEval_eq_zero_of_relations _ _ _ (map_add M.H) (map_smulₛₗ M.H) (H_mul_H M)
    (fun x i => ?_) (fun x i => ?_) (fun i => ?_) (fun i j hij => ?_) (fun i j hij => ?_)
    fun i j hij => ?_
  · have hc : M.H x * expEval (-(1 / 4)) (M.H (h i)) = expEval (-(1 / 4)) (M.H (h i)) * M.H x :=
      (expEval_commute (H_mul_H M (h i) x) _).eq.symm
    rw [posOperator, mul_assoc, ← hc, ← mul_assoc, ← mul_assoc, ← sub_mul, M.lie_H_E,
      hb.root_apply, smul_mul_assoc]
  · have hc : M.H x * expEval (1 / 4) (M.H (h i)) = expEval (1 / 4) (M.H (h i)) * M.H x :=
      (expEval_commute (H_mul_H M (h i) x) _).eq.symm
    rw [negOperator, mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_assoc, ← hc, ← mul_assoc,
      ← mul_assoc, ← sub_mul, M.lie_H_F, hb.root_apply, neg_mul, smul_mul_assoc, smul_neg,
      smul_comm]
  · set d := B (α i) (α i) / 2
    have hLF : expEval (-(1 / 4)) (M.H (h i)) * M.F i =
        (hadicPow d : ℂ⟦X⟧) • (M.F i * expEval (-(1 / 4)) (M.H (h i))) := by
      rw [expEval_H_mul_F, hself]
      congr 3
      ring
    have hLE : expEval (1 / 4) (M.H (h i)) * M.E i =
        (hadicPow d : ℂ⟦X⟧) • (M.E i * expEval (1 / 4) (M.H (h i))) := by
      rw [expEval_H_mul_E, hself]
      congr 3
      ring
    have h1 : posOperator h M i * negOperator h M i =
        (rootScalar d * (hadicPow d : ℂ⟦X⟧)) • (M.E i * M.F i) := by
      rw [posOperator, negOperator, mul_smul_comm, mul_assoc, ← mul_assoc (expEval (-(1 / 4)) _),
        hLF, smul_mul_assoc, mul_smul_comm, mul_assoc (M.F i), expEval_neg_mul, mul_one, smul_smul]
    have h2 : negOperator h M i * posOperator h M i =
        (rootScalar d * (hadicPow d : ℂ⟦X⟧)) • (M.F i * M.E i) := by
      rw [posOperator, negOperator, smul_mul_assoc, mul_assoc, ← mul_assoc (expEval (1 / 4) _),
        hLE, smul_mul_assoc, mul_smul_comm, mul_assoc (M.E i), expEval_mul_neg, mul_one, smul_smul]
    have h3 : X * (rootScalar d * (hadicPow d : ℂ⟦X⟧)) =
        (hadicPow d : ℂ⟦X⟧) - (hadicPow (-d) : ℂ⟦X⟧) := by
      rw [← mul_assoc, X_mul_rootScalar, sub_mul, one_mul, ← Units.val_mul, ← hadicPow_add]
      congr 3
      ring
    refine smul_right_injective _ (X_ne_zero : (X : ℂ⟦X⟧) ≠ 0) ?_
    change (X : ℂ⟦X⟧) • (posOperator h M i * negOperator h M i -
      negOperator h M i * posOperator h M i) = (X : ℂ⟦X⟧) • sinhEval (M.H (h i))
    rw [h1, h2, ← smul_sub, smul_smul, h3, M.lie_E_F, if_pos rfl, K_root_eq_expEval hb,
      K_neg_root_eq_expEval hb, X_smul_sinhEval]
  · have hLF := expEval_H_mul_F M (-(1 / 4)) (h i) j
    have hLE := expEval_H_mul_E M (1 / 4) (h j) i
    have e : 1 / 4 * α i (h j) = -(-(1 / 4) * α j (h i)) := by
      rw [hsymm]
      ring
    rw [e] at hLE
    have hc := expEval_H_mul_expEval_H M (-(1 / 4)) (1 / 4) (h i) (h j)
    rw [posOperator, negOperator, mul_smul_comm, smul_mul_assoc, mul_assoc,
      ← mul_assoc (expEval (-(1 / 4)) _), hLF, smul_mul_assoc, mul_smul_comm, mul_assoc (M.F j), hc,
      mul_assoc (M.F j), ← mul_assoc (expEval (1 / 4) _), hLE, smul_mul_assoc, mul_smul_comm,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, E_mul_F_of_ne M hij]
  · have hhx := expEval_H_mul_E M (-(1 / 4)) (h j) i
    rw [hsymm] at hhx
    rw [hunit]
    exact qSerre_mul_right_eq_zero _ _ (expEval_H_mul_E M _ (h i) i) (expEval_H_mul_E M _ (h i) j)
      hhx (expEval_H_mul_expEval_H M _ _ _ _) (M.serre_E i j hij _ (hserre i j hij))
  · have hhx := expEval_H_mul_F M (1 / 4) (h j) i
    rw [hsymm] at hhx
    rw [hunit, negOperator, negOperator, qSerre_smul_smul, qSerre_mul_right_eq_zero _ _
      (expEval_H_mul_F M _ (h i) i) (expEval_H_mul_F M _ (h i) j) hhx
      (expEval_H_mul_expEval_H M _ _ _ _) (M.serre_F i j hij _ (hserre i j hij)), smul_zero]

/-- **The action of the quantized enveloping algebra `U_h(𝔤)`** on a weight representation. -/
def envelopingAction (hb : IsEnvelopingDatum B α b h A) (M : HadicWeightRep Λ B α) :
    Carrier b h A →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ M.M :=
  quantizedEnveloping.lift b h A (fun x => M.H x) (posOperator h M) (negOperator h M)
    (preEval_operators hb M)

@[simp]
theorem envelopingAction_cartan (hb : IsEnvelopingDatum B α b h A) (M : HadicWeightRep Λ B α)
    (x : 𝔥) :
    envelopingAction hb M (cartan b h A x) = M.H x :=
  lift_cartan _ _ _ (preEval_operators hb M) x

@[simp]
theorem envelopingAction_pos (hb : IsEnvelopingDatum B α b h A) (M : HadicWeightRep Λ B α) (i : ι) :
    envelopingAction hb M (pos b h A i) = posOperator h M i :=
  lift_pos _ _ _ (preEval_operators hb M) i

@[simp]
theorem envelopingAction_neg (hb : IsEnvelopingDatum B α b h A) (M : HadicWeightRep Λ B α) (i : ι) :
    envelopingAction hb M (neg b h A i) = negOperator h M i :=
  lift_neg _ _ _ (preEval_operators hb M) i

@[simp]
theorem envelopingAction_expCartan (hb : IsEnvelopingDatum B α b h A) (M : HadicWeightRep Λ B α)
    (s : ℂ) (x : 𝔥) : envelopingAction hb M (expCartan b h A s x) = expEval s (M.H x) :=
  lift_expCartan _ _ _ (preEval_operators hb M) s x

/-- The operator `E i` is the action of `X_i⁺ e^{ħ H_i / 4}`. -/
theorem envelopingAction_E (hb : IsEnvelopingDatum B α b h A) (M : HadicWeightRep Λ B α) (i : ι) :
    envelopingAction hb M (pos b h A i * expCartan b h A (1 / 4) (h i)) = M.E i := by
  rw [map_mul, envelopingAction_pos, envelopingAction_expCartan, posOperator, mul_assoc,
    expEval_neg_mul, mul_one]

/-- A multiple of the operator `F i` is the action of `X_i⁻ e^{-ħ H_i / 4}`. -/
theorem envelopingAction_F (hb : IsEnvelopingDatum B α b h A) (M : HadicWeightRep Λ B α) (i : ι) :
    envelopingAction hb M (neg b h A i * expCartan b h A (-(1 / 4)) (h i)) =
      rootScalar (B (α i) (α i) / 2) • M.F i := by
  rw [map_mul, envelopingAction_neg, envelopingAction_expCartan, negOperator, smul_mul_assoc,
    mul_assoc, expEval_mul_neg, mul_one]

/-- The constant coefficient of `(1 - e^{-2 c h}) / h` is `2 c`. -/
theorem constantCoeff_rootScalar (c : ℂ) : constantCoeff (rootScalar c) = 2 * c := by
  rw [← coeff_zero_eq_constantCoeff_apply, rootScalar, coeff_mk]
  change -coeff 1 (rescale (-(2 * c)) (exp ℂ)) = _
  rw [coeff_rescale, coeff_exp]
  simp

theorem rootScalar_ne_zero {c : ℂ} (hc : c ≠ 0) : rootScalar c ≠ 0 := fun h0 => by
  have h1 := constantCoeff_rootScalar c
  rw [h0, map_zero] at h1
  exact mul_ne_zero two_ne_zero hc h1.symm

/-- The maps of weight representations commute with the action of `U_h(𝔤)`. -/
theorem comp_envelopingAction (hb : IsEnvelopingDatum B α b h A) {M N : HadicWeightRep Λ B α}
    (f : M ⟶ N) (u : Carrier b h A) :
    f.hom ∘ₗ envelopingAction hb M u = envelopingAction hb N u ∘ₗ f.hom := by
  have hexp (s : ℂ) (x : 𝔥) : f.hom ∘ₗ expEval s (M.H x) = expEval s (N.H x) ∘ₗ f.hom :=
    ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, expEval_apply_of_mem hv,
        expEval_apply_of_mem (f.map_mem_weightSpace hv), map_smul]
  refine comp_eq_comp _ _ _ (fun x => ?_) (fun i => ?_) (fun i => ?_) u
  · rw [envelopingAction_cartan, envelopingAction_cartan, f.comm_H]
  · rw [envelopingAction_pos, envelopingAction_pos, posOperator, posOperator]
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, f.comm_E,
      LinearMap.comp_assoc, hexp, LinearMap.comp_assoc]
  · rw [envelopingAction_neg, envelopingAction_neg, negOperator, negOperator]
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_smul, LinearMap.smul_comp,
      ← LinearMap.comp_assoc, f.comm_F, LinearMap.comp_assoc, hexp, LinearMap.comp_assoc]

end QuantumGroup.HadicWeightRep

end
