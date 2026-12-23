/-
Derivatives in the group ring of a free product with an infinite cyclic group.
-/
import Canon.Lemmas.GroupTheory.TreeSpelling.FreeProduct
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Induction
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# Derivatives in the group ring of the band

In `R = C * ⟨t⟩` there is a derivative with respect to `t` which is invariant under `C` on the
left, and it gives the values of the cocycles that vanish on `C`.  A group over `R` with sections
has derivatives with respect to its marked elements, and they give the values of the homomorphisms
to wreath products that send the marked elements to central functions.  If the marked elements are
joined in pairs to circles whose product is a commutator, the derivatives along a retraction that
kills all circles but one are governed by the derivatives of the joining elements.

## Main results

* `Manifold3.CyclicSurgery.Tower.exists_rightDerivative`
* `Manifold3.CyclicSurgery.Tower.exists_relativeDerivative`
* `Manifold3.CyclicSurgery.Tower.map_eq_fibre_of_derivative`
* `Manifold3.CyclicSurgery.Tower.derivative_circle`

This file contains lemmas and auxiliary definitions only.
-/

namespace Manifold3.CyclicSurgery.Tower

open Monoid MonoidAlgebra TreeSpelling

universe u

/-- The sum of the values of a function on a group over the coefficients of an element of its
integral group ring. -/
noncomputable def coeffSum {G V : Type*} [AddCommGroup V] (F : G → V) :
    MonoidAlgebra ℤ G →ₗ[ℤ] V :=
  (Finsupp.linearCombination ℤ F).comp (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

theorem coeffSum_apply {G V : Type*} [AddCommGroup V] (F : G → V) (v : MonoidAlgebra ℤ G) :
    coeffSum F v = v.coeff.sum fun h n => n • F h :=
  rfl

@[simp] theorem coeffSum_single {G V : Type*} [AddCommGroup V] (F : G → V) (g : G) (n : ℤ) :
    coeffSum F (single g n) = n • F g :=
  Finsupp.linearCombination_single ℤ n g

/-- Left multiplication by a group element moves the function. -/
theorem coeffSum_single_mul {G V : Type*} [Group G] [AddCommGroup V] (F : G → V) (g : G)
    (v : MonoidAlgebra ℤ G) : coeffSum F (single g 1 * v) = coeffSum (fun h => F (g * h)) v := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb]
  | single h n => simp [single_mul_single]

/-- Right multiplication by a group element moves the function. -/
theorem coeffSum_mul_single {G V : Type*} [Group G] [AddCommGroup V] (F : G → V) (g : G)
    (v : MonoidAlgebra ℤ G) : coeffSum F (v * single g 1) = coeffSum (fun h => F (h * g)) v := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [add_mul, map_add, map_add, ha, hb]
  | single h n => simp [single_mul_single]

/-- A group element acts on the group ring by right multiplication by its inverse. -/
noncomputable def mulInvRight (G : Type*) [Group G] :
    G →* MulAut (Multiplicative (MonoidAlgebra ℤ G)) where
  toFun g := AddEquiv.toMultiplicative
    { toFun := (· * single g⁻¹ 1)
      invFun := (· * single g 1)
      left_inv := fun v => by simp [mul_assoc, single_mul_single, ← one_def]
      right_inv := fun v => by simp [mul_assoc, single_mul_single, ← one_def]
      map_add' := fun v w => add_mul v w _ }
  map_one' := MulEquiv.ext fun v => Multiplicative.toAdd.injective (by
    show v.toAdd * single (1 : G)⁻¹ 1 = v.toAdd
    rw [inv_one, ← one_def, mul_one])
  map_mul' g h := MulEquiv.ext fun v => Multiplicative.toAdd.injective (by
    show v.toAdd * single (g * h)⁻¹ 1 = v.toAdd * single h⁻¹ 1 * single g⁻¹ 1
    rw [mul_assoc, single_mul_single, mul_inv_rev, mul_one])

/-- **The derivative with respect to the cyclic factor.** It is invariant under the other factor
on the left and gives the values of the cocycles vanishing on it. -/
theorem exists_rightDerivative (C : Type*) [Group C] :
    ∃ L : MonoidAlgebra ℤ (CoprodInt C) →ₗ[ℤ] MonoidAlgebra ℤ (CoprodInt C),
      (∀ c, L (single (Coprod.inl c) 1) = 0) ∧ L (single CoprodInt.gen 1) = 1 ∧
      (∀ g v, L (single g 1 * v) = L (single g 1) * v + L v) ∧
      ∀ {P V : Type*} [Group P] [AddCommGroup V] (f : CoprodInt C →* P)
        (d : CoprodInt C → P → V), IsCocycle f d → (∀ c x, d (Coprod.inl c) x = 0) →
        ∀ η x, d η x = (L (single η 1)).coeff.sum
          fun h n => n • d CoprodInt.gen (f (CoprodInt.gen * h * η⁻¹) * x) := by
  let Φ : CoprodInt C →*
      SemidirectProduct (Multiplicative (MonoidAlgebra ℤ (CoprodInt C))) (CoprodInt C)
        (mulInvRight _) :=
    Coprod.lift (SemidirectProduct.inr.comp Coprod.inl)
      (zpowersHom _ ⟨.ofAdd (single CoprodInt.gen⁻¹ 1), CoprodInt.gen⟩)
  have hΦ : ∀ g, (Φ g).right = g := fun g => DFunLike.congr_fun
    (show SemidirectProduct.rightHom.comp Φ = MonoidHom.id _ from
      Coprod.hom_ext (MonoidHom.ext fun c => by simp [Φ]) (MonoidHom.ext_mint (by simp [Φ]))) g
  let D : CoprodInt C → MonoidAlgebra ℤ (CoprodInt C) := fun g => (Φ g).left.toAdd * single g 1
  have hD : ∀ g h, D (g * h) = D g * single h 1 + D h := fun g h => by
    show (Φ (g * h)).left.toAdd * single (g * h) 1 = _
    rw [map_mul, SemidirectProduct.mul_left, hΦ]
    show ((Φ g).left.toAdd + (Φ h).left.toAdd * single g⁻¹ 1) * single (g * h) 1 = _
    simp [D, add_mul, mul_assoc, single_mul_single]
  have hinl : ∀ c, D (Coprod.inl c) = 0 := fun c => by simp [D, Φ]
  have hgen : D CoprodInt.gen = 1 := by simp [D, Φ, single_mul_single, one_def]
  refine ⟨coeffSum D, fun c => by simp [hinl], by simp [hgen], fun g v => ?_, ?_⟩
  · rw [coeffSum_single_mul]
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]; abel
    | single h n =>
      simp only [coeffSum_single, hD, one_smul, smul_add]
      rw [← mul_smul_comm, smul_single, smul_eq_mul, mul_one]
  intro P V _ _ f d hd hd0 η x
  rw [coeffSum_single, one_smul, ← coeffSum_apply]
  let S : CoprodInt C → P → V := fun η x =>
    coeffSum (fun h => d CoprodInt.gen (f (CoprodInt.gen * h * η⁻¹) * x)) (D η)
  have hS : IsCocycle f S := fun g h x => by
    simp only [S, hD, map_add, coeffSum_mul_single]
    simp [mul_assoc, map_mul, map_inv]
  have hdiff : IsCocycle f fun g x => d g x + -S g x := hd.add hS.neg
  let T : Subgroup (CoprodInt C) :=
    { carrier := {g | ∀ x, d g x + -S g x = 0}
      one_mem' := hdiff.map_one
      mul_mem' := fun {a b} ha hb x => (hdiff a b x).trans ((congrArg₂ (· + ·) (ha x) (hb _)).trans (add_zero 0))
      inv_mem' := fun {a} ha x => (hdiff.map_inv a x).trans ((congrArg Neg.neg (ha _)).trans neg_zero) }
  have hT : T = ⊤ := by
    rw [eq_top_iff, ← Coprod.range_inl_sup_range_inr, sup_le_iff]
    have hg : CoprodInt.gen ∈ T := fun x => by
      simp [S, hgen, one_def]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨c, rfl⟩ x
      simp [S, hinl, hd0]
    · rintro _ ⟨n, rfl⟩
      rw [show (Coprod.inr n : CoprodInt C) = CoprodInt.gen ^ n.toAdd by
        rw [← map_zpow, ← ofAdd_zsmul]; simp]
      exact zpow_mem hg _
  exact add_neg_eq_zero.1 ((hT ▸ Subgroup.mem_top η : η ∈ T) x)

section

variable {R : Type u} {Ip : Type u} [Group R] [Group Ip] {m : ℕ} {p : Ip →* R}

/-- **Derivatives with respect to marked elements.** -/
theorem exists_relativeDerivative {e : Fin m → Ip} (hsec : HasSections p e)
    (he : ∀ j, p (e j) = 1) (hker : p.ker ≤ Subgroup.normalClosure (Set.range e)) :
    ∃ zeta : Ip → Fin m → MonoidAlgebra ℤ R,
      (∀ k k', p k = 1 → p k' = 1 → zeta (k * k') = zeta k + zeta k') ∧
      (∀ g k, p k = 1 → ∀ j, zeta (g * k * g⁻¹) j = single (p g) 1 * zeta k j) ∧
      ∀ i j, zeta (e i) j = if i = j then 1 else 0 := by
  obtain ⟨d, hd, hde⟩ := hsec.exists_cocycle he
    (fun i x => (Pi.single i (single x⁻¹ 1) : Fin m → MonoidAlgebra ℤ R))
  let H : Subgroup Ip :=
    { carrier := {k | p k = 1 ∧ ∀ x j, d k x j = single x⁻¹ 1 * d k 1 j}
      one_mem' := ⟨map_one p, fun x j => by simp [hd.map_one]⟩
      mul_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], fun x j => by
        simp only [hd a b, ha.1, inv_one, one_mul, Pi.add_apply, mul_add]
        rw [ha.2, hb.2]⟩
      inv_mem' := fun {a} ha => ⟨by simp [ha.1], fun x j => by
        simp only [hd.map_inv, ha.1, one_mul, Pi.neg_apply, mul_neg]
        rw [ha.2]⟩ }
  have hH : p.ker ≤ H := hker.trans ((Subgroup.closure_le _).2 fun y hy => by
    obtain ⟨_, ⟨i, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hy
    obtain ⟨g, rfl⟩ := isConj_iff.1 hc
    refine ⟨by simp [he], fun x j => ?_⟩
    rw [hd.map_conj g _ (he i), hd.map_conj g _ (he i), hde]
    simp only [Pi.single_apply]
    split_ifs <;> simp [single_mul_single])
  refine ⟨fun k => d k 1, fun k k' hk _ => by funext j; simp [hd k k', hk], fun g k hk j => ?_,
    fun i j => ?_⟩
  · show d (g * k * g⁻¹) 1 j = _
    rw [hd.map_conj g k hk, (hH hk).2 _ j, mul_one, inv_inv]
  · simp [hde, Pi.single_apply, eq_comm, one_def]

/-- **Homomorphisms with central values on the marked elements.** Their values on the kernel are
given by the derivatives. -/
theorem map_eq_fibre_of_derivative {P N V : Type*} [Group P] [Group N] [AddCommGroup V]
    {κ : Multiplicative V →* N} (hκ : ∀ v n, Commute (κ v) n) {e : Fin m → Ip}
    (he : ∀ j, p (e j) = 1) (hker : p.ker ≤ Subgroup.normalClosure (Set.range e))
    {zeta : Ip → Fin m → MonoidAlgebra ℤ R}
    (hadd : ∀ k k', p k = 1 → p k' = 1 → zeta (k * k') = zeta k + zeta k')
    (hconj : ∀ g k, p k = 1 → ∀ j, zeta (g * k * g⁻¹) j = single (p g) 1 * zeta k j)
    (hval : ∀ i j, zeta (e i) j = if i = j then 1 else 0)
    (iota : R →* P) (psi : Ip →* N ≀ᵣ P) (hpsi : ∀ g, (psi g).right = iota (p g))
    (f : Fin m → P → V) (hf : ∀ j, psi (e j) = fibre κ (f j)) {k : Ip} (hk : p k = 1) :
    psi k = fibre κ fun x =>
      ∑ j, (zeta k j).coeff.sum fun h n => n • f j ((iota h)⁻¹ * x) := by
  let F : Ip → P → V := fun k x => ∑ j, coeffSum (fun h => f j ((iota h)⁻¹ * x)) (zeta k j)
  have hone : zeta 1 = 0 := by simpa using hadd 1 1 (map_one p) (map_one p)
  have hF : ∀ a b, p a = 1 → p b = 1 → F (a * b) = fun x => F a x + F b x := fun a b ha hb => by
    funext x
    simp [F, hadd a b ha hb, Finset.sum_add_distrib]
  have hF1 : F 1 = fun _ => 0 := by funext x; simp [F, hone]
  let H : Subgroup Ip :=
    { carrier := {y | p y = 1 ∧ psi y = fibre κ (F y)}
      one_mem' := ⟨map_one p, by rw [map_one, hF1, fibre_zero]⟩
      mul_mem' := fun {a b} ha hb =>
        ⟨by simp [ha.1, hb.1], by rw [map_mul, ha.2, hb.2, hF a b ha.1 hb.1, fibre_add]⟩
      inv_mem' := fun {a} ha => by
        have ha' : p a⁻¹ = 1 := by simp [ha.1]
        refine ⟨ha', ?_⟩
        rw [map_inv, ha.2, inv_eq_iff_mul_eq_one, ← fibre_add, ← hF a a⁻¹ ha.1 ha',
          mul_inv_cancel, hF1, fibre_zero] }
  refine ((hker.trans ((Subgroup.closure_le H).2 fun y hy => ?_)) hk).2
  obtain ⟨_, ⟨i, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hy
  obtain ⟨g, rfl⟩ := isConj_iff.1 hc
  refine ⟨by simp [he], ?_⟩
  rw [map_conj_eq_fibre hκ (p := iota.comp p) psi hpsi g (hf i)]
  congr 1
  funext x
  rw [show F (g * e i * g⁻¹) x = coeffSum (fun h => f i ((iota h)⁻¹ * x)) (single (p g) 1) from
    (Finset.sum_eq_single i (fun j _ hj => by simp [hconj g _ (he i), hval, Ne.symm hj])
      (by simp)).trans (by simp [hconj g _ (he i), hval])]
  simp

end

/-- **The derivative along a circle.** If the product of the pairs of circles is a commutator, the
derivatives of the joining elements are governed by those along a retraction that kills all
circles but one. -/
theorem derivative_circle {C D Ip : Type*} [Group C] [Group D] [Group Ip] {m : ℕ}
    {p : Ip →* CoprodInt C} (ip : D →* Ip) (cap : D → C)
    (hip : ∀ d, p (ip d) = Coprod.inl (cap d)) (e e' : Fin m → D) (a : Fin m → Ip)
    (ha : ∀ j, a j * ip (e j) * (a j)⁻¹ = ip (e' j)) (he : ∀ j, p (ip (e j)) = 1)
    {L : MonoidAlgebra ℤ (CoprodInt C) →ₗ[ℤ] MonoidAlgebra ℤ (CoprodInt C)}
    (hL : ∀ c, L (single (Coprod.inl c) 1) = 0)
    (hLmul : ∀ g v, L (single g 1 * v) = L (single g 1) * v + L v)
    {zeta : Ip → Fin m → MonoidAlgebra ℤ (CoprodInt C)}
    (hadd : ∀ k k', p k = 1 → p k' = 1 → zeta (k * k') = zeta k + zeta k')
    (hconj : ∀ g k, p k = 1 → ∀ j, zeta (g * k * g⁻¹) j = single (p g) 1 * zeta k j)
    (hval : ∀ i j, zeta (ip (e i)) j = if i = j then 1 else 0)
    (ret : Ip →* Ip) (hret : p.comp ret = p) (l : Fin m)
    (hkill : ∀ j, j ≠ l → ret (ip (e j)) = 1)
    (hprod : (List.ofFn fun j => e j * (e' j)⁻¹).prod ∈ commutator D) (j : Fin m) :
    L (single (p (a l)) 1) * zeta (ret (ip (e l))) j = L (single (p (a j)) 1) := by
  have hret' : ∀ g, p (ret g) = p g := DFunLike.congr_fun hret
  have hone : zeta 1 = 0 := by simpa using hadd 1 1 (map_one p) (map_one p)
  let Λ : p.ker →* Multiplicative (Fin m → MonoidAlgebra ℤ (CoprodInt C)) :=
    MonoidHom.mk' (fun k => .ofAdd fun i => L (zeta k i)) fun k k' => by
      rw [← ofAdd_add]
      congr 1
      funext i
      simp [hadd _ _ k.2 k'.2]
  have hΛinv : ∀ (g k : Ip) (hk : p k = 1) (hk' : p (g * k * g⁻¹) = 1) (c : C),
      p g = Coprod.inl c → Λ ⟨_, hk'⟩ = Λ ⟨k, hk⟩ := fun g k hk hk' c hg => by
    refine Multiplicative.toAdd.injective (funext fun i => ?_)
    show L (zeta (g * k * g⁻¹) i) = L (zeta k i)
    rw [hconj g k hk, hLmul, hg, hL, zero_mul, zero_add]
  have hv : ∀ d, p ((ret (ip d))⁻¹ * ip d) = 1 := fun d => by simp [hret']
  let W : D →* Multiplicative (Fin m → MonoidAlgebra ℤ (CoprodInt C)) :=
    MonoidHom.mk' (fun d => Λ ⟨_, hv d⟩) fun d d' => by
      have hmove : p ((ret (ip d'))⁻¹ * ((ret (ip d))⁻¹ * ip d) * ((ret (ip d'))⁻¹)⁻¹) = 1 := by
        simp [hret']
      have hg : p (ret (ip d'))⁻¹ = Coprod.inl (cap d')⁻¹ := by simp [hret', hip]
      rw [← hΛinv _ _ (hv d) hmove _ hg, ← map_mul Λ]
      congr 1
      apply Subtype.ext
      show (ret (ip (d * d')))⁻¹ * ip (d * d') = _
      simp only [map_mul, Subgroup.coe_mul]
      group
  have hc : ∀ i, p (ret (ip (e i))) = 1 := fun i => by rw [hret', he]
  let y : (Fin m → Ip) → (Fin m → Ip) → Fin m → Ip := fun b k i =>
    k i * (b i * k i * (b i)⁻¹)⁻¹
  have hy : ∀ b k, (∀ i, p (k i) = 1) → ∀ i, p (y b k i) = 1 := fun b k hk i => by
    simp [y, hk i]
  have hsum : ∀ (b k : Fin m → Ip) (hk : ∀ i, p (k i) = 1),
      (Λ (List.ofFn fun i => (⟨_, hy b k hk i⟩ : p.ker)).prod).toAdd j =
        -∑ i, L (single (p (b i)) 1) * zeta (k i) j := fun b k hk => by
    rw [map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod, Finset.sum_apply,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    show L (zeta (y b k i) j) = _
    have hb : p (b i * k i * (b i)⁻¹) = 1 := by simp [hk i]
    have hinv : zeta (b i * k i * (b i)⁻¹)⁻¹ = -zeta (b i * k i * (b i)⁻¹) :=
      eq_neg_of_add_eq_zero_right (by
        rw [← hadd _ _ hb (by rw [map_inv, hb, inv_one]), mul_inv_cancel, hone])
    rw [hadd _ _ (hk i) (by rw [map_inv, hb, inv_one]), hinv, Pi.add_apply, Pi.neg_apply, hconj _ _ (hk i),
      map_add, map_neg, hLmul]
    abel
  set x := (List.ofFn fun i => e i * (e' i)⁻¹).prod
  have hx : W x = 1 := Abelianization.commutator_subset_ker W hprod
  set u := (List.ofFn fun i => (⟨_, hy a (ip ∘ e) he i⟩ : p.ker)).prod with hu₀
  set u' := (List.ofFn fun i =>
    (⟨_, hy (ret ∘ a) (ret ∘ ip ∘ e) hc i⟩ : p.ker)).prod with hu₁
  have hu : (u : Ip) = ip x := by
    rw [hu₀, Subgroup.val_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
    congr 2
    funext i
    simp [y, ← ha]
  have hu' : (u' : Ip) = ret (ip x) := by
    rw [hu₁, ← hu, Subgroup.val_list_prod, hu₀, Subgroup.val_list_prod, map_list_prod,
      List.map_ofFn, List.map_ofFn, List.map_ofFn]
    congr 2
    funext i
    simp [y]
  have h : Λ u = Λ u' := by
    rw [← one_mul (Λ u'), ← hx, show W x = (Λ u')⁻¹ * Λ u from ?_, inv_mul_cancel_comm]
    · rw [← map_inv, ← map_mul]
      refine congrArg Λ (Subtype.ext ?_)
      simp [hu, hu']
  have h' := congrArg (fun v => v.toAdd j) h
  rw [hu₀, hu₁, hsum a (ip ∘ e) he, hsum (ret ∘ a) (ret ∘ ip ∘ e) hc, neg_inj] at h'
  simp only [Function.comp_apply, hval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, hret'] at h'
  rw [Finset.sum_eq_single l (fun i _ hi => by rw [hkill i hi, hone]; simp) (by simp)] at h'
  exact h'.symm

end Manifold3.CyclicSurgery.Tower
