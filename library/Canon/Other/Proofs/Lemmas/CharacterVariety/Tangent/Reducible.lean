import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.TraceVector
import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.TriangularTriple
import Mathlib.Data.Sym.Card
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tangent vectors at a reducible character of a one relator group

Let `t = λ + λ⁻¹` be a reducible character of a group with `n` generators and one relator. If
`λ² ≠ 1` at a generator, the diagonal terms and the products of an upper and a lower first order
term give at least `(n - 2)² + n - 1` independent tangent vectors at `t`. If `λ² = 1` and the
relator is a product of commutators, the products of two homomorphisms to `ℂ` give at least
`n (n + 1) / 2` of them.

## Main results

* `le_finrank_tangentVectors_of_sq_ne_one`: the bound off the central characters.
* `choose_le_finrank_tangentVectors_of_sq_eq_one`: the bound at the central characters.
-/

noncomputable section

open TensorProduct

namespace Canon.CharacterVariety.Tangent

variable {G : Type*} [Group G]

section Second

variable {A B C : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C] {P : A →ₗ[ℂ] B →ₗ[ℂ] C}

/-- The second order term of the trace of a deformation of a diagonal representation, as a linear
function of a functional on the diagonal terms. -/
private def secondOrderTrace (l : G →* ℂˣ) (f : G →* TriangularTriple P) :
    Module.Dual ℂ C →ₗ[ℂ] (G → ℂ) :=
  LinearMap.pi fun x => ((l x : ℂ) - (l x : ℂ)⁻¹) • Module.Dual.eval ℂ C (f x).centre +
    (l x : ℂ)⁻¹ • Module.Dual.eval ℂ C (P (f x).left (f x).right)

private theorem secondOrderTrace_apply (l : G →* ℂˣ) (f : G →* TriangularTriple P)
    (ξ : Module.Dual ℂ C) (x : G) : secondOrderTrace l f ξ x =
      ((l x : ℂ) - (l x : ℂ)⁻¹) * ξ (f x).centre + (l x : ℂ)⁻¹ * ξ (P (f x).left (f x).right) :=
  rfl

private theorem secondOrderTrace_mem (l : G →* ℂˣ) (f : G →* TriangularTriple P)
    (hf : ∀ x, (f x).unit = l x ^ 2) (ξ : Module.Dual ℂ C) :
    secondOrderTrace l f ξ ∈ tangentVectors fun x => (l x : ℂ) + (l x : ℂ)⁻¹ := by
  refine ⟨by simp [secondOrderTrace_apply], fun x y => ?_⟩
  have hx : (l x : ℂ) ≠ 0 := (l x).ne_zero
  have hy : (l y : ℂ) ≠ 0 := (l y).ne_zero
  simp only [secondOrderTrace_apply, map_mul, map_inv, TriangularTriple.centre_mul,
    TriangularTriple.left_mul, TriangularTriple.right_mul, TriangularTriple.centre_inv,
    TriangularTriple.left_inv, TriangularTriple.right_inv, TriangularTriple.unit_inv, hf,
    Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, map_add, map_neg,
    map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul]
  field_simp
  ring

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {r : FreeGroup σ}

omit [Fintype σ] [DecidableEq σ] in
private theorem secondOrderTrace_injective (l : PresentedGroup {r} →* ℂˣ)
    (f : PresentedGroup {r} →* TriangularTriple P) (hf : ∀ x, (f x).unit = l x ^ 2) (p : σ)
    (hp : l (PresentedGroup.of p) ^ 2 ≠ 1)
    (hleft : (f (PresentedGroup.of p)).left = 0) (hright : (f (PresentedGroup.of p)).right = 0)
    (hspan : ∀ ξ : Module.Dual ℂ C,
      (∀ i j, ξ (P (f (PresentedGroup.of i)).left (f (PresentedGroup.of j)).right) = 0) →
        (∀ i, ξ (f (PresentedGroup.of i)).centre = 0) → ξ = 0) :
    Function.Injective (secondOrderTrace l f) := by
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ => ?_
  set P₀ := PresentedGroup.of (rels := {r}) p
  have hd : ∀ x, ((l x : ℂ) - (l x : ℂ)⁻¹) * ξ (f x).centre +
      (l x : ℂ)⁻¹ * ξ (P (f x).left (f x).right) = 0 := fun x => congrFun hξ x
  have hq : (l P₀ : ℂ) - (l P₀ : ℂ)⁻¹ ≠ 0 := fun h => hp (Units.ext (by
    rw [sub_eq_zero] at h
    rw [Units.val_pow_eq_pow_val, sq, Units.val_one]
    nth_rw 2 [h]
    exact mul_inv_cancel₀ (l P₀).ne_zero))
  have hunit : ∀ {u}, l u = 1 → (f u).unit = 1 := fun h => by simp [hf, h]
  have hP₀ : ξ (f P₀).centre = 0 := by
    have := hd P₀
    simpa [hleft, hq] using this
  have hker : ∀ u, l u = 1 → ξ (f u).centre = 0 ∧ ξ (P (f u).left (f u).right) = 0 := by
    intro u hu
    have h₁ := hd u
    simp [hu] at h₁
    have h₂ := hd (P₀ * u)
    simp [hunit hu, hu, hleft, hright, hP₀, h₁] at h₂
    exact ⟨h₂.resolve_left hq, h₁⟩
  have hzero : ∀ u v, l u = 1 → l v = 1 → ξ (P (f v).left (f u).right) = 0 := by
    intro u v hu hv
    have hanti := (hker (v * u) (by simp [hu, hv])).2
    simp [hunit hu, (hker u hu).2, (hker v hv).2] at hanti
    have h₂ := hd (P₀ * v * u)
    simp [hunit hu, hunit hv, hu, hv, hleft, hright, hP₀, (hker u hu).1, (hker v hv).1,
      (hker u hu).2, (hker v hv).2] at h₂
    refine (mul_eq_zero.1 (?_ : ((l P₀ : ℂ) - (l P₀ : ℂ)⁻¹) * _ = 0)).resolve_left hq
    linear_combination h₂ - (l P₀ : ℂ)⁻¹ * hanti
  have hpsq : (l P₀ : ℂ) ^ 2 ≠ 1 := fun h => hp (Units.ext (by simpa using h))
  have hl : ∀ i, l (PresentedGroup.of i * P₀ * (PresentedGroup.of i)⁻¹ * P₀⁻¹) = 1 := fun i => by
    simp
  have hleft' : ∀ i, ∃ c : ℂ, c ≠ 0 ∧
      (f (PresentedGroup.of i * P₀ * (PresentedGroup.of i)⁻¹ * P₀⁻¹)).left =
        c • (f (PresentedGroup.of i)).left := fun i => by
    refine ⟨(l (PresentedGroup.of i) : ℂ) ^ 2 * (1 - (l P₀ : ℂ) ^ 2), mul_ne_zero
      (pow_ne_zero _ (l _).ne_zero) (sub_ne_zero.2 (Ne.symm hpsq)), ?_⟩
    simp only [map_mul, map_inv, TriangularTriple.left_mul, TriangularTriple.left_inv,
      TriangularTriple.unit_inv, hf, hleft, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      inv_inv, smul_zero, neg_zero, zero_add, smul_add, smul_neg, smul_smul]
    match_scalars
    field_simp [(l P₀).ne_zero, (l (PresentedGroup.of i)).ne_zero]
    ring
  have hright' : ∀ i, ∃ c : ℂ, c ≠ 0 ∧
      (f (PresentedGroup.of i * P₀ * (PresentedGroup.of i)⁻¹ * P₀⁻¹)).right =
        c • (f (PresentedGroup.of i)).right := fun i => by
    refine ⟨((l (PresentedGroup.of i) : ℂ) ^ 2)⁻¹ * (1 - ((l P₀ : ℂ) ^ 2)⁻¹), mul_ne_zero
      (inv_ne_zero (pow_ne_zero _ (l _).ne_zero))
      (sub_ne_zero.2 (Ne.symm (mt inv_eq_one.1 hpsq))), ?_⟩
    simp only [map_mul, map_inv, TriangularTriple.right_mul, TriangularTriple.right_inv,
      TriangularTriple.unit_inv, hf, hright, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      smul_zero, neg_zero, add_zero, smul_add, smul_neg, smul_smul]
    match_scalars
    field_simp [(l P₀).ne_zero, (l (PresentedGroup.of i)).ne_zero]
    ring
  have hij : ∀ i j,
      ξ (P (f (PresentedGroup.of i)).left (f (PresentedGroup.of j)).right) = 0 := by
    intro i j
    obtain ⟨c, hc, hci⟩ := hleft' i
    obtain ⟨c', hc', hcj⟩ := hright' j
    have h := hzero _ _ (hl j) (hl i)
    rw [hci, hcj] at h
    simpa [hc, hc'] using h
  refine hspan ξ hij fun i => ?_
  have h₁ := hd (PresentedGroup.of i)
  simp [hij] at h₁
  rcases h₁ with h₁ | h₁
  · have h₂ := hd (P₀ * PresentedGroup.of i)
    simp [hf, hleft, hright, hP₀, hij] at h₂
    refine h₂.resolve_left fun h => hq ?_
    rw [sub_eq_zero] at h₁ h ⊢
    have hx : (l (PresentedGroup.of i) : ℂ) ≠ 0 := (l _).ne_zero
    refine mul_right_cancel₀ hx (h.trans ?_)
    rw [← h₁, mul_comm]
  · exact h₁

/-- At a reducible character that is not central the products of first order upper and lower
terms, and the diagonal terms, span at least `(n - 2)² + n - 1` tangent vectors. -/
theorem le_finrank_tangentVectors_of_sq_ne_one (l : PresentedGroup {r} →* ℂˣ) (p : σ)
    (hp : l (PresentedGroup.of p) ^ 2 ≠ 1)
    [Module.Finite ℂ (tangentVectors fun x => (l x : ℂ) + (l x : ℂ)⁻¹)] :
    (Fintype.card σ - 2) * (Fintype.card σ - 2) + (Fintype.card σ - 1) ≤
      Module.finrank ℂ (tangentVectors fun x => (l x : ℂ) + (l x : ℂ)⁻¹) := by
  let P₁ : (σ → ℂ) →ₗ[ℂ] (σ → ℂ) →ₗ[ℂ] ((σ → ℂ) ⊗[ℂ] (σ → ℂ)) × (σ → ℂ) :=
    (TensorProduct.mk ℂ (σ → ℂ) (σ → ℂ)).compr₂ (LinearMap.inl ℂ _ _)
  let gens : σ → TriangularTriple P₁ := fun i =>
    ⟨l (PresentedGroup.of i) ^ 2, Pi.single i 1, Pi.single i 1, (0, Pi.single i 1)⟩
  set R := FreeGroup.lift gens r
  let SA : Submodule ℂ (σ → ℂ) := Submodule.span ℂ {Pi.single p 1, R.left}
  let SB : Submodule ℂ (σ → ℂ) := Submodule.span ℂ {Pi.single p 1, R.right}
  let γ₀ : ((σ → ℂ) ⊗[ℂ] (σ → ℂ)) × (σ → ℂ) →ₗ[ℂ]
      (((σ → ℂ) ⧸ SA) ⊗[ℂ] ((σ → ℂ) ⧸ SB)) × (σ → ℂ) :=
    (TensorProduct.map SA.mkQ SB.mkQ).prodMap LinearMap.id
  let SC := Submodule.span ℂ {γ₀ R.centre}
  let P₂ : ((σ → ℂ) ⧸ SA) →ₗ[ℂ] ((σ → ℂ) ⧸ SB) →ₗ[ℂ]
      ((((σ → ℂ) ⧸ SA) ⊗[ℂ] ((σ → ℂ) ⧸ SB)) × (σ → ℂ)) ⧸ SC :=
    (TensorProduct.mk ℂ _ _).compr₂ (SC.mkQ.comp (LinearMap.inl ℂ _ _))
  let Φ : TriangularTriple P₁ →* TriangularTriple P₂ :=
    TriangularTriple.map SA.mkQ SB.mkQ (SC.mkQ.comp γ₀) fun a b => by simp [P₁, P₂, γ₀]
  let uhom : TriangularTriple P₁ →* ℂˣ :=
    { toFun := (·.unit), map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hunit : R.unit = 1 := by
    have h : uhom.comp (FreeGroup.lift gens) =
        ((powMonoidHom 2).comp l).comp (PresentedGroup.mk {r}) :=
      FreeGroup.ext_hom _ _ fun i => by simp [uhom, gens, PresentedGroup.of]
    exact (DFunLike.congr_fun h r).trans (by
      simp [PresentedGroup.one_of_mem (Set.mem_singleton r)])
  have hrel : ∀ w ∈ ({r} : Set (FreeGroup σ)), FreeGroup.lift (Φ ∘ gens) w = 1 := by
    intro w hw
    rw [Set.mem_singleton_iff.1 hw]
    rw [show FreeGroup.lift (Φ ∘ gens) r = Φ R from DFunLike.congr_fun
      (FreeGroup.ext_hom (FreeGroup.lift (Φ ∘ gens)) (Φ.comp (FreeGroup.lift gens))
        fun i => by simp) r]
    refine TriangularTriple.ext hunit ?_ ?_ ?_
    · exact (Submodule.Quotient.mk_eq_zero SA).2 (Submodule.subset_span (by simp))
    · exact (Submodule.Quotient.mk_eq_zero SB).2 (Submodule.subset_span (by simp))
    · exact (Submodule.Quotient.mk_eq_zero SC).2 (Submodule.subset_span rfl)
  let f := PresentedGroup.toGroup hrel
  have hof : ∀ i, f (PresentedGroup.of i) = Φ (gens i) := fun i => PresentedGroup.toGroup.of hrel
  have hf : ∀ x, (f x).unit = l x ^ 2 := fun x => by
    let u₂ : TriangularTriple P₂ →* ℂˣ :=
      { toFun := (·.unit), map_one' := rfl, map_mul' := fun _ _ => rfl }
    exact DFunLike.congr_fun (PresentedGroup.ext (φ := u₂.comp f)
      (ψ := (powMonoidHom 2).comp l) fun i => by simp [u₂, hof, Φ, gens, TriangularTriple.map]) x
  have hinj : Function.Injective (secondOrderTrace l f) := by
    refine secondOrderTrace_injective l f hf p hp ?_ ?_ fun ξ hP hc => ?_
    · exact (congrArg TriangularTriple.left (hof p)).trans
        ((Submodule.Quotient.mk_eq_zero SA).2 (Submodule.subset_span (by simp [gens])))
    · exact (congrArg TriangularTriple.right (hof p)).trans
        ((Submodule.Quotient.mk_eq_zero SB).2 (Submodule.subset_span (by simp [gens])))
    · refine Submodule.linearMap_qext _ (LinearMap.prod_ext (TensorProduct.ext ?_) ?_)
      · refine Submodule.linearMap_qext _ ((Pi.basisFun ℂ σ).ext fun i => ?_)
        refine Submodule.linearMap_qext _ ((Pi.basisFun ℂ σ).ext fun j => ?_)
        simpa [hof, Φ, gens, P₂, TriangularTriple.map] using hP i j
      · refine (Pi.basisFun ℂ σ).ext fun i => ?_
        simpa [hof, Φ, gens, γ₀, TriangularTriple.map] using hc i
  let T := (secondOrderTrace l f).codRestrict
    (tangentVectors fun x => (l x : ℂ) + (l x : ℂ)⁻¹) (secondOrderTrace_mem l f hf)
  have hT : Function.Injective T := fun a b h => hinj (congrArg Subtype.val h)
  refine le_trans ?_ (LinearMap.finrank_le_finrank_of_injective hT)
  rw [Subspace.dual_finrank_eq]
  have hS : ∀ v w : σ → ℂ, Fintype.card σ - 2 ≤
      Module.finrank ℂ ((σ → ℂ) ⧸ Submodule.span ℂ {v, w}) := fun v w => by
    classical
    have h := Submodule.finrank_quotient_add_finrank (Submodule.span ℂ ({v, w} : Set (σ → ℂ)))
    have h₂ : Module.finrank ℂ (Submodule.span ℂ ({v, w} : Set (σ → ℂ))) ≤ 2 := by
      refine le_trans ?_ (Finset.card_le_two (a := v) (b := w))
      have h₃ := finrank_span_finset_le_card (R := ℂ) ({v, w} : Finset (σ → ℂ))
      rwa [Set.finrank, Finset.coe_insert, Finset.coe_singleton] at h₃
    rw [Module.finrank_fintype_fun_eq_card] at h
    omega
  have hC := Submodule.finrank_quotient_add_finrank SC
  have hC₁ : Module.finrank ℂ SC ≤ 1 := by
    simpa using finrank_span_le_card (R := ℂ) ({γ₀ R.centre} : Set _)
  have hσ : 1 ≤ Fintype.card σ := Fintype.card_pos_iff.2 ⟨p⟩
  rw [Module.finrank_prod, Module.finrank_tensorProduct,
    Module.finrank_fintype_fun_eq_card] at hC
  have : (Fintype.card σ - 2) * (Fintype.card σ - 2) ≤
      Module.finrank ℂ ((σ → ℂ) ⧸ SA) * Module.finrank ℂ ((σ → ℂ) ⧸ SB) :=
    Nat.mul_le_mul (hS _ _) (hS _ _)
  omega

end Second

section Central

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {r : FreeGroup σ}

/-- At a central character of a group whose relator is a product of commutators the products of two
homomorphisms to `ℂ` span at least `n (n + 1) / 2` tangent vectors. -/
theorem choose_le_finrank_tangentVectors_of_sq_eq_one
    (hr : FreeGroup.lift (fun i : σ => Multiplicative.ofAdd (Pi.single i 1 : σ → ℂ)) r = 1)
    (l : PresentedGroup {r} →* ℂˣ) (hl : ∀ x, l x ^ 2 = 1)
    [Module.Finite ℂ (tangentVectors fun x => (l x : ℂ) + (l x : ℂ)⁻¹)] :
    (Fintype.card σ + 1).choose 2 ≤
      Module.finrank ℂ (tangentVectors fun x => (l x : ℂ) + (l x : ℂ)⁻¹) := by
  let h := PresentedGroup.toGroup (rels := {r})
    (f := fun i : σ => Multiplicative.ofAdd (Pi.single i 1 : σ → ℂ)) (by rintro _ rfl; exact hr)
  let v : PresentedGroup {r} → σ → ℂ := fun x => (h x).toAdd
  let q : PresentedGroup {r} → Sym2 σ → ℂ := fun x =>
    Sym2.lift ⟨fun i j => v x i * v x j, fun i j => mul_comm _ _⟩
  let T : (Sym2 σ → ℂ) →ₗ[ℂ] (PresentedGroup {r} → ℂ) :=
    LinearMap.pi fun x => (l x : ℂ) • ∑ z, q x z • LinearMap.proj z
  have hTx : ∀ S x, T S x = (l x : ℂ) * ∑ z, q x z * S z := fun S x => by
    simp [T]
  have hlinv : ∀ x, (l x : ℂ)⁻¹ = l x := fun x =>
    inv_eq_of_mul_eq_one_right (by rw [← sq, ← Units.val_pow_eq_pow_val, hl, Units.val_one])
  have hv : ∀ x y, v (x * y) = v x + v y ∧ v (x * y⁻¹) = v x - v y := fun x y =>
    ⟨by simp [v], by simp [v, sub_eq_add_neg]⟩
  have hmem : ∀ S, T S ∈ tangentVectors fun x => (l x : ℂ) + (l x : ℂ)⁻¹ := by
    refine fun S => ⟨?_, fun x y => ?_⟩
    · rw [hTx]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z _ => ?_)
      induction z using Sym2.ind with
      | _ i j => simp [q, v]
    · have hq : ∀ z, q (x * y) z + q (x * y⁻¹) z = 2 * (q x z + q y z) := fun z => by
        induction z using Sym2.ind with
        | _ i j =>
          simp only [q, Sym2.lift_mk, (hv x y).1, (hv x y).2, Pi.add_apply, Pi.sub_apply]
          ring
      have hinv : (l (y⁻¹) : ℂ) = l y := by rw [map_inv, Units.val_inv_eq_inv_val, hlinv]
      simp only [hTx, map_mul, Units.val_mul, hinv, hlinv, ← mul_add, ← Finset.sum_add_distrib,
        ← add_mul, hq]
      simp only [mul_add, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      ring
  have hinj : Function.Injective T := (injective_iff_map_eq_zero _).2 fun S hS => by
    have h0 : ∀ x, ∑ z, q x z * S z = 0 := fun x =>
      (mul_eq_zero.1 ((hTx S x).symm.trans (congrFun hS x))).resolve_left (l x).ne_zero
    refine funext fun z => ?_
    induction z using Sym2.ind with
    | _ k m =>
      have hpol : ∀ z, q (PresentedGroup.of k * PresentedGroup.of m) z -
          q (PresentedGroup.of k) z - q (PresentedGroup.of m) z =
            if z = s(k, m) then (if k = m then 2 else 1) else 0 := fun z => by
        induction z using Sym2.ind with
        | _ i j =>
          simp only [q, Sym2.lift_mk, (hv _ _).1, Pi.add_apply, Sym2.eq_iff]
          simp only [v, h, PresentedGroup.toGroup.of, toAdd_ofAdd, Pi.single_apply]
          split_ifs <;> simp_all
          norm_num
      have h := congrArg (fun g : Sym2 σ → ℂ => ∑ z, g z * S z) (funext hpol)
      simp only [sub_mul, Finset.sum_sub_distrib, h0, sub_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      split_ifs at h <;> simpa using h.symm
  have hT : Function.Injective (T.codRestrict _ hmem) := fun a b h =>
    hinj (congrArg Subtype.val h)
  refine le_trans ?_ (LinearMap.finrank_le_finrank_of_injective hT)
  rw [Module.finrank_fintype_fun_eq_card, Sym2.card]

end Central

end Canon.CharacterVariety.Tangent

end
