import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finite.Sigma
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Dual
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Vectors in a product of spaces given by their pairings, and contractions in pairs

For finite-dimensional spaces `V i`, a finite number of them, a vector of `⨂ i, V i` is given by
its pairings with the products of functionals, and any multilinear function of the functionals
occurs. This gives the product over `p` of vectors in the products over the fibres. A second
construction contracts chosen pairs of factors by bilinear forms and keeps the other factors.

## Main definitions

* `PiTensorProduct.ofPairing`: the vector with given pairings, with `ofPairing_spec` and
  `ext_of_pairing`.
* `PiTensorProduct.sigmaProd`: the product of vectors in the products over the fibres.
* `PiTensorProduct.pairContraction`: the contraction of pairs of factors.
-/

universe w v

namespace PiTensorProduct

open Module
open scoped TensorProduct

variable {k : Type w} [Field k]

section Pairing

variable {ι : Type*} [Finite ι] {V : ι → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, FiniteDimensional k (V i)]

/-- The vector of `⨂ i, V i` with the given pairings with products of functionals. -/
noncomputable def ofPairing (g : MultilinearMap k (fun i => Dual k (V i)) k) : ⨂[k] i, V i :=
  (Module.evalEquiv k (⨂[k] i, V i)).symm (lift g ∘ₗ (dualDistribEquiv (R := k)).symm.toLinearMap)

/-- The pairings of `ofPairing g`. -/
theorem ofPairing_spec (g : MultilinearMap k (fun i => Dual k (V i)) k) (φ : ∀ i, Dual k (V i)) :
    dualDistrib (⨂ₜ[k] i, φ i) (ofPairing g) = g φ := by
  rw [ofPairing, Module.apply_evalEquiv_symm_apply, LinearMap.comp_apply]
  exact (congrArg (lift g) ((dualDistribEquiv (R := k)).symm_apply_apply (⨂ₜ[k] i, φ i))).trans
    (lift.tprod φ)

/-- A vector is determined by its pairings with products of functionals. -/
theorem ext_of_pairing {x y : ⨂[k] i, V i}
    (h : ∀ φ : ∀ i, Dual k (V i), dualDistrib (⨂ₜ[k] i, φ i) x = dualDistrib (⨂ₜ[k] i, φ i) y) :
    x = y := by
  refine (Module.evalEquiv k (⨂[k] i, V i)).injective (LinearMap.ext fun f => ?_)
  obtain ⟨t, rfl⟩ := (dualDistribEquiv (R := k) (M := V)).surjective f
  have h' : (LinearMap.applyₗ x).comp (dualDistribEquiv (R := k) (M := V)).toLinearMap =
      (LinearMap.applyₗ y).comp (dualDistribEquiv (R := k) (M := V)).toLinearMap :=
    PiTensorProduct.ext (MultilinearMap.ext fun φ => h φ)
  exact LinearMap.congr_fun h' t

end Pairing

section Map

variable {ι : Type*} [Finite ι] {V W : ι → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

/-- The pairings of the image under maps of the factors. -/
theorem dualDistrib_map (g : ∀ i, V i →ₗ[k] W i) (φ : ∀ i, Dual k (W i)) (x : ⨂[k] i, V i) :
    dualDistrib (⨂ₜ[k] i, φ i) (map g x) =
      dualDistrib (⨂ₜ[k] i, (φ i).comp (g i)) x := by
  have := Fintype.ofFinite ι
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r u => simp
  | add a b ha hb => simp only [map_add, ha, hb]

end Map

section Sigma

variable {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ p, Finite (κ p)] {V : (Σ p, κ p) → Type v}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

omit [Fintype ι] [∀ p, Finite (κ p)] [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] in
/-- Changing one coordinate changes one coordinate of one fibre. -/
theorem update_sigma_apply {q : ι} [DecidableEq (Σ p, κ p)] [DecidableEq (κ q)] {W : (Σ p, κ p) → Type*}
    (φ : ∀ i, W i) (g : κ q) (a : W ⟨q, g⟩) :
    (fun f => Function.update φ ⟨q, g⟩ a ⟨q, f⟩) =
        Function.update (fun f => φ ⟨q, f⟩) g a ∧
      ∀ p, p ≠ q → (fun f => Function.update φ ⟨q, g⟩ a ⟨p, f⟩) = fun f => φ ⟨p, f⟩ := by
  refine ⟨funext fun f => ?_, fun p hp => funext fun f => ?_⟩
  · by_cases h : f = g
    · subst h
      simp
    · rw [Function.update_of_ne h, Function.update_of_ne]
      simpa using h
  · rw [Function.update_of_ne]
    exact fun h => hp (congrArg Sigma.fst h)

open Classical in
/-- The multilinear function whose value is the product over `p` of the pairings with `x p`. -/
noncomputable def sigmaPairing (x : ∀ p, ⨂[k] f : κ p, V ⟨p, f⟩) :
    MultilinearMap k (fun i => Dual k (V i)) k where
  toFun φ := ∏ p, dualDistrib (⨂ₜ[k] f : κ p, φ ⟨p, f⟩) (x p)
  map_update_add' {inst} φ := by
    rintro ⟨q, g⟩ a b
    have h := fun c : Dual k (V ⟨q, g⟩) => update_sigma_apply (W := fun i => Dual k (V i)) φ g c
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
    simp only [(h _).1, MultilinearMap.map_update_add, map_add, LinearMap.add_apply]
    rw [add_mul]
    refine congrArg₂ _ (congrArg₂ _ rfl (Finset.prod_congr rfl fun p hp => ?_))
      (congrArg₂ _ rfl (Finset.prod_congr rfl fun p hp => ?_)) <;>
    simp only [(h _).2 p (Finset.ne_of_mem_erase hp)]
  map_update_smul' {inst} φ := by
    rintro ⟨q, g⟩ c a
    have h := fun c : Dual k (V ⟨q, g⟩) => update_sigma_apply (W := fun i => Dual k (V i)) φ g c
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
    simp only [(h _).1, MultilinearMap.map_update_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, mul_assoc]
    refine congrArg _ (congrArg _ (Finset.prod_congr rfl fun p hp => ?_))
    simp only [(h _).2 p (Finset.ne_of_mem_erase hp)]

variable [∀ i, FiniteDimensional k (V i)]

/-- The product over `p` of vectors in the products over the fibres. -/
noncomputable def sigmaProd (x : ∀ p, ⨂[k] f : κ p, V ⟨p, f⟩) : ⨂[k] i, V i :=
  ofPairing (sigmaPairing x)

/-- The product of products is the product. -/
theorem sigmaProd_tprod (u : ∀ i, V i) :
    sigmaProd (fun p => ⨂ₜ[k] f : κ p, u ⟨p, f⟩) = ⨂ₜ[k] i, u i := by
  have := fun p => Fintype.ofFinite (κ p)
  refine ext_of_pairing fun φ => ?_
  rw [sigmaProd, ofPairing_spec, dualDistrib_apply]
  change ∏ p, dualDistrib (⨂ₜ[k] f : κ p, φ ⟨p, f⟩) (⨂ₜ[k] f : κ p, u ⟨p, f⟩) = _
  simp only [dualDistrib_apply]
  exact (Fintype.prod_sigma fun i => φ i (u i)).symm

/-- Linear maps of the factors act on a product of products fibre by fibre. -/
theorem map_sigmaProd {W : (Σ p, κ p) → Type v} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    [∀ i, FiniteDimensional k (W i)] (g : ∀ i, V i →ₗ[k] W i)
    (x : ∀ p, ⨂[k] f : κ p, V ⟨p, f⟩) :
    map g (sigmaProd x) = sigmaProd fun p => map (fun f => g ⟨p, f⟩) (x p) := by
  refine ext_of_pairing fun φ => ?_
  refine (dualDistrib_map g φ _).trans ((ofPairing_spec _ _).trans ?_)
  refine Eq.trans ?_ (ofPairing_spec _ _).symm
  exact Finset.prod_congr rfl fun p _ =>
    (dualDistrib_map (fun f => g ⟨p, f⟩) (fun f => φ ⟨p, f⟩) (x p)).symm

end Sigma

section Contraction

variable {ι : Type*} [Finite ι] {V : ι → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (σ : ι → ι) (S : Set ι) (hσ : Function.Involutive σ) (hS₀ : ∀ i ∈ S, σ i ≠ i)
  (hS : ∀ i, σ i ≠ i → (i ∈ S ↔ σ i ∉ S)) (B : ∀ s : S, V s →ₗ[k] V (σ s) →ₗ[k] k)

omit [Finite ι] in
include hσ hS₀ hS in
/-- As a function of one coordinate, the paired products and the product of the fixed coordinates
are linear. -/
theorem exists_linearMap_update [DecidableEq ι] [Fintype S] (ψ : ∀ i, V i) (j : ι) :
    ∃ L : V j →ₗ[k] ⨂[k] t : {i // σ i = i}, V t.1, ∀ c,
      (∏ s : S, B s (Function.update ψ j c s.1) (Function.update ψ j c (σ s.1))) •
        (⨂ₜ[k] t : {i // σ i = i}, Function.update ψ j c t.1) = L c := by
  by_cases hj : σ j = j
  · refine ⟨(∏ s : S, B s (ψ s.1) (ψ (σ s.1))) •
      (tprod k).toLinearMap (fun t : {i // σ i = i} => ψ t.1) ⟨j, hj⟩, fun c => ?_⟩
    rw [LinearMap.smul_apply, MultilinearMap.toLinearMap_apply]
    refine congrArg₂ _ (Finset.prod_congr rfl fun s _ => ?_) (congrArg _ (funext fun t => ?_))
    · rw [Function.update_of_ne, Function.update_of_ne]
      · intro h
        refine hS₀ s.1 s.2 ?_
        rw [← hσ s.1, h, hj, hj]
      · exact fun h => hS₀ s.1 s.2 (h ▸ hj)
    · by_cases ht : t = ⟨j, hj⟩
      · subst ht
        simp
      · rw [Function.update_of_ne ht, Function.update_of_ne fun h => ht (Subtype.ext h)]
  have h2 : ∀ c : V j, (fun t : {i // σ i = i} => Function.update ψ j c t.1) =
      fun t : {i // σ i = i} => ψ t.1 := fun c => funext fun t =>
    Function.update_of_ne (fun h => hj (by rw [← h]; exact t.2)) _ _
  by_cases hjS : j ∈ S
  · have hne : ∀ s : S, σ s.1 ≠ j := fun s h =>
      (hS s.1 (hS₀ s.1 s.2)).1 s.2 (h ▸ hjS)
    refine ⟨((∏ s ∈ Finset.univ.erase (⟨j, hjS⟩ : S), B s (ψ s.1) (ψ (σ s.1))) •
      (B ⟨j, hjS⟩).flip (ψ (σ j))).smulRight (⨂ₜ[k] t : {i // σ i = i}, ψ t.1), fun c => ?_⟩
    rw [LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul,
      mul_comm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hjS⟩ : S)), h2]
    simp only [Function.update_self, Function.update_of_ne (hne ⟨j, hjS⟩)]
    refine congrArg (· • _) (congrArg _ (Finset.prod_congr rfl fun s hs => ?_))
    have hs' : s.1 ≠ j := fun h => Finset.ne_of_mem_erase hs (Subtype.ext h)
    simp only [Function.update_of_ne hs', Function.update_of_ne (hne s)]
  · have hT : σ j ∈ S := by
      by_contra h
      exact hjS ((hS j hj).2 h)
    obtain ⟨s₀, hs₀, rfl⟩ : ∃ s ∈ S, σ s = j := ⟨σ j, hT, hσ j⟩
    have hne : ∀ s : S, s.1 ≠ σ s₀ := fun s h => hjS (h ▸ s.2)
    refine ⟨((∏ s ∈ Finset.univ.erase (⟨s₀, hs₀⟩ : S), B s (ψ s.1) (ψ (σ s.1))) •
      B ⟨s₀, hs₀⟩ (ψ s₀)).smulRight (⨂ₜ[k] t : {i // σ i = i}, ψ t.1), fun c => ?_⟩
    rw [LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul,
      mul_comm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨s₀, hs₀⟩ : S)), h2]
    simp only [Function.update_self, Function.update_of_ne (hne ⟨s₀, hs₀⟩)]
    refine congrArg (· • _) (congrArg _ (Finset.prod_congr rfl fun s hs => ?_))
    have hs' : σ s.1 ≠ σ s₀ := fun h =>
      Finset.ne_of_mem_erase hs (Subtype.ext (hσ.injective h))
    simp only [Function.update_of_ne (hne s), Function.update_of_ne hs']

/-- The multilinear map that pairs the coordinates `s` and `σ s` for `s ∈ S` by `B s` and keeps
the coordinates that `σ` fixes. -/
noncomputable def pairMap :
    MultilinearMap k V (⨂[k] t : {i // σ i = i}, V t.1) where
  toFun ψ := (∏ᶠ s : S, B s (ψ s.1) (ψ (σ s.1))) • ⨂ₜ[k] t : {i // σ i = i}, ψ t.1
  map_update_add' {inst} ψ j a b := by
    have := Fintype.ofFinite S
    obtain ⟨L, hL⟩ := exists_linearMap_update σ S hσ hS₀ hS B ψ j
    simp only [finprod_eq_prod_of_fintype, hL, map_add]
  map_update_smul' {inst} ψ j c a := by
    have := Fintype.ofFinite S
    obtain ⟨L, hL⟩ := exists_linearMap_update σ S hσ hS₀ hS B ψ j
    simp only [finprod_eq_prod_of_fintype, hL, map_smul]

/-- The contraction of the pairs `{s, σ s}`, `s ∈ S`, by the forms `B s`. -/
noncomputable def pairContraction : (⨂[k] i, V i) →ₗ[k] ⨂[k] t : {i // σ i = i}, V t.1 :=
  lift (pairMap σ S hσ hS₀ hS B)

/-- The value of the contraction on a product. -/
theorem pairContraction_tprod (ψ : ∀ i, V i) :
    pairContraction σ S hσ hS₀ hS B (⨂ₜ[k] i, ψ i) =
      (∏ᶠ s : S, B s (ψ s.1) (ψ (σ s.1))) • ⨂ₜ[k] t : {i // σ i = i}, ψ t.1 :=
  lift.tprod ψ

end Contraction

end PiTensorProduct
