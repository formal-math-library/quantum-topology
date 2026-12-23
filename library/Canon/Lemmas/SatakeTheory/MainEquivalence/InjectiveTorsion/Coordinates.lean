/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.MainEquivalence.InjectiveTorsion.Finite
import Mathlib.RingTheory.Flat.Basic

/-!
# Derivations with coordinates are coregular on the torsion of an injective module

Let `D` be a noetherian algebra over a noetherian algebra `A` of characteristic zero, and let `E` be
the torsion of an injective `D`-module with respect to an ideal of `A`. Let `C` be a flat
`A`-algebra with derivations `Ξ 1, …, Ξ d` that extend those of elements `ξ 1, …, ξ d` of `D`. If
`C` is a union of stable finitely generated modules and has triangular coordinates, then each
operator `Ξ j ⊗ 1 + 1 ⊗ ξ j` maps the joint kernel of the earlier ones in `C ⊗ E` onto itself.

## Main results

* `SatakeTheory.MainEquivalence.exists_eq_of_coordinates`
-/

open scoped TensorProduct

universe u

namespace SatakeTheory.MainEquivalence

/-- If a module is the union of its finitely generated stable submodules, then each finitely
generated submodule lies in a stable one. -/
theorem exists_fg_le_stable {A C : Type u} [CommRing A] [AddCommGroup C] [Module A C] {d : ℕ}
    {ψ : Fin d → C → C} (hψ : ∀ j x y, ψ j (x + y) = ψ j x + ψ j y)
    (hC : ∀ c : C, ∃ N : Submodule A C, N.FG ∧ c ∈ N ∧ ∀ j, ∀ x ∈ N, ψ j x ∈ N)
    {Q : Submodule A C} (hQ : Q.FG) :
    ∃ N : Submodule A C, N.FG ∧ Q ≤ N ∧ ∀ j, ∀ x ∈ N, ψ j x ∈ N := by
  induction Q, hQ using Submodule.fg_induction with
  | singleton c =>
    obtain ⟨N, h1, h2, h3⟩ := hC c
    exact ⟨N, h1, (Submodule.span_singleton_le_iff_mem c N).2 h2, h3⟩
  | sup P Q _ _ hP hQ =>
    obtain ⟨N, h1, h2, h3⟩ := hP
    obtain ⟨N', h1', h2', h3'⟩ := hQ
    refine ⟨N ⊔ N', h1.sup h1', sup_le_sup h2 h2', fun j x hx => ?_⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [hψ]
    exact Submodule.add_mem_sup (h3 j y hy) (h3' j z hz)

variable {k A C D J E : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing C] [Algebra k C]
  [Algebra A C] [Ring D] [Algebra k D] [AddCommGroup E] [Module D E] [Module A E] {φ : A →ₐ[k] D}

/-- Values of a linear combination of derivations that is a commutator. -/
theorem commutator_apply_eq_sum [IsScalarTower k A C] {d : ℕ} {Ξ : Fin d → Derivation k C C}
    {γ : Fin d → k} {i j : Fin d} (h : ⁅Ξ j, Ξ i⁆ = ∑ l, γ l • Ξ l) (c : C) :
    Ξ j (Ξ i c) - Ξ i (Ξ j c) = ∑ l, algebraMap k A (γ l) • Ξ l c := by
  have := congrFun (congrArg Derivation.coeFnAddMonoidHom h) c
  simpa [Derivation.commutator_apply] using this

/-- The restriction of a derivation to a stable submodule. -/
theorem exists_restriction {δ : Derivation k A A} {Ξ : Derivation k C C}
    (hΞ : ∀ a, Ξ (algebraMap A C a) = algebraMap A C (δ a)) {N : Submodule A C}
    (hN : ∀ x ∈ N, Ξ x ∈ N) : ∃ ψ : N →+ N, (∀ x, N.subtype (ψ x) = Ξ x) ∧
      ∀ a n, ψ (a • n) = a • ψ n + δ a • n := by
  refine ⟨AddMonoidHom.mk' (fun x => ⟨Ξ x, hN x x.2⟩) fun x y => by ext; simp, fun x => rfl,
    fun a n => N.subtype_injective ?_⟩
  change Ξ (a • (n : C)) = a • Ξ n + δ a • (n : C)
  rw [Algebra.smul_def, Derivation.leibniz, hΞ, smul_eq_mul, smul_eq_mul, mul_comm (n : C),
    ← Algebra.smul_def, ← Algebra.smul_def]

variable [AddCommGroup J] [Module D J] [Module A J] {d : ℕ} {ξ : Fin d → D}
  {δ : Fin d → Derivation k A A} {Ξ : Fin d → Derivation k C C}
  {Θ : Fin d → C ⊗[A] E →+ C ⊗[A] E}

/-- An element of `C ⊗ E` that is killed by some of the operators comes from such an element over a
finitely generated stable submodule of `C`. -/
theorem exists_stable_preimage (hE : ∀ a (e : E), φ a • e = a • e)
    (hξ : ∀ j a, ξ j * φ a = φ a * ξ j + φ (δ j a))
    (hΞ : ∀ j a, Ξ j (algebraMap A C a) = algebraMap A C (δ j a))
    (hC : ∀ c : C, ∃ N : Submodule A C, N.FG ∧ c ∈ N ∧ ∀ j, ∀ x ∈ N, Ξ j x ∈ N)
    (hΘ : ∀ j c e, Θ j (c ⊗ₜ e) = Ξ j c ⊗ₜ e + c ⊗ₜ (ξ j • e)) {j : Fin d} {x : C ⊗[A] E}
    (hx : ∀ i < j, Θ i x = 0) :
    ∃ (P : Submodule A C) (ψ : Fin d → P →+ P) (U : Fin d → P ⊗[A] E →+ P ⊗[A] E) (w : P ⊗[A] E),
      P.FG ∧ (∀ i x, P.subtype (ψ i x) = Ξ i x) ∧
      (∀ i a n, ψ i (a • n) = a • ψ i n + δ i a • n) ∧
      (∀ i n e, U i (n ⊗ₜ e) = ψ i n ⊗ₜ e + n ⊗ₜ (ξ i • e)) ∧
      P.subtype.rTensor E w = x ∧ ∀ i < j, U i w = 0 := by
  obtain ⟨Q, hQ, y, rfl⟩ := Submodule.exists_fg_le_eq_rTensor_subtype x
  obtain ⟨N, hN, hQN, hs⟩ := exists_fg_le_stable (fun i => map_add (Ξ i)) hC hQ
  choose ψ hψ hψ' using fun i => exists_restriction (hΞ i) (hs i)
  choose T hT using fun i => exists_tensorOperator hE (hξ i) (hψ' i)
  let z := (Submodule.inclusion hQN).rTensor E y
  have hz : N.subtype.rTensor E z = Q.subtype.rTensor E y := by
    rw [← LinearMap.rTensor_comp_apply]
    rfl
  have hz' (i : Fin d) (hi : i < j) : N.subtype.rTensor E (T i z) = N.subtype.rTensor E 0 := by
    rw [map_zero, ← hx i hi, ← hz]
    exact map_operator (ψ' := (Ξ i : C →+ C)) (fun n => hψ i n) (fun _ => rfl) (hT i) (hΘ i) z
  -- a larger submodule over which the equations hold
  choose L hL hNL hz'' using fun i : {i // i < j} => hN.exists_rTensor_fg_inclusion_eq (hz' i i.2)
  obtain ⟨P, hP, hNP, hs'⟩ := exists_fg_le_stable (fun i => map_add (Ξ i)) hC
    (hN.sup (Submodule.fg_iSup L hL))
  choose χ hχ hχ' using fun i => exists_restriction (hΞ i) (hs' i)
  choose U hU using fun i => exists_tensorOperator hE (hξ i) (hχ' i)
  refine ⟨P, χ, U, (Submodule.inclusion (le_sup_left.trans hNP)).rTensor E z, hP, hχ, hχ', hU, ?_,
    fun i hi => ?_⟩
  · rw [← hz, ← LinearMap.rTensor_comp_apply]
    rfl
  · have h1 := map_operator (f := Submodule.inclusion (le_sup_left.trans hNP)) (g := LinearMap.id)
      (fun n => P.subtype_injective ((hψ i n).trans (hχ i (Submodule.inclusion _ n)).symm))
      (fun _ => rfl) (hT i) (hU i) z
    have h2 := congrArg ((Submodule.inclusion
      ((le_iSup L ⟨i, hi⟩).trans (le_sup_right.trans hNP))).rTensor E) (hz'' ⟨i, hi⟩)
    rw [map_zero, map_zero, ← LinearMap.rTensor_comp_apply] at h2
    exact h1.symm.trans h2

variable [CharZero k] [IsNoetherianRing A] [IsScalarTower k A C] [Module.Flat A C]
  [IsNoetherianRing D] [Module.Injective D J] [Module.Injective A J]
  (hJ : ∀ a (x : J), φ a • x = a • x) (hE : ∀ a (e : E), φ a • e = a • e) {I : Ideal A}
  {ι : E →ₗ[D] J} (hι : Function.Injective ι)
  (hI : ∀ x, x ∈ Set.range ι ↔ ∃ n, ∀ a ∈ I ^ n, a • x = 0)
  (hξ : ∀ j a, ξ j * φ a = φ a * ξ j + φ (δ j a)) (hδ : ∀ j, ∀ a ∈ I, δ j a ∈ I)
  (hΞ : ∀ j a, Ξ j (algebraMap A C a) = algebraMap A C (δ j a))
  (hC : ∀ c : C, ∃ N : Submodule A C, N.FG ∧ c ∈ N ∧ ∀ j, ∀ x ∈ N, Ξ j x ∈ N)
  (hlie : ∀ i j, i < j → ∃ γ : Fin d → k, (∀ l, j ≤ l → γ l = 0) ∧
    ξ j * ξ i - ξ i * ξ j = ∑ l, γ l • ξ l ∧ ⁅Ξ j, Ξ i⁆ = ∑ l, γ l • Ξ l)
  {t : Fin d → C} (ht : ∀ j, Ξ j (t j) = 1) (ht' : ∀ i j, i < j → Ξ i (t j) = 0)
  (hΘ : ∀ j c e, Θ j (c ⊗ₜ e) = Ξ j c ⊗ₜ e + c ⊗ₜ (ξ j • e))

omit [CharZero k] in
include hJ hE hι hI hξ hδ hΞ hC hlie hΘ in
/-- Each operator is onto on the joint kernel of the earlier ones, up to elements killed by a
power. -/
theorem exists_iterate_eq (j : Fin d) (x : C ⊗[A] E) (hx : ∀ i < j, Θ i x = 0) :
    ∃ (p : ℕ) (x' : C ⊗[A] E), (∀ i < j, Θ i x' = 0) ∧ (Θ j)^[p] x = (Θ j)^[p + 1] x' := by
  obtain ⟨P, ψ, U, w, hP, hψ, hψ', hU, rfl, hw⟩ := exists_stable_preimage hE hξ hΞ hC hΘ hx
  choose V hV using fun i => exists_tensorOperator hJ (hξ i) (hψ' i)
  let κ : E →ₗ[A] J :=
    { toFun := ι
      map_add' := map_add ι
      map_smul' := fun a e => by rw [← hE, map_smul, hJ, RingHom.id_apply] }
  have : Module.Finite A P := Module.Finite.iff_fg.mpr hP
  have hUV (i) (v : P ⊗[A] E) : κ.lTensor P (U i v) = V i (κ.lTensor P v) :=
    map_operator (fun _ => rfl) (map_smul ι (ξ i)) (hU i) (hV i) v
  have hUΘ (i) (v : P ⊗[A] E) : P.subtype.rTensor E (U i v) = Θ i (P.subtype.rTensor E v) :=
    map_operator (ψ' := (Ξ i : C →+ C)) (fun n => hψ i n) (fun _ => rfl) (hU i) (hΘ i) v
  have hκ (v : P ⊗[A] E) (hv : κ.lTensor P v = 0) : P.subtype.rTensor E v = 0 := by
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := C) κ hι
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_apply, hv, map_zero, map_zero]
  obtain ⟨p, w', h1, h2⟩ := exists_operator_iterate_eq (ψ := ψ) (ι := κ) (j := j) hJ hI hξ hδ
    (fun i hi => by
      obtain ⟨γ, h0, h1, h2⟩ := hlie i j hi
      refine ⟨γ, h0, h1, fun n => P.subtype_injective ?_⟩
      simpa [← hψ] using commutator_apply_eq_sum (A := A) h2 n) hV w
    fun i hi => by rw [← hUV, hw i hi, map_zero]
  refine ⟨p, P.subtype.rTensor E w', fun i hi => ?_, ?_⟩
  · rw [← hUΘ]
    exact hκ _ ((hUV i w').trans (h1 i hi))
  · have hV' (p : ℕ) (v : P ⊗[A] E) : κ.lTensor P ((U j)^[p] v) = (V j)^[p] (κ.lTensor P v) :=
      Function.Semiconj.iterate_right (hUV j) p v
    have hΘ' (p : ℕ) (v : P ⊗[A] E) :
        P.subtype.rTensor E ((U j)^[p] v) = (Θ j)^[p] (P.subtype.rTensor E v) :=
      Function.Semiconj.iterate_right (hUΘ j) p v
    rw [← hΘ', ← hΘ', ← sub_eq_zero, ← map_sub]
    exact hκ _ (by rw [map_sub, hV', hV', h2, sub_self])

include hJ hE hι hI hξ hδ hΞ hC hlie ht ht' hΘ in
/-- **Derivations with coordinates are coregular on the torsion of an injective module.** -/
theorem exists_eq_of_coordinates (j : Fin d) (x : C ⊗[A] E) (hx : ∀ i < j, Θ i x = 0) :
    ∃ y, (∀ i < j, Θ i y = 0) ∧ Θ j y = x := by
  obtain ⟨p, x', hx', h⟩ := exists_iterate_eq hJ hE hι hI hξ hδ hΞ hC hlie hΘ j x hx
  have hs (m) (hm : ∀ i < j, Θ i m = 0) : ∀ i < j, Θ i (Θ j m) = 0 := by
    refine operator_operator_eq_zero (ψ := fun i => (Ξ i : C →+ C)) hE (fun i hi => ?_) hΘ hm
    obtain ⟨γ, h0, h1, h2⟩ := hlie i j hi
    exact ⟨γ, h0, h1, commutator_apply_eq_sum h2⟩
  have hL (i c) (m : C ⊗[A] E) : Θ i (c • m) = Ξ i c • m + c • Θ i m := by
    induction m with
    | zero => simp
    | add m m' h h' => simp only [map_add, smul_add, h, h']; abel
    | tmul c' e =>
      simp only [TensorProduct.smul_tmul', hΘ, smul_eq_mul, Derivation.leibniz, smul_add,
        TensorProduct.add_tmul]
      rw [mul_comm c']
      abel
  obtain ⟨y, hy, h'⟩ := exists_eq_pow_smul hL (ht j) (fun i => ht' i j) hs p 0 (x - Θ j x')
    (fun i hi => by rw [map_sub, hx i hi, hs x' hx' i hi, sub_zero]) (by
      rw [iterate_map_sub, h, Function.iterate_succ_apply, sub_self])
  refine ⟨x' + y, fun i hi => by rw [map_add, hx' i hi, hy i hi, add_zero], ?_⟩
  rw [map_add, h', pow_zero, one_smul, add_sub_cancel]

end SatakeTheory.MainEquivalence
