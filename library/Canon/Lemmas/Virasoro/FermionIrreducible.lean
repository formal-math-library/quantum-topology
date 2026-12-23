/-
The states of a chiral fermion form one irreducible representation of its field.
-/
import Canon.Lemmas.Virasoro.FermionPair
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange

/-!
# The chiral fermion is irreducible

The form on the Fock space pairs the descendants of the vacuum with the elements of a sector of a
free boson without a kernel, so every sector of real momentum is an irreducible module of the
Virasoro algebra.  On the two sectors of momenta `0` and `1` the weights are integers and half
integers, hence a subspace that is stable under the modes `L_n` is a sum of its parts in the two
sectors, and the vertex operator takes each vacuum to the other.

## Main results

* `VirasoroAlgebra.BosonPair.eq_bot_or_eq_top`: the subspaces of a sector stable under the `L_n`.
* `VirasoroAlgebra.FermionPair.eq_bot_or_eq_top`: those of both sectors, stable also under the
  vertex operator of charge `1`.
-/

noncomputable section

namespace VirasoroAlgebra

open Virasoro.Oscillator Polynomial

/-- A polynomial in `L 0` acts as the number `c` on a combination of descendants of an eigenvector
if it has the value `c` at enough weights. -/
theorem exists_forall_aeval {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule VirasoroAlgebra V] [LieModule ℂ VirasoroAlgebra V] {w u : V} {a : ℂ}
    (hw : ⁅L 0, w⁆ = a • w) (hu : u ∈ vacuumModule w) :
    ∃ n : ℕ, ∀ (p : ℂ[X]) (c : ℂ), (∀ k ≤ n, p.eval (a + (k : ℂ)) = c) →
      aeval (LieModule.toEnd ℂ VirasoroAlgebra V (L 0)) p u = c • u := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l, rfl⟩ := hu
    exact ⟨_, fun p c hp => by
      rw [Module.End.aeval_apply_of_mem_apply_eq_smul (lie_L_zero_descendant_eq_smul hw l),
        hp _ le_rfl]⟩
  | zero => exact ⟨0, fun p c _ => by rw [map_zero, smul_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨max m n, fun p c hp => by
      rw [map_add, hm p c fun k hk => hp k (hk.trans (le_max_left _ _)),
        hn p c fun k hk => hp k (hk.trans (le_max_right _ _)), smul_add]⟩
  | smul t x _ hx =>
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, fun p c hp => by rw [map_smul, hn p c hp, smul_comm]⟩

namespace BosonPair

variable {ν : ℝ} {P : Submodule ℂ (Sector ν)}

/-- A stable subspace of a sector that contains the vacuum is everything. -/
theorem eq_top_of_vac_mem (hP : ∀ n : ℤ, ∀ u ∈ P, ⁅L n, u⁆ ∈ P) (h : vac ν ∈ P) : P = ⊤ := by
  have hd : ∀ l, descendant (vac ν) l ∈ P := fun l => by
    induction l with
    | nil => exact h
    | cons n l ih => rw [descendant_cons]; exact hP _ _ ih
  refine eq_top_iff.2 fun v _ => ?_
  suffices cyclicSpan (ν : ℂ) ≤ P.map (poly ν) by
    obtain ⟨u, hu, he⟩ := this (poly_mem ν v)
    exact poly_injective ν he ▸ hu
  refine Submodule.span_le.2 ?_
  rintro _ ⟨l, rfl⟩
  exact ⟨_, hd l, poly_descendant ν l⟩

/-- A stable subspace with a nonzero element contains one with a constant term. -/
theorem exists_constantTerm_ne_zero (hP : ∀ n : ℤ, ∀ u ∈ P, ⁅L n, u⁆ ∈ P) {u : Sector ν}
    (hu : u ∈ P) (hu0 : u ≠ 0) : ∃ w ∈ P, constantTerm ν w ≠ 0 := by
  by_contra! hc
  refine hu0 (poly_injective ν ?_)
  rw [map_zero]
  refine eq_zero_of_forall_form ν (poly_mem ν u) fun v hv => ?_
  have key : ∀ l, ∀ w ∈ P, form (poly ν w) (vacuumDescendant (ν : ℂ) l) = 0 := fun l => by
    induction l with
    | nil => exact fun w hw => (form_comm _ _).trans (hc w hw)
    | cons n l ih =>
      intro w hw
      have h := ih _ (hP ((n : ℤ) + 1) w hw)
      rwa [poly_lie, form_L_left] at h
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨l, rfl⟩ := hv; exact key l u hu
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul t x _ hx => rw [map_smul, hx, smul_zero]

/-- **A sector of real momentum is an irreducible module of the Virasoro algebra.** -/
theorem eq_bot_or_eq_top (hP : ∀ n : ℤ, ∀ u ∈ P, ⁅L n, u⁆ ∈ P) : P = ⊥ ∨ P = ⊤ := by
  refine or_iff_not_imp_left.2 fun hbot => ?_
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨w, hw, hw0⟩ := exists_constantTerm_ne_zero hP hu hu0
  have h := C_coeff_zero_mem_of_D_zero_mem (P.map (poly ν)) (by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨⁅L 0, u⁆ - ((ν : ℂ) ^ 2 / 2) • u, sub_mem (hP 0 u hu) (P.smul_mem _ hu), ?_⟩
    rw [map_sub, map_smul, poly_lie, L_zero]
    simp) ⟨w, hw, rfl⟩
  obtain ⟨x, hx, hx'⟩ := h
  refine eq_top_of_vac_mem hP ?_
  have hv : x = constantTerm ν w • vac ν := poly_injective ν (by
    rw [hx', map_smul, poly_vac, constantTerm, LinearMap.comp_apply, form_one_left,
      MvPolynomial.smul_eq_C_mul, mul_one])
  rw [hv] at hx
  exact (P.smul_mem_iff hw0).1 hx

/-- The descendants of the vacuum span the sector. -/
theorem mem_vacuumModule (u : Sector ν) : u ∈ vacuumModule (vac ν) := by
  suffices cyclicSpan (ν : ℂ) ≤ (vacuumModule (vac ν)).map (poly ν) by
    obtain ⟨w, hw, he⟩ := this (poly_mem ν u)
    exact poly_injective ν he ▸ hw
  refine Submodule.span_le.2 ?_
  rintro _ ⟨l, rfl⟩
  exact ⟨_, Submodule.subset_span ⟨l, rfl⟩, poly_descendant ν l⟩

end BosonPair

namespace FermionPair

open BosonPair (Sector vac atInt between)

/-- The states of one sector are combinations of descendants of its vacuum. -/
theorem mk_mem_vacuumModule (μ : ℝ) (u : Sector 0) (w : Sector μ) :
    mk μ (u, 0) ∈ vacuumModule (chiralState μ 0) ∧
      mk μ (0, w) ∈ vacuumModule (chiralState μ 1) := by
  have key : ∀ l, descendant (chiralState μ 0) l = mk μ (descendant (vac 0) l, 0) ∧
      descendant (chiralState μ 1) l = mk μ (0, descendant (vac μ) l) := fun l => by
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons n l ih =>
      simp only [descendant_cons]
      rw [ih.1, ih.2, lie_mk, lie_mk, lie_zero, lie_zero]
      exact ⟨rfl, rfl⟩
  constructor
  · refine (Submodule.span_le (p := (vacuumModule (chiralState μ 0)).comap
      ((mk μ).toLinearMap ∘ₗ LinearMap.inl ℂ _ _))).2 ?_ (BosonPair.mem_vacuumModule u)
    rintro _ ⟨l, rfl⟩
    exact Submodule.subset_span ⟨l, (key l).1⟩
  · refine (Submodule.span_le (p := (vacuumModule (chiralState μ 1)).comap
      ((mk μ).toLinearMap ∘ₗ LinearMap.inr ℂ _ _))).2 ?_ (BosonPair.mem_vacuumModule w)
    rintro _ ⟨l, rfl⟩
    exact Submodule.subset_span ⟨l, (key l).2⟩

variable {N : Submodule ℂ (Chiral 1)}

/-- A subspace that is stable under `L 0` contains the parts of its elements in both sectors, as
the weights are integers in one and half integers in the other. -/
theorem mk_left_mem (hL : ∀ x ∈ N, ⁅L 0, x⁆ ∈ N) {u : Sector 0} {w : Sector 1}
    (h : mk 1 (u, w) ∈ N) : mk 1 (u, 0) ∈ N := by
  classical
  obtain ⟨m, hm⟩ := exists_forall_aeval (lie_chiralState 1 0).1 (mk_mem_vacuumModule 1 u w).1
  obtain ⟨n, hn⟩ := exists_forall_aeval (lie_chiralState 1 1).1 (mk_mem_vacuumModule 1 u w).2
  let A : Finset ℂ := (Finset.range (m + 1)).image fun k : ℕ => (k : ℂ)
  let B : Finset ℂ := (Finset.range (n + 1)).image fun k : ℕ => 1 / 2 + (k : ℂ)
  let p : ℂ[X] := Lagrange.interpolate (A ∪ B) id fun z => if z ∈ A then 1 else 0
  have hp : ∀ z ∈ A ∪ B, p.eval z = if z ∈ A then 1 else 0 := fun z hz =>
    Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) hz
  have h1 := hm p 1 fun k hk => by
    have hA : (k : ℂ) ∈ A := Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    simp only [BosonPair.weight, Matrix.cons_val_zero, Complex.ofReal_zero, zero_add]
    rw [hp _ (Finset.mem_union_left _ hA), if_pos hA]
  have h2 := hn p 0 fun k hk => by
    have hB : 1 / 2 + (k : ℂ) ∈ B :=
      Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    have hA : 1 / 2 + (k : ℂ) ∉ A := fun hA => by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hA
      have h3 : (2 * j : ℂ) = 1 + 2 * k := by linear_combination 2 * hj
      have h4 : 2 * j = 1 + 2 * k := by exact_mod_cast h3
      omega
    have h5 : ((BosonPair.weight 1 1 : ℝ) : ℂ) + (k : ℂ) = 1 / 2 + (k : ℂ) := by
      simp [BosonPair.weight]
    rw [h5, hp _ (Finset.mem_union_right _ hB), if_neg hA]
  have h3 := aeval_apply_smul_mem_of_le_comap h p
    (LieModule.toEnd ℂ VirasoroAlgebra (Chiral 1) (L 0)) hL
  have h4 : mk 1 (u, w) = mk 1 (u, 0) + mk 1 (0, w) := by rw [← map_add]; simp
  rwa [h4, map_add, h1, h2, one_smul, zero_smul, add_zero] at h3

/-- **The states of the chiral fermion form one irreducible representation.** -/
theorem eq_bot_or_eq_top (hL : ∀ n : ℤ, ∀ x ∈ N, ⁅L n, x⁆ ∈ N)
    (hV : ∀ a : ℝ, ∀ x ∈ N, vertex 1 a x ∈ N) : N = ⊥ ∨ N = ⊤ := by
  have hr : ∀ {u : Sector 0} {w : Sector 1}, mk 1 (u, w) ∈ N → mk 1 (0, w) ∈ N := fun {u w} h => by
    have h1 := sub_mem h (mk_left_mem (hL 0) h)
    rw [← map_sub] at h1
    simpa using h1
  have h0 := BosonPair.eq_bot_or_eq_top (ν := 0)
    (P := N.comap ((mk 1).toLinearMap ∘ₗ LinearMap.inl ℂ _ _)) fun n u hu => by
      have h := hL n _ hu
      change ⁅L n, mk 1 (u, 0)⁆ ∈ N at h
      rwa [lie_mk, lie_zero] at h
  have h1 := BosonPair.eq_bot_or_eq_top (ν := 1)
    (P := N.comap ((mk 1).toLinearMap ∘ₗ LinearMap.inr ℂ _ _)) fun n u hu => by
      have h := hL n _ hu
      change ⁅L n, mk 1 (0, u)⁆ ∈ N at h
      rwa [lie_mk, lie_zero] at h
  have h01 : chiralState 1 0 ∈ N ↔ chiralState 1 1 ∈ N := by
    constructor <;> intro h
    · have h2 := hV 0 _ h
      change vertex 1 0 (mk 1 (vac 0, 0)) ∈ N at h2
      have h4 : atInt (between 0 1) 0 = between 0 1 0 := by
        simpa using BosonPair.atInt_intCast (between 0 1) 0
      rw [vertex_mk, map_zero, h4] at h2
      have h3 := BosonPair.between_vac 1 0
      simp only [Nat.factorial_zero, Nat.cast_one, one_smul, Nat.cast_zero, pow_zero,
        Module.End.one_apply] at h3
      rwa [h3] at h2
    · have h2 := hV (-1) _ h
      change vertex 1 (-1) (mk 1 (0, vac 1)) ∈ N at h2
      rw [vertex_mk, map_zero, show (-1 : ℝ) + 1 ^ 2 = ((0 : ℤ) : ℝ) by norm_num,
        BosonPair.atInt_intCast, BosonPair.between_back_zero] at h2
      exact h2
  by_cases h : chiralState 1 0 ∈ N
  · refine Or.inr (eq_top_iff.2 fun v _ => mem_of_chiralState 1 N (fun i => ?_)
      (fun k _ => hL (-k)) v)
    fin_cases i
    exacts [h, h01.1 h]
  · refine Or.inl ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
    obtain ⟨⟨u, w⟩, rfl⟩ := (mk 1).surjective x
    have hu : mk 1 (u, 0) ∈ N := mk_left_mem (hL 0) hx
    have hw := hr hx
    have h2 := h0.resolve_right fun ht => h (ht ▸ Submodule.mem_top : vac 0 ∈ _)
    have h3 := h1.resolve_right fun ht => h (h01.2 (ht ▸ Submodule.mem_top : vac 1 ∈ _))
    rw [(Submodule.eq_bot_iff _).1 h2 u hu, (Submodule.eq_bot_iff _).1 h3 w hw]
    exact map_zero _

end FermionPair

end VirasoroAlgebra
