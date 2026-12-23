/-
The Goldman pairing is nondegenerate on classes of crossed homomorphisms.
-/
import Canon.Lemmas.SU2Rep.LocusDimension
import Canon.Lemmas.SU2Rep.QuaternionConj
import Canon.Lemmas.SU2Rep.StandardGenerators

/-!
# Nondegeneracy of the Goldman pairing

In a free group on `a 0, …, b (g - 1)` the formula of the Goldman pairing makes sense for crossed
homomorphisms that need not vanish on the product `R` of the commutators, and there it has no
radical: the values of the first argument on the four words at the handle `i` are determined,
handle by handle, by its pairings with the crossed homomorphisms supported at one letter.  For a
group with standard generators a crossed homomorphism in the radical pairs on the free group
through the value at `R` only, hence differs from a principal one by an element of that radical.

## Main results

* `SU2Rep.eq_zero_of_forall_goldmanForm_free_eq_zero`: the formula on a free group has no radical.
* `Casson.mem_coboundaries_of_forall_goldmanForm_eq_zero`: for standard generators the radical of
  the pairing consists of the principal crossed homomorphisms.
-/

open Matrix

namespace SU2Rep

/-- A matrix of `su(2)` that is orthogonal to `su(2)` for the trace form is zero. -/
theorem eq_zero_of_forall_re_trace_mul {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W ∈ su2)
    (h : ∀ Y ∈ su2, ((W * Y).trace).re = 0) : W = 0 :=
  by_contra fun h0 => re_trace_mul_self_ne_zero hW h0 (h W hW)

variable {g : ℕ} (σ : FreeGroup (Fin g ⊕ Fin g) →* specialUnitaryGroup (Fin 2) ℂ)

/-- The Goldman formula in terms of the values of the first crossed homomorphism on inverses. -/
theorem goldmanForm_eq_sum_trace_inv {Γ : Type*} [Group Γ] (a b : Fin g → Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ cocycles ρ) (v : Γ → Matrix (Fin 2) (Fin 2) ℂ) :
    goldmanForm a b ρ u v = ∑ i : Fin g,
      ((((u (commutatorProd a b i)⁻¹ -
            u (commutatorProd a b i * a i * b i * (a i)⁻¹)⁻¹) * v (a i)).trace).re +
        (((u (commutatorProd a b i * a i)⁻¹ -
            u (commutatorProd a b i * (a i * b i * (a i)⁻¹ * (b i)⁻¹))⁻¹) * v (b i)).trace).re) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cupForm, cup_eq_trace_inv_mul ρ hu.2, sub_mul, trace_sub, Complex.sub_re]
  ring

/-- The value on `(C z)⁻¹` of a crossed homomorphism vanishing on `C`. -/
theorem cocycle_inv_mul_of_eq_zero {Γ : Type*} [Group Γ]
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ cocycles ρ) {C : Γ} (hC : u C = 0) (z : Γ) : u (C * z)⁻¹ = u z⁻¹ := by
  rw [_root_.mul_inv_rev, hu.2, cocycle_inv ρ hu.2 C, hC]
  simp

/-- A crossed homomorphism `u` with `u ((a b a⁻¹)⁻¹) = 0` and `u a⁻¹ = u ((a b a⁻¹ b⁻¹)⁻¹)` vanishes
on `a` and `b`. -/
theorem cocycle_eq_zero_of_handle {Γ : Type*} [Group Γ]
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ cocycles ρ) {a b : Γ} (h1 : u (a * b * a⁻¹)⁻¹ = 0)
    (h2 : u a⁻¹ = u (a * b * a⁻¹ * b⁻¹)⁻¹) : u a = 0 ∧ u b = 0 := by
  have hA : u a⁻¹ = u b := by
    rw [h2, _root_.mul_inv_rev, inv_inv, hu.2, h1]
    simp
  have hBA : u (b⁻¹ * a⁻¹) = 0 := by
    rw [hu.2, hA, ← hu.2, inv_mul_cancel, cocycle_one ρ hu]
  have ha : u a = 0 := by
    rw [show (a * b * a⁻¹)⁻¹ = a * (b⁻¹ * a⁻¹) by group, hu.2, hBA] at h1
    simpa using h1
  refine ⟨ha, ?_⟩
  rw [← hA, cocycle_inv ρ hu.2, ha]
  simp

/-- The formula of the Goldman pairing on a free group has no radical. -/
theorem eq_zero_of_forall_goldmanForm_free_eq_zero
    {U : FreeGroup (Fin g ⊕ Fin g) → Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ cocycles σ)
    (h : ∀ V ∈ cocycles σ, goldmanForm (fun j => FreeGroup.of (Sum.inl j))
      (fun j => FreeGroup.of (Sum.inr j)) σ U V = 0) : U = 0 := by
  classical
  set A : Fin g → FreeGroup (Fin g ⊕ Fin g) := fun j => FreeGroup.of (Sum.inl j) with hA
  set B : Fin g → FreeGroup (Fin g ⊕ Fin g) := fun j => FreeGroup.of (Sum.inr j) with hB
  have hmem : ∀ (k : Fin g ⊕ Fin g) (Y : Matrix (Fin 2) (Fin 2) ℂ), Y ∈ su2 →
      ∀ l, (Pi.single k Y : Fin g ⊕ Fin g → Matrix (Fin 2) (Fin 2) ℂ) l ∈ su2 := by
    intro k Y hY l
    rcases eq_or_ne l k with rfl | hl
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hl]
      exact su2.zero_mem
  have hca : ∀ i : Fin g, U (commutatorProd A B i)⁻¹ =
      U (commutatorProd A B i * A i * B i * (A i)⁻¹)⁻¹ := by
    intro i
    refine sub_eq_zero.1 (eq_zero_of_forall_re_trace_mul (su2.sub_mem (hU.1 _) (hU.1 _))
      fun Y hY => ?_)
    have h' := h _ (freeCocycle_mem_cocycles σ (hmem (Sum.inl i) Y hY))
    rw [goldmanForm_eq_sum_trace_inv A B σ hU, Finset.sum_eq_single i] at h'
    · simpa [hA, hB, freeCocycle_of] using h'
    · intro j _ hj
      simp [hA, hB, freeCocycle_of, hj]
    · simp
  have hcb : ∀ i : Fin g, U (commutatorProd A B i * A i)⁻¹ =
      U (commutatorProd A B i * (A i * B i * (A i)⁻¹ * (B i)⁻¹))⁻¹ := by
    intro i
    refine sub_eq_zero.1 (eq_zero_of_forall_re_trace_mul (su2.sub_mem (hU.1 _) (hU.1 _))
      fun Y hY => ?_)
    have h' := h _ (freeCocycle_mem_cocycles σ (hmem (Sum.inr i) Y hY))
    rw [goldmanForm_eq_sum_trace_inv A B σ hU, Finset.sum_eq_single i] at h'
    · simpa [hA, hB, freeCocycle_of] using h'
    · intro j _ hj
      simp [hA, hB, freeCocycle_of, hj]
    · simp
  have step : ∀ i : Fin g, U (commutatorProd A B i) = 0 → U (A i) = 0 ∧ U (B i) = 0 := by
    intro i hC
    refine cocycle_eq_zero_of_handle σ hU ?_ ?_
    · rw [← cocycle_inv_mul_of_eq_zero σ hU hC,
        show commutatorProd A B i * (A i * B i * (A i)⁻¹) =
          commutatorProd A B i * A i * B i * (A i)⁻¹ by group, ← hca i,
        cocycle_inv σ hU.2, hC]
      simp
    · have e := hcb i
      rwa [cocycle_inv_mul_of_eq_zero σ hU hC, cocycle_inv_mul_of_eq_zero σ hU hC] at e
  have hC : ∀ k, k ≤ g → U (commutatorProd A B k) = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [show commutatorProd A B 0 = 1 from prod_take_ofFn_zero _]
      exact cocycle_one σ hU
    | succ k ih =>
      intro hk
      have hk0 := ih (Nat.le_of_succ_le hk)
      obtain ⟨ha, hb⟩ := step ⟨k, hk⟩ hk0
      rw [show commutatorProd A B (k + 1) = commutatorProd A B k *
          (A ⟨k, hk⟩ * B ⟨k, hk⟩ * (A ⟨k, hk⟩)⁻¹ * (B ⟨k, hk⟩)⁻¹) from
        prod_take_ofFn_succ _ (⟨k, hk⟩ : Fin g)]
      simp [hU.2, cocycle_inv σ hU.2, hk0, ha, hb]
  refine cocycle_eq_zero_of_generators σ hU fun k => ?_
  rcases k with i | i
  · exact (step i (hC i i.2.le)).1
  · exact (step i (hC i i.2.le)).2

/-- The pairing of a principal crossed homomorphism with any crossed homomorphism is the trace form
of its vector and the value at the product of the commutators. -/
theorem goldmanForm_coboundaryMap_left {Γ : Type*} [Group Γ] (a b : Fin g → Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ)
    {v : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hv : v ∈ cocycles ρ) :
    goldmanForm a b ρ (coboundaryMap ρ X) v = ((X * v (commutatorProd a b g)).trace).re := by
  have h := foxSum_coboundary a b (fun z => ((X * v z).trace).re)
  rw [← foxSum_congr a b (cup_coboundary_left ρ X hv.2), cocycle_one ρ hv, mul_zero, trace_zero,
    Complex.zero_re, sub_zero] at h
  rw [commutatorProd, prod_take_ofFn_self]
  exact h

end SU2Rep

namespace Casson

open SU2Rep

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ}

/-- **Nondegeneracy of the Goldman pairing.**  For standard generators, a crossed homomorphism
that pairs to zero with every crossed homomorphism is principal. -/
theorem mem_coboundaries_of_forall_goldmanForm_eq_zero (hab : IsStandardGenerators a b)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ cocycles ρ) (h : ∀ v ∈ cocycles ρ, goldmanForm a b ρ u v = 0) :
    u ∈ coboundaries ρ := by
  classical
  set π : FreeGroup (Fin g ⊕ Fin g) →* Γ := FreeGroup.lift (Sum.elim a b) with hπ
  set A : Fin g → FreeGroup (Fin g ⊕ Fin g) := fun j => FreeGroup.of (Sum.inl j) with hA
  set B : Fin g → FreeGroup (Fin g ⊕ Fin g) := fun j => FreeGroup.of (Sum.inr j) with hB
  set R := commutatorProd A B g with hR
  have hU : u ∘ π ∈ cocycles (ρ.comp π) :=
    ⟨fun w => hu.1 _, fun v w => by simp [hu.2]⟩
  let L : cocycles (ρ.comp π) →ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearMap.pi su2CoordLin ∘ₗ (LinearMap.proj R) ∘ₗ (cocycles (ρ.comp π)).subtype
  let Φ : Module.Dual ℝ (cocycles (ρ.comp π)) :=
    goldmanFormBilin A B (ρ.comp π) (u ∘ π) ∘ₗ (cocycles (ρ.comp π)).subtype
  have hker : ∀ V, L V = 0 → Φ V = 0 := by
    intro V hV
    have hVR : V.1 R = 0 := by
      rw [← su2Mat_su2CoordLin (V.2.1 R)]
      exact su2Mat_eq_zero_iff.2 ⟨congrFun hV 0, congrFun hV 1, congrFun hV 2⟩
    have hfree : V.1 = freeCocycle (ρ.comp π) fun k => V.1 (FreeGroup.of k) :=
      eq_of_cocycle_identity_of_generators (ρ.comp π) V.2.2 (freeCocycle_mul _ _)
        fun k => by rw [freeCocycle_of]
    obtain ⟨v, hv, hvk⟩ := (hab.exists_mem_cocycles_iff ρ fun k => V.1 (FreeGroup.of k)).2
      ⟨fun k => V.2.1 _, (congrFun hfree R).symm.trans hVR⟩
    have hcomp : v ∘ π = V.1 := by
      rw [comp_eq_freeCocycle ρ π hv.2, hfree]
      congr 1
      funext k
      simp [hπ, hvk]
    change goldmanForm A B (ρ.comp π) (u ∘ π) V.1 = 0
    rw [← hcomp]
    exact (by simpa [hπ, hA, hB] using (goldmanForm_map π A B ρ u v).symm :
      goldmanForm A B (ρ.comp π) (fun w => u (π w)) (fun w => v (π w)) =
        goldmanForm a b ρ u v).trans (h v hv)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual ℝ (Fin 3 → ℝ), ψ ∘ₗ L = Φ := by
    have hmem : Φ ∈ L.dualMap.range := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      exact fun V hV => hker V hV
    exact hmem
  set c : Fin 3 → ℝ := fun e => -(ψ (Pi.single e 1) / 2) with hc
  set X := su2Mat (c 0) (c 1) (c 2) with hX
  have hXU : u ∘ π - coboundaryMap (ρ.comp π) X = 0 := by
    refine eq_zero_of_forall_goldmanForm_free_eq_zero (ρ.comp π)
      (Submodule.sub_mem _ hU (coboundaries_le_cocycles _ ⟨X, su2Mat_mem _ _ _, rfl⟩))
      fun V hV => ?_
    change goldmanFormBilin A B (ρ.comp π) (u ∘ π - coboundaryMap (ρ.comp π) X) V = 0
    rw [map_sub, LinearMap.sub_apply]
    change goldmanForm A B (ρ.comp π) (u ∘ π) V -
      goldmanForm A B (ρ.comp π) (coboundaryMap (ρ.comp π) X) V = 0
    rw [goldmanForm_coboundaryMap_left A B _ X hV, sub_eq_zero]
    have h1 : goldmanForm A B (ρ.comp π) (u ∘ π) V = ψ (L ⟨V, hV⟩) :=
      (LinearMap.congr_fun hψ ⟨V, hV⟩).symm
    rw [h1, pi_eq_sum_univ' (L ⟨V, hV⟩), map_sum, ← su2Mat_su2CoordLin (hV.1 R), hX,
      re_trace_su2Mat_mul, Fin.sum_univ_three]
    simp only [map_smul, smul_eq_mul, hc, L, LinearMap.comp_apply, LinearMap.pi_apply,
      Submodule.subtype_apply, LinearMap.proj_apply]
    ring
  refine ⟨X, su2Mat_mem _ _ _, funext fun γ => ?_⟩
  obtain ⟨w, rfl⟩ := hab.1 γ
  exact (sub_eq_zero.1 (congrFun hXU w)).symm

end Casson
