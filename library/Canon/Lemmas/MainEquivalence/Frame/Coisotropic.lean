import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GoodFiltration
import Canon.Lemmas.MainEquivalence.Frame.Integrability
import Mathlib.Algebra.Module.GradedModule

/-!
# Characteristic varieties are coisotropic

Let `M` be a module with a good filtration over a ring with a differential frame over a Noetherian
`ℚ`-algebra. The commutator of two operators whose symbols vanish on a component of the
characteristic variety of `M` has a symbol vanishing there. This is Gabber's theorem for the modules
over the Rees ring of the order filtration.

## Main results

* `DifferentialFrame.Filtration.IsGood.symbol_commutator_mem`
-/

noncomputable section

open MvPolynomial DirectSum

universe u v w

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  {M : Type w} [AddCommGroup M] [Module D M]

variable (Φ) in
/-- The operators of order at most `i`. -/
abbrev piece (i : ℕ) : AddSubgroup D := Φ.orderLT (i + 1)

/-- The elements of degree at most `i`. -/
abbrev Filtration.piece (G : Φ.Filtration M) (i : ℕ) : AddSubgroup M := G.level (i + 1)

instance : SetLike.GradedMonoid Φ.piece where
  one_mem := Φ.one_mem_orderLT
  mul_mem i j _ _ hP hQ := Φ.mul_mem_orderLT (a := i) (b := j + 1) hP hQ

instance (G : Φ.Filtration M) : SetLike.GradedSMul Φ.piece G.piece where
  smul_mem _ _ _ _ hP hm := G.smul_mem_succ hP hm

theorem Filtration.IsGood.symbol_commutator_mem [IsNoetherianRing R] [Algebra ℚ R]
    {G : Φ.Filtration M} (hG : G.IsGood) {p : Ideal (MvPolynomial (Fin n) R)}
    (hp : p ∈ (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).minimalPrimes) {a b : ℕ}
    {P Q : D} (hP : P ∈ Φ.orderLT (a + 1)) (hQ : Q ∈ Φ.orderLT (b + 1))
    (hPp : Φ.symbol a P ∈ p) (hQp : Φ.symbol b Q ∈ p) :
    Φ.symbol (a + b - 1) (P * Q - Q * P) ∈ p := by
  classical
  have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  let σ : (⨁ i, Φ.piece i) →+* MvPolynomial (Fin n) R :=
    DirectSum.toSemiring (fun i => (Φ.symbol i).comp (Φ.piece i).subtype)
      (by
        show Φ.symbol 0 1 = 1
        rw [← Φ.nf_one, Φ.symbol_nf (isHomogeneous_one _ _)])
      (fun P Q => Φ.symbol_mul P.2 Q.2)
  have hσ' : ∀ i P, σ (DirectSum.of (fun i => Φ.piece i) i P) = Φ.symbol i P :=
    fun i P => DirectSum.toSemiring_of _ _ _ _ _
  let π : (⨁ i, G.piece i) →+ G.Gr := DirectSum.toAddMonoid fun j => G.cls j
  have hπ' : ∀ i x, π (DirectSum.of (fun i => G.piece i) i x) = G.cls i x :=
    fun i x => DirectSum.toAddMonoid_of _ _ _
  let h : ⨁ i, Φ.piece i := DirectSum.of (fun i => Φ.piece i) 1
    ⟨1, Φ.orderLT_mono (Nat.le_succ 1) Φ.one_mem_orderLT⟩
  have hmul : ∀ i (P : Φ.piece i), h * DirectSum.of (fun i => Φ.piece i) i P =
      DirectSum.of (fun i => Φ.piece i) (i + 1) ⟨P, Φ.orderLT_mono (Nat.le_succ _) P.2⟩ :=
    fun i P => by
      rw [DirectSum.of_mul_of]
      exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_comm 1 i) (one_mul _))
  have hsmul : ∀ i (x : G.piece i), h • DirectSum.of (fun i => G.piece i) i x =
      DirectSum.of (fun i => G.piece i) (i + 1) ⟨x, G.mono' (Nat.le_succ _) x.2⟩ :=
    fun i x => by
      rw [DirectSum.Gmodule.of_smul_of]
      exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_comm 1 i) (one_smul _ _))
  have hcom : P * Q - Q * P ∈ Φ.orderLT (a + b) := by
    refine Φ.mem_orderLT_of_symbol_eq_zero (sub_mem (Φ.mul_mem_orderLT (b := b + 1) hP hQ) ?_) ?_
    · rw [add_comm a]
      exact Φ.mul_mem_orderLT (b := a + 1) hQ hP
    · rw [map_sub, Φ.symbol_mul hP hQ, add_comm a, Φ.symbol_mul hQ hP, mul_comm, sub_self]
  have hcom' : P * Q - Q * P ∈ Φ.piece (a + b - 1) := Φ.orderLT_mono (by omega) hcom
  have key := Integrability.mem_of_commutator (σ := σ) (π := π) (h := h) hp
    (P := DirectSum.of (fun i => Φ.piece i) a ⟨P, hP⟩)
    (Q := DirectSum.of (fun i => Φ.piece i) b ⟨Q, hQ⟩)
    (C := DirectSum.of (fun i => Φ.piece i) (a + b - 1) ⟨P * Q - Q * P, hcom'⟩)
    (fun s => by
      induction s using MvPolynomial.induction_on' with
      | monomial α c =>
        exact ⟨DirectSum.of (fun i => Φ.piece i) α.degree ⟨Φ.nf (monomial α c),
          Φ.nf_mem_orderLT (monomial_mem_polyLT _ (Nat.lt_succ_self _))⟩,
          (hσ' _ _).trans (Φ.symbol_nf (isHomogeneous_monomial _ rfl))⟩
      | add s t hs ht =>
        obtain ⟨x, rfl⟩ := hs
        obtain ⟨y, rfl⟩ := ht
        exact ⟨x + y, map_add _ _ _⟩)
    (fun y => by
      induction y using G.gr_induction with
      | zero => exact ⟨0, map_zero _⟩
      | add s t hs ht =>
        obtain ⟨x, rfl⟩ := hs
        obtain ⟨y, rfl⟩ := ht
        exact ⟨x + y, map_add _ _ _⟩
      | cls j x => exact ⟨_, hπ' j x⟩)
    (fun P x => by
      induction P using DirectSum.induction_on with
      | zero => rw [zero_smul, map_zero, map_zero, zero_smul]
      | add P Q hP hQ => rw [add_smul, map_add, hP, hQ, map_add, add_smul]
      | of i P =>
        induction x using DirectSum.induction_on with
        | zero => rw [smul_zero, map_zero, smul_zero]
        | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
        | of j x =>
          rw [DirectSum.Gmodule.of_smul_of, hσ', hπ', hπ', G.symbol_smul_cls P.2]
          rfl)
    ((hσ' _ _).trans (Φ.symbol_eq_zero Φ.one_mem_orderLT))
    (fun r hr => by
      have h₁ : ∀ i, Φ.symbol i (r i : D) = 0 := fun i => by
        have h₂ : ∀ r : ⨁ i, Φ.piece i, homogeneousComponent i (σ r) = Φ.symbol i (r i : D) :=
          fun r => by
            induction r using DirectSum.induction_on with
            | zero => rw [map_zero, map_zero]; exact (map_zero (Φ.symbol i)).symm
            | add P Q hP hQ => rw [map_add, map_add, hP, hQ]; exact (map_add (Φ.symbol i) _ _).symm
            | of j P =>
              rw [hσ', homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
                (Φ.symbol_isHomogeneous j _)), DirectSum.coe_of_apply]
              by_cases hij : i = j
              · rw [if_pos hij, if_pos hij.symm, hij]
              · rw [if_neg hij, if_neg (Ne.symm hij)]
                exact (map_zero (Φ.symbol i)).symm
        rw [← h₂, hr, map_zero]
      have h₂ : ∀ i, ∃ r', DirectSum.of (fun i => Φ.piece i) i (r i) = h * r' := fun i => by
        have h₃ := Φ.mem_orderLT_of_symbol_eq_zero (r i).2 (h₁ i)
        rcases i with _ | i
        · rw [Φ.orderLT_zero, AddSubgroup.mem_bot] at h₃
          exact ⟨0, by rw [mul_zero, show r 0 = 0 from Subtype.ext h₃, map_zero]⟩
        · exact ⟨_, (hmul i ⟨_, h₃⟩).symm⟩
      choose r' hr' using h₂
      exact ⟨∑ i ∈ DFinsupp.support r, r' i, by
        rw [Finset.mul_sum, ← Finset.sum_congr rfl fun i _ => hr' i, DirectSum.sum_support_of]⟩)
    (fun x hx => by
      have h₁ : ∀ i, (x i : M) ∈ G.level i := fun i => by
        have h₂ : ∀ x : ⨁ i, G.piece i, G.component i (π x) = QuotientAddGroup.mk (x i) :=
          fun x => by
            induction x using DirectSum.induction_on with
            | zero => rw [map_zero, map_zero]; rfl
            | add x y hx hy => rw [map_add, map_add, hx, hy]; rfl
            | of j x =>
              rw [hπ']
              by_cases hij : i = j
              · subst hij
                rw [G.component_cls_self, DirectSum.of_eq_same]
              · rw [G.component_cls_of_ne (Ne.symm hij), DirectSum.of_eq_of_ne _ _ _ hij]
                rfl
        have h₃ := h₂ x
        rw [hx, map_zero, eq_comm, QuotientAddGroup.eq_zero_iff] at h₃
        exact AddSubgroup.mem_addSubgroupOf.1 h₃
      have h₂ : ∀ i, ∃ x', DirectSum.of (fun i => G.piece i) i (x i) = h • x' := fun i => by
        have h₃ := h₁ i
        rcases i with _ | i
        · rw [G.level_zero, AddSubgroup.mem_bot] at h₃
          exact ⟨0, by rw [smul_zero, show x 0 = 0 from Subtype.ext h₃, map_zero]⟩
        · exact ⟨_, (hsmul i ⟨_, h₃⟩).symm⟩
      choose x' hx' using h₂
      exact ⟨∑ i ∈ DFinsupp.support x, x' i, by
        rw [Finset.smul_sum, ← Finset.sum_congr rfl fun i _ => hx' i, DirectSum.sum_support_of]⟩)
    (fun r => by
      induction r using DirectSum.induction_on with
      | zero => rw [mul_zero, zero_mul]
      | add P Q hP hQ => rw [mul_add, hP, hQ, add_mul]
      | of i P =>
        rw [DirectSum.of_mul_of, DirectSum.of_mul_of]
        exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_comm 1 i)
          ((one_mul _).trans (mul_one _).symm)))
    (fun x hx => by
      have h₁ : ∀ x : ⨁ i, G.piece i, ∀ j, ((h • x) (j + 1) : M) = x j := fun x j => by
        induction x using DirectSum.induction_on with
        | zero => rw [smul_zero]; rfl
        | add x y hx hy => 
          rw [smul_add]
          exact congrArg₂ (· + ·) hx hy
        | of i x =>
          rw [hsmul, DirectSum.coe_of_apply, DirectSum.coe_of_apply]
          by_cases hij : i = j
          · rw [if_pos hij, if_pos (by rw [hij])]
          · rw [if_neg hij, if_neg (by omega)]
            rfl
      refine DFinsupp.ext fun j => Subtype.ext ?_
      rw [← h₁, hx]
      rfl)
    (by
      have h₁ : DirectSum.of (fun i => Φ.piece i) b ⟨Q, hQ⟩ *
          DirectSum.of (fun i => Φ.piece i) a ⟨P, hP⟩ = DirectSum.of (fun i => Φ.piece i) (a + b)
            ⟨Q * P, by rw [add_comm a]; exact Φ.mul_mem_orderLT (b := a + 1) hQ hP⟩ := by
        rw [DirectSum.of_mul_of]
        exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_comm b a) rfl)
      rw [hmul, DirectSum.of_mul_of, h₁, ← map_sub]
      rcases Nat.eq_zero_or_pos (a + b) with h0 | h0
      · rw [h0, Φ.orderLT_zero, AddSubgroup.mem_bot] at hcom
        exact ((congrArg _ (Subtype.ext hcom : _ = (0 : Φ.piece (a + b)))).trans (map_zero _)).trans
          ((congrArg _ (Subtype.ext hcom : _ = (0 : Φ.piece (a + b - 1 + 1)))).trans
            (map_zero _)).symm
      · exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (Nat.sub_add_cancel h0).symm
          rfl)) (by rw [hσ']; exact hPp) (by rw [hσ']; exact hQp)
  rwa [hσ'] at key

end DifferentialFrame
