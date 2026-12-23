import Canon.Other.Proofs.Manifold.Torsion.ChainComplex
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The homology of a complex of circles

A complex of dimension one in which the edges follow each other in `m` cycles, each edge with one
weight at both ends, has in each of the degrees zero and one the homology of `m` points: its
classes are one vertex and one fundamental cycle of each circle.

## Main results

* `Canon.BasedChainComplex.exists_homologyBasis_of_cycles`
-/

noncomputable section

open Finset Module Matrix

namespace Canon.BasedChainComplex

variable {F : Type*} [Field F]

/-- One vertex and one fundamental cycle of each circle form bases of the homology. -/
theorem exists_homologyBasis_of_cycles {C : BasedChainComplex F}
    (hr : ∀ i, 2 ≤ i → C.rank i = 0) (tail : Fin (C.rank 1) ≃ Fin (C.rank 0))
    (σ : Equiv.Perm (Fin (C.rank 1))) {m : ℕ} (c : Fin (C.rank 1) → Fin m)
    (hc : ∀ x y, σ.SameCycle x y ↔ c x = c y) (last : Fin m → Fin (C.rank 1))
    (hlast : ∀ k, c (last k) = k) (ε : Fin (C.rank 1) → F) (hε : ∀ e, ε e ≠ 0)
    (hd : ∀ v e, C.differential 0 v e =
      (if tail (σ e) = v then ε e else 0) - if tail e = v then ε e else 0) :
    C.betti 0 = m ∧ C.betti 1 = m ∧ ∃ hb : C.HomologyBasis,
      (∀ (j : Fin (C.betti 0)) (k : Fin m), (j : ℕ) = k →
        hb 0 j = C.homologyMk 0 ⟨Pi.single (tail (σ (last k))) 1, trivial⟩) ∧
      ∀ (j : Fin (C.betti 1)) (k : Fin m), (j : ℕ) = k →
        ∃ z : C.cycles 1, C.homologyMk 1 z = hb 1 j ∧
          ∀ e, (z : C.Chains 1) e = if c e = k then (ε e)⁻¹ else 0 := by
  classical
  have hcσ : ∀ e, c (σ e) = c e := fun e => (hc _ _).1 ⟨-1, by simp⟩
  have hcol : ∀ e, C.d 0 (Pi.single e 1) = ε e •
      ((Pi.single (tail (σ e)) 1 : C.Chains 0) - Pi.single (tail e) 1) := fun e => by
    funext v
    simp only [d, mulVecLin_apply, mulVec_single_one, col_apply, hd, Pi.smul_apply, Pi.sub_apply,
      Pi.single_apply, smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero]
    exact congrArg₂ (· - ·) (if_congr eq_comm rfl rfl) (if_congr eq_comm rfl rfl)
  -- degree zero: the circle of a vertex
  let Φ : C.Chains 0 →ₗ[F] Fin m → F :=
    (Pi.basisFun F _).constr F fun v => Pi.single (c (tail.symm v)) 1
  have hΦ : ∀ v, Φ (Pi.single v 1) = Pi.single (c (tail.symm v)) 1 := fun v => by
    rw [← Pi.basisFun_apply F]
    exact Basis.constr_basis _ _ _ _
  have hΦd : Φ ∘ₗ C.d 0 = 0 := (Pi.basisFun F _).ext fun e => by
    simp [hcol, hΦ, hcσ]
  let cls : Fin (C.rank 0) → C.Homology 0 := fun v => C.homologyMk 0 ⟨Pi.single v 1, trivial⟩
  have hstep : ∀ e, cls (tail (σ e)) = cls (tail e) := fun e => by
    refine (Submodule.Quotient.eq _).2 ?_
    refine ⟨(ε e)⁻¹ • Pi.single e 1, ?_⟩
    rw [map_smul, hcol, smul_smul, inv_mul_cancel₀ (hε e), one_smul]
    rfl
  let f : Fin m → C.Homology 0 := fun k => cls (tail (σ (last k)))
  have hf : ∀ v, cls v = f (c (tail.symm v)) := fun v => by
    obtain ⟨i, hi⟩ := ((hc (tail.symm v) (σ (last (c (tail.symm v))))).2
      (by rw [hcσ, hlast])).exists_nat_pow_eq
    have hpow : ∀ i : ℕ, cls (tail ((σ ^ i) (tail.symm v))) = cls v := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
    rw [← hpow i, hi]
  have hspan : ⊤ ≤ Submodule.span F (Set.range f) := by
    rintro y -
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hx' : (⟨x, hx⟩ : C.cycles 0) = ∑ v, x v • ⟨Pi.single v 1, trivial⟩ := Subtype.ext (by
      simp only [Submodule.coe_sum, SetLike.val_smul]
      exact (pi_eq_sum_univ' x).trans rfl)
    rw [← Submodule.mkQ_apply, hx', map_sum]
    refine Submodule.sum_mem _ fun v _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hf v).symm⟩)
  have hind : LinearIndependent F f := by
    refine LinearIndependent.of_comp (((C.boundaries 0).comap (C.cycles 0).subtype).liftQ
      (Φ ∘ₗ (C.cycles 0).subtype) ?_) ?_
    · rintro ⟨x, hx⟩ ⟨w, rfl⟩
      exact LinearMap.congr_fun hΦd w
    · convert! (Pi.basisFun F (Fin m)).linearIndependent using 1
      funext k
      simp [f, cls, homologyMk, hΦ, hcσ, hlast]
  have b₀ : C.betti 0 = m := by
    rw [betti, finrank_eq_card_basis (Basis.mk hind hspan), Fintype.card_fin]
  -- degree one: the fundamental cycles
  have hd1 : C.boundaries 1 = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨w, rfl⟩
    funext v
    have : IsEmpty (Fin (C.rank 2)) := by rw [hr 2 le_rfl]; exact Fin.isEmpty
    simp [d, mulVec, dotProduct]
  have hz : ∀ k, (fun e => if c e = k then (ε e)⁻¹ else 0) ∈ C.cycles 1 := fun k => by
    show C.d 0 _ = 0
    rw [pi_eq_sum_univ' fun e => if c e = k then (ε e)⁻¹ else 0, map_sum]
    simp only [ite_smul, zero_smul, apply_ite (C.d 0), map_zero, map_smul, hcol, smul_smul,
      inv_mul_cancel₀ (hε _), one_smul]
    rw [← sum_filter, sum_sub_distrib, sub_eq_zero]
    refine Finset.sum_equiv σ (fun e => by simp [hcσ]) fun e _ => rfl
  let z : Fin m → C.cycles 1 := fun k => ⟨_, hz k⟩
  have hind₁ : LinearIndependent F fun k => C.homologyMk 1 (z k) := by
    let Ψ : C.Chains 1 →ₗ[F] Fin m → F :=
      LinearMap.pi fun k => ε (last k) • LinearMap.proj (last k)
    refine LinearIndependent.of_comp (((C.boundaries 1).comap (C.cycles 1).subtype).liftQ
      (Ψ ∘ₗ (C.cycles 1).subtype) ?_) ?_
    · rintro ⟨x, hx⟩ hx'
      obtain rfl : x = 0 := by simpa [hd1] using hx'
      simp
    · convert! (Pi.basisFun F (Fin m)).linearIndependent using 1
      funext k l
      by_cases h : l = k
      · subst h
        simp [Ψ, z, homologyMk, hlast, hε]
      · simp [Ψ, z, homologyMk, hlast, h]
  have b₁ : C.betti 1 = m := by
    have h0 := C.rank_eq 0
    have h1 := C.rank_eq 1
    have hb1 : C.boundaryRank 1 = 0 := by rw [boundaryRank, hd1, finrank_bot]
    have he := Fintype.card_congr tail
    simp only [Fintype.card_fin] at he
    simp only [prevRank, hb1] at h0 h1
    omega
  let hb : C.HomologyBasis := fun i => match i with
    | 0 => (Basis.mk hind hspan).reindex (finCongr b₀.symm)
    | 1 => (Basis.mk hind₁ (hind₁.span_eq_top_of_card_eq_finrank'
        ((Fintype.card_fin m).trans b₁.symm)).ge).reindex (finCongr b₁.symm)
    | i + 2 => finBasis F _
  refine ⟨b₀, b₁, hb, fun j k hjk => ?_, fun j k hjk => ⟨z k, ?_, fun e => rfl⟩⟩
  · obtain rfl : k = finCongr b₀ j := Fin.ext hjk.symm
    simp [hb, f, cls]
  · obtain rfl : k = finCongr b₁ j := Fin.ext hjk.symm
    simp [hb]

end Canon.BasedChainComplex

end
