import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.RootOfUnity

/-!
# Negligible endomorphisms in families of ideals of the Temperley–Lieb algebras

Let `K n` be two-sided ideals of the algebras on `n` strands, mapped into each other when a strand
is added, and suppose that the Jones–Wenzl idempotent on `N` strands lies in `K N`, where
`S N δ = 0` first. Then every negligible element of an algebra lies in its ideal: a morphism on
fewer strands between two morphisms is, up to a power of `δ`, the morphism next to further strands
between two others.

## Main results

* `Canon.TL.mem_of_isNegligible_end`
* `Canon.TL.jonesWenzl_asHom_mem_of_aeval_mem`
-/

noncomputable section

namespace Canon.TL

open CategoryTheory Polynomial

variable {k : Type*} [Field k] {δ : k}
  (K : ∀ n, Submodule k (TLCat.of δ n ⟶ TLCat.of δ n))

/-- A member next to two more strands, between a cup and a cap, is the loop value times the
member. -/
theorem cup_tensorHom_id_two_cap {p : ℕ} (x : TLCat.of δ p ⟶ TLCat.of δ p) :
    tensorHom δ (𝟙 (TLCat.of δ p)) (diagram δ (PlanarMatching.cupAt (n := 0) 0)) ≫
        tensorHom δ x (𝟙 (TLCat.of δ 2)) ≫
          tensorHom δ (𝟙 (TLCat.of δ p)) (diagram δ (PlanarMatching.capAt (n := 0) 0)) =
      δ • x := by
  rw [tensorHom_comp, tensorHom_comp, Category.id_comp, Category.comp_id, Category.id_comp,
    cupAt_capAt_self, tensorHom_smul, tensorHom_id_zero]

variable {K}
variable (hcomp : ∀ (n : ℕ) (a b x : TLCat.of δ n ⟶ TLCat.of δ n), x ∈ K n → a ≫ x ≫ b ∈ K n)
  (htensor : ∀ (n : ℕ) (x : TLCat.of δ n ⟶ TLCat.of δ n), x ∈ K n →
    tensorHom δ x (𝟙 (TLCat.of δ 1)) ∈ K (n + 1))

include hcomp htensor in
/-- A member on no more strands between two morphisms is a member. -/
theorem comp_comp_mem_of_le (hδ : δ ≠ 0) {p M : ℕ} (h : p ≤ M) (a : TLCat.of δ M ⟶ TLCat.of δ p)
    (b : TLCat.of δ p ⟶ TLCat.of δ M) {x : TLCat.of δ p ⟶ TLCat.of δ p} (hx : x ∈ K p) :
    a ≫ x ≫ b ∈ K M := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  induction d using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    rcases d with _ | _ | d
    · obtain rfl : M = p := hd
      exact hcomp _ a b x hx
    · have : IsEmpty (PlanarMatching M p) := ⟨fun D => by
        have := even_add_of_planarMatching D
        rw [Nat.even_iff] at this
        omega⟩
      rw [show a = 0 from Subsingleton.elim (α := PlanarMatching M p →₀ k) _ _,
        Limits.zero_comp]
      exact (K M).zero_mem
    · have h2 : tensorHom δ x (𝟙 (TLCat.of δ 2)) ∈ K (p + 2) := by
        rw [tensorHom_id_two]
        exact htensor _ _ (htensor _ _ hx)
      have key : a ≫ x ≫ b = δ⁻¹ •
          ((a ≫ tensorHom δ (𝟙 (TLCat.of δ p)) (diagram δ (PlanarMatching.cupAt (n := 0) 0))) ≫
            tensorHom δ x (𝟙 (TLCat.of δ 2)) ≫
              (tensorHom δ (𝟙 (TLCat.of δ p)) (diagram δ (PlanarMatching.capAt (n := 0) 0)) ≫
                b)) := by
        have e := congrArg (fun f => δ⁻¹ • (a ≫ f ≫ b)) (cup_tensorHom_id_two_cap x)
        simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul, smul_smul,
          inv_mul_cancel₀ hδ, one_smul] at e ⊢
        exact e.symm
      rw [key]
      exact (K M).smul_mem _ (ih d (by omega) (by omega) _ _ h2 (by omega))

variable {N : ℕ}
include hcomp htensor in
/-- A negligible endomorphism lies in every family of ideals that grows with added strands and
contains the idempotent on `N` strands. -/
theorem mem_of_isNegligible_end (hδ : δ ≠ 0)
    (hu : ∀ j : ℕ, 1 ≤ j → j < N → (Chebyshev.S k j).eval δ ≠ 0)
    (hN : (jonesWenzl δ N).asHom ∈ K N) {M : ℕ} {z : TLCat.of δ M ⟶ TLCat.of δ M}
    (hz : IsNegligible z) : z ∈ K M := by
  let P : ∀ n m, Submodule k (TLCat.of δ n ⟶ TLCat.of δ m) := fun n m =>
    { carrier := {x | ∀ a b, a ≫ x ≫ b ∈ K M}
      add_mem' := fun {x y} hx hy a b => by
        rw [Preadditive.add_comp, Preadditive.comp_add]
        exact (K M).add_mem (hx a b) (hy a b)
      zero_mem' := fun a b => by
        rw [Limits.zero_comp, Limits.comp_zero]
        exact (K M).zero_mem
      smul_mem' := fun r x hx a b => by
        rw [Linear.smul_comp, Linear.comp_smul]
        exact (K M).smul_mem r (hx a b) }
  have hmem : ∀ r, (jonesWenzl δ N).asHom ∈ K N →
      tensorHom δ (jonesWenzl δ N).asHom (𝟙 (TLCat.of δ r)) ∈ K (N + r) := fun r h => by
    induction r with
    | zero => rwa [tensorHom_id_zero]
    | succ r ih => rw [tensorHom_id_succ]; exact htensor _ _ ih
  have hzP : z ∈ P M M := mem_of_isNegligible hu P
    (fun n p q m c d x hx a b => by simpa using hx (a ≫ c) (d ≫ b))
    (fun r hr a b => by
      rw [wenzlSeq_eq_tensorHom_id]
      exact comp_comp_mem_of_le hcomp htensor hδ (by simpa using hr) a b (hmem r hN))
    hz
  simpa using hzP (𝟙 _) (𝟙 _)

include hcomp in
/-- If the value of a polynomial at an element lies in the ideal on `N` strands, and its value at
the coefficient of the identity in the element is not zero, then the idempotent lies there. -/
theorem jonesWenzl_asHom_mem_of_aeval_mem
    (hu : ∀ j : ℕ, 1 ≤ j → j < N → (Chebyshev.S k j).eval δ ≠ 0)
    (l : TemperleyLieb δ N) (P : k[X]) (hl : (aeval l P).asHom ∈ K N)
    (h : P.eval (idCoeff l) ≠ 0) : (jonesWenzl δ N).asHom ∈ K N := by
  have key : jonesWenzl δ N * aeval l P = P.eval (idCoeff l) • jonesWenzl δ N := by
    have hp : ∀ i : ℕ, jonesWenzl δ N * l ^ i = idCoeff l ^ i • jonesWenzl δ N := fun i => by
      induction i with
      | zero => rw [pow_zero, pow_zero, mul_one, one_smul]
      | succ i ih =>
        rw [pow_succ l, ← mul_assoc, ih, smul_mul_assoc,
          (isJonesWenzl_jonesWenzl_of_le hu le_rfl).isInternalClasp.mul_eq, smul_smul,
          pow_succ (idCoeff l)]
    clear hl h
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, mul_add, hp, hq, eval_add, add_smul]
    | monomial i c =>
      rw [aeval_monomial, eval_monomial, ← Algebra.smul_def, mul_smul_comm, hp, smul_smul]
  have hm : (jonesWenzl δ N * aeval l P).asHom ∈ K N := by
    have := hcomp N (𝟙 _) (jonesWenzl δ N).asHom _ hl
    rw [Category.id_comp] at this
    exact this
  rw [key] at hm
  exact ((K N).smul_mem_iff h).1 hm

end Canon.TL

end
