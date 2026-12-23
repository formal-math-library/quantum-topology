/-
The geometric bases of the stated skein algebra of the bigon are bases, from an isomorphism onto
the quantum coordinate ring and a coproduct.
-/
import Canon.Lemmas.Skein.BigonHeightOrder

/-!
# The geometric bases of the bigon are bases

Let `φ` be an algebra isomorphism of the stated skein algebra of the bigon onto `O_{q²}(SL(2))`
that sends the four single arcs to the four generators.  A decreasing sequence of signs is `1`
below some index `p` and `-1` from `p` on, so the diagrams of the geometric bases are indexed by
the triples `(n, p, s)` with `p, s ≤ n`.  The isomorphism sends the canonical diagram with the
index `(n, p, s)` to a monomial of Kashiwara's basis, and different indices give different
monomials; so the canonical basis is a basis of the module.  The positively ordered diagrams are
the canonical diagrams up to powers of `q`, so they form a basis as well, when there is a
coproduct.

## Main results

* `QuantumGroup.OqSL2.exists_eq_signsBelow_of_antitone`: a decreasing sequence of signs.
* `QuantumGroup.OqSL2.signWord_signsBelow_eq_monomial`: the word of a decreasing and an
  increasing sequence of signs as a monomial of Kashiwara's basis.
* `Skein.Bigon.linearIndependent_basis`, `Skein.Bigon.span_basis_eq_top`: the two geometric bases
  are linearly independent and span the stated skein algebra of the bigon.
-/

open scoped Manifold TensorProduct
open Set

noncomputable section

namespace QuantumGroup

namespace OqSL2

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- A decreasing sequence of signs is `1` below some index and `-1` from this index on. -/
theorem exists_eq_signsBelow_of_antitone :
    ∀ (n : ℕ) (η : Fin n → ℤˣ), Antitone η → ∃ p ≤ n, η = signsBelow n p
  | 0, _, _ => ⟨0, le_rfl, funext fun j => j.elim0⟩
  | n + 1, η, hη => by
    rcases Int.units_eq_one_or (η (Fin.last n)) with h | h
    · refine ⟨n + 1, le_rfl, funext fun j => ?_⟩
      have h1 : η j = 1 := units_eq_one_of_one_le (h ▸ hη (Fin.le_last j))
      rw [h1, signsBelow, if_pos j.2]
    · obtain ⟨p, hp, e⟩ := exists_eq_signsBelow_of_antitone n (fun j => η j.castSucc)
        fun i j hij => hη (Fin.castSucc_le_castSucc_iff.2 hij)
      refine ⟨p, Nat.le_succ_of_le hp, funext fun j => ?_⟩
      induction j using Fin.lastCases with
      | last =>
        rw [h, signsBelow, if_neg]
        rw [Fin.val_last]
        omega
      | cast i => exact congrFun e i

/-- An increasing sequence of signs is `-1` below some index and `1` from this index on. -/
theorem exists_eq_neg_signsBelow_of_monotone (n : ℕ) (μ : Fin n → ℤˣ) (hμ : Monotone μ) :
    ∃ s ≤ n, μ = fun j => -signsBelow n s j := by
  have h : Antitone fun j => -μ j := fun i j hij => by
    have h1 := hμ hij
    change -μ j ≤ -μ i
    rcases Int.units_eq_one_or (μ i) with hi | hi <;>
      rcases Int.units_eq_one_or (μ j) with hj | hj
    · rw [hi, hj]
    · rw [hi, hj] at h1
      exact absurd h1 (by decide)
    · rw [hi, hj]
      decide
    · rw [hi, hj]
  obtain ⟨s, hs, e⟩ := exists_eq_signsBelow_of_antitone n _ h
  exact ⟨s, hs, funext fun j => by rw [← congrFun e j, neg_neg]⟩

/-- The index, among the monomials of Kashiwara's basis, of the word of the sequences of length
`n` with `1` on the left below `p` and `-1` on the right below `s`. -/
def sortedIndex (x : ℕ × ℕ × ℕ) : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) :=
  if x.2.2 ≤ x.2.1 then Sum.inl (x.1 - x.2.1, x.2.1 - x.2.2, x.2.2)
  else Sum.inr (x.1 - x.2.2, x.2.2 - x.2.1 - 1, x.2.1)

/-- Different triples `(n, p, s)` with `p, s ≤ n` have different indices. -/
theorem sortedIndex_injOn :
    Set.InjOn sortedIndex {x : ℕ × ℕ × ℕ | x.2.1 ≤ x.1 ∧ x.2.2 ≤ x.1} := by
  rintro ⟨n, p, s⟩ ⟨hp, hs⟩ ⟨n', p', s'⟩ ⟨hp', hs'⟩ h
  change p ≤ n at hp
  change s ≤ n at hs
  change p' ≤ n' at hp'
  change s' ≤ n' at hs'
  change (if s ≤ p then Sum.inl (n - p, p - s, s) else Sum.inr (n - s, s - p - 1, p)) =
    if s' ≤ p' then Sum.inl (n' - p', p' - s', s') else Sum.inr (n' - s', s' - p' - 1, p') at h
  by_cases h1 : s ≤ p <;> by_cases h2 : s' ≤ p'
  · rw [if_pos h1, if_pos h2, Sum.inl.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨e1, e2, e3⟩ := h
    rw [Prod.mk.injEq, Prod.mk.injEq]
    omega
  · rw [if_pos h1, if_neg h2] at h
    exact absurd h Sum.inl_ne_inr
  · rw [if_neg h1, if_pos h2] at h
    exact absurd h Sum.inr_ne_inl
  · rw [if_neg h1, if_neg h2, Sum.inr.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨e1, e2, e3⟩ := h
    rw [Prod.mk.injEq, Prod.mk.injEq]
    omega

/-- The word of the sequences of length `n` with `1` on the left below `p` and `-1` on the right
below `s`, for `p, s ≤ n`, is the monomial of Kashiwara's basis with the index
`sortedIndex (n, p, s)`. -/
theorem signWord_signsBelow_eq_monomial {n p s : ℕ} (hp : p ≤ n) (hs : s ≤ n) :
    (signWord (signsBelow n p) (fun j => -signsBelow n s j) : OqSL2 R q) =
      monomial R q (sortedIndex (n, p, s)) := by
  rw [signWord_signsBelow, sortedIndex]
  by_cases h : s ≤ p
  · rw [if_pos h]
    have h1 : n - max p s = n - p := by omega
    have h2 : min n p - min n s = p - s := by omega
    have h3 : min n s - min n p = 0 := by omega
    have h4 : min n (min p s) = s := by omega
    rw [h1, h2, h3, h4, pow_zero, mul_one]
    rfl
  · rw [if_neg h]
    have h1 : n - max p s = n - s := by omega
    have h2 : min n p - min n s = 0 := by omega
    have h3 : min n s - min n p = (s - p - 1) + 1 := by omega
    have h4 : min n (min p s) = p := by omega
    rw [h1, h2, h3, h4, pow_zero, mul_one]
    rfl

end OqSL2

end QuantumGroup

namespace Skein

namespace Bigon

open QuantumGroup

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The diagram of the geometric basis with the height order `ε` and the index `(n, p, s)`: `n`
parallel arcs whose left states are `+` below the level `p` and whose right states are `-` below
the level `s`. -/
def basisDiagram (ε : ℤˣ) (x : {x : ℕ × ℕ × ℕ // x.2.1 ≤ x.1 ∧ x.2.2 ≤ x.1}) :
    StatedSkein orientation R r :=
  StatedSkein.mk orientation R r
    (arcs.tangle ε (OqSL2.signsBelow x.1.1 x.1.2.1) fun j => -OqSL2.signsBelow x.1.1 x.1.2.2 j)

/-- The set of the classes of the diagrams with decreasing left states and increasing right
states, for the height order `ε`, is the set of the classes of the diagrams
`basisDiagram R r ε x`: for `ε = 1` it is the canonical basis and for `ε = -1` the positive
basis. -/
theorem basis_eq_range_basisDiagram (ε : ℤˣ) :
    StatedSkein.mk orientation R r ''
        {T | ∃ (n : ℕ) (η μ : Fin n → ℤˣ), Antitone η ∧ Monotone μ ∧ T = arcs.tangle ε η μ} =
      Set.range (basisDiagram R r ε) := by
  ext y
  constructor
  · rintro ⟨_, ⟨n, η, μ, hη, hμ, rfl⟩, rfl⟩
    obtain ⟨p, hp, rfl⟩ := OqSL2.exists_eq_signsBelow_of_antitone n η hη
    obtain ⟨s, hs, rfl⟩ := OqSL2.exists_eq_neg_signsBelow_of_monotone n μ hμ
    exact ⟨⟨(n, p, s), hp, hs⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    exact mk_arcs_mem_basis R r ε (OqSL2.antitone_signsBelow _ _)
      (OqSL2.monotone_neg_signsBelow _ _)

variable (φ : StatedSkein orientation R r ≃ₐ[R] OqSL2 R (r ^ 4))
  (hφ : φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![1])) = OqSL2.a ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![-1])) = OqSL2.b ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![-1] ![1])) = OqSL2.c ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![-1] ![-1])) = OqSL2.d)

include hφ in
/-- The isomorphism sends the canonical diagram with the index `(n, p, s)` to the monomial of
Kashiwara's basis with the index `sortedIndex (n, p, s)`. -/
theorem algEquiv_basisDiagram_one (x : {x : ℕ × ℕ × ℕ // x.2.1 ≤ x.1 ∧ x.2.2 ≤ x.1}) :
    φ (basisDiagram R r 1 x) = OqSL2.monomial R (r ^ 4) (OqSL2.sortedIndex x.1) := by
  obtain ⟨⟨n, p, s⟩, hp, hs⟩ := x
  rw [basisDiagram, algEquiv_mk_arcs_one R r φ hφ, ← OqSL2.signWord_eq_prod_ite,
    OqSL2.signWord_signsBelow_eq_monomial hp hs]

include hφ in
/-- The canonical diagrams are linearly independent. -/
theorem linearIndependent_basisDiagram_one : LinearIndependent R (basisDiagram R r 1) := by
  have h1 : LinearIndependent R (fun x : {x : ℕ × ℕ × ℕ // x.2.1 ≤ x.1 ∧ x.2.2 ≤ x.1} =>
      OqSL2.monomial R (r ^ 4) (OqSL2.sortedIndex x.1)) :=
    OqSL2.linearIndependent_monomial.comp _ fun x y h =>
      Subtype.ext (OqSL2.sortedIndex_injOn x.2 y.2 h)
  have h2 : (φ.toLinearEquiv : StatedSkein orientation R r →ₗ[R] OqSL2 R (r ^ 4)) ∘
      basisDiagram R r 1 = fun x => OqSL2.monomial R (r ^ 4) (OqSL2.sortedIndex x.1) :=
    funext fun x => algEquiv_basisDiagram_one R r φ hφ x
  exact LinearIndependent.of_comp _ (h2 ▸ h1)

variable (Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r)
  (hΔ : IsCoproduct R r Δ)

include hφ hΔ in
/-- Every positively ordered diagram is a unit times the canonical diagram with the same
index. -/
theorem exists_basisDiagram_neg_one_eq_smul :
    ∃ u : {x : ℕ × ℕ × ℕ // x.2.1 ≤ x.1 ∧ x.2.2 ≤ x.1} → Rˣ,
      ∀ x, basisDiagram R r (-1) x = u x • basisDiagram R r 1 x := by
  choose k hk using fun x : {x : ℕ × ℕ × ℕ // x.2.1 ≤ x.1 ∧ x.2.2 ≤ x.1} =>
    mk_arcs_neg_one_eq_smul R r φ hφ Δ hΔ (OqSL2.antitone_signsBelow x.1.1 x.1.2.1)
  exact ⟨fun x => (r ^ 2) ^ k x, fun x => hk x _⟩

include hφ hΔ in
/-- **The geometric bases of the bigon are linearly independent**, when the stated skein algebra
of the bigon is isomorphic to `O_{q²}(SL(2))` with the single arcs going to the generators and
has a coproduct. -/
theorem linearIndependent_basis (ε : ℤˣ) :
    LinearIndependent R (fun x : (StatedSkein.mk orientation R r ''
        {T | ∃ (n : ℕ) (η μ : Fin n → ℤˣ), Antitone η ∧ Monotone μ ∧ T = arcs.tangle ε η μ} :
          Set _) => (x : StatedSkein orientation R r)) := by
  have h1 := linearIndependent_basisDiagram_one R r φ hφ
  rw [basis_eq_range_basisDiagram]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact h1.linearIndepOn_id
  · obtain ⟨u, hu⟩ := exists_basisDiagram_neg_one_eq_smul R r φ hφ Δ hΔ
    have h2 : basisDiagram R r (-1) = u • basisDiagram R r 1 := funext hu
    rw [h2]
    exact (h1.units_smul u).linearIndepOn_id

include hφ hΔ in
/-- **The geometric bases of the bigon span the stated skein algebra**, when it is isomorphic to
`O_{q²}(SL(2))` with the single arcs going to the generators and has a coproduct. -/
theorem span_basis_eq_top (ε : ℤˣ) :
    Submodule.span R (StatedSkein.mk orientation R r ''
      {T | ∃ (n : ℕ) (η μ : Fin n → ℤˣ), Antitone η ∧ Monotone μ ∧ T = arcs.tangle ε η μ}) =
        ⊤ := by
  have h1 : Submodule.span R (canonicalBasis R r) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have h2 : Submodule.span R (Set.range (OqSL2.monomial R (r ^ 4))) ≤
        (Submodule.span R (canonicalBasis R r)).comap
          (φ.symm.toLinearEquiv : OqSL2 R (r ^ 4) →ₗ[R] StatedSkein orientation R r) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have h4 := OqSL2.monomial_mem_kashiwaraBasis (R := R) (q := r ^ 4) i
      rw [← image_basis_one_eq_kashiwaraBasis R r φ hφ] at h4
      obtain ⟨z, hz, e⟩ := h4
      have e' : φ.symm (OqSL2.monomial R (r ^ 4) i) = z := by rw [← e, φ.symm_apply_apply]
      exact (e'.symm ▸ Submodule.subset_span hz :
        φ.symm (OqSL2.monomial R (r ^ 4) i) ∈ Submodule.span R (canonicalBasis R r))
    have h3 : φ y ∈ Submodule.span R (Set.range (OqSL2.monomial R (r ^ 4))) := by
      rw [OqSL2.span_monomial]
      exact Submodule.mem_top
    have h5 : φ.symm (φ y) ∈ Submodule.span R (canonicalBasis R r) := h2 h3
    rwa [φ.symm_apply_apply] at h5
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact canonicalBasis_eq_image R r ▸ h1
  · rw [eq_top_iff, ← h1, Submodule.span_le,
      show canonicalBasis R r = Set.range (basisDiagram R r 1) from
        (canonicalBasis_eq_image R r).trans (basis_eq_range_basisDiagram R r 1)]
    rintro _ ⟨x, rfl⟩
    obtain ⟨u, hu⟩ := exists_basisDiagram_neg_one_eq_smul R r φ hφ Δ hΔ
    have h2 : basisDiagram R r 1 x = (u x)⁻¹ • basisDiagram R r (-1) x := by
      rw [hu x, inv_smul_smul]
    rw [h2, Units.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ((basis_eq_range_basisDiagram R r (-1)).symm ▸ ⟨x, rfl⟩))

end Bigon

end Skein
