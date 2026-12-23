/-
Uniqueness up to signs of Lusztig's canonical basis of `f`.
-/
import Canon.QuantumGroup.LusztigCanonicalBasis
import Canon.Lemmas.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.Crystal.Global.NormOne
import Canon.Lemmas.Crystal.Loop.SelfDual

/-!
# Uniqueness of the canonical basis of `f` up to signs

Two bases of the integral form `A_f` over `ℤ[q, q⁻¹]` that are fixed by the bar involution and
almost orthonormal for Lusztig's form differ by a bijection that changes each element at most by
a sign (`QuantumGroup.LusztigAlgebra.IsCanonicalBasisUpToSign.exists_equiv_eq_or_eq_neg`).

An element of one basis is a bar-invariant element of `A_f` of norm in `1 + q ℤ[[q]]`, so by the
norm-one lemma it is, up to a sign, an element of the other basis
(`QuantumGroup.LusztigAlgebra.IsCanonicalBasisUpToSign.exists_eq_or_eq_neg`), and this element is
unique because a basis does not contain a vector together with its opposite.
-/

namespace QuantumGroup

open Crystal (regularAtZero evalZero)

open scoped RatFunc

/-- A rational function whose Laurent expansion at `q = 0` lies in `c + q ℤ[[q]]`, for `c` equal
to `1` or `0`, is regular at `0` with value `c`. -/
theorem mem_regularAtZero_and_evalZero_of_expansion {a : RatFunc ℚ} (P : Prop) [Decidable P]
    {p : PowerSeries ℤ}
    (h : algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a = (if P then 1 else 0) +
      HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) p)) :
    a ∈ regularAtZero ∧ evalZero a = if P then 1 else 0 := by
  have h1 : algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a = HahnSeries.ofPowerSeries ℤ ℚ
      ((if P then 1 else 0) + PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) p) := by
    rw [h, map_add]
    split_ifs
    · rw [map_one]
    · rw [map_zero]
  have h2 := mem_regularAtZero_of_eq_ofPowerSeries h1
  refine ⟨h2, ?_⟩
  rw [← coeff_zero_of_mem_regularAtZero h2, h, HahnSeries.coeff_add,
    coeff_zero_ofPowerSeries_X_mul, add_zero]
  split_ifs
  · rw [HahnSeries.coeff_one, if_pos rfl]
  · rw [HahnSeries.coeff_zero]

namespace LusztigAlgebraB

variable {I : Type*} {C : CartanDatum I}

open Classical in
/-- The values of Lusztig's form on an almost orthonormal set are regular at `q = 0`, with value
`1` on the diagonal and `0` off the diagonal. -/
theorem IsAlmostOrthonormal.mem_regularAtZero_and_evalZero {B : Set (LusztigAlgebraB C)}
    (hB : IsAlmostOrthonormal C B) {b b' : LusztigAlgebraB C} (hb : b ∈ B) (hb' : b' ∈ B) :
    form C b b' ∈ regularAtZero ∧ evalZero (form C b b') = if b = b' then 1 else 0 := by
  obtain ⟨p, hp⟩ := hB b hb b' hb'
  exact mem_regularAtZero_and_evalZero_of_expansion (b = b') hp

/-- An almost orthonormal set is linearly independent over `ℚ(q)`. -/
theorem IsAlmostOrthonormal.linearIndependent {B : Set (LusztigAlgebraB C)}
    (hB : IsAlmostOrthonormal C B) :
    LinearIndependent (RatFunc ℚ) (fun b : B => (b : LusztigAlgebraB C)) := by
  classical
  refine Crystal.linearIndependent_of_evalZero_bilin (form C) _
    (fun j k => (hB.mem_regularAtZero_and_evalZero j.2 k.2).1) (fun j k hjk => ?_) (fun j => ?_)
  · rw [(hB.mem_regularAtZero_and_evalZero j.2 k.2).2, if_neg fun h => hjk (Subtype.ext h)]
  · rw [(hB.mem_regularAtZero_and_evalZero j.2 j.2).2, if_pos rfl]

/-- An almost orthonormal set does not contain a vector together with its opposite. -/
theorem IsAlmostOrthonormal.neg_notMem {B : Set (LusztigAlgebraB C)}
    (hB : IsAlmostOrthonormal C B) {b : LusztigAlgebraB C} (hb : b ∈ B) : -b ∉ B := by
  classical
  intro hnb
  have h1 := (hB.mem_regularAtZero_and_evalZero hb hb).2
  have h2 := (hB.mem_regularAtZero_and_evalZero hb hnb).2
  rw [if_pos rfl] at h1
  rw [map_neg, Crystal.evalZero_neg, h1] at h2
  split_ifs at h2 <;> norm_num at h2

/-- **The elements of a canonical basis up to signs are determined up to signs.**  If `B` is a
basis of `A_f` fixed by the bar involution and almost orthonormal, then every bar-invariant
element `x` of `A_f` with `(x, x) ∈ 1 + q ℤ[[q]]` is an element of `B` or the opposite of one. -/
theorem IsCanonicalBasisUpToSign.exists_eq_or_eq_neg {B : Set (LusztigAlgebraB C)}
    (hB : IsCanonicalBasisUpToSign C B) {x : LusztigAlgebraB C} (hx : x ∈ integralForm C)
    (hxbar : bar C x = x) (hxx : IsAlmostOrthonormal C {x}) :
    ∃ b ∈ B, x = b ∨ x = -b := by
  classical
  obtain ⟨-, hspan, hbar, hort⟩ := hB
  have hx' : x ∈ Submodule.span (laurentSubalgebra ℤ ℚ)
      (Set.range fun b : B => (b : LusztigAlgebraB C)) := by
    rw [Subtype.range_coe, hspan]
    exact hx
  have hxx' := hxx.mem_regularAtZero_and_evalZero (Set.mem_singleton x) (Set.mem_singleton x)
  rw [if_pos rfl] at hxx'
  obtain ⟨b, hb⟩ := Crystal.exists_eq_or_eq_neg_of_norm_one (form C) (bar C).toAddMonoidHom
    (fun a v => bar_smul C a v) (fun b : B => (b : LusztigAlgebraB C)) (fun b => hbar b b.2)
    hort.linearIndependent (fun j k => (hort.mem_regularAtZero_and_evalZero j.2 k.2).1)
    (fun j k => by
      rw [(hort.mem_regularAtZero_and_evalZero j.2 k.2).2]
      simp only [Subtype.ext_iff])
    hx' hxbar hxx'.1 hxx'.2
  exact ⟨b, b.2, hb⟩

/-- **Uniqueness of the canonical basis up to signs.**  Two bases of the integral form `A_f`
over `ℤ[q, q⁻¹]` that are fixed by the bar involution and almost orthonormal differ by a
bijection that changes each element at most by a sign. -/
theorem IsCanonicalBasisUpToSign.exists_equiv_eq_or_eq_neg {B B' : Set (LusztigAlgebraB C)}
    (hB : IsCanonicalBasisUpToSign C B) (hB' : IsCanonicalBasisUpToSign C B') :
    ∃ e : B ≃ B', ∀ b : B, (e b : LusztigAlgebraB C) = b ∨ (e b : LusztigAlgebraB C) = -b := by
  -- an element of one basis is, up to a sign, an element of the other
  have key : ∀ {B₁ B₂ : Set (LusztigAlgebraB C)}, IsCanonicalBasisUpToSign C B₁ →
      IsCanonicalBasisUpToSign C B₂ → ∀ b ∈ B₁, ∃ b' ∈ B₂, b' = b ∨ b' = -b := by
    intro B₁ B₂ h₁ h₂ b hb
    have hmem : b ∈ integralForm C := by
      have h := Submodule.subset_span (R := laurentSubalgebra ℤ ℚ) hb
      rw [h₁.2.1] at h
      exact h
    have hort : IsAlmostOrthonormal C {b} := by
      intro x hx y hy
      rw [Set.mem_singleton_iff] at hx hy
      subst hx
      subst hy
      exact h₁.2.2.2 _ hb _ hb
    obtain ⟨b', hb', h⟩ := h₂.exists_eq_or_eq_neg hmem (h₁.2.2.1 b hb) hort
    refine ⟨b', hb', ?_⟩
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])
  -- two elements of a basis that agree up to a sign are equal
  have uniq : ∀ {B₁ : Set (LusztigAlgebraB C)}, IsCanonicalBasisUpToSign C B₁ →
      ∀ {x y : LusztigAlgebraB C}, x ∈ B₁ → y ∈ B₁ → (x = y ∨ x = -y) → x = y := by
    intro B₁ h₁ x y hx hy h
    rcases h with h | h
    · exact h
    · exact absurd (h ▸ hx) (h₁.2.2.2.neg_notMem hy)
  choose f hf hf' using key hB hB'
  choose g hg hg' using key hB' hB
  refine ⟨⟨fun b => ⟨f b b.2, hf b b.2⟩, fun b' => ⟨g b' b'.2, hg b' b'.2⟩, fun b => ?_,
    fun b' => ?_⟩, fun b => hf' b b.2⟩
  · have h : g (f b b.2) (hf b b.2) = b := uniq hB (hg _ (hf b b.2)) b.2 (by
      rcases hg' _ (hf b b.2) with h1 | h1 <;> rcases hf' b b.2 with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact Or.inr (h1.trans h2)
      · exact Or.inr (by rw [h1, h2])
      · exact Or.inl (by rw [h1, h2, neg_neg]))
    exact Subtype.ext h
  · have h : f (g b' b'.2) (hg b' b'.2) = b' := uniq hB' (hf _ (hg b' b'.2)) b'.2 (by
      rcases hf' _ (hg b' b'.2) with h1 | h1 <;> rcases hg' b' b'.2 with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact Or.inr (h1.trans h2)
      · exact Or.inr (by rw [h1, h2])
      · exact Or.inl (by rw [h1, h2, neg_neg]))
    exact Subtype.ext h

end LusztigAlgebraB

end QuantumGroup
