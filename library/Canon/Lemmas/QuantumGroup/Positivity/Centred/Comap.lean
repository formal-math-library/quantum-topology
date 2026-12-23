/-
Centred families in corners.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Symmetry

/-!
# Centred families in corners

A centred family beneath an idempotent `Ω` is a centred family of any graded ring that is mapped
isomorphically onto the corner of `Ω`, with the same linking.  Symmetric centres bound the
centres by the degrees between members over the same index.

## Main results

* `QuantumGroup.PositivityRoute.IsCentredFamily.comap`
* `QuantumGroup.PositivityRoute.IsCentredFamily.linked_comap_iff`
* `QuantumGroup.PositivityRoute.IsCentredFamily.abs_centre_le`
-/

namespace QuantumGroup.PositivityRoute

variable {K R R' ι : Type*} [Field K] [Ring R] [Algebra K R] [Ring R'] [Algebra K R']
  {𝒜 : ℤ → Submodule K R} {ℬ : ℤ → Submodule K R'} [SetLike.GradedMonoid 𝒜] {e : ι → R}
  {z : ι → ℤ} (a : R' →ₗ[K] R) (Ω : R) (e' : ι → R')

omit [SetLike.GradedMonoid 𝒜] in
/-- A centred family beneath `Ω` pulls back along a multiplicative injection onto the corner of
`Ω`. -/
theorem IsCentredFamily.comap (h : IsCentredFamily 𝒜 e z) (hmul : ∀ x y, a (x * y) = a x * a y)
    (hinj : Function.Injective a) (hmem : ∀ δ, ∀ x ∈ ℬ δ, a x ∈ 𝒜 δ)
    (hsurj : ∀ δ, ∀ x ∈ 𝒜 δ, Ω * x * Ω = x → ∃ x' ∈ ℬ δ, a x' = x)
    (hl : ∀ k, Ω * e k = e k) (hr : ∀ k, e k * Ω = e k) (he : ∀ k, a (e' k) = e k) :
    IsCentredFamily ℬ e' z := by
  refine ⟨fun k => ?_, fun k => hinj (by rw [hmul, he, (h.idem k).eq]), fun i j δ hδ x hx => ?_,
    fun i j x hx hfix hx0 => ?_⟩
  · obtain ⟨x', hx', hax⟩ := hsurj 0 (e k) (h.mem_zero k) (by rw [hl, hr])
    rwa [← hinj ((he k).trans hax.symm)] at hx'
  · refine hinj ?_
    rw [hmul, hmul, he, he, map_zero, h.eq_zero i j δ hδ _ (hmem δ x hx)]
  · obtain ⟨y, hy, hyfix, hxy, hyx⟩ := h.exists_inverse i j (a x) (hmem _ x hx)
      (by rw [← he i, ← he j, ← hmul, ← hmul, hfix]) (fun h0 => hx0 (hinj (by rw [h0, map_zero])))
    obtain ⟨y', hy', rfl⟩ := hsurj _ y hy (by
      rw [← hyfix]
      simp only [← mul_assoc, hl]
      rw [mul_assoc _ (e i) Ω, hr])
    exact ⟨y', hy', hinj (by rw [hmul, hmul, he, he, hyfix]), hinj (by rw [hmul, he, hxy]),
      hinj (by rw [hmul, he, hyx])⟩

omit [SetLike.GradedMonoid 𝒜] in
/-- The pulled back family has the same linking. -/
theorem IsCentredFamily.linked_comap_iff (hmul : ∀ x y, a (x * y) = a x * a y)
    (hinj : Function.Injective a) (hmem : ∀ δ, ∀ x ∈ ℬ δ, a x ∈ 𝒜 δ)
    (hsurj : ∀ δ, ∀ x ∈ 𝒜 δ, Ω * x * Ω = x → ∃ x' ∈ ℬ δ, a x' = x)
    (hl : ∀ k, Ω * e k = e k) (hr : ∀ k, e k * Ω = e k) (he : ∀ k, a (e' k) = e k) (i j : ι) :
    Linked ℬ e' z i j ↔ Linked 𝒜 e z i j := by
  constructor
  · rintro ⟨x, hx, hfix, hx0⟩
    exact ⟨a x, hmem _ x hx, by rw [← he i, ← he j, ← hmul, ← hmul, hfix],
      fun h0 => hx0 (hinj (by rw [h0, map_zero]))⟩
  · rintro ⟨x, hx, hfix, hx0⟩
    obtain ⟨x', hx', rfl⟩ := hsurj _ x hx (by
      rw [← hfix]
      simp only [← mul_assoc, hl]
      rw [mul_assoc _ (e j) Ω, hr])
    exact ⟨x', hx', hinj (by rw [hmul, hmul, he, he, hfix]),
      fun h0 => hx0 (by rw [h0, map_zero])⟩

omit [SetLike.GradedMonoid 𝒜] in
/-- If nothing of degree below `-2 r` lies between members over the same index, symmetric
centres lie between `-r` and `r`. -/
theorem IsCentredFamily.abs_centre_le [Finite ι] (h : IsCentredFamily 𝒜 e z) {W : Type*}
    {p : ι → W} (hsymm : HasSymmetricCentres 𝒜 e z p) (hne : ∀ k, e k ≠ 0) {r : ℤ}
    (hvan : ∀ k l δ, p k = p l → δ < -(2 * r) → ∀ x ∈ 𝒜 δ, e k * x * e l = 0) (k : ι) :
    |z k| ≤ r := by
  have hpos : 0 < Nat.card {l // p l = p k ∧ z l = z k ∧ Linked 𝒜 e z l k} := by
    have : Nonempty {l // p l = p k ∧ z l = z k ∧ Linked 𝒜 e z l k} := ⟨⟨k, rfl, rfl,
      e k, by simpa using h.mem_zero k, by rw [(h.idem k).eq, (h.idem k).eq], hne k⟩⟩
    exact Nat.card_pos
  rw [hsymm (p k) k (z k)] at hpos
  obtain ⟨⟨l, hpl, hzl, hlk⟩⟩ := (Nat.card_pos_iff.1 hpos).1
  obtain ⟨x, hx, hxfix, hx0⟩ := hlk
  obtain ⟨y, hy, hyfix, hy0⟩ := h.linked_symm ⟨x, hx, hxfix, hx0⟩
  rw [abs_le]
  constructor
  · by_contra hlt
    exact hy0 (by rw [← hyfix, hvan k l _ hpl.symm (by omega) y hy])
  · by_contra hlt
    exact hx0 (by rw [← hxfix, hvan l k _ hpl (by omega) x hx])

end QuantumGroup.PositivityRoute
