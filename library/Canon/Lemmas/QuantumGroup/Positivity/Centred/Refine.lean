/-
Refinement of centred blocks into centred families of primitive idempotents.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Family
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Primitive

/-!
# Refinement of centred blocks

A complete family of blocks with centres, in which nothing lies below the difference of centres
and every element of that degree has a quasi-inverse, is refined by a centred family of non-zero
idempotents.

## Main results

* `QuantumGroup.PositivityRoute.exists_refinement`
-/

open Finset

namespace QuantumGroup.PositivityRoute

variable {K R : Type*} [Field K] [Ring R] [Algebra K R] {𝒜 : ℤ → Submodule K R}
  [SetLike.GradedMonoid 𝒜]

/-- Blocks `π` with centres `z` are refined by a centred family of non-zero idempotents. -/
theorem exists_refinement [FiniteDimensional K (𝒜 0)] {J : Type} [Fintype J] [DecidableEq J]
    (π : J → R) (z : J → ℤ) (hπ : CompleteOrthogonalIdempotents π) (hπ0 : ∀ a, π a ∈ 𝒜 0)
    (hvan : ∀ a b δ, δ < z a - z b → ∀ x ∈ 𝒜 δ, π a * x * π b = 0)
    (hquasi : ∀ a b, ∀ x ∈ 𝒜 (z a - z b), π a * x * π b = x →
      ∃ y ∈ 𝒜 (z b - z a), x * y * x = x) :
    ∃ (κ : Type) (_ : Fintype κ) (q : κ → J) (e : κ → R),
      IsCentredFamily 𝒜 e (z ∘ q) ∧ CompleteOrthogonalIdempotents e ∧ (∀ i, e i ≠ 0) ∧
        ∀ a, ∑ i with q i = a, e i = π a := by
  classical
  let π₀ : J → 𝒜 0 := fun a => ⟨π a, hπ0 a⟩
  choose κ hκ g hgo hgs hg using fun a => exists_primitive_decomposition K (e := π₀ a)
    (show IsIdempotentElem (π₀ a) from Subtype.ext (hπ.idem a).eq)
  obtain ⟨e, he⟩ : ∃ e : (Σ a, κ a) → R, ∀ i, e i = g i.1 i.2 := ⟨_, fun _ => rfl⟩
  have hmem : ∀ i, e i ∈ 𝒜 0 := fun i => he i ▸ (g i.1 i.2).2
  have hidem : ∀ i, IsIdempotentElem (e i) := fun i => by
    rw [he]; exact congrArg Subtype.val ((hgo i.1).idem i.2).eq
  have hπe : ∀ i, π i.1 * e i = e i ∧ e i * π i.1 = e i := fun i => by
    obtain ⟨hl, hr⟩ := corner_mul (show IsIdempotentElem (π₀ i.1) from
      Subtype.ext (hπ.idem _).eq) (hg i.1 i.2).2
    rw [he]
    exact ⟨congrArg Subtype.val hl, congrArg Subtype.val hr⟩
  have hortho : Pairwise fun i j => e i * e j = 0 := fun i j hij => by
    change e i * e j = 0
    by_cases h : i.1 = j.1
    · obtain ⟨a, i⟩ := i
      obtain ⟨b, j⟩ := j
      obtain rfl : a = b := h
      rw [he, he]
      exact congrArg Subtype.val ((hgo a).ortho fun h' => hij (congrArg (Sigma.mk a) h'))
    · rw [← (hπe i).2, ← (hπe j).1, mul_assoc, ← mul_assoc (π i.1), hπ.ortho h, zero_mul,
        mul_zero]
  have hprim : ∀ i, ∀ h ∈ 𝒜 0, IsIdempotentElem h → e i * h * e i = h → h = 0 ∨ h = e i := by
    intro i h hh hhh heh
    rw [he] at heh ⊢
    rcases (hg i.1 i.2).1.2.2 ⟨h, hh⟩ (Subtype.ext hhh.eq) (Subtype.ext heh) with h0 | h0
    · exact Or.inl (congrArg Subtype.val h0)
    · exact Or.inr (congrArg Subtype.val h0)
  have hsum : ∀ a, ∑ i with i.1 = a, e i = π a := by
    intro a
    have : ∑ i : Σ a, κ a with i.1 = a, e i = ∑ i, (g a i : R) := by
      refine (sum_bij (fun i _ => (⟨a, i⟩ : Σ a, κ a)) (fun i _ => by simp)
        (fun i _ j _ h => by simpa using h) ?_ fun i _ => (he _).symm).symm
      rintro ⟨b, i⟩ hb
      simp only [mem_filter, mem_univ, true_and] at hb
      subst hb
      exact ⟨i, mem_univ _, rfl⟩
    rw [this, ← AddSubmonoidClass.coe_finsetSum, hgs]
  refine ⟨Σ a, κ a, inferInstance, Sigma.fst, e,
    ⟨hmem, hidem, fun i j δ hδ x hx => ?_, fun i j x hx hfix hx0 => ?_⟩,
    ⟨⟨hidem, hortho⟩, ?_⟩,
    fun i h => (hg i.1 i.2).1.2.1 (Subtype.ext (by rw [← he, h]; rfl)), hsum⟩
  · calc e i * x * e j = e i * (π i.1 * x * π j.1) * e j := by
          simp only [mul_assoc, (hπe j).1]
          rw [← mul_assoc (e i) (π i.1), (hπe i).2]
      _ = 0 := by rw [hvan _ _ δ hδ x hx, mul_zero, zero_mul]
  · have hxl : e i * x = x := by
      conv_lhs => rw [← hfix]
      simp only [← mul_assoc, (hidem i).eq]
      exact hfix
    have hxr : x * e j = x := by
      conv_lhs => rw [← hfix]
      rw [mul_assoc, (hidem j).eq, hfix]
    obtain ⟨y, hy, hxyx⟩ := hquasi i.1 j.1 x hx (by
      calc π i.1 * x * π j.1 = π i.1 * (e i * x * e j) * π j.1 := by rw [hfix]
        _ = x := by simp only [← mul_assoc, (hπe i).1]; rw [mul_assoc _ (e j), (hπe j).2, hfix])
    set t := e j * y * e i
    have htm : t ∈ 𝒜 (z j.1 - z i.1) := mem_sandwich (hmem j) (hmem i) hy
    have hxtx : x * t * x = x := by
      simp only [t, ← mul_assoc, hxr]
      rw [mul_assoc _ (e i), hxl, hxyx]
    have htl : e j * t = t := by simp only [t, ← mul_assoc, (hidem j).eq]
    have htr : t * e i = t := by simp only [t, mul_assoc, (hidem i).eq]
    refine ⟨t, htm, by rw [htl, htr], ?_, ?_⟩
    · refine (hprim i (x * t) ?_ ?_ ?_).resolve_left fun h => hx0 (by rw [← hxtx, h, zero_mul])
      · simpa using SetLike.mul_mem_graded hx htm
      · rw [IsIdempotentElem, ← mul_assoc, hxtx]
      · conv_lhs => rw [← mul_assoc (e i) x, hxl, mul_assoc, htr]
    · refine (hprim j (t * x) ?_ ?_ ?_).resolve_left fun h => hx0 (by
        rw [← hxtx, mul_assoc, h, mul_zero])
      · simpa using SetLike.mul_mem_graded htm hx
      · rw [IsIdempotentElem, mul_assoc, ← mul_assoc x, hxtx]
      · conv_lhs => rw [← mul_assoc (e j) t, htl, mul_assoc, hxr]
  · rw [← sum_fiberwise univ Sigma.fst e, ← hπ.complete]
    exact sum_congr rfl fun a _ => hsum a

end QuantumGroup.PositivityRoute
