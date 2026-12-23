/-
Centred families beneath given idempotents.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Local
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Symmetry

/-!
# Centred families beneath given idempotents

If a complete centred family is given, every idempotent of degree `0` is a sum of orthogonal
copies of its members, and these copies form a centred family again.

## Main results

* `QuantumGroup.PositivityRoute.IsCentredFamily.exists_corners`
-/

open Finset

namespace QuantumGroup.PositivityRoute

variable {K R : Type*} [Field K] [Ring R] [Algebra K R] {𝒜 : ℤ → Submodule K R}
  [SetLike.GradedMonoid 𝒜]

/-- A primitive idempotent of degree `0` is a copy of a member of every complete centred family. -/
theorem IsCentredFamily.exists_copy [FiniteDimensional K (𝒜 0)] {ι : Type*} [Fintype ι]
    {e : ι → R} {z : ι → ℤ} (h : IsCentredFamily 𝒜 e z) (hc : CompleteOrthogonalIdempotents e)
    {g : 𝒜 0} (hg : IsPrimitiveIdempotent g) :
    ∃ a, ∃ u ∈ 𝒜 0, ∃ v ∈ 𝒜 0, u * e a = u ∧ e a * v = v ∧ u * v = g ∧ v * u = e a := by
  let e₀ : ι → 𝒜 0 := fun a => ⟨e a, h.mem_zero a⟩
  have hsum : ∑ a, g * e₀ a * g = g := by
    rw [← sum_mul, ← mul_sum, show ∑ a, e₀ a = 1 from Subtype.ext (by simpa [e₀] using hc.complete),
      mul_one, hg.1.eq]
  obtain ⟨a, -, y, hy, hxy, -⟩ := hg.exists_inverse_of_sum K univ (fun a => g * e₀ a * g)
    (fun a _ => by simp only [← mul_assoc, hg.1.eq]; rw [mul_assoc _ g g, hg.1.eq]) hsum
  set u : R := (g : R) * e a with hu
  set v : R := e a * (y : R) with hv
  have hy' : (g : R) * y * g = y := congrArg Subtype.val hy
  have hxy' : (g : R) * e a * g * y = g := congrArg Subtype.val hxy
  obtain ⟨hgy, hyg⟩ := corner_mul (show IsIdempotentElem (g : R) from congrArg Subtype.val hg.1.eq)
    hy'
  have hum : u ∈ 𝒜 0 := by simpa using SetLike.mul_mem_graded g.2 (h.mem_zero a)
  have hvm : v ∈ 𝒜 0 := by simpa using SetLike.mul_mem_graded (h.mem_zero a) y.2
  have hue : u * e a = u := by rw [hu, mul_assoc, (h.idem a).eq]
  have hev : e a * v = v := by rw [hv, ← mul_assoc, (h.idem a).eq]
  have huv : u * v = g := by
    rw [hv, ← mul_assoc, hue, hu]
    calc (g : R) * e a * y = g * e a * (g * y) := by rw [hgy]
      _ = g := by rw [← mul_assoc, hxy']
  refine ⟨a, u, hum, v, hvm, hue, hev, huv, ?_⟩
  have hgne : (g : R) ≠ 0 := fun h0 => hg.2.1 (Subtype.ext h0)
  have hvg : v * g = v := by rw [hv, mul_assoc, hyg]
  have hidem : IsIdempotentElem (v * u) := by
    rw [IsIdempotentElem, mul_assoc, ← mul_assoc u v, huv, ← mul_assoc, hvg]
  have hne : v * u ≠ 0 := fun h0 => hgne (by
    rw [← (show IsIdempotentElem (g : R) from congrArg Subtype.val hg.1.eq).eq]
    conv_lhs => rw [← huv]
    rw [mul_assoc, ← mul_assoc v, h0, zero_mul, mul_zero])
  have hfix : e a * (v * u) * e a = v * u := by rw [← mul_assoc, hev, mul_assoc, hue]
  exact h.eq_of_isIdempotentElem (by simpa using SetLike.mul_mem_graded hvm hum) hfix hidem hne

/-- Beneath complete orthogonal idempotents `ω` of degree `0` lies a complete centred family of
copies of the members of a given one. -/
theorem IsCentredFamily.exists_corners [FiniteDimensional K (𝒜 0)] {ι : Type*} [Fintype ι]
    {e : ι → R} {z : ι → ℤ} (h : IsCentredFamily 𝒜 e z) (hc : CompleteOrthogonalIdempotents e)
    {W : Type} [Fintype W] [DecidableEq W] {ω : W → R} (hω : CompleteOrthogonalIdempotents ω)
    (hω0 : ∀ w, ω w ∈ 𝒜 0) :
    ∃ (κ : Type) (_ : Fintype κ) (p : κ → W) (q : κ → ι) (g : κ → R),
      IsCentredFamily 𝒜 g (z ∘ q) ∧ CompleteOrthogonalIdempotents g ∧ (∀ k, g k ≠ 0) ∧
        (∀ w, ∑ k with p k = w, g k = ω w) ∧
        ∀ k, ∃ u ∈ 𝒜 0, ∃ v ∈ 𝒜 0,
          u * e (q k) = u ∧ e (q k) * v = v ∧ u * v = g k ∧ v * u = e (q k) := by
  classical
  let ω₀ : W → 𝒜 0 := fun w => ⟨ω w, hω0 w⟩
  have hω₀ : ∀ w, IsIdempotentElem (ω₀ w) := fun w => Subtype.ext (hω.idem w).eq
  choose κ hκ g hgo hgs hg using fun w => exists_primitive_decomposition K (hω₀ w)
  choose q u hu v hv hue hev huv hvu using fun k : Σ w, κ w => h.exists_copy hc (hg k.1 k.2).1
  have hcopy : ∀ k : Σ w, κ w, ∃ u ∈ 𝒜 0, ∃ v ∈ 𝒜 0,
      u * e (q k) = u ∧ e (q k) * v = v ∧ u * v = (g k.1 k.2 : R) ∧ v * u = e (q k) :=
    fun k => ⟨u k, hu k, v k, hv k, hue k, hev k, huv k, hvu k⟩
  have hωg : ∀ k : Σ w, κ w, ω k.1 * g k.1 k.2 = g k.1 k.2 ∧ (g k.1 k.2 : R) * ω k.1 = g k.1 k.2 :=
    fun k =>
      have h2 := corner_mul (hω₀ k.1) (hg k.1 k.2).2
      ⟨congrArg Subtype.val h2.1, congrArg Subtype.val h2.2⟩
  have horth : Pairwise fun i j : Σ w, κ w => (g i.1 i.2 : R) * g j.1 j.2 = 0 := by
    rintro ⟨a, i⟩ ⟨b, j⟩ hij
    change (g a i : R) * g b j = 0
    by_cases hab : a = b
    · subst hab
      exact congrArg Subtype.val ((hgo a).ortho fun h' => hij (congrArg (Sigma.mk a) h'))
    · rw [← (hωg ⟨a, i⟩).2, ← (hωg ⟨b, j⟩).1, mul_assoc, ← mul_assoc (ω a), hω.ortho hab, zero_mul,
        mul_zero]
  have hsum : ∀ w, ∑ k : (Σ w, κ w) with k.1 = w, (g k.1 k.2 : R) = ω w := by
    intro w
    have hsingle : ∑ k : (Σ w, κ w) with k.1 = w, (g k.1 k.2 : R) = ∑ i, (g w i : R) := by
      refine (sum_bij (fun i _ => (⟨w, i⟩ : Σ w, κ w)) (fun i _ => by simp)
        (fun i _ j _ h => by simpa using h) ?_ fun i _ => rfl).symm
      rintro ⟨b, i⟩ hb
      simp only [mem_filter, mem_univ, true_and] at hb
      subst hb
      exact ⟨i, mem_univ _, rfl⟩
    rw [hsingle, ← AddSubmonoidClass.coe_finsetSum, hgs]
  refine ⟨Σ w, κ w, inferInstance, Sigma.fst, q, fun k => g k.1 k.2,
    h.of_iso q fun k => ⟨u k, by simpa using hu k, v k, by simpa using hv k, hue k, hev k, huv k,
      hvu k⟩,
    ⟨⟨fun k => congrArg Subtype.val (hg k.1 k.2).1.1.eq, horth⟩, ?_⟩,
    fun k h0 => (hg k.1 k.2).1.2.1 (Subtype.ext h0), hsum, hcopy⟩
  rw [← sum_fiberwise univ Sigma.fst, ← hω.complete]
  exact sum_congr rfl fun w _ => hsum w

end QuantumGroup.PositivityRoute
