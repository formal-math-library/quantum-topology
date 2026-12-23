/-
The Chern forms of line bundles over the moduli space that are multiples of its symplectic form.
-/
import Canon.Lemmas.Supplements.PrequantumIntegrality.DiagonalTwist
import Canon.Lemmas.Supplements.PrequantumIntegrality.RankTwo

/-!
# The Chern forms of line bundles over the moduli space

The Chern form of a line bundle with connection over the moduli space of flat `SU(n)`-connections
may be a multiple of the symplectic form `ω`.  Then this multiple is determined by the line bundle,
and it is an integral one of `(2n / gcd(n, d)) ω`, since the areas of spheres are integers.

## Main results

* `Supplements.ModuliLineBundle.HasChernForm.exists_int`: the possible multiples.
* `Supplements.ModuliLineBundle.HasChernForm.unique`: the multiple is unique.
-/

open FurtherTheory.Faithful FlatConnection Filter QuantumRep.SUn Topology
open Supplements.PrequantumIntegrality
open scoped ContDiff Manifold

noncomputable section

namespace Supplements

variable {g n : ℕ} {d : ZMod n}

section Bundle

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] {K : ℝ}
  {Ω : Π m : irreducibleModuli g n d, TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ]
    TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ] ℝ} {P : Type*} [TopologicalSpace P] [T2Space P]
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n + 1))) P]
  [IsManifold (𝓡 (moduliDim g n + 1)) ∞ P] [MulAction Circle P] {π : P → irreducibleModuli g n d}
  {θ : Π p : P, TangentSpace (𝓡 (moduliDim g n + 1)) p →L[ℝ] ℝ} {Y : Type*} [TopologicalSpace Y]
  [T2Space Y] [MulAction Circle Y] [ContinuousSMul Circle Y] {ι : P → Y}

/-- **The normalisations of the symplectic form that have a prequantum line bundle** over the whole
moduli space: if `K` times the pairing of Atiyah and Bott is the Chern form of a line bundle with
connection whose parallel transport is defined along all smooth curves of representations, then `K`
is an integral multiple of `2n / gcd(n, d)`. -/
theorem exists_eq_mul_ampleMultiple (hA : IsModuliAtlas g n d) (hΩ : IsAtiyahBottForm K Ω)
    (hg : 2 ≤ g) (hn : 2 ≤ n)
    (h : IsCircleConnection (E := EuclideanSpace ℝ (Fin (moduliDim g n)))
      (fun (t : ℝ) (p : P) => Circle.exp t • p) π θ) (hπ : Function.Surjective π)
    (hc : HasCurvatureForm (𝓡 (moduliDim g n + 1)) θ fun p v w => Ω (π p)
      (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) π p v)
      (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) π p w))
    (hY : ∀ (c : Circle) (p : Y), c • p = p → c = 1) (hι : Function.Injective ι)
    (hιs : ∀ (c : Circle) p, ι (c • p) = c • ι p) (hL : HasHorizontalLifts π θ ι) :
    ∃ m : ℤ, K = 2 * ampleMultiple n d * m := by
  have : NeZero n := ⟨by omega⟩
  rcases hn.eq_or_lt with rfl | hn'
  · obtain rfl | rfl : d = 0 ∨ d = 1 := by
      fin_cases d
      exacts [Or.inl rfl, Or.inr rfl]
    · obtain ⟨m, hm⟩ := RankTwo.exists_int hA hΩ hg h hπ hc hY hι hιs hL
      exact ⟨m, by simpa [ampleMultiple] using hm⟩
    · exact FurtherNotions.PrequantumIntegrality.exists_eq_mul_ampleMultiple hA hΩ hg hn h hπ hc
        (Or.inr (by decide))
  · exact exists_eq_mul_of_forall fun k =>
      exists_mul_eq_of_three_le hA hΩ hg h hπ hc hY hι hιs hL hn' (by simp)

end Bundle

namespace ModuliLineBundle

variable (L : ModuliLineBundle g n d)

attribute [local instance] irrAction

/-- Smooth curves of representations have horizontal lifts to the line bundle. -/
theorem hasHorizontalLifts : HasHorizontalLifts
    (fun p : {p : L.Total // L.proj p ∈ irreducibleModuli g n d} =>
      (⟨L.proj p.1, p.2⟩ : irreducibleModuli g n d)) L.θ Subtype.val := by
  classical
  intro γ hγ
  obtain ⟨c, hc, hcγ, hch⟩ := L.exists_horizontal_lift γ hγ
  refine ⟨c, hc, fun t ht => ?_⟩
  rw [← hcγ] at ht
  let q : ℝ → {p : L.Total // L.proj p ∈ irreducibleModuli g n d} := fun s =>
    if hs : L.proj (c s) ∈ irreducibleModuli g n d then ⟨c s, hs⟩ else ⟨c t, ht⟩
  have hq : ∀ᶠ s in 𝓝 t, (q s).1 = c s := by
    have h1 := (L.isQuotientMap_proj.continuous.comp hc).continuousAt.eventually
      (isOpen_irreducibleModuli.mem_nhds ht)
    exact h1.mono fun s hs => congrArg Subtype.val (dif_pos hs)
  refine ⟨q, ?_⟩
  filter_upwards [hq.eventually_nhds] with s hs
  exact ⟨hs.self_of_nhds, hch s q hs, (congrArg L.proj hs.self_of_nhds).trans (hcγ s)⟩

/-- The projection to the irreducible locus is surjective. -/
theorem surjective_proj : Function.Surjective
    fun p : {p : L.Total // L.proj p ∈ irreducibleModuli g n d} =>
      (⟨L.proj p.1, p.2⟩ : irreducibleModuli g n d) := fun m => by
  obtain ⟨p, hp⟩ := L.isQuotientMap_proj.surjective m.1
  exact ⟨⟨p, hp ▸ m.2⟩, Subtype.ext hp⟩

variable {L}

/-- **The Chern forms** that are multiples of the symplectic form `ω` are the integral multiples of
`(2n / gcd(n, d)) ω`. -/
theorem HasChernForm.exists_int {s : ℝ} (h : L.HasChernForm s) (hn : 2 ≤ n) :
    ∃ k : ℤ, s = k * (2 * ampleMultiple n d) := by
  let := (moduliAtlas L.two_le_genus n d).1
  have := (moduliAtlas L.two_le_genus n d).2.1
  have hΩ : IsAtiyahBottForm s fun m => s • (moduliForm L.two_le_genus n d).1 m :=
    fun γ γ' hγ hγ' h =>
      congrArg (s * ·) ((moduliForm L.two_le_genus n d).2.2 γ γ' hγ hγ' h)
  obtain ⟨m, hm⟩ := exists_eq_mul_ampleMultiple (moduliAtlas L.two_le_genus n d).2.2 hΩ
    L.two_le_genus hn L.isCircleConnection L.surjective_proj h L.free Subtype.val_injective
    (fun _ _ => rfl) L.hasHorizontalLifts
  exact ⟨m, hm.trans (mul_comm _ _)⟩

/-- **The multiple of the symplectic form is unique** where the moduli space is not a point. -/
theorem HasChernForm.unique {s s' : ℝ} (h : L.HasChernForm s) (h' : L.HasChernForm s')
    (hn : 2 ≤ n) : s = s' := by
  let := (moduliAtlas L.two_le_genus n d).1
  have := (moduliAtlas L.two_le_genus n d).2.1
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ρ⟩ := nonempty_irreducibleRep L.two_le_genus d
  obtain ⟨p, hp⟩ := L.surjective_proj ρ.toModuli
  obtain ⟨σ, hσ⟩ := (moduliForm L.two_le_genus n d).2.1
  -- the symplectic form does not vanish
  have h0 : 0 < moduliDim g n := by
    have h1 : 0 < n ^ 2 - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero hn)
    have h2 : 0 < g - 1 := Nat.sub_pos_of_lt L.two_le_genus
    exact Nat.mul_pos two_pos (Nat.mul_pos h1 h2)
  have h1 : ∃ v w, σ.toFun ⟨L.proj p.1, p.2⟩ ![v, w] ≠ 0 := by
    by_contra! h2
    have : Nontrivial (EuclideanSpace ℝ (Fin (moduliDim g n))) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using h0)
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin (moduliDim g n)))
    exact hv (σ.nondegenerate _ v (h2 v))
  obtain ⟨v, w, hvw⟩ := h1
  obtain ⟨v, rfl⟩ := L.surjective_mfderiv_proj p v
  obtain ⟨w, rfl⟩ := L.surjective_mfderiv_proj p w
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_vectorField_eq _ v
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_vectorField_eq _ w
  have h3 := (h X Y hX hY p).symm.trans (h' X Y hX hY p)
  rw [hσ] at hvw
  exact mul_right_cancel₀ hvw (mul_left_cancel₀ (by simp [Real.pi_ne_zero]) h3)

end ModuliLineBundle

end Supplements
