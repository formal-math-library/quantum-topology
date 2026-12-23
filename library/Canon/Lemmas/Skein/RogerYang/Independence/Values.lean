/-
Independence of the values of reduced links on decorated Teichmüller space.
-/
import Canon.Lemmas.Skein.RogerYang.Independence.Assembly
import Canon.Lemmas.Skein.RogerYang.Independence.Loops
import Canon.Lemmas.Skein.RogerYang.Independence.PunctureLoopValue

/-!
# Independence of the values of reduced links

On a surface with punctures and negative Euler characteristic, the functions on decorated
Teichmüller space given by monomials in the horocycle lengths times the values of reduced links,
one for each class of link and exponent, are linearly independent, once the values obey the skein
relations and reduced links span the skein algebra.

Route: the loop systems give independent functions with exponents (`exists_loopFunctions`), and
every reduced link is determined by the leading exponent of the square of its value and its ends
(`linearIndependent_values_of_loopSystems`).

## Main statements

* `Skein.RogerYang.linearIndependent_values_of_span`: the independence.
-/

open scoped Manifold ContDiff
open Set Topology TopologicalSpace Teichmuller

noncomputable section

universe u

namespace Skein.RogerYang

variable {Sbar : Type u} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {U : Opens Sbar} {g n : ℕ}

/-- **Independence of the values of reduced links.** -/
theorem linearIndependent_values_of_span (o : Manifold.Orientation (𝓡 2) Sbar)
    (hU : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n)
    {u : ↥(range (Subtype.val : U → Sbar))ᶜ →
      (AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))ˣ}
    (hu : ∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1)
    (hW : ∀ x : DecoratedSpace (Subtype.val : U → Sbar),
      ∃ W : Link (range (Subtype.val : U → Sbar))ᶜ → ℂ,
      (∀ L L', L.IsotopicB L' → W L = W L') ∧
      (∀ Lp LA LB, IsCrossingTriple o Lp LA LB → W Lp = W LA + W LB) ∧
      (∀ (v : ↥(range (Subtype.val : U → Sbar))ᶜ) Lp Ll Lr, IsPunctureTriple o v.1 Lp Ll Lr →
        ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * W Lp = W Ll + W Lr) ∧
      (∀ L L', IsTrivialLoopUnion o L L' → W L' = -2 * W L) ∧
      (∀ (v : ↥(range (Subtype.val : U → Sbar))ᶜ) L L',
        IsPunctureLoopUnion o v.1 L L' → W L' = 2 * W L) ∧
      (∀ α β, W (α.stack β) = W α * W β) ∧ W (Link.empty _) = 1 ∧
      ∀ (L : Link (range (Subtype.val : U → Sbar))ᶜ) (p q : ℕ)
        (c : Fin p → ℝ × ℝ → Sbar × ℝ) (a : Fin q → ℝ × ℝ → Sbar × ℝ),
        L.IsCrossingless c a → W L = classicalValue x c a)
    (hspan : Submodule.span (AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))
      (Span.reducedSet (Subtype.val : U → Sbar) o _ 1 u) = ⊤) :
    ∀ (N : ℕ) (L : Fin N → Link (range (Subtype.val : U → Sbar))ᶜ) (p q : Fin N → ℕ)
      (c : ∀ i, Fin (p i) → ℝ × ℝ → Sbar × ℝ) (a : ∀ i, Fin (q i) → ℝ × ℝ → Sbar × ℝ)
      (α : Fin N → (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)),
      (∀ i, (L i).IsCrossingless (c i) (a i)) →
      (∀ i, IsEssentialParam (L i) (c i) (a i)) →
      (∀ i, Span.HasSimpleEnds (a i)) →
      Function.Injective (fun i => (LinkClass.mk (L i), α i)) → ∀ z : Fin N → ℂ,
      (∀ x : DecoratedSpace (Subtype.val : U → Sbar),
        ∑ i, z i * ((α i).prod fun v e => ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) ^ e) *
          classicalValue x (c i) (a i) = 0) → z = 0 := by
  obtain ⟨S₀, _, _, _, _, _, o₀, Φ, N, S, f, κ, hf, hmul, hsq, hforget, hκ, hκinj⟩ :=
    exists_loopFunctions o hU hn hgn
  exact linearIndependent_values_of_loopSystems o o₀ Φ hU hn hgn hu hW hspan f hf hmul hsq hforget
    hκ hκinj fun hg hn3 L p q c a h he ha => ⟨4 ^ q, pow_ne_zero _ (by norm_num),
      (exists_doubledValue_eq_of_three_punctures o (hg ▸ hn3 ▸ hU) h he ha).2⟩

end Skein.RogerYang
