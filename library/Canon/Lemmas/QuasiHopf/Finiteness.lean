/-
Finiteness of semisimple quasi-Hopf algebras up to twist equivalence, from finiteness of
fusion categories up to tensor equivalence.
-/
import Canon.Lemmas.QuasiHopf.Dimension
import Canon.Lemmas.QuasiHopf.Reconstruction
import Canon.TensorCat.Functor

/-!
# From tensor equivalence of representations to twist equivalence

* `Hopf.QuasiBialgebra.isTwistEquivalent_of_isTensorEquivalent`: two finite-dimensional
  quasi-bialgebras over an algebraically closed field whose categories of representations
  are fusion categories and tensor equivalent are twist equivalent. The equivalence preserves
  the dimensions of the underlying spaces, because these are the Frobenius–Perron
  dimensions, so it carries the regular representation to the regular representation
  (`Hopf.QuasiBialgebra.Rep.nonempty_iso_map_regular`); the twist is then read off from the
  tensorator (`Hopf.QuasiBialgebra.Rep.isTwistEquivalent_of_iso_regular`).
* `Hopf.QuasiBialgebra.exists_bound_isTwistEquivalent`: if among sufficiently many fusion
  categories with `N` classes of simple objects and integer Frobenius–Perron dimension two are
  tensor equivalent, then among sufficiently many quasi-Hopf algebras that are products of
  `N` matrix algebras two are twist equivalent.
-/

namespace Hopf

namespace QuasiBialgebra

universe w x

open CategoryTheory TensorCat

/-- Two finite-dimensional quasi-bialgebras over an algebraically closed field whose
categories of representations are fusion categories and are tensor equivalent are twist
equivalent. -/
theorem isTwistEquivalent_of_isTensorEquivalent {k : Type w} {H H' : Type x} [Field k]
    [IsAlgClosed k] [Ring H] [Algebra k H] [Ring H'] [Algebra k H'] [Module.Finite k H]
    [Module.Finite k H'] {Q : QuasiBialgebra k H} {Q' : QuasiBialgebra k H'}
    [IsFusion k (Rep Q)] [IsFusion k (Rep Q')] (h : IsTensorEquivalent k (Rep Q) (Rep Q')) :
    Q.IsTwistEquivalent Q' := by
  obtain ⟨F, _, hF, _⟩ := h
  obtain ⟨γ⟩ := Rep.nonempty_iso_map_regular F hF
  obtain ⟨_, _, _, -, -⟩ := hF
  exact Rep.isTwistEquivalent_of_iso_regular F γ

/-- Finiteness of quasi-Hopf algebras from finiteness of fusion categories: suppose that, for
some bound, among that many fusion categories over `k` with `N` isomorphism classes of simple
objects and integer Frobenius–Perron dimension two are tensor equivalent. Then, for the same
bound, among that many quasi-Hopf algebras over `k` that are finite-dimensional and
isomorphic as algebras to products of `N` matrix algebras of positive sizes, two are twist
equivalent: their categories of representations are such fusion categories. -/
theorem exists_bound_isTwistEquivalent (k : Type w) [Field k] [IsAlgClosed k] (N : ℕ)
    (hC : ∃ B : ℕ, ∀ (D : Fin (B + 1) → Type (max (w + 1) x)) [∀ i, Category.{w} (D i)]
      [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] [∀ i, MonoidalCategory (D i)]
      [∀ i, IsFusion k (D i)],
      (∀ i, rank (D i) = N) → (∀ i, ∃ n : ℤ, FPdimCat k (D i) = n) →
      ∃ i j, i ≠ j ∧ IsTensorEquivalent k (D i) (D j)) :
    ∃ B : ℕ, ∀ (H : Fin (B + 1) → Type x) [∀ i, Ring (H i)] [∀ i, Algebra k (H i)]
      (Q : ∀ i, Hopf.QuasiBialgebra k (H i)),
      (∀ i, (Q i).IsQuasiHopf) → (∀ i, IsSemisimpleRing (H i)) →
      (∀ i, Module.Finite k (H i)) →
      (∀ i, ∃ d : Fin N → ℕ, (∀ j, 0 < d j) ∧
        Nonempty (H i ≃ₐ[k] ∀ j, Matrix (Fin (d j)) (Fin (d j)) k)) →
      ∃ i j, i ≠ j ∧ (Q i).IsTwistEquivalent (Q j) := by
  obtain ⟨B, hB⟩ := hC
  refine ⟨B, fun H _ _ Q hQ _ hfin hblocks => ?_⟩
  have : ∀ i, IsFusion k (Rep (Q i)) := fun i => by
    obtain ⟨d, hd, ⟨e⟩⟩ := hblocks i
    exact Rep.isFusion e (hQ i) hd
  obtain ⟨i, j, hij, hE⟩ := hB (fun i => Rep (Q i))
    (fun i => by
      obtain ⟨d, hd, ⟨e⟩⟩ := hblocks i
      exact Rep.rank_eq (Q i) e hd)
    (fun i => by
      obtain ⟨d, hd, ⟨e⟩⟩ := hblocks i
      exact Rep.exists_int_FPdimCat_eq (Q i) e hd)
  have := hfin i
  have := hfin j
  exact ⟨i, j, hij, isTwistEquivalent_of_isTensorEquivalent hE⟩

end QuasiBialgebra

end Hopf
