/-
The web space of the A2 spider on the graphs in the disc.
-/
import Canon.Lemmas.Skein.Spider.A2.DiskBasis
import Canon.Lemmas.Skein.Spider.A2.WebBasis

/-!
# The web space on the graphs in the disc

Kuperberg's web space `W(s)` is the space of formal combinations of the non-elliptic bipartite
trivalent graphs in the disc with ends `s`.  It is the space of morphisms of the A2 spider from the
empty word to `s`: the elements `Skein.A2.basisWeb` are the graphs.

## Main results

* `Skein.A2.exists_basis_a2BasisWeb`
-/

open CategoryTheory MonoidalCategory Metric

namespace Skein.A2

open PlanarWebSignature Kuperberg

/-- **The elements `Skein.A2.basisWeb` are the basis webs of the source's web space**: the
non-elliptic bipartite trivalent graphs in the disc with ends `s`, up to isotopy relative to the
boundary, are a basis of the space of morphisms to `s`, and the element of a non-elliptic web is its
own drawing, carried by a homeomorphism `φ` of the closed lower half plane onto the closed disc less
a point of the rim. -/
theorem exists_basis_a2BasisWeb {K : Type*} [CommRing K] (v : Kˣ) (s : List ℤˣ) :
    ∃ (φ : OpenPartialHomeomorph ℂ ℂ) (p : ℂ)
      (b : Module.Basis (A2BasisWeb (a2Word s)) K (𝟙_ (Spider v) ⟶ ⟨s⟩)),
      {z | z.im ≤ 0} ⊆ φ.source ∧ φ '' {z | z.im ≤ 0} = closedBall 0 1 \ {p} ∧
      (∀ k < s.length, φ k = Complex.exp (2 * Real.pi * Complex.I * k / s.length)) ∧
      ∀ (d : signature.Web [] s) (h : IsNonElliptic (Quot.mk _ d)),
        ∃ h', basisWeb v ⟨Quot.mk _ d, h⟩ = b (Quot.mk _ ⟨φ '' drawing d.1, h'⟩) := by
  obtain ⟨φ, p, e, hs, hi, hk, he⟩ := exists_equiv_a2BasisWeb s
  obtain ⟨b, hb⟩ := exists_basis_basisWeb v s
  refine ⟨φ, p, b.reindex e, hs, hi, hk, fun d h => ?_⟩
  obtain ⟨h', hd⟩ := he d h
  exact ⟨h', by rw [← hd, b.reindex_apply, e.symm_apply_apply, hb]⟩

end Skein.A2
