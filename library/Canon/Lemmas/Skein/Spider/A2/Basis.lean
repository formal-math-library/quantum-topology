/-
The non-elliptic A2 webs are a basis of the web spaces.
-/
import Canon.Lemmas.Skein.Spider.A2.Invariant

/-!
# The basis webs of the A2 spider

Kuperberg defines the web space of a sign word as the vector space with the non-elliptic webs as a
basis, in which the three relations evaluate the other webs.  At a parameter that is no root of
unity this is the space of morphisms of the presented spider.
-/

namespace Skein.A2

open CategoryTheory MonoidalCategory PlanarWebSignature

/-- **The non-elliptic webs are a basis** of the webs with ends `s` modulo the three relations of
the A2 spider, at a parameter that is no root of unity. -/
theorem exists_basis_modulo_relations {K : Type} [Field K] (q : Kˣ)
    (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (s : List signature.Colour) :
    ∃ b : Module.Basis {c : signature.WebClass [] s // IsNonElliptic c} K
        ((⟨[]⟩ : PlanarWebCategory signature (relations q)) ⟶ ⟨s⟩),
      ∀ c, b c = PlanarWebCategory.ofWebClass c.1 :=
  haveI : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) := ⟨hq⟩
  ⟨.mk (A2Layers.linearIndependent_basisWeb q s) (A2Layers.span_basisWeb q s).ge,
    fun c => Module.Basis.mk_apply _ _ c⟩

end Skein.A2
