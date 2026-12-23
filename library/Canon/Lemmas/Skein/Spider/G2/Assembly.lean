/-
Kuperberg's theorem on the G2 spider from the count of non-elliptic webs.
-/
import Canon.Lemmas.Skein.Spider.G2.Gauge
import Canon.Lemmas.Skein.Spider.G2.Separation

/-!
# The G2 theorem from the count of non-elliptic webs

Once there are no more non-elliptic webs with `k` ends than weight paths to zero with `k` steps,
every interpretation over `ℂ(q)` is an equivalence with the tensor powers of the module and takes
the non-elliptic webs to bases of the invariants.

* `Skein.G2.equivalence_and_basis_of_card_le`: the theorem from the count.
-/

open CategoryTheory MonoidalCategory QuantumGroup

namespace Skein.G2

open PlanarWebSignature

/-- The G2 theorem for every interpretation, from the count of non-elliptic webs. -/
theorem equivalence_and_basis_of_card_le
    (hfin : ∀ k, Finite {c : singleSignature.WebClass [] (strands k) // IsNonElliptic c})
    (hcard : ∀ k, Nat.card {c : singleSignature.WebClass [] (strands k) // IsNonElliptic c} ≤
      Nat.card {π : List Label // IsReturn k π})
    (Φ : SpiderFunctor (genericParameter ℂ) singleSignature) :
    (Φ.functor.Full ∧ Φ.functor.Faithful ∧
        Φ.functor.essImage = isTensorWord (fun _ : singleSignature.Colour => G2Fundamental.V (genericParameter ℂ))) ∧
      ∀ k : ℕ,
        LinearIndependent (RatFunc ℂ)
            (fun c : {c : singleSignature.WebClass [] (strands k) // IsNonElliptic c} =>
              Φ.invariant c.1) ∧
          Submodule.span (RatFunc ℂ)
              (Set.range fun c : {c : singleSignature.WebClass [] (strands k) // IsNonElliptic c} =>
                Φ.invariant c.1) = ⊤ := by
  have hG := fun k =>
    have := hfin k
    bijective_and_linearIndependent_of_card_le (genericParameter ℂ) k (hcard k)
  obtain ⟨hfull, hfaith, -⟩ :=
    full_faithful_essImage_of_bijective (interpretation (genericParameter ℂ)) fun k => (hG k).1
  have : (interpretationFunctor (genericParameter ℂ)).Full := hfull
  have : (interpretationFunctor (genericParameter ℂ)).Faithful := hfaith
  obtain ⟨γ, hγ⟩ := exists_gauge Φ
  have hb := bijective_map_of_agree Φ γ hγ fun k => (hG k).1
  exact ⟨full_faithful_essImage_of_bijective Φ fun k => (hb k).1,
    fun k => basis_invariant_of_bijective Φ (hb k).1 (hb k).2 (hG k).2⟩

end Skein.G2
