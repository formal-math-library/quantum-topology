/-
Words that write gluing data of a closed manifold.
-/
import Canon.Lemmas.NormalSurfaces.Decide.Decoder
import Canon.Lemmas.NormalSurfaces.Verifier.FreeFace
import Canon.Lemmas.Complexity.NatListCode
import Canon.Lemmas.JonesCounting.ReadWord

/-!
# Reading a word as a gluing

The words of gluing data with a given closed 3-manifold as their space are the words of gluings of
all faces, and such a word is recognised by reading it as a list of numbers, writing the list back
and testing it with `NormalSurfaces.isGluingList`.

## Main results

* `NormalSurfaces.exists_partialGluing_code_iff`: only gluings of all faces occur.
* `NormalSurfaces.exists_partialGluing_code_iff_read`: the same in terms of the reader of words.
-/

namespace NormalSurfaces

open Computability Complexity

variable {n : ℕ}

/-- Gluing data without a free face come from a gluing of all faces. -/
theorem exists_toPartialGluing_eq (G : PartialGluing n)
    (h : ∀ f, (G.pairing f).isSome = true) :
    ∃ g : TetrahedralGluing (Fin n), g.toPartialGluing = G := by
  choose x hx using fun f => Option.isSome_iff_exists.1 (h f)
  have hsymm : ∀ f, x (x f).1 = (f, (x f).2⁻¹) := fun f => Option.some.inj
    ((hx (x f).1).symm.trans (G.pairing_symm f _ _ (hx f)))
  refine ⟨{
    partner := fun f => (x f).1
    vertexMap := fun f => (x f).2
    partner_partner := fun f => congrArg Prod.fst (hsymm f)
    partner_ne := fun f => G.pairing_ne f _ _ (hx f)
    vertexMap_self := fun f => G.pairing_opposite f _ _ (hx f)
    vertexMap_partner := fun f => congrArg Prod.snd (hsymm f) }, ?_⟩
  obtain ⟨p, hp₁, hp₂, hp₃⟩ := G
  simp only [TetrahedralGluing.toPartialGluing, PartialGluing.mk.injEq]
  exact funext fun f => (hx f).symm

/-- A gluing of all faces and its partial gluing have homeomorphic spaces. -/
theorem nonempty_toPartialGluing_space_homeomorph (g : TetrahedralGluing (Fin n)) :
    Nonempty (g.toPartialGluing.space ≃ₜ g.space) := by
  have h : g.toPartialGluing.Glued = g.Glued := by
    refine funext₂ fun x y => propext ?_
    simp only [PartialGluing.Glued, TetrahedralGluing.Glued, TetrahedralGluing.toPartialGluing,
      Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨a, f, σ, ⟨rfl, rfl⟩, h₀, h₁, h₂⟩
      exact ⟨a, h₀, h₁, h₂⟩
    · rintro ⟨a, h₀, h₁, h₂⟩
      exact ⟨a, _, _, ⟨rfl, rfl⟩, h₀, h₁, h₂⟩
  change Nonempty (Quot g.toPartialGluing.Glued ≃ₜ _)
  rw [h]
  exact ⟨Homeomorph.refl _⟩

variable {X : Type} [TopologicalSpace X]

/-- If `X` is a closed 3-manifold, a word writes gluing data with space homeomorphic to `X`
exactly when it writes the list of such a gluing of all faces. -/
theorem exists_partialGluing_code_iff (hX : TopManifold.IsClosedManifold 3 X) (w : List Γ') :
    (∃ (n : ℕ) (G : PartialGluing n), G.code = w ∧ Nonempty (G.space ≃ₜ X)) ↔
      ∃ (n : ℕ) (g : TetrahedralGluing (Fin n)),
        natListCode g.numberList = w ∧ Nonempty (g.space ≃ₜ X) := by
  constructor
  · rintro ⟨n, G, hw, ⟨e⟩⟩
    obtain ⟨g, rfl⟩ := exists_toPartialGluing_eq G
      (isSome_pairing_of_isClosedManifold G (hX.of_homeomorph e.symm))
    obtain ⟨e'⟩ := nonempty_toPartialGluing_space_homeomorph g
    exact ⟨n, g, hw, ⟨e'.symm.trans e⟩⟩
  · rintro ⟨n, g, hw, ⟨e⟩⟩
    obtain ⟨e'⟩ := nonempty_toPartialGluing_space_homeomorph g
    exact ⟨n, g.toPartialGluing, hw, ⟨e'.trans e⟩⟩

/-- If `X` is a closed 3-manifold, a word writes gluing data with space homeomorphic to `X`
exactly when it is the word of the list that is read from it, that list passes the test of
gluings, and every gluing with that list has a space homeomorphic to `X`. -/
theorem exists_partialGluing_code_iff_read (hX : TopManifold.IsClosedManifold 3 X)
    (w : List Γ') :
    (∃ (n : ℕ) (G : PartialGluing n), G.code = w ∧ Nonempty (G.space ≃ₜ X)) ↔
      natListCode (readNatsBits w).1 = w ∧ isGluingList (readNatsBits w).1 = true ∧
        ∀ (n : ℕ) (g : TetrahedralGluing (Fin n)), g.numberList = (readNatsBits w).1 →
          Nonempty (g.space ≃ₜ X) := by
  rw [exists_partialGluing_code_iff hX]
  constructor
  · rintro ⟨n, g, rfl, he⟩
    simp only [readNatsBits_natListCode]
    refine ⟨trivial, isGluingList_numberList g, fun m g' hg' => ?_⟩
    obtain rfl : m = n := by rw [← g'.headI_numberList, hg', g.headI_numberList]
    obtain rfl := numberList_injective hg'
    exact he
  · rintro ⟨hw, hc, h⟩
    obtain ⟨n, g, hg⟩ := isGluingList_iff.1 hc
    exact ⟨n, g, by rw [hg, hw], h n g hg⟩

end NormalSurfaces
