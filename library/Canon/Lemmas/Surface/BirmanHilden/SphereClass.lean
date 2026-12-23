/-
The classes of the marked sphere fixing infinity and the action on free products of involutions.
-/
import Canon.Lemmas.Braid.SphereMotion.BraidHom
import Canon.Lemmas.Surface.BirmanHilden.Loops

/-!
# Classes of the marked sphere and conjugations of free products of involutions

A word in half twists is isotopic to the identity on the marked sphere when its braid acts on the
free product of groups of order two by one conjugation: the braids acting so are the powers of the
full twist, which is isotopic to the identity.

## Main results

* `Surface.BirmanHilden.exists_braid_class`: the braid of a word, its action and its class.
* `Surface.BirmanHilden.isotopicThrough_wordSphere_one`: a conjugation gives an isotopy.
-/

open OnePoint Set Topology InvolutionProduct
open Braid.SphereMotion
open Braid.BraidGroup (involutionAction)
open scoped unitInterval

noncomputable section

namespace Surface.BirmanHilden

variable {n : ℕ}

/-- The map of a word maps `0, …, n - 1` onto themselves and fixes `∞`. -/
theorem wordSphere_mem_planeGroup (w : List (Fin (n - 1) × Bool)) :
    wordSphere w ∈ planeGroup (natPoints n) :=
  (mem_closure_letterSphere (wordSphere_mem_closure w)).1

/-- **A further letter.** If a braid acts as a word and has its class, the product with the
generator of a letter, or its inverse, acts as the word with the letter in front and has its
class. -/
theorem braid_class_cons
    {φ : Braid.BraidGroup n →*
      ↥(planeGroup (natPoints n)) ⧸ Homeomorph.isotopicToOne (planeGroup (natPoints n))}
    (hφ : ∀ i, φ (Braid.BraidGroup.σ i) = letterClass true i) {w : List (Fin (n - 1) × Bool)}
    {β : Braid.BraidGroup n}
    (hβ : ∀ g, toInvolutions n (Braid.artinWordEquiv w g) =
      involutionAction n β (toInvolutions n g))
    (hβ' : φ β = QuotientGroup.mk ⟨wordSphere w, wordSphere_mem_planeGroup w⟩)
    (i : Fin (n - 1)) (b : Bool) :
    (∀ g, toInvolutions n (Braid.artinWordEquiv ((i, b) :: w) g) =
        involutionAction n (β * bif b then Braid.BraidGroup.σ i else (Braid.BraidGroup.σ i)⁻¹)
          (toInvolutions n g)) ∧
      φ (β * bif b then Braid.BraidGroup.σ i else (Braid.BraidGroup.σ i)⁻¹) =
        QuotientGroup.mk ⟨wordSphere ((i, b) :: w), wordSphere_mem_planeGroup _⟩ := by
  have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by simp [Fin.ext_iff]
  cases b with
  | true =>
    rw [cond_true]
    refine ⟨fun g => ?_, ?_⟩
    · rw [Braid.artinWordEquiv_cons, hβ, map_mul, MulAut.mul_apply,
        Braid.BraidGroup.involutionAction_σ, Braid.artinLetterEquiv_true,
        toInvolutions_artinHom hne]
    · rw [map_mul, hβ', hφ, letterClass, ← QuotientGroup.mk_mul]
      exact congrArg _ (Subtype.ext (wordSphere_cons _ _).symm)
  | false =>
    rw [cond_false]
    refine ⟨fun g => ?_, ?_⟩
    · rw [Braid.artinWordEquiv_cons, hβ, map_mul, MulAut.mul_apply]
      congr 1
      rw [map_inv, MulAut.inv_def, MulEquiv.eq_symm_apply, Braid.BraidGroup.involutionAction_σ,
        ← toInvolutions_artinHom hne, ← Braid.artinLetterEquiv_true i]
      congr 1
      rw [Braid.artinLetterEquiv_true, Braid.artinLetterEquiv_false,
        ← FreeGroup.artinEquiv_apply hne, ← FreeGroup.artinEquiv_symm_apply hne,
        MulEquiv.apply_symm_apply]
    · rw [map_mul, map_inv, hβ', hφ, letterClass, ← QuotientGroup.mk_inv,
        ← QuotientGroup.mk_mul]
      refine congrArg _ (Subtype.ext ?_)
      show wordSphere w * (letterSphere (i, true))⁻¹ = wordSphere ((i, false) :: w)
      rw [wordSphere_cons, ← letterSphere_not, Bool.not_true]

/-- **The braid of a word.** It acts on the free product of groups of order two as the word acts
on the free group, and the homomorphism to the classes of the marked sphere maps it to the class
of the map of the word. -/
theorem exists_braid_class
    {φ : Braid.BraidGroup n →*
      ↥(planeGroup (natPoints n)) ⧸ Homeomorph.isotopicToOne (planeGroup (natPoints n))}
    (hφ : ∀ i, φ (Braid.BraidGroup.σ i) = letterClass true i) (w : List (Fin (n - 1) × Bool)) :
    ∃ β : Braid.BraidGroup n,
      (∀ g, toInvolutions n (Braid.artinWordEquiv w g) =
        involutionAction n β (toInvolutions n g)) ∧
      φ β = QuotientGroup.mk ⟨wordSphere w, wordSphere_mem_planeGroup w⟩ := by
  induction w with
  | nil =>
    refine ⟨1, fun g => by simp, ?_⟩
    rw [map_one, ← QuotientGroup.mk_one]
    exact congrArg _ (Subtype.ext wordSphere_nil.symm)
  | cons a w ih =>
    obtain ⟨β, hβ, hβ'⟩ := ih
    exact ⟨_, braid_class_cons hφ hβ hβ' a.1 a.2⟩

/-- **A conjugation gives an isotopy.** If the automorphism of a word acts on the free product of
groups of order two by one conjugation, the map of the word is isotopic to the identity through
homeomorphisms fixing `∞` and mapping `0, …, n - 1` onto themselves. -/
theorem isotopicThrough_wordSphere_one (hn : 2 ≤ n) (w : List (Fin (n - 1) × Bool))
    (u : InvolutionProduct ℕ)
    (hu : ∀ k : Fin n,
      toInvolutions n (Braid.artinWordEquiv w (FreeGroup.of k)) = u * gen k.val * u⁻¹) :
    Homeomorph.IsotopicThrough (planeGroup (natPoints n)) (wordSphere w) 1 := by
  obtain ⟨φ, hφ, -, hturn⟩ := exists_braidGroup_hom n true
  obtain ⟨β, hβ, hβ'⟩ := exists_braid_class hφ w
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
    ((Braid.BraidGroup.turn_spec hn).2 β u fun j hj => by
      rw [← toInvolutions_of (⟨j, hj⟩ : Fin n), ← hβ]
      exact (hu ⟨j, hj⟩).trans (by rw [toInvolutions_of]))
  have h1 : φ β = 1 := by rw [← hk, map_zpow, hturn, one_zpow]
  rw [hβ', QuotientGroup.eq_one_iff, Homeomorph.mem_isotopicToOne] at h1
  exact h1

end Surface.BirmanHilden
