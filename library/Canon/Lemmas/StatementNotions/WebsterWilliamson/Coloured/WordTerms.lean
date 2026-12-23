import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LetterMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.RingPiece

/-!
# The terms of the complex of a word

The terms of the complex of a coloured braid word are the rings of the open webs for all levels. The
differential is the sum of the maps of the letters.

## Main definitions

* `WebsterWilliamson.IsWordTerms`: isomorphisms with these properties.
-/

open Soergel Soergel.Singular Braid Braid.BraidGroup

noncomputable section

namespace WebsterWilliamson

variable {k : Type} [CommRing k] {n N : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The differential of a letter goes to the next level if the letter is negative, and to the level
before if it is positive. -/
def Levels.IsStep (t : Fin w.length) (I J : Levels μ w) : Prop :=
  if w[t].2 then J.IsNext t I else I.IsNext t J

/-- The terms of the complex of a word are the rings of the open webs for all levels. The
differential is the sum of the maps of the letters, also after homomorphisms to other rings. -/
structure IsWordTerms (hN : ∑ a, μ a = N) (e : (braidComplex k μ w).carrier ≃ₗ[k]
    ∀ I : Levels μ w, (levelWeb N μ w I).ring k) : Prop where
  xl (y m I) : e ((braidComplex k μ w).xl y m) I = levelWeb.leftVar k hN I y * e m I
  xr (y m I) : e ((braidComplex k μ w).xr y m) I = levelWeb.rightVar k hN I y * e m I
  mem {m : (braidComplex k μ w).carrier} {p b : ℤ} (hm : m ∈ (braidComplex k μ w).piece p b) (I) :
    (b = I.degree → e m I ∈ (levelWeb N μ w I).ringPiece k (p - I.shift)) ∧
      (b ≠ I.degree → e m I = 0)
  levelDiff_apply {V : Levels μ w → Type} [∀ I, CommRing (V I)] [∀ I, Algebra k (V I)]
    {φ : ∀ I, (levelWeb N μ w I).ring k →ₐ[k] V I} {f : Fin w.length → ∀ I J, V I →ₗ[k] V J}
    (hf : ∀ t I J, I.IsStep t J → IsLetterMap t (φ I) (φ J) (f t I J))
    (hf' : ∀ t I J, ¬ I.IsStep t J → f t I J = 0) (m J) :
    levelDiff f (fun I ↦ φ I (e m I)) J = φ J (e ((braidComplex k μ w).d m) J)

end WebsterWilliamson
