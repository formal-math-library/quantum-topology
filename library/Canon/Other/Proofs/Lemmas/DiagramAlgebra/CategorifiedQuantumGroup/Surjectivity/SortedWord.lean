import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.Closure
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.ShortSpan

/-!
# Words that keep a sequence sorted

Call a signed sequence sorted when its upward strands are to the left of its downward ones. Dots,
crossings of strands of one sign and circles at the far right send sorted sequences to sorted
ones; their composites are the sorted words. Surjectivity of `γ` rests on these words spanning
all diagrams between sorted sequences of `n` strands modulo those through shorter sequences.

## Main definitions

* `Canon.CategorifiedQuantumGroup.SortedWord`: the words.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}

namespace CategorifiedQuantumGroup

open SignedIndex Generator TwoPresentation

/-- The sorted sequence with upward strands `p` and downward strands `q`. -/
abbrev sortedSequence (p q : List I) : SignedSequence I := p.map pos ++ q.map neg

variable (k) (R : RootDatum D X)

/-- The composites of dots, crossings of strands of one sign and circles at the far right between
sorted sequences. -/
inductive SortedWord :
    SignedSequence I → SignedSequence I → (quiver R).DiagramAlgebra k → Prop
  | one (p q : List I) : SortedWord (sortedSequence p q) (sortedSequence p q) 1
  | circle (p q : List I) (s : SignedIndex I) (m : ℕ) :
      SortedWord (sortedSequence p q) (sortedSequence p q)
        ((quiver R).whisker k (sortedSequence p q) [] (circle k R s m))
  | dotUp (p₁ : List I) (i : I) (p₂ q : List I) :
      SortedWord (sortedSequence (p₁ ++ i :: p₂) q) (sortedSequence (p₁ ++ i :: p₂) q)
        ((quiver R).slice k (p₁.map pos) (dot (pos i)) (sortedSequence p₂ q))
  | dotDown (p q₁ : List I) (i : I) (q₂ : List I) :
      SortedWord (sortedSequence p (q₁ ++ i :: q₂)) (sortedSequence p (q₁ ++ i :: q₂))
        ((quiver R).slice k (sortedSequence p q₁) (dot (neg i)) (q₂.map neg))
  | crossUp (p₁ : List I) (i j : I) (p₂ q : List I) :
      SortedWord (sortedSequence (p₁ ++ i :: j :: p₂) q) (sortedSequence (p₁ ++ j :: i :: p₂) q)
        ((quiver R).slice k (p₁.map pos) (crossUp i j) (sortedSequence p₂ q))
  | crossDown (p q₁ : List I) (i j : I) (q₂ : List I) :
      SortedWord (sortedSequence p (q₁ ++ i :: j :: q₂)) (sortedSequence p (q₁ ++ j :: i :: q₂))
        ((quiver R).slice k (sortedSequence p q₁) (crossDown i j) (q₂.map neg))
  | mul {x y z : SignedSequence I} {a b : (quiver R).DiagramAlgebra k} :
      SortedWord x y a → SortedWord y z b → SortedWord x z (a * b)

variable {k}

/-- Sorted words span the diagrams between sorted sequences modulo shorter sequences. -/
def SortedSpanning (P : KLRParameters D k) (lam : X) : Prop :=
  ∀ p q p' q' : List I, p.Perm p' → q.Perm q' →
    (quiver R).diagrams k (sortedSequence p q) (sortedSequence p' q') ≤
      Submodule.span k {a | SortedWord k R (sortedSequence p q) (sortedSequence p' q') a} ⊔
        shortSpan R P lam (p.length + q.length) (sortedSequence p q) (sortedSequence p' q')

end CategorifiedQuantumGroup

end Canon

end
