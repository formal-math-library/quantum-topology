/-
The moves of the induction of Hogancamp and Mellit, for every family of symmetrizers.
-/
import Canon.Lemmas.Soergel.Symmetrizer.HMMoves.Conj
import Canon.Lemmas.Soergel.Symmetrizer.HMMoves.Free
import Canon.Lemmas.Soergel.Symmetrizer.HMMoves.Grow
import Canon.Lemmas.Soergel.Symmetrizer.HMMoves.Shift
import Canon.Lemmas.Soergel.Symmetrizer.HMMoves.Strand
import Canon.Lemmas.Soergel.Symmetrizer.HMMoves.TopBot

/-!
# The moves of the induction of Hogancamp and Mellit hold

Every family of symmetrizers over a nontrivial commutative ring has the moves collected in
`Soergel.KFamily.HMMoves`, on which the induction of Hogancamp and Mellit for the homology of
the complexes `F(u) ⊗ E(l, N)` rests (`Soergel.KFamily.hmMoves`): conjugation, the second Markov
move at the last strand, the triviality of the symmetrizer on one strand, the two ways of removing
a strand that passes through the block and crosses it once, the strand that joins the block, the
free strand, and the growth of the block. Each move is proved in a file of its own under
`Canon.Lemmas.Soergel.Symmetrizer.HMMoves`.
-/

namespace Soergel

variable {k : Type} [CommRing k]

/-- **The moves of the induction of Hogancamp and Mellit**, for a family of symmetrizers over a
nontrivial commutative ring. -/
theorem KFamily.hmMoves [Nontrivial k] (fam : KFamily k) : fam.HMMoves where
  conj := fam.hmMoves_conj
  free := fam.hmMoves_free
  one := fam.hmMoves_one
  top := fam.hmMoves_top
  bot := fam.hmMoves_bot
  shift := fam.hmMoves_shift
  strand := fam.hmMoves_strand
  grow := fam.hmMoves_grow

end Soergel
