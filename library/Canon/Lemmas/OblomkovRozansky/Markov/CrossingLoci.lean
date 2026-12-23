/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.StepSpaces
import Canon.Lemmas.OblomkovRozansky.ParabolicLocus

/-!
# The loci of a crossing on three copies

A crossing of the strands `i + 1` and `i + 2` of rank `n + 1` on the middle and first of three
frames is supported, after its stages, on the points where this pair lies on the graph of its
parabolic subgroup; a crossing of the strands `i` and `i + 1` of rank `n` on the first and middle
frames of a middle frame of rank `n` likewise.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.threeParabolic`, `OblomkovRozansky.Markov.threeGraph`: the loci of rank
  `n + 1`.
* `OblomkovRozansky.Markov.midParabolic`, `OblomkovRozansky.Markov.midGraph`: those of rank `n`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace
open LinearAlgebraicGroup (regularFunctions)

namespace MatrixFactorization.BorelSpace.CopyMap

variable {n ℓ ℓ' : ℕ} {G G' : Type} [Group G] [Group G'] {R₀ : Subalgebra ℂ (G → ℂ)}
  {R₀' : Subalgebra ℂ (G' → ℂ)} {S' : BorelSpace G' R₀' n ℓ'} {S : BorelSpace G R₀ n ℓ}

/-- The points that a map with copies takes into an invariant subset. -/
def preimageLocus (φ : CopyMap S' S) (Z : SubMulAction (EquivGroup G n ℓ) S.Point) :
    SubMulAction (EquivGroup G' n ℓ') S'.Point where
  carrier := {z | φ.toFun z ∈ Z}
  smul_mem' h z hz := show φ.toFun (h • z) ∈ Z by
    rw [φ.toFun_smul]
    exact Z.smul_mem _ hz

theorem mem_preimageLocus (φ : CopyMap S' S) {Z : SubMulAction (EquivGroup G n ℓ) S.Point}
    {z : S'.Point} : z ∈ φ.preimageLocus Z ↔ φ.toFun z ∈ Z :=
  Iff.rfl

instance (φ : CopyMap S' S) {Z : SubMulAction (EquivGroup G n ℓ) S.Point}
    [hZ : Fact (S.IsClosedLocus Z)] : Fact (S'.IsClosedLocus (φ.preimageLocus Z)) :=
  ⟨fun _ h => hZ.out _ fun a ha h0 => h _ (φ.regular a ha) fun _ hy => h0 _ hy⟩

end MatrixFactorization.BorelSpace.CopyMap

namespace MatrixFactorization.BorelSpace

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

/-- An invariant subset in one rank more. -/
def inflateLocus (Z : SubMulAction (EquivGroup G n ℓ) S.Point) :
    SubMulAction (EquivGroup G (n + 1) ℓ) S.inflate.Point where
  carrier := {z | (show S.Point from z) ∈ Z}
  smul_mem' h z hz := show (show S.Point from h • z) ∈ Z by
    rw [inflate_smul]
    exact Z.smul_mem _ hz

instance {Z : SubMulAction (EquivGroup G n ℓ) S.Point} [hZ : Fact (S.IsClosedLocus Z)] :
    Fact (S.inflate.IsClosedLocus (inflateLocus Z)) :=
  ⟨hZ.out⟩

end MatrixFactorization.BorelSpace

namespace OblomkovRozansky.Markov

variable {n : ℕ}

/-- The crossing one strand further, among the crossings of rank `n + 1`. -/
abbrev nextCrossing (i : Fin (n - 1)) : Fin n :=
  ⟨i.val + 1, by omega⟩

theorem leftStrand_nextCrossing (i : Fin (n - 1)) :
    leftStrand (n := n + 1) (nextCrossing i) = (leftStrand i).succ :=
  Fin.ext rfl

theorem rightStrand_nextCrossing (i : Fin (n - 1)) :
    rightStrand (n := n + 1) (nextCrossing i) = (rightStrand i).succ :=
  Fin.ext rfl

variable (n) in
/-- The first and middle frames, in rank `n`, of a middle frame of rank `n`. -/
def midPair : CopyMap (midStrands n) (configurationSpace n 2).inflate where
  toFun p := (proj12 n).toFun ((midTotal n).toFun p)
  copies k := (proj12 n).copies k
  groupPart := (midTotal n).groupPart
  groupPart_regular := (midTotal n).groupPart_regular
  regular a ha := (midTotal n).regular _ ((proj12 n).regular a ha)
  map_smul h p :=
    (congrArg (proj12 n).toFun ((midTotal n).map_smul h p)).trans ((proj12 n).map_smul _ _)

/-- The points at which the middle and first frames are in the parabolic subgroup of a
crossing. -/
def threeParabolic (j : Fin n) :
    SubMulAction (EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 3) (threeStrands n).Point :=
  (threePair n ![1, 0]).preimageLocus (parabolicLocus (n := n + 1) j)

instance (j : Fin n) : Fact ((threeStrands n).IsClosedLocus (threeParabolic j)) :=
  inferInstanceAs (Fact (IsClosedLocus _ (CopyMap.preimageLocus _ _)))

/-- The points at which the middle and first frames are on the graph of a crossing. -/
def threeGraph (j : Fin n) :
    SubMulAction (EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 3) (threeStrands n).Point :=
  (threePair n ![1, 0]).preimageLocus (parabolicGraph (n := n + 1) j)

instance (j : Fin n) : Fact ((threeStrands n).IsClosedLocus (threeGraph j)) :=
  inferInstanceAs (Fact (IsClosedLocus _ (CopyMap.preimageLocus _ _)))

/-- The points at which the first and middle frames, in rank `n`, are in the parabolic subgroup of
a crossing. -/
def midParabolic (i : Fin (n - 1)) :
    SubMulAction (EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 3) (midStrands n).Point :=
  (midPair n).preimageLocus (inflateLocus (parabolicLocus i))

instance (i : Fin (n - 1)) : Fact ((midStrands n).IsClosedLocus (midParabolic i)) :=
  inferInstanceAs (Fact (IsClosedLocus _ (CopyMap.preimageLocus _ _)))

/-- The points at which the first and middle frames, in rank `n`, are on the graph of a
crossing. -/
def midGraph (i : Fin (n - 1)) :
    SubMulAction (EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 3) (midStrands n).Point :=
  (midPair n).preimageLocus (inflateLocus (parabolicGraph i))

instance (i : Fin (n - 1)) : Fact ((midStrands n).IsClosedLocus (midGraph i)) :=
  inferInstanceAs (Fact (IsClosedLocus _ (CopyMap.preimageLocus _ _)))

end OblomkovRozansky.Markov
