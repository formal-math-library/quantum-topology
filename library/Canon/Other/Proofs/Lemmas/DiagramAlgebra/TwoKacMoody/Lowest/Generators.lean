import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.Functors

/-!
# Dots, crossings, units and counits of the lowest representation

The dot and the crossing multiply the inducing diagrams on the right by the dot and the crossing of
the new strands, the crossing of equal colours with a sign. The unit puts a new strand next to an
element and the counit lets a diagram act.

## Main definitions

* `Canon.KLR.Cyclotomic.dotNat`, `Canon.KLR.Cyclotomic.crossNat`,
  `Canon.KLR.Cyclotomic.unitNat`, `Canon.KLR.Cyclotomic.counitNat`: the natural transformations.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.KLR

universe u v

open SizeAlgebra InductionPart

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type v} [CommRing k]
  {P : KLRParameters D k} {a : I → Polynomial k}

namespace Cyclotomic

open scoped Classical

variable {n : ℕ}

/-- The dot of the last strand. -/
def lastDot (n : ℕ) : CyclotomicAlgebra P (n + 1) a := cyclotomicMk P (n + 1) a (X P n)

lemma commute_lastDot (b : CyclotomicAlgebra P n a) :
    Commute (addStrandQuot P n a b) (lastDot n) := by
  obtain ⟨b, rfl⟩ := cyclotomicMk_surjective b
  exact (commute_addStrand_X b).map (cyclotomicMk P (n + 1) a)

lemma commute_lastDot_lastColour (i : I) :
    Commute (lastDot (P := P) (a := a) n) (lastColour n i) :=
  (commute_X_colour n n i).map (cyclotomicMk P (n + 1) a)

/-- The dot at each number of strands. -/
def dotApp (i : I) (M : Modules P a) : (induce i).obj M ⟶ (induce i).obj M
  | 0 => 0
  | n + 1 => mulRightPart (commute_lastColour n i) (lastDot n) commute_lastDot
      (commute_lastDot_lastColour i) (M n)

/-- The dot. -/
def dotNat (i : I) : induce (P := P) (a := a) i ⟶ induce i where
  app := dotApp i
  naturality {_ M'} f := funext fun n => by
    cases n with
    | zero => exact hom_induceObj_zero i (M := M') _ _
    | succ n =>
      exact mulRightPart_natural (commute_lastColour n i) (lastDot n) commute_lastDot
        (commute_lastDot_lastColour i) (f n)

/-- The crossing of the last two strands towards the colours `j` and `i`, with the sign `-1` for
equal colours. -/
def lastCross (i j : I) (n : ℕ) : CyclotomicAlgebra P (n + 2) a :=
  (if i = j then (-1 : k) else 1) •
    cyclotomicMk P (n + 2) a (T P n * (colour P (n + 1) j * colour P n i))

lemma lastCross_mul_lastColour (i j : I) :
    lastCross (P := P) (a := a) i j n * lastColour (n + 1) j = lastCross i j n := by
  rw [lastCross, lastColour, smul_mul_assoc, ← map_mul, mul_assoc,
    (commute_colour (n + 1) n j i).eq, mul_assoc, colour_mul_self]

lemma commute_lastCross (i j : I) (b : CyclotomicAlgebra P n a) :
    Commute (addStrandQuot P (n + 1) a (addStrandQuot P n a b)) (lastCross i j n) := by
  obtain ⟨b, rfl⟩ := cyclotomicMk_surjective b
  refine Commute.smul_right (((commute_addStrand_addStrand_T b).mul_right
    ((commute_addStrand_colour _ j).mul_right ?_)).map (cyclotomicMk P (n + 2) a)) _
  have h := (commute_addStrand_colour b i).map (addStrand P (n + 1))
  rwa [addStrand_colour (Nat.lt_succ_self n)] at h

/-- The crossing at each number of strands. -/
def crossApp (i j : I) (M : Modules P a) :
    (induce i).obj ((induce j).obj M) ⟶ (induce j).obj ((induce i).obj M)
  | 0 => 0
  | 1 => 0
  | n + 2 => crossMap (commute_lastColour n i) (lastColour_mul_self n i) (commute_lastColour n j)
      (commute_lastColour (n + 1) j) (commute_lastColour (n + 1) i) (commute_lastCross i j)
      (lastCross_mul_lastColour i j) (M n)

instance (i j : I) (M : Modules P a) :
    Subsingleton (((induce i).obj ((induce j).obj M)) 1) := by
  refine ⟨fun p q => Subtype.ext ?_⟩
  have h : ∀ r : induced (addStrandQuot P 0 a) (induceObj j M 0), r = 0 := fun r =>
    induced_induction (motive := (· = 0)) r rfl (fun u x => by rw [Subsingleton.elim x 0, map_zero])
      fun s t hs ht => by rw [hs, ht, add_zero]
  exact (h p.1).trans (h q.1).symm

/-- The crossing. -/
def crossNat (i j : I) :
    induce (P := P) (a := a) j ⋙ induce i ⟶ induce i ⋙ induce j where
  app := crossApp i j
  naturality {_ M'} f := funext fun n => by
    match n with
    | 0 => exact hom_induceObj_zero j (M := (induce i).obj M') _ _
    | 1 =>
      exact ModuleCat.hom_ext (LinearMap.ext fun _ =>
        Subsingleton.elim (α := (induce j).obj ((induce i).obj M') 1) _ _)
    | n + 2 =>
      exact crossMap_natural (commute_lastColour n i) (lastColour_mul_self n i)
        (commute_lastColour n j) (commute_lastColour (n + 1) j) (commute_lastColour (n + 1) i)
        (commute_lastCross i j) (lastCross_mul_lastColour i j) (f n)

/-- The unit. -/
def unitNat (i : I) : 𝟭 (Modules P a) ⟶ induce i ⋙ restrict i where
  app M n := unitMap (commute_lastColour n i) (lastColour_mul_self n i) (M n)
  naturality {_ _} f := funext fun n =>
    unitMap_natural (commute_lastColour n i) (lastColour_mul_self n i) (f n)

/-- The counit at each number of strands. -/
def counitApp (i : I) (M : Modules P a) : (induce i).obj ((restrict i).obj M) ⟶ M
  | 0 => 0
  | n + 1 => counitMap (commute_lastColour n i) (M (n + 1))

/-- The counit. -/
def counitNat (i : I) : restrict (P := P) (a := a) i ⋙ induce i ⟶ 𝟭 _ where
  app := counitApp i
  naturality {_ _} f := funext fun n => by
    cases n with
    | zero =>
      refine ModuleCat.hom_ext (LinearMap.ext fun _ => ?_)
      exact (map_zero (f 0).hom).symm
    | succ n => exact counitMap_natural (commute_lastColour n i) (f (n + 1))

end Cyclotomic

end Canon.KLR

end
