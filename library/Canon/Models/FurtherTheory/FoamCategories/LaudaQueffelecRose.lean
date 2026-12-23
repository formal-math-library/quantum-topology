/-
The presentation of categorified quantum `sl_m` by Lauda, Queffelec and Rose.
-/
import Canon.FoamCategories.Sl2.QuantumSl

/-!
# Categorified quantum `sl_m` as Lauda, Queffelec and Rose present it

The source presents `U_Q(sl_m)` by dots and crossings on upward and on downward strands, cups and
caps, with every dotted bubble of degree zero equal to the identity and with `Q`-cyclic crossings.
This file writes that presentation out, for any scalars `t i j`, so that
`FoamCat.Sl2.CategorifiedSl` can be compared with it.

* `FurtherTheory.LaudaQueffelecRose.Generator`: the generating diagrams.
* `FurtherTheory.LaudaQueffelecRose.Relation`: the relations.
* `FurtherTheory.LaudaQueffelecRose.DiagramCategory`: the 2-category of all diagrams.
-/

open KacMoody PresentedBicategory FoamCat.Sl2

noncomputable section

namespace FurtherTheory.LaudaQueffelecRose

variable {k : Type} [CommRing k] {m : ℕ}

/-- The upward strand `E_i`. -/
abbrev E (i : Fin (m - 1)) : Letter (Fin (m - 1)) := (1, i)

/-- The downward strand `F_i`. -/
abbrev F (i : Fin (m - 1)) : Letter (Fin (m - 1)) := (-1, i)

/-- The generating diagrams, each with the weight `λ` of the region on its right. -/
inductive Generator (m : ℕ) : Type
  /-- The dot on `E_i`. -/
  | upDot (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ)
  /-- The dot on `F_i`. -/
  | downDot (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ)
  /-- The crossing from `E_i E_j` to `E_j E_i`. -/
  | upCross (i j : Fin (m - 1)) (lam : Fin (m - 1) → ℤ)
  /-- The crossing from `F_i F_j` to `F_j F_i`. -/
  | downCross (i j : Fin (m - 1)) (lam : Fin (m - 1) → ℤ)
  /-- The cup from `1` to `F_i E_i`. -/
  | cupFE (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ)
  /-- The cup from `1` to `E_i F_i`. -/
  | cupEF (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ)
  /-- The cap from `F_i E_i` to `1`. -/
  | capFE (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ)
  /-- The cap from `E_i F_i` to `1`. -/
  | capEF (i : Fin (m - 1)) (lam : Fin (m - 1) → ℤ)

namespace Generator

/-- The weight on the right of a generating diagram. -/
def weight : Generator m → (Fin (m - 1) → ℤ)
  | upDot _ lam => lam
  | downDot _ lam => lam
  | upCross _ _ lam => lam
  | downCross _ _ lam => lam
  | cupFE _ lam => lam
  | cupEF _ lam => lam
  | capFE _ lam => lam
  | capEF _ lam => lam

/-- The word below a generating diagram. -/
def bottom : Generator m → List (Letter (Fin (m - 1)))
  | upDot i _ => [E i]
  | downDot i _ => [F i]
  | upCross i j _ => [E i, E j]
  | downCross i j _ => [F i, F j]
  | cupFE _ _ => []
  | cupEF _ _ => []
  | capFE i _ => [F i, E i]
  | capEF i _ => [E i, F i]

/-- The word above a generating diagram. -/
def top : Generator m → List (Letter (Fin (m - 1)))
  | upDot i _ => [E i]
  | downDot i _ => [F i]
  | upCross i j _ => [E j, E i]
  | downCross i j _ => [F j, F i]
  | cupFE i _ => [F i, E i]
  | cupEF i _ => [E i, F i]
  | capFE _ _ => []
  | capEF _ _ => []

/-- The degree of a generating diagram. -/
def degree : Generator m → ℤ
  | upDot _ _ => 2
  | downDot _ _ => 2
  | upCross i j _ => -slRoot m j i
  | downCross i j _ => -slRoot m j i
  | cupFE i lam => 1 + lam i
  | cupEF i lam => 1 - lam i
  | capFE i lam => 1 + lam i
  | capEF i lam => 1 - lam i

end Generator

open Generator

variable (k) in
/-- Combinations of stacked generating diagrams; in a product the first factor is at the bottom. -/
abbrev Diagrams (m : ℕ) : Type := PreCell k (Letter (Fin (m - 1))) (Generator m)

/-- The generating diagram `g` with the word `u` on its left and the word `v` on its right, over the
weight `lam` on the far right. -/
def put (lam : Fin (m - 1) → ℤ) (u : List (Letter (Fin (m - 1))))
    (g : (Fin (m - 1) → ℤ) → Generator m) (v : List (Letter (Fin (m - 1)))) : Diagrams k m :=
  FreeAlgebra.ι k (u, g (wordAct (act (slRoot m)) v lam), v)

section

variable (lam : Fin (m - 1) → ℤ) (i j : Fin (m - 1))

/-- The sideways crossing from `E_i F_j` to `F_j E_i`. -/
def sideEF : Diagrams k m :=
  put lam [] (cupFE j) [E i, F j] * put lam [F j] (upCross j i) [F j] *
    put lam [F j, E i] (capEF j) []

/-- The sideways crossing from `F_j E_i` to `E_i F_j`. -/
def sideFE : Diagrams k m :=
  put lam [F j, E i] (cupEF j) [] * put lam [F j] (upCross i j) [F j] *
    put lam [] (capFE j) [E i, F j]

/-- The clockwise bubble with `n` dots. -/
def clockwise (n : ℕ) : Diagrams k m :=
  put lam [] (cupEF i) [] * put lam [] (upDot i) [F i] ^ n * put lam [] (capEF i) []

/-- The counterclockwise bubble with `n` dots. -/
def counterclockwise (n : ℕ) : Diagrams k m :=
  put lam [] (cupFE i) [] * put lam [F i] (upDot i) [] ^ n * put lam [] (capFE i) []

/-- The series `p` with `p 0 = 1` and `∑_{a + b = n} p a * q b = 0` for `n ≥ 1`, when `q 0 = 1`. -/
def inverse (q : ℕ → Diagrams k m) : ℕ → Diagrams k m
  | 0 => 1
  | n + 1 => -∑ a : Fin (n + 1), inverse q a * q (n + 1 - a)

/-- For `λ_i < 0` the clockwise bubble with `λ_i - 1 + n` dots, a negative number for `n ≤ -λ_i`. -/
def fakeClockwise : ℕ → Diagrams k m :=
  inverse fun b => counterclockwise lam i (-lam i - 1 + b).toNat

/-- For `λ_i > 0` the counterclockwise bubble with `-λ_i - 1 + n` dots, a negative number for
`n ≤ λ_i`. -/
def fakeCounterclockwise : ℕ → Diagrams k m :=
  inverse fun a => clockwise lam i (lam i - 1 + a).toNat

/-- The nodes `i` and `j` are joined. -/
def Adjacent : Prop := (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1

end

/-- The relations of `U_Q(sl_m)` with the scalars `t`: `Relation t lam x y ρ` says that `ρ = 0` is a
relation between diagrams from the word `x` to the word `y` over the weight `lam`. -/
inductive Relation (t : Fin (m - 1) → Fin (m - 1) → kˣ) (lam : Fin (m - 1) → ℤ) :
    List (Letter (Fin (m - 1))) → List (Letter (Fin (m - 1))) → Diagrams k m → Prop
  -- `E_i` and `F_i` are biadjoint
  | zigzag₁ (i) : Relation t lam [E i] [E i]
      (put lam [E i] (cupFE i) [] * put lam [] (capEF i) [E i] - 1)
  | zigzag₂ (i) : Relation t lam [F i] [F i]
      (put lam [] (cupFE i) [F i] * put lam [F i] (capEF i) [] - 1)
  | zigzag₃ (i) : Relation t lam [E i] [E i]
      (put lam [] (cupEF i) [E i] * put lam [E i] (capFE i) [] - 1)
  | zigzag₄ (i) : Relation t lam [F i] [F i]
      (put lam [F i] (cupEF i) [] * put lam [] (capFE i) [F i] - 1)
  -- dots and crossings are `Q`-cyclic
  | cyclicDot₁ (i) : Relation t lam [F i] [F i]
      (put lam [] (downDot i) [] - put lam [] (cupFE i) [F i] * put lam [F i] (upDot i) [F i] *
        put lam [F i] (capEF i) [])
  | cyclicDot₂ (i) : Relation t lam [F i] [F i]
      (put lam [] (downDot i) [] - put lam [F i] (cupEF i) [] * put lam [F i] (upDot i) [F i] *
        put lam [] (capFE i) [F i])
  | cyclicCross₁ (i j) : Relation t lam [F i, F j] [F j, F i]
      (put lam [] (downCross i j) [] - ((t i j)⁻¹ : kˣ).1 • (put lam [] (cupFE j) [F i, F j] *
        put lam [F j] (cupFE i) [E j, F i, F j] * put lam [F j, F i] (upCross i j) [F i, F j] *
        put lam [F j, F i, E j] (capEF i) [F j] * put lam [F j, F i] (capEF j) []))
  | cyclicCross₂ (i j) : Relation t lam [F i, F j] [F j, F i]
      (put lam [] (downCross i j) [] - ((t j i)⁻¹ : kˣ).1 • (put lam [F i, F j] (cupEF i) [] *
        put lam [F i, F j, E i] (cupEF j) [F i] * put lam [F i, F j] (upCross i j) [F j, F i] *
        put lam [F i] (capFE j) [E i, F j, F i] * put lam [] (capFE i) [F j, F i]))
  -- the quiver Hecke relations
  | nilSquare (i) : Relation t lam [E i, E i] [E i, E i]
      (put lam [] (upCross i i) [] * put lam [] (upCross i i) [])
  | nilDot₁ (i) : Relation t lam [E i, E i] [E i, E i]
      (put lam [] (upDot i) [E i] * put lam [] (upCross i i) [] -
        put lam [] (upCross i i) [] * put lam [E i] (upDot i) [] - 1)
  | nilDot₂ (i) : Relation t lam [E i, E i] [E i, E i]
      (put lam [] (upCross i i) [] * put lam [] (upDot i) [E i] -
        put lam [E i] (upDot i) [] * put lam [] (upCross i i) [] - 1)
  | doubleFar (i j) (hij : i ≠ j) (h : ¬Adjacent i j) : Relation t lam [E i, E j] [E i, E j]
      (put lam [] (upCross i j) [] * put lam [] (upCross j i) [] - (t i j).1 • 1)
  | doubleNear (i j) (h : Adjacent i j) : Relation t lam [E i, E j] [E i, E j]
      (put lam [] (upCross i j) [] * put lam [] (upCross j i) [] -
        ((t i j).1 • put lam [] (upDot i) [E j] + (t j i).1 • put lam [E i] (upDot j) []))
  | slide₁ (i j) (hij : i ≠ j) : Relation t lam [E i, E j] [E j, E i]
      (put lam [] (upDot i) [E j] * put lam [] (upCross i j) [] -
        put lam [] (upCross i j) [] * put lam [E j] (upDot i) [])
  | slide₂ (i j) (hij : i ≠ j) : Relation t lam [E i, E j] [E j, E i]
      (put lam [E i] (upDot j) [] * put lam [] (upCross i j) [] -
        put lam [] (upCross i j) [] * put lam [] (upDot j) [E i])
  | braid (i j l) (h : ¬(i = l ∧ Adjacent i j)) : Relation t lam [E i, E j, E l] [E l, E j, E i]
      (put lam [] (upCross i j) [E l] * put lam [E j] (upCross i l) [] *
          put lam [] (upCross j l) [E i] -
        put lam [E i] (upCross j l) [] * put lam [] (upCross i l) [E j] *
          put lam [E l] (upCross i j) [])
  | braidNear (i j) (h : Adjacent i j) : Relation t lam [E i, E j, E i] [E i, E j, E i]
      (put lam [] (upCross i j) [E i] * put lam [E j] (upCross i i) [] *
          put lam [] (upCross j i) [E i] -
        put lam [E i] (upCross j i) [] * put lam [] (upCross i i) [E j] *
          put lam [E i] (upCross i j) [] - (t i j).1 • 1)
  -- the mixed relations
  | mixedEF (i j) (hij : i ≠ j) : Relation t lam [E i, F j] [E i, F j]
      (sideEF lam i j * sideFE lam i j - (t j i).1 • 1)
  | mixedFE (i j) (hij : i ≠ j) : Relation t lam [F i, E j] [F i, E j]
      (sideFE lam j i * sideEF lam j i - (t i j).1 • 1)
  -- bubbles of negative degree vanish, those of degree zero are identities
  | clockwiseNeg (i) (n : ℕ) (h : n < lam i - 1) : Relation t lam [] [] (clockwise lam i n)
  | clockwiseZero (i) (n : ℕ) (h : n = lam i - 1) : Relation t lam [] [] (clockwise lam i n - 1)
  | counterclockwiseNeg (i) (n : ℕ) (h : n < -lam i - 1) :
      Relation t lam [] [] (counterclockwise lam i n)
  | counterclockwiseZero (i) (n : ℕ) (h : n = -lam i - 1) :
      Relation t lam [] [] (counterclockwise lam i n - 1)
  -- the extended `sl_2` relations
  | rightCurl (i) (h : 0 < lam i) : Relation t lam [E i] [E i]
      (put lam [E i] (cupEF i) [] * put lam [] (upCross i i) [F i] * put lam [E i] (capEF i) [])
  | rightCurlFake (i) (n : ℕ) (h : lam i = -n) : Relation t lam [E i] [E i]
      (put lam [E i] (cupEF i) [] * put lam [] (upCross i i) [F i] * put lam [E i] (capEF i) [] +
        ∑ f ∈ Finset.antidiagonal n,
          put lam [] (upDot i) [] ^ f.1 * whisk k [E i] [] (fakeClockwise lam i f.2))
  | leftCurl (i) (h : (lam + slRoot m i) i < 0) : Relation t lam [E i] [E i]
      (put lam [] (cupFE i) [E i] * put lam [F i] (upCross i i) [] * put lam [] (capFE i) [E i])
  | leftCurlFake (i) (n : ℕ) (h : (lam + slRoot m i) i = n) : Relation t lam [E i] [E i]
      (put lam [] (cupFE i) [E i] * put lam [F i] (upCross i i) [] * put lam [] (capFE i) [E i] -
        ∑ f ∈ Finset.antidiagonal n,
          whisk k [] [E i] (fakeCounterclockwise (lam + slRoot m i) i f.2) *
            put lam [] (upDot i) [] ^ f.1)
  | splitEF (i) (h : lam i ≤ 0) : Relation t lam [E i, F i] [E i, F i]
      (1 + sideEF lam i i * sideFE lam i i)
  | splitFE (i) (h : 0 ≤ lam i) : Relation t lam [F i, E i] [F i, E i]
      (1 + sideFE lam i i * sideEF lam i i)
  | splitEFPos (i) (n : ℕ) (h : lam i = n + 1) : Relation t lam [E i, F i] [E i, F i]
      (1 + sideEF lam i i * sideFE lam i i -
        ∑ f ∈ Finset.antidiagonal n, ∑ g ∈ Finset.antidiagonal f.2,
          put lam [] (upDot i) [F i] ^ f.1 * put lam [] (capEF i) [] *
            fakeCounterclockwise lam i g.1 * put lam [] (cupEF i) [] *
            put lam [] (upDot i) [F i] ^ g.2)
  | splitFENeg (i) (n : ℕ) (h : lam i = -(n + 1)) : Relation t lam [F i, E i] [F i, E i]
      (1 + sideFE lam i i * sideEF lam i i -
        ∑ f ∈ Finset.antidiagonal n, ∑ g ∈ Finset.antidiagonal f.2,
          put lam [F i] (upDot i) [] ^ f.1 * put lam [] (capFE i) [] *
            fakeClockwise lam i g.1 * put lam [] (cupFE i) [] *
            put lam [F i] (upDot i) [] ^ g.2)

/-- The scalars of section 3: `t i (i + 1) = 1`, `t i (i - 1) = -1` and `1` at distant nodes. -/
def scalar (i j : Fin (m - 1)) : kˣ := if (j : ℕ) + 1 = i then -1 else 1

variable (k m)

/-- The 2-category of all diagrams. -/
abbrev DiagramCategory : Type :=
  PresentedBicategory k (act (slRoot m)) weight bottom top
    fun lam x y => {ρ | Relation scalar lam x y ρ}

end FurtherTheory.LaudaQueffelecRose
