import Canon.Lemmas.Homfly.SymmetricColoured.Interpolation
import Canon.Lemmas.QuiverSeries.RibbonSkein.PlatValue

/-!
# The value of a plat commutes with specialisations

Where `q` goes to a value that is no root of unity and `a` to a value that is not zero,
`platSeq q a W` goes to the sequence of the values.
-/

open Finset QuiverSeries

namespace QuiverSeries.RibbonSkein

open Homfly Homfly.SymColour

variable {L : Type*} [Field L] [Algebra ℚ L] {φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L}
  {x z : AQField} {y w : L}

/-- Two sets of coordinates of which the second are the values of the first. -/
def CoordSpecialises (φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L) (c : ℕ → ℕ → AQField)
    (d : ℕ → ℕ → L) : Prop :=
  ∀ j i, Specialises φ (c j i) (d j i)

variable (hx : Specialises φ x y) (hy : y ≠ 0)

include hx hy

omit hy in
/-- The value of a swap of coordinates. -/
theorem CoordSpecialises.swap {c : ℕ → ℕ → AQField} {d : ℕ → ℕ → L}
    (hc : CoordSpecialises φ c d) : CoordSpecialises φ (swapCoord x c) (swapCoord y d) :=
  fun _ _ => (hx.pow _).mul (hc _ _)

variable (hn : ∀ n, 0 < n → y ^ n ≠ 1)
include hn

omit hy hn in
/-- The value of `(q²; q²)_n`. -/
theorem specialises_qPochhammerSelf_sq (n : ℕ) :
    Specialises φ (qPochhammerSelf (x ^ 2) n) (qPochhammerSelf (y ^ 2) n) :=
  Specialises.prod _ fun i _ => Specialises.one.sub ((hx.pow 2).pow i)

/-- The value of a coefficient of a crossing. -/
theorem specialises_crossCoeff (a b u : ℕ) :
    Specialises φ (crossCoeff x a b u) (crossCoeff y a b u) := by
  have h2 := qPochhammerSelf_ne_zero (sq_pow_ne_one_of hn)
  unfold crossCoeff
  split_ifs
  · exact (((Specialises.one.neg.pow u).mul (hx.zpow hy _)).mul
      (Specialises.prod _ fun l _ => Specialises.one.sub (hx.zpow hy _))).mul
      ((specialises_qPochhammerSelf_sq hx b).div ((specialises_qPochhammerSelf_sq hx u).mul
        (specialises_qPochhammerSelf_sq hx _)) (mul_ne_zero (h2 _) (h2 _)))
  · exact Specialises.zero

/-- The value of a change of coordinates. -/
theorem CoordSpecialises.expand {c : ℕ → ℕ → AQField} {d : ℕ → ℕ → L}
    (hc : CoordSpecialises φ c d) : CoordSpecialises φ (expandCoord x c) (expandCoord y d) :=
  fun _ _ => Specialises.sum _ fun _ _ => (specialises_crossCoeff hx hy hn _ _ _).mul (hc _ _)

variable (hz : Specialises φ z w) (hw : w ≠ 0)
include hz hw

omit hy hn hw in
/-- The value of a twist factor. -/
theorem specialises_twistFactor (n : ℕ) :
    Specialises φ (twistFactor x z n) (twistFactor y w n) :=
  (hz.pow n).mul (hx.pow _)

/-- The value of the closure of a symmetriser. -/
theorem specialises_symTrace (i k : ℕ) :
    Specialises φ (symTrace x z i k) (symTrace y w i k) := by
  refine Specialises.prod _ fun l _ => ((hz.mul (hx.pow _)).sub
    ((hz.inv hw).mul ((hx.pow _).inv (pow_ne_zero _ hy)))).div
      ((hx.pow _).sub ((hx.pow _).inv (pow_ne_zero _ hy))) ?_
  refine sub_ne_zero.2 fun e => hn ((i + l + 1) + (i + l + 1)) (by omega) ?_
  rw [pow_add]
  nth_rewrite 2 [e]
  exact mul_inv_cancel₀ (pow_ne_zero _ hy)

/-- The value of a step of a word. -/
theorem CoordSpecialises.step (s sgn : Bool) {p : Fin 3} {c : ℕ → ℕ → AQField} {d : ℕ → ℕ → L}
    (hc : CoordSpecialises φ c d) :
    (coordStep x z s sgn (p, c)).1 = (coordStep y w s sgn (p, d)).1 ∧
      CoordSpecialises φ (coordStep x z s sgn (p, c)).2 (coordStep y w s sgn (p, d)).2 := by
  have hi := hx.inv hy
  have hy' : y⁻¹ ≠ 0 := inv_ne_zero hy
  have hn' : ∀ n, 0 < n → y⁻¹ ^ n ≠ 1 := fun n h0 h1 =>
    hn n h0 (by rwa [inv_pow, inv_eq_one] at h1)
  have hκ : ∀ n, twistFactor y w n ≠ 0 := fun n =>
    mul_ne_zero (pow_ne_zero _ hw) (pow_ne_zero _ hy)
  have hf := specialises_twistFactor hx hz
  have hpos : ∀ {c d}, CoordSpecialises φ c d →
      CoordSpecialises φ (mulPosCoord x c) (mulPosCoord y d) :=
    fun h => (h.swap hx).expand hx hy hn
  have hneg : ∀ {c d}, CoordSpecialises φ c d →
      CoordSpecialises φ (mulNegCoord x c) (mulNegCoord y d) :=
    fun h => (h.expand hi hy' hn').swap hi
  have htp : ∀ {c d}, CoordSpecialises φ c d →
      CoordSpecialises φ (turnPosCoord x z c) (turnPosCoord y w d) :=
    fun h j i => (((hf i).div (hf j) (hκ j)).pow 2).mul ((h.expand hi hy' hn') j i)
  have htn : ∀ {c d}, CoordSpecialises φ c d →
      CoordSpecialises φ (turnNegCoord x z c) (turnNegCoord y w d) :=
    fun h => CoordSpecialises.expand hx hy hn
      fun j i => (((hf j).div (hf i) (hκ i)).pow 2).mul (h j i)
  fin_cases p <;> cases s <;> cases sgn <;> refine ⟨rfl, ?_⟩
  · exact hc
  · exact hpos (htp (hneg hc))
  · exact hneg hc
  · exact hpos hc
  · exact hpos (htn (hneg hc))
  · exact hc
  · exact hc
  · exact htp hc
  · exact hneg hc
  · exact hpos hc
  · exact htn hc
  · exact hc

/-- The value of the coordinates of a word. -/
theorem specialises_wordCoord : ∀ W : List (Fin 3 × Bool),
    (wordCoord x z W).1 = (wordCoord y w W).1 ∧
      CoordSpecialises φ (wordCoord x z W).2 (wordCoord y w W).2
  | [] => ⟨rfl, fun j i => by
      show Specialises φ (cupsCoord x z j i) (cupsCoord y w j i)
      unfold cupsCoord
      split_ifs
      exacts [specialises_twistFactor hx hz j, Specialises.zero]⟩
  | l :: W => by
    obtain ⟨h1, h2⟩ := specialises_wordCoord W
    show (coordStep x z _ l.2 ((wordCoord x z W).1, (wordCoord x z W).2)).1 =
      (coordStep y w _ l.2 ((wordCoord y w W).1, (wordCoord y w W).2)).1 ∧ _
    rw [h1]
    have h := CoordSpecialises.step hx hy hn hz hw (decide (l.1 ≠ 1)) l.2
      (p := (wordCoord y w W).1) h2
    refine ⟨h.1, ?_⟩
    have e : wordCoord x z (l :: W) =
        coordStep x z (decide (l.1 ≠ 1)) l.2 ((wordCoord y w W).1, (wordCoord x z W).2) :=
      congrArg (fun p => coordStep x z _ _ (p, (wordCoord x z W).2)) h1
    rw [e]
    exact h.2

/-- **The value of a plat commutes with specialisations.** -/
theorem specialises_platSeq (W : List (Fin 3 × Bool)) (j : ℕ) :
    Specialises φ (platSeq x z W j) (platSeq y w W j) := by
  have hκ : ∀ n, twistFactor y w n ≠ 0 := fun n =>
    mul_ne_zero (pow_ne_zero _ hw) (pow_ne_zero _ hy)
  unfold platSeq closeCoord
  exact Specialises.sum _ fun i _ =>
    ((specialises_wordCoord hx hy hn hz hw (W.map reduceLetter)).2 j i).mul
    ((specialises_symTrace hx hy hn hz hw i (j - i)).div
      ((specialises_twistFactor hx hz j).mul (specialises_twistFactor hx hz i))
      (mul_ne_zero (hκ j) (hκ i)))

end QuiverSeries.RibbonSkein
