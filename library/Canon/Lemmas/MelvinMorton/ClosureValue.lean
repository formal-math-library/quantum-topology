import Canon.MelvinMorton.Symbol
import Canon.Lemmas.MelvinMorton.MarkovInvariance

/-!
# The value of a function of braid words on a link

`Braid.closureValue f L` is the common value of `f` on the braid words with closure `L`. By the
theorems of Alexander and Markov it is the value of `f` at any one such word as soon as `f` takes
the same value on words with Markov equivalent braids.

## Main results

* `Braid.closureValue_eq_of_forall`: the value, when all words with closure `L` give the same.
* `Braid.closureValue_eq_of_markovEquiv`: the value at a word with closure `L`, for a function
  that is constant on the classes of Markov equivalence, and a link with at least one component.
* `Braid.closureValue_eq_of_isotopic`: isotopic links have the same value.
* `Braid.closureValueNeZero_eq_closureValue`: the value on a link of a function of the braid
  words on at least one strand is the value of its extension by zero to all braid words.
* `MelvinMorton.closureValue_highestOrderPart`, `MelvinMorton.closureValue_alexanderConwaySeries`:
  the two power series invariants of the Melvin–Morton conjecture on the closure of a word.
* `MelvinMorton.closureValueNeZero_alexanderConwaySeries`: the invariant `A` of knots, as it
  stands in `MelvinMorton.alexanderConwaySymbol`, on the closure of a word.
* `MelvinMorton.closureValue_highestOrderPart_mul`: `MM(K) · A(K) = 1` for every knot `K`.

The Alexander–Conway power series is a function of the braid words on at least one strand. The
proofs use its extension by zero to the word on no strand,
`MelvinMorton.alexanderConwaySeriesOfWord`, to which the results on `Braid.closureValue` apply.
-/

open scoped Manifold

namespace Braid

variable {α : Type*} [Zero α] {f : (n : ℕ) → List (Fin (n - 1) × Bool) → α} {m : ℕ}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- If all braid words with closure `L` give the value `x`, and there is such a word, then the
value on `L` is `x`. -/
theorem closureValue_eq_of_forall {x : α}
    (hex : ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L)
    (h : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L → f n w = x) :
    closureValue f L = x := by
  have hx : ∃ x : α, (∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L) ∧
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L → f n w = x := ⟨x, hex, h⟩
  obtain ⟨n, w, hw⟩ := hex
  rw [closureValue, dif_pos hx, ← hx.choose_spec.2 n w hw, h n w hw]

/-- If two braid words with closure `L` give different values, the value on `L` is zero. -/
theorem closureValue_eq_zero_of_ne {n n' : ℕ} {w : List (Fin (n - 1) × Bool)}
    {w' : List (Fin (n' - 1) × Bool)} (hw : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L)
    (hw' : IsClosure (BraidGroup.mk n' (FreeGroup.mk w')) L) (h : f n w ≠ f n' w') :
    closureValue f L = 0 := by
  rw [closureValue, dif_neg]
  rintro ⟨x, -, hx⟩
  exact h ((hx n w hw).trans (hx n' w' hw').symm)

/-- Isotopic links are closures of the same braid words, so they have the same value. -/
theorem closureValue_eq_of_isotopic (h : L.IsotopicB L') :
    closureValue f L = closureValue f L' := by
  have key : ∀ {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m},
      L.IsotopicB L' → ∀ x : α,
      ((∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
          IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L) ∧
        ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
          IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L → f n w = x) →
      (∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
          IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L') ∧
        ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
          IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L' → f n w = x := by
    rintro L L' h x ⟨⟨n, w, hw⟩, hall⟩
    exact ⟨⟨n, w, hw.of_isotopic h⟩, fun n' w' hw' => hall n' w' (hw'.of_isotopic h.symm)⟩
  by_cases hx : ∃ x : α, (∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L) ∧
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L → f n w = x
  · obtain ⟨x, hx⟩ := hx
    rw [closureValue_eq_of_forall hx.1 hx.2,
      closureValue_eq_of_forall (key h x hx).1 (key h x hx).2]
  · rw [closureValue, dif_neg hx, closureValue, dif_neg]
    rintro ⟨x, hx'⟩
    exact hx ⟨x, key h.symm x hx'⟩

/-- Let `f` take the same value on any two braid words with Markov equivalent braids. On a link
`L` with at least one component, the closure of the braid of the word `w`, the value of `f` is
`f n w` (Markov's theorem). -/
theorem closureValue_eq_of_markovEquiv
    (hf : ∀ (n n' : ℕ) (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool)),
      MarkovEquiv ⟨n, BraidGroup.mk n (FreeGroup.mk w)⟩ ⟨n', BraidGroup.mk n' (FreeGroup.mk w')⟩ →
        f n w = f n' w')
    (hm : 1 ≤ m) {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L) : closureValue f L = f n w :=
  closureValue_eq_of_forall ⟨n, w, hw⟩ fun n' w' hw' =>
    hf n' n w' w (markovEquiv_of_isClosure hm hw' hw)

/-- Two conditions that hold of the same values have the same chosen value. -/
private theorem dite_choose_congr {p q : α → Prop} (h : p = q) :
    (open Classical in if h : ∃ x, p x then h.choose else (0 : α)) =
      (open Classical in if h : ∃ x, q x then h.choose else (0 : α)) := by
  subst h
  rfl

/-- The value on a link with at least one component of a function of the braid words on at least
one strand is the value of its extension by zero to the words on no strand: no such word has
closure the link. -/
theorem closureValueNeZero_eq_closureValue
    (f : (n : ℕ) → [NeZero n] → List (Fin (n - 1) × Bool) → α) [NeZero m] :
    closureValueNeZero f L =
      closureValue (fun n w => if h : n = 0 then 0 else haveI : NeZero n := ⟨h⟩; f n w) L := by
  have hpq : (fun x : α =>
      (∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
          IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L) ∧
        ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool))
          (hw : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L),
          haveI := hw.neZero
          f n w = x) = fun x =>
      (∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
          IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L) ∧
        ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
          IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L →
            (if h : n = 0 then 0 else haveI : NeZero n := ⟨h⟩; f n w) = x := by
    funext x
    refine propext (and_congr_right fun _ => forall₃_congr fun n w hw => ?_)
    rw [dif_neg hw.neZero.ne]
  unfold closureValueNeZero closureValue
  exact dite_choose_congr hpq

end Braid

namespace MelvinMorton

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {n : ℕ}
  {w : List (Fin (n - 1) × Bool)}

/-- The invariant `MM` of knots: on the closure of the braid of a word it is the highest order
part of the coloured Jones polynomial of the word. -/
theorem closureValue_highestOrderPart
    (hw : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K) :
    Braid.closureValue highestOrderPart K = highestOrderPart n w :=
  Braid.closureValue_eq_of_markovEquiv (fun _ _ => highestOrderPart_eq_of_markovEquiv) le_rfl hw

/-- The Alexander–Conway power series as a function of braid words, extended by zero to the
word on no strand: for a word `w` on `m ≥ 1` strands it is the Alexander–Conway power series of
the braid of `w`, and for the word on no strand, whose braid closes to the empty link and to no
knot, it is zero. -/
noncomputable def alexanderConwaySeriesOfWord (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    PowerSeries ℚ :=
  if h : m = 0 then 0
  else haveI : NeZero m := ⟨h⟩; alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))

/-- On a word on at least one strand the function `MelvinMorton.alexanderConwaySeriesOfWord` of
braid words is the Alexander–Conway power series of the braid of the word. -/
theorem alexanderConwaySeriesOfWord_eq (n : ℕ) [NeZero n] (w : List (Fin (n - 1) × Bool)) :
    alexanderConwaySeriesOfWord n w =
      alexanderConwaySeries (Braid.BraidGroup.mk n (FreeGroup.mk w)) :=
  dif_neg (NeZero.ne n)

/-- The function `MelvinMorton.alexanderConwaySeriesOfWord` of braid words takes the same value
on two words with Markov equivalent braids. -/
theorem alexanderConwaySeriesOfWord_eq_of_markovEquiv {n n' : ℕ} (w : List (Fin (n - 1) × Bool))
    (w' : List (Fin (n' - 1) × Bool))
    (h : Braid.MarkovEquiv ⟨n, Braid.BraidGroup.mk n (FreeGroup.mk w)⟩
      ⟨n', Braid.BraidGroup.mk n' (FreeGroup.mk w')⟩) :
    alexanderConwaySeriesOfWord n w = alexanderConwaySeriesOfWord n' w' := by
  by_cases hn : n = 0
  · have hn' : n' = 0 := h.fst_eq_zero_iff.mp hn
    rw [alexanderConwaySeriesOfWord, dif_pos hn, alexanderConwaySeriesOfWord, dif_pos hn']
  · have hn' : n' ≠ 0 := fun h0 => hn (h.fst_eq_zero_iff.mpr h0)
    have : NeZero n := ⟨hn⟩
    have : NeZero n' := ⟨hn'⟩
    rw [alexanderConwaySeriesOfWord_eq, alexanderConwaySeriesOfWord_eq]
    exact alexanderConwaySeries_mk_eq_of_markovEquiv w w' h

/-- The invariant `A` of knots: on the closure of the braid of a word it is the Alexander–Conway
power series of the braid. -/
theorem closureValue_alexanderConwaySeries [NeZero n]
    (hw : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K) :
    Braid.closureValue alexanderConwaySeriesOfWord K =
      alexanderConwaySeries (Braid.BraidGroup.mk n (FreeGroup.mk w)) := by
  rw [← alexanderConwaySeriesOfWord_eq]
  exact Braid.closureValue_eq_of_markovEquiv
    (fun _ _ => alexanderConwaySeriesOfWord_eq_of_markovEquiv) le_rfl hw

/-- The invariant `A` of knots, the value on a knot of the Alexander–Conway power series of the
braid words on at least one strand, is the value of the extension of that function by zero. -/
theorem closureValueNeZero_alexanderConwaySeries_eq_closureValue
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    Braid.closureValueNeZero (fun m [NeZero m] w =>
        alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) K =
      Braid.closureValue alexanderConwaySeriesOfWord K :=
  Braid.closureValueNeZero_eq_closureValue _

/-- The invariant `A` of knots, as it stands in `MelvinMorton.alexanderConwaySymbol`: on the
closure of the braid of a word it is the Alexander–Conway power series of the braid. -/
theorem closureValueNeZero_alexanderConwaySeries [NeZero n]
    (hw : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K) :
    Braid.closureValueNeZero (fun m [NeZero m] w =>
        alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) K =
      alexanderConwaySeries (Braid.BraidGroup.mk n (FreeGroup.mk w)) := by
  rw [closureValueNeZero_alexanderConwaySeries_eq_closureValue,
    closureValue_alexanderConwaySeries hw]

/-- The weight system `S_A` is the symbol of the invariant of knots given by the extension by
zero of the Alexander–Conway power series of braid words. -/
theorem alexanderConwaySymbol_eq_seriesSymbol_closureValue :
    alexanderConwaySymbol =
      Vassiliev.seriesSymbol (Braid.closureValue alexanderConwaySeriesOfWord) := by
  unfold alexanderConwaySymbol
  congr 1
  funext K
  exact closureValueNeZero_alexanderConwaySeries_eq_closureValue K

/-- **The Melvin–Morton conjecture for the two invariants of knots**: `MM(K) · A(K) = 1` for
every knot `K` in `ℝ³`. -/
theorem closureValue_highestOrderPart_mul
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    Braid.closureValue highestOrderPart K *
      Braid.closureValue alexanderConwaySeriesOfWord K = 1 := by
  obtain ⟨n, w, hw⟩ := Braid.exists_isClosure_mk K
  have : NeZero n := hw.neZero
  rw [closureValue_highestOrderPart hw, closureValue_alexanderConwaySeries hw,
    highestOrderPart_mul_alexanderConwaySeries hw]

end MelvinMorton
