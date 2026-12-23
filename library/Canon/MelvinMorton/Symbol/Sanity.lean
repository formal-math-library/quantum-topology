import Canon.MelvinMorton.Symbol
import Canon.MelvinMorton.HighestOrderPart.Sanity
import Canon.MelvinMorton.AlexanderConway.Sanity
import Canon.Braid.Closure.Sanity
import Canon.Vassiliev.Symbol.Sanity
import Canon.Lemmas.MelvinMorton.MarkovInvariance
import Canon.Lemmas.MelvinMorton.AlexanderConway
import Canon.Lemmas.Jacobi.ChordSpan
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.Jacobi.OfChordDiagram
import Canon.Lemmas.MelvinMorton.SymbolCore
import Canon.Lemmas.MelvinMorton.SymbolValues
import Canon.Lemmas.Jacobi.ConwayMul

/-!
# Tests for the weight systems of the Melvin–Morton conjecture

* The value of a function of braid words on a link: it is the common value on the words with
  that closure, it is the value at any one word for a function that does not change under the
  Markov moves, it is the same on isotopic links, and it is the default `0` for the number of
  strands, which takes the values `1` and `2` on two words whose closure is the unknot. For a
  function of the braid words on at least one strand the value has the same properties, and the
  two readings agree on a link with at least one component.
* The two power series invariants of knots: `MM` and `A` on the closure of a word, on the unknot
  and on the trefoil; both are even, begin with `1`, and `MM(K) · A(K) = 1` for every knot `K`.
* The symbol of a power series invariant: a linear functional with the values of the symbol on
  chord diagrams is unique, the symbol of a constant series is its constant term on the empty
  diagram, and the series whose constant term is the coefficient of `h²` of `A` has no symbol.
* The weight systems `S_MM` and `S_A`: each is the only linear functional that can have the
  values of the symbol on chord diagrams; such a functional is `1` on the diagram without chords
  and vanishes on the chord diagrams with an odd number of chords.
* Both weight systems have the values of the symbols, so the default of the definition is not
  reached: `S_A` is the state sum of the Alexander–Conway weight system, `1` on a chord diagram
  if doubling all the chords leaves one curve and `0` otherwise, for instance `1` on the two
  crossed chords and `0` on the two parallel chords; `S_A` is multiplicative for the connected
  sum of closed diagrams; `S_MM + S_A = 0` on connected diagrams, which is the Melvin–Morton
  conjecture for the weight systems; and on the wheel with two spokes `S_A` is `-2` and `S_MM` is
  `2`, so the two weight systems are different.
-/

namespace MelvinMorton.SymbolSanity

open scoped Manifold

open PowerSeries

/-! ### The value of a function of braid words on a link -/

section ClosureValue

variable {α : Type*} [Zero α] {f : (n : ℕ) → List (Fin (n - 1) × Bool) → α} {m : ℕ}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- Value. If `L` is the closure of the braid of a word and every word with closure `L` gives
the value `x`, then the value on `L` is `x`. -/
theorem closureValue_eq {x : α} {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L)
    (h : ∀ (n' : ℕ) (w' : List (Fin (n' - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) L → f n' w' = x) :
    Braid.closureValue f L = x := by
  have hx : ∃ x : α, (∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L) ∧
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L → f n w = x :=
    ⟨x, ⟨n, w, hw⟩, h⟩
  rw [Braid.closureValue, dif_pos hx, ← hx.choose_spec.2 n w hw, h n w hw]

/-- Default. If two braid words with closure `L` give different values, the value on `L` is
zero. -/
theorem closureValue_eq_zero_of_ne {n n' : ℕ} {w : List (Fin (n - 1) × Bool)}
    {w' : List (Fin (n' - 1) × Bool)}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L)
    (hw' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) L) (h : f n w ≠ f n' w') :
    Braid.closureValue f L = 0 := by
  rw [Braid.closureValue, dif_neg]
  rintro ⟨x, -, hx⟩
  exact h ((hx n w hw).trans (hx n' w' hw').symm)

/-- Value. A constant function of braid words has its constant value on every link: every link
is the closure of a braid word (Alexander's theorem). -/
theorem closureValue_const (c : α) :
    Braid.closureValue (fun _ _ => c) L = c := by
  obtain ⟨n, w, hw⟩ := Braid.exists_isClosure_mk L
  exact closureValue_eq hw fun _ _ _ => rfl

/-- The empty word on one strand and the word `σ₀` on two strands both have the unknot as
closure. -/
theorem isClosure_unknot :
    Braid.IsClosure (Braid.BraidGroup.mk 1 (FreeGroup.mk [])) Knot.unknot ∧
      Braid.IsClosure (Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), true)]))
        Knot.unknot := by
  refine ⟨?_, ?_⟩
  · have h : Braid.BraidGroup.mk 1 (FreeGroup.mk []) = 1 := map_one _
    rw [h]
    exact Braid.ClosureSanity.isClosure_one_unknot
  · have h : Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), true)]) =
        (Braid.BraidGroup.σ 0 : Braid.BraidGroup 2) := Braid.BraidGroup.mk_of 0
    rw [h]
    exact Braid.ClosureSanity.isClosure_σ_unknot.1

/-- Default, an instance. The number of strands is not a function of the closure: it is `1` on
the empty word on one strand and `2` on the word `σ₀` on two strands, both with the unknot as
closure. So its value on the unknot is the default `0`. -/
theorem closureValue_strands_unknot :
    Braid.closureValue (fun n _ => (n : ℤ)) Knot.unknot = 0 :=
  closureValue_eq_zero_of_ne (f := fun n _ => (n : ℤ)) isClosure_unknot.1 isClosure_unknot.2
    (by decide)

/-- Property. Isotopic links have the same value: they are closures of the same braid words. -/
theorem closureValue_eq_of_isotopic (h : L.IsotopicB L') :
    Braid.closureValue f L = Braid.closureValue f L' := by
  have key : ∀ {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m},
      L.IsotopicB L' → ∀ x : α,
      ((∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
          Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L) ∧
        ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
          Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L → f n w = x) →
      (∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
          Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L') ∧
        ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
          Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L' → f n w = x := by
    rintro L L' h x ⟨⟨n, w, hw⟩, hall⟩
    exact ⟨⟨n, w, hw.of_isotopic h⟩, fun n' w' hw' => hall n' w' (hw'.of_isotopic h.symm)⟩
  by_cases hx : ∃ x : α, (∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L) ∧
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L → f n w = x
  · obtain ⟨x, ⟨n, w, hw⟩, hx⟩ := hx
    obtain ⟨⟨n', w', hw'⟩, hx'⟩ := key h x ⟨⟨n, w, hw⟩, hx⟩
    rw [closureValue_eq hw hx, closureValue_eq hw' hx']
  · rw [Braid.closureValue, dif_neg hx, Braid.closureValue, dif_neg]
    rintro ⟨x, hx'⟩
    exact hx ⟨x, key h.symm x hx'⟩

/-- Value (Markov's theorem). Let `f` take the same value on any two braid words with Markov
equivalent braids. On a link with at least one component, the closure of the braid of the word
`w`, the value of `f` is `f n w`. -/
theorem closureValue_eq_of_markovEquiv
    (hf : ∀ (n n' : ℕ) (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool)),
      Braid.MarkovEquiv ⟨n, Braid.BraidGroup.mk n (FreeGroup.mk w)⟩
        ⟨n', Braid.BraidGroup.mk n' (FreeGroup.mk w')⟩ → f n w = f n' w')
    (hm : 1 ≤ m) {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L) :
    Braid.closureValue f L = f n w :=
  closureValue_eq hw fun n' w' hw' => hf n' n w' w (Braid.markovEquiv_of_isClosure hm hw' hw)

variable {g : (n : ℕ) → [NeZero n] → List (Fin (n - 1) × Bool) → α}

/-- The two readings agree. For a function `f` of the braid words on any number of strands, the
value on a link with at least one component of its restriction to the words on at least one
strand is the value of `f`. -/
theorem closureValueNeZero_eq_closureValue [NeZero m] :
    Braid.closureValueNeZero (fun n [NeZero n] w => f n w) L = Braid.closureValue f L :=
  rfl

/-- Value. If `L`, a link with at least one component, is the closure of the braid of a word and
every word with closure `L` gives the value `x`, then the value on `L` is `x`. -/
theorem closureValueNeZero_eq [NeZero m] {x : α} {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L)
    (h : ∀ (n' : ℕ) [NeZero n'] (w' : List (Fin (n' - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) L → g n' w' = x) :
    Braid.closureValueNeZero g L = x := by
  have hx : ∃ x : α, (∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L) ∧
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool))
        (hw : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L),
        haveI := hw.neZero
        g n w = x :=
    ⟨x, ⟨n, w, hw⟩, fun n' w' hw' => @h n' hw'.neZero w' hw'⟩
  rw [Braid.closureValueNeZero, dif_pos hx, ← hx.choose_spec.2 n w hw]
  exact @h n hw.neZero w hw

/-- Default. If two braid words on at least one strand with closure `L` give different values,
the value on `L` is zero. -/
theorem closureValueNeZero_eq_zero_of_ne [NeZero m] {n n' : ℕ} [NeZero n] [NeZero n']
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L)
    (hw' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) L) (h : g n w ≠ g n' w') :
    Braid.closureValueNeZero g L = 0 := by
  rw [Braid.closureValueNeZero, dif_neg]
  rintro ⟨x, -, hx⟩
  exact h ((hx n w hw).trans (hx n' w' hw').symm)

/-- Default, an instance. The number of strands of the words on at least one strand has the
default value `0` on the unknot, the closure of a word on one strand and of a word on two. -/
theorem closureValueNeZero_strands_unknot :
    Braid.closureValueNeZero (fun n [NeZero n] _ => (n : ℤ)) Knot.unknot = 0 :=
  closureValueNeZero_eq_zero_of_ne (g := fun n [NeZero n] _ => (n : ℤ)) isClosure_unknot.1
    isClosure_unknot.2 (by decide)

end ClosureValue

/-! ### The two power series invariants of knots -/

section Invariants

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {n : ℕ}
  {w : List (Fin (n - 1) × Bool)}

/-- Value. The invariant `MM` on the closure of the braid of a word is the highest order part of
the coloured Jones polynomial of the word. -/
theorem closureValue_highestOrderPart
    (hw : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K) :
    Braid.closureValue highestOrderPart K = highestOrderPart n w :=
  closureValue_eq hw fun _ _ hw' => highestOrderPart_eq_of_isClosure hw' hw

/-- The word on no strand does not count. The value on a link with at least one component, a
knot for instance, of a function of braid words does not depend on its value on the word on no
strand, whose braid closes to the empty link: two functions that agree on the words on at least
one strand have the same value on such a link. -/
theorem closureValue_congr_of_neZero {α : Type*} [Zero α]
    {f g : (n : ℕ) → List (Fin (n - 1) × Bool) → α} {m : ℕ} (hm : 1 ≤ m)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (h : ∀ (n : ℕ) [NeZero n] (w : List (Fin (n - 1) × Bool)), f n w = g n w) :
    Braid.closureValue f L = Braid.closureValue g L := by
  have key : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L → f n w = g n w := by
    intro n w hw
    have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp (hw.one_le_of_one_le hm)⟩
    exact h n w
  by_cases hx : ∃ x : α, (∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L) ∧
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L → f n w = x
  · obtain ⟨x, ⟨n, w, hw⟩, hx⟩ := hx
    rw [closureValue_eq hw hx,
      closureValue_eq hw fun n' w' hw' => (key n' w' hw').symm.trans (hx n' w' hw')]
  · rw [Braid.closureValue, dif_neg hx, Braid.closureValue, dif_neg]
    rintro ⟨x, hex, hx'⟩
    exact hx ⟨x, hex, fun n w hw => (key n w hw).trans (hx' n w hw)⟩

/-- Value. The invariant `A` on the closure of the braid of a word is the Alexander–Conway power
series of the braid. -/
theorem closureValueNeZero_alexanderConwaySeries [NeZero n]
    (hw : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K) :
    Braid.closureValueNeZero (fun m [NeZero m] w =>
        alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) K =
      alexanderConwaySeries (Braid.BraidGroup.mk n (FreeGroup.mk w)) :=
  closureValueNeZero_eq hw fun _ _ _ hw' => alexanderConwaySeries_eq_of_isClosure_mk hw' hw

/-- Value. On the unknot `MM` is `(e^{h/2} - e^{-h/2}) / h = 1 + h²/24 + …`. -/
theorem closureValue_highestOrderPart_unknot :
    X * Braid.closureValue highestOrderPart Knot.unknot =
        rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-1 / 2 : ℚ) (exp ℚ) ∧
      coeff 0 (Braid.closureValue highestOrderPart Knot.unknot) = 1 ∧
      coeff 1 (Braid.closureValue highestOrderPart Knot.unknot) = 0 ∧
      coeff 2 (Braid.closureValue highestOrderPart Knot.unknot) = 1 / 24 := by
  rw [closureValue_highestOrderPart isClosure_unknot.1]
  exact ⟨highestOrderPart.unknot_word, highestOrderPart.unknot_word_coeff⟩

/-- Value. On the unknot `A` is `h / (e^{h/2} - e^{-h/2}) = 1 - h²/24 + …`. -/
theorem closureValueNeZero_alexanderConwaySeries_unknot :
    Braid.closureValueNeZero (fun m [NeZero m] w =>
        alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) Knot.unknot =
        hDivExpHalfSub ∧
      coeff 2 (Braid.closureValueNeZero (fun m [NeZero m] w =>
        alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) Knot.unknot) =
        -1 / 24 := by
  have h : Braid.BraidGroup.mk 1 (FreeGroup.mk []) = 1 := map_one _
  rw [closureValueNeZero_alexanderConwaySeries isClosure_unknot.1, h]
  exact ⟨alexanderConwaySeries_unknot, coeff_alexanderConwaySeries_unknot.2.2.1⟩

/-- The word `σ₀³` on two strands has the right trefoil as closure. -/
theorem isClosure_rightTrefoil :
    Braid.IsClosure
      (Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)]))
      Knot.rightTrefoil := by
  have h1 : Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)])
      = (Braid.BraidGroup.σ 0 : Braid.BraidGroup 2) ^ 3 := by
    have h2 : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)] :
        FreeGroup (Fin (2 - 1))) = FreeGroup.of 0 ^ 3 := rfl
    rw [h2, map_pow, Braid.BraidGroup.mk_of]
  rw [h1]
  exact Braid.ClosureSanity.isClosure_cube_rightTrefoil

/-- Value. On the right trefoil `A = 1 + (23/24) h² + …` and `MM = 1 - (23/24) h² + …`. -/
theorem coeff_two_rightTrefoil :
    coeff 2 (Braid.closureValueNeZero (fun m [NeZero m] w =>
        alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) Knot.rightTrefoil) =
        23 / 24 ∧
      coeff 2 (Braid.closureValue highestOrderPart Knot.rightTrefoil) = -23 / 24 := by
  have h1 : Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)])
      = (Braid.BraidGroup.σ 0 : Braid.BraidGroup 2) ^ 3 := by
    have h2 : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)] :
        FreeGroup (Fin (2 - 1))) = FreeGroup.of 0 ^ 3 := rfl
    rw [h2, map_pow, Braid.BraidGroup.mk_of]
  rw [closureValueNeZero_alexanderConwaySeries isClosure_rightTrefoil,
    closureValue_highestOrderPart isClosure_rightTrefoil, h1]
  exact ⟨coeff_alexanderConwaySeries_trefoil.2.2, highestOrderPart.trefoil_coeff.2.2⟩

/-- Property (the Melvin–Morton conjecture): `MM(K) · A(K) = 1` for every knot `K`. -/
theorem closureValue_highestOrderPart_mul
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    Braid.closureValue highestOrderPart K *
      Braid.closureValueNeZero (fun m [NeZero m] w =>
        alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) K = 1 := by
  obtain ⟨n, w, hw⟩ := Braid.exists_isClosure_mk K
  have : NeZero n := hw.neZero
  rw [closureValue_highestOrderPart hw, closureValueNeZero_alexanderConwaySeries hw,
    highestOrderPart_mul_alexanderConwaySeries hw]

/-- Property. For every knot `K` the series `A(K)` is even and begins with `1`. -/
theorem closureValueNeZero_alexanderConwaySeries_even
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    rescale (-1 : ℚ) (Braid.closureValueNeZero (fun m [NeZero m] w =>
        alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) K) =
        Braid.closureValueNeZero (fun m [NeZero m] w =>
          alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) K ∧
      coeff 0 (Braid.closureValueNeZero (fun m [NeZero m] w =>
        alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) K) = 1 := by
  obtain ⟨n, w, hw⟩ := Braid.exists_isClosure_mk K
  have : NeZero n := hw.neZero
  rw [closureValueNeZero_alexanderConwaySeries hw]
  refine ⟨rescale_neg_one_alexanderConwaySeries_of_isClosure w K hw, ?_⟩
  obtain ⟨hn, hcyc⟩ := ColoredJones.isCycleOn_of_isClosure w K hw
  rw [coeff_zero_eq_constantCoeff_apply]
  refine constantCoeff_alexanderConwaySeries_of_isCycleOn _ ?_
  have h1 := hcyc.inv
  rwa [Braid.strandPerm_eq_toPerm_inv, inv_inv] at h1

/-- Property. For every knot `K` the series `MM(K)` is even and begins with `1`. -/
theorem closureValue_highestOrderPart_even
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    rescale (-1 : ℚ) (Braid.closureValue highestOrderPart K) =
        Braid.closureValue highestOrderPart K ∧
      coeff 0 (Braid.closureValue highestOrderPart K) = 1 := by
  obtain ⟨n, w, hw⟩ := Braid.exists_isClosure_mk K
  have h1 := closureValue_highestOrderPart_mul K
  have h2 := (closureValueNeZero_alexanderConwaySeries_even K).2
  rw [closureValue_highestOrderPart hw] at h1 ⊢
  refine ⟨highestOrderPart.rescale_neg_one_of_isClosure w K hw, ?_⟩
  have h3 := congrArg (coeff 0) h1
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
    ← coeff_zero_eq_constantCoeff_apply, h2, mul_one] at h3
  rw [h3]
  simp

end Invariants

/-! ### The symbol of a power series invariant -/

section SeriesSymbol

variable {R : Type*} [CommRing R]
  {f : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries R}
  {S S' : Jacobi.ClosedSpace R →ₗ[R] R}

/-- Property. At most one linear functional has the values of the symbol of `f` on chord
diagrams: the symbol of a knot invariant has one value at each chord diagram, and chord diagrams
span the space of closed diagrams. -/
theorem isSeriesSymbol_unique (h : Vassiliev.IsSeriesSymbol R f S)
    (h' : Vassiliev.IsSeriesSymbol R f S') : S = S' :=
  Jacobi.ClosedSpace.hom_ext_ofChordDiagram fun D =>
    Vassiliev.Sanity.isSymbolAt_unique (h D) (h' D)

/-- Value. If a linear functional has the values of the symbol of `f` on chord diagrams, it is
the symbol of `f`. -/
theorem seriesSymbol_eq (h : Vassiliev.IsSeriesSymbol R f S) : Vassiliev.seriesSymbol f = S := by
  have hex : ∃! S : Jacobi.ClosedSpace R →ₗ[R] R, Vassiliev.IsSeriesSymbol R f S :=
    ⟨S, h, fun _ h' => isSeriesSymbol_unique h' h⟩
  rw [Vassiliev.seriesSymbol, dif_pos hex]
  exact isSeriesSymbol_unique hex.choose_spec.1 h

/-- Default. If no linear functional has the values of the symbol of `f` on chord diagrams, the
symbol of `f` is zero. -/
theorem seriesSymbol_eq_zero (h : ∀ S, ¬ Vassiliev.IsSeriesSymbol R f S) :
    Vassiliev.seriesSymbol f = 0 := by
  rw [Vassiliev.seriesSymbol, dif_neg]
  rintro ⟨S, hS, -⟩
  exact h S hS

/-- Property. The symbol of `f` has the values of the symbol on chord diagrams exactly when some
linear functional has them. -/
theorem isSeriesSymbol_seriesSymbol_iff :
    Vassiliev.IsSeriesSymbol R f (Vassiliev.seriesSymbol f) ↔
      ∃ S, Vassiliev.IsSeriesSymbol R f S :=
  ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => (seriesSymbol_eq h).symm ▸ h⟩

/-- Value. The closed diagram of a chord diagram has no trivalent vertex, and it has no leg
exactly when the chord diagram has no chord. -/
theorem vertexFree_ofChordDiagram (D : ChordDiagram.OnCircles 1) :
    Jacobi.TangleSpace.vertexFree R (fun _ : Unit => Jacobi.SiteKind.circle) 0
      (Jacobi.TangleSpace.of R _ (Jacobi.ofChordDiagram D)) = if D.order = 0 then 1 else 0 := by
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  have h2 := Jacobi.count_eq_two_of_isCode hw
  have hlen : (w 0).length = 0 ↔ (w 0).length / 2 = 0 := by
    constructor
    · intro h
      rw [h]
    · intro h
      by_contra h0
      obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos
        (Nat.pos_of_ne_zero h0))
      have h3 := h2 a (by rw [hl]; exact List.mem_cons_self)
      have h4 := List.count_le_length (a := a) (l := w 0)
      omega
  rw [Jacobi.ofChordDiagram_eq_of_chordTangle, Jacobi.TangleSpace.vertexFree_of,
    ChordDiagram.OnCircles.order_mk, Fin.sum_univ_one]
  have h5 : Fintype.card (Jacobi.chordTangle (w 0) h2).V = 0 := Fintype.card_fin 0
  have h6 : Fintype.card (Jacobi.chordTangle (w 0) h2).L = (w 0).length := Fintype.card_fin _
  simp only [h5, h6, true_and, hlen]

/-- Example. The symbol of a constant power series invariant: its value on a chord diagram is
the constant term of the series if the diagram has no chord, and zero otherwise. -/
theorem isSeriesSymbol_const (c : PowerSeries R) :
    Vassiliev.IsSeriesSymbol R (fun _ => c)
      (constantCoeff c •
        Jacobi.TangleSpace.vertexFree R (fun _ : Unit => Jacobi.SiteKind.circle) 0) := by
  intro D
  rw [LinearMap.smul_apply, vertexFree_ofChordDiagram]
  by_cases hD : D.order = 0
  · rw [if_pos hD, smul_eq_mul, mul_one, hD]
    refine ⟨⟨fun _ _ _ => rfl, fun k _ _ hk _ => ?_⟩, fun k K T hK _ => ?_⟩
    · have : Nonempty (Fin k) := ⟨⟨0, lt_of_le_of_lt (Nat.zero_le _) hk⟩⟩
      exact Vassiliev.Cube.sum_const_eq_zero _
    have hk : k = 0 := by
      rw [← Vassiliev.Sanity.order_chordDiagram K, hK]
      exact hD
    subst hk
    simp
  · rw [if_neg hD, smul_zero]
    exact Vassiliev.Sanity.isSymbolAt_const_zero _ (Nat.pos_of_ne_zero hD)

/-- Example. The constant series `1` has a symbol: the functional that is `1` on the closed
diagrams without trivalent vertices and without legs and `0` on all other diagrams. -/
theorem isSeriesSymbol_one :
    Vassiliev.IsSeriesSymbol ℚ (fun _ => (1 : PowerSeries ℚ))
      (Jacobi.TangleSpace.vertexFree ℚ (fun _ : Unit => Jacobi.SiteKind.circle) 0) := by
  have h := isSeriesSymbol_const (1 : PowerSeries ℚ)
  rwa [map_one, one_smul] at h

/-- Value. The symbol of a constant power series invariant. -/
theorem seriesSymbol_const (c : PowerSeries R) :
    Vassiliev.seriesSymbol
        (fun _ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 => c) =
      constantCoeff c •
        Jacobi.TangleSpace.vertexFree R (fun _ : Unit => Jacobi.SiteKind.circle) 0 :=
  seriesSymbol_eq (isSeriesSymbol_const c)

/-- Property. A linear functional with the values of the symbol of `f` on chord diagrams takes
on the diagram without chords the constant term of `f`, which is the same for all knots. -/
theorem constantCoeff_eq_of_isSeriesSymbol (h : Vassiliev.IsSeriesSymbol R f S)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    coeff 0 (f K) = S (Jacobi.TangleSpace.of R _ (Jacobi.ofChordDiagram
      (ChordDiagram.OnCircles.mk (fun _ : Fin 1 => ([] : List ℕ)) ChordDiagram.isCode_empty))) := by
  have h1 := h (ChordDiagram.OnCircles.mk (fun _ : Fin 1 => ([] : List ℕ))
    ChordDiagram.isCode_empty)
  rw [ChordDiagram.OnCircles.order_mk_empty] at h1
  exact (Vassiliev.Sanity.isSymbolAt_empty_iff _ _ _).1 h1 K

/-- Non-example. The invariant of knots that is the constant series with value the coefficient
of `h²` of `A(K)` has no symbol: its constant term is `-1/24` on the unknot and `23/24` on the
trefoil, whereas an invariant of order zero is constant. Its symbol is the default `0`. -/
theorem seriesSymbol_coeff_two :
    (∀ S, ¬ Vassiliev.IsSeriesSymbol ℚ
      (fun K => C (coeff 2 (Braid.closureValueNeZero (fun m [NeZero m] w =>
        alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) K))) S) ∧
    Vassiliev.seriesSymbol
      (fun K => C (coeff 2 (Braid.closureValueNeZero (fun m [NeZero m] w =>
        alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) K))) = 0 := by
  have key : ∀ S, ¬ Vassiliev.IsSeriesSymbol ℚ
      (fun K => C (coeff 2 (Braid.closureValueNeZero (fun m [NeZero m] w =>
        alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) K))) S := by
    intro S hS
    have h1 := constantCoeff_eq_of_isSeriesSymbol hS Knot.unknot
    have h2 := constantCoeff_eq_of_isSeriesSymbol hS Knot.rightTrefoil
    rw [← h2] at h1
    simp only [coeff_zero_C] at h1
    rw [closureValueNeZero_alexanderConwaySeries_unknot.2, coeff_two_rightTrefoil.1] at h1
    norm_num at h1
  exact ⟨key, seriesSymbol_eq_zero key⟩

end SeriesSymbol

/-! ### The weight systems `S_MM` and `S_A` -/

section WeightSystems

variable {S : Jacobi.ClosedSpace ℚ →ₗ[ℚ] ℚ}

/-- Value. A linear functional with the values of the symbol of `MM` on chord diagrams is
`S_MM`. -/
theorem highestOrderSymbol_eq
    (h : Vassiliev.IsSeriesSymbol ℚ (Braid.closureValue highestOrderPart) S) :
    highestOrderSymbol = S :=
  seriesSymbol_eq h

/-- Value. A linear functional with the values of the symbol of `A` on chord diagrams is
`S_A`. -/
theorem alexanderConwaySymbol_eq
    (h : Vassiliev.IsSeriesSymbol ℚ (Braid.closureValueNeZero fun m [NeZero m] w =>
      alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) S) :
    alexanderConwaySymbol = S :=
  seriesSymbol_eq h

/-- Value. A linear functional with the values of the symbol of `MM` on chord diagrams is `1` on
the diagram without chords, since `MM(K)` begins with `1`. -/
theorem apply_empty_of_isSeriesSymbol_highestOrderPart
    (h : Vassiliev.IsSeriesSymbol ℚ (Braid.closureValue highestOrderPart) S) :
    S (Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram
      (ChordDiagram.OnCircles.mk (fun _ : Fin 1 => ([] : List ℕ)) ChordDiagram.isCode_empty))) =
      1 := by
  rw [← constantCoeff_eq_of_isSeriesSymbol h Knot.unknot]
  exact closureValue_highestOrderPart_unknot.2.1

/-- Value. A linear functional with the values of the symbol of `A` on chord diagrams is `1` on
the diagram without chords, since `A(K)` begins with `1`. -/
theorem apply_empty_of_isSeriesSymbol_alexanderConwaySeries
    (h : Vassiliev.IsSeriesSymbol ℚ (Braid.closureValueNeZero fun m [NeZero m] w =>
      alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) S) :
    S (Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram
      (ChordDiagram.OnCircles.mk (fun _ : Fin 1 => ([] : List ℕ)) ChordDiagram.isCode_empty))) =
      1 := by
  rw [← constantCoeff_eq_of_isSeriesSymbol h Knot.unknot]
  exact (closureValueNeZero_alexanderConwaySeries_even Knot.unknot).2

/-- The coefficient of an odd power of `h` in an even power series is zero. -/
theorem coeff_eq_zero_of_rescale_neg_one {g : PowerSeries ℚ} (hg : rescale (-1 : ℚ) g = g)
    {n : ℕ} (hn : Odd n) : coeff n g = 0 := by
  have h := congrArg (coeff n) hg
  rw [coeff_rescale, hn.neg_one_pow] at h
  linarith

/-- Value. `S_MM` vanishes on every chord diagram with an odd number of chords, since `MM(K)`
is an even series for every knot `K`. -/
theorem highestOrderSymbol_ofChordDiagram_of_odd (D : ChordDiagram.OnCircles 1)
    (hD : Odd D.order) :
    highestOrderSymbol (Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram D)) = 0 := by
  by_cases hex : ∃ S, Vassiliev.IsSeriesSymbol ℚ (Braid.closureValue highestOrderPart) S
  · obtain ⟨S, hS⟩ := hex
    rw [highestOrderSymbol_eq hS]
    have h0 : (fun K => coeff D.order (Braid.closureValue highestOrderPart K)) = fun _ => 0 :=
      funext fun K => coeff_eq_zero_of_rescale_neg_one (closureValue_highestOrderPart_even K).1 hD
    have h1 := hS D
    rw [h0] at h1
    exact Vassiliev.Sanity.isSymbolAt_unique h1
      (Vassiliev.Sanity.isSymbolAt_const_zero 0 hD.pos)
  · rw [highestOrderSymbol, seriesSymbol_eq_zero fun S hS => hex ⟨S, hS⟩, LinearMap.zero_apply]

/-- Value. `S_A` vanishes on every chord diagram with an odd number of chords, since `A(K)` is
an even series for every knot `K`. -/
theorem alexanderConwaySymbol_ofChordDiagram_of_odd (D : ChordDiagram.OnCircles 1)
    (hD : Odd D.order) :
    alexanderConwaySymbol (Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram D)) = 0 := by
  by_cases hex :
      ∃ S, Vassiliev.IsSeriesSymbol ℚ (Braid.closureValueNeZero fun m [NeZero m] w =>
        alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) S
  · obtain ⟨S, hS⟩ := hex
    rw [alexanderConwaySymbol_eq hS]
    have h0 : (fun K => coeff D.order (Braid.closureValueNeZero (fun m [NeZero m] w =>
        alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) K)) = fun _ => 0 :=
      funext fun K =>
        coeff_eq_zero_of_rescale_neg_one (closureValueNeZero_alexanderConwaySeries_even K).1 hD
    have h1 := hS D
    rw [h0] at h1
    exact Vassiliev.Sanity.isSymbolAt_unique h1
      (Vassiliev.Sanity.isSymbolAt_const_zero 0 hD.pos)
  · rw [alexanderConwaySymbol, seriesSymbol_eq_zero fun S hS => hex ⟨S, hS⟩,
      LinearMap.zero_apply]

/-- Property. `S_MM` is not zero exactly when it has the values of the symbol of `MM` on chord
diagrams; then it is `1` on the diagram without chords. -/
theorem highestOrderSymbol_ne_zero_iff :
    highestOrderSymbol ≠ 0 ↔
      Vassiliev.IsSeriesSymbol ℚ (Braid.closureValue highestOrderPart) highestOrderSymbol := by
  constructor
  · intro h
    by_contra hS
    refine h (seriesSymbol_eq_zero fun S hS' => hS ?_)
    rw [highestOrderSymbol_eq hS']
    exact hS'
  · intro h h0
    have h1 := apply_empty_of_isSeriesSymbol_highestOrderPart h
    rw [h0, LinearMap.zero_apply] at h1
    exact zero_ne_one h1

/-- Property. `S_A` is not zero exactly when it has the values of the symbol of `A` on chord
diagrams; then it is `1` on the diagram without chords. -/
theorem alexanderConwaySymbol_ne_zero_iff :
    alexanderConwaySymbol ≠ 0 ↔
      Vassiliev.IsSeriesSymbol ℚ (Braid.closureValueNeZero fun m [NeZero m] w =>
        alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) alexanderConwaySymbol := by
  constructor
  · intro h
    by_contra hS
    refine h (seriesSymbol_eq_zero fun S hS' => hS ?_)
    rw [alexanderConwaySymbol_eq hS']
    exact hS'
  · intro h h0
    have h1 := apply_empty_of_isSeriesSymbol_alexanderConwaySeries h
    rw [h0, LinearMap.zero_apply] at h1
    exact zero_ne_one h1

/-- Example. `S_A` has the values of the symbol of `A` on chord diagrams: the default of the
definition is not reached. -/
theorem isSeriesSymbol_alexanderConwaySymbol :
    Vassiliev.IsSeriesSymbol ℚ (Braid.closureValueNeZero fun m [NeZero m] w =>
      alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) alexanderConwaySymbol := by
  rw [alexanderConwaySymbol_eq_conwayWeight,
    funext closureValueNeZero_alexanderConwaySeries_eq_closureValue]
  exact isSeriesSymbol_conwayWeight

/-- Example. `S_MM` has the values of the symbol of `MM` on chord diagrams: the default of the
definition is not reached. -/
theorem isSeriesSymbol_highestOrderSymbol :
    Vassiliev.IsSeriesSymbol ℚ (Braid.closureValue highestOrderPart) highestOrderSymbol := by
  rw [highestOrderSymbol_eq_convInverse]
  exact isSeriesSymbol_convInverse_conwayWeight

/-- Value. Both weight systems are `1` on the diagram without chords. -/
theorem apply_empty :
    highestOrderSymbol (Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram
        (ChordDiagram.OnCircles.mk (fun _ : Fin 1 => ([] : List ℕ)) ChordDiagram.isCode_empty))) =
        1 ∧
      alexanderConwaySymbol (Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram
        (ChordDiagram.OnCircles.mk (fun _ : Fin 1 => ([] : List ℕ)) ChordDiagram.isCode_empty))) =
        1 :=
  ⟨apply_empty_of_isSeriesSymbol_highestOrderPart isSeriesSymbol_highestOrderSymbol,
    apply_empty_of_isSeriesSymbol_alexanderConwaySeries isSeriesSymbol_alexanderConwaySymbol⟩

/-- Value. On the class of a closed diagram `S_A` is the state sum of the diagram: the sum over
the states of the trivalent vertices with one curve of the products of the signs. -/
theorem alexanderConwaySymbol_of (D : Jacobi.TangleDiagram Unit) :
    alexanderConwaySymbol (Jacobi.TangleSpace.of ℚ _ D) = (D.conwayState : ℚ) := by
  rw [alexanderConwaySymbol_eq_conwayWeight, Jacobi.conwayWeight_of]

/-- Value. On a chord diagram with Gauss word `w`, `S_A` is `1` if doubling all the chords
leaves one curve, and `0` otherwise. -/
theorem alexanderConwaySymbol_ofChordDiagram {w : Fin 1 → List ℕ} (hw : ChordDiagram.IsCode w) :
    alexanderConwaySymbol
        (Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram (ChordDiagram.OnCircles.mk w hw))) =
      if ∀ x y, (Jacobi.smoothingPerm (w 0) (Jacobi.count_eq_two_of_isCode hw)).SameCycle x y
        then 1 else 0 := by
  rw [alexanderConwaySymbol_eq_conwayWeight, Jacobi.conwayWeight_ofChordDiagram]

/-- Value. `S_A` is `1` on the chord diagram with two crossed chords. -/
theorem alexanderConwaySymbol_crossed :
    alexanderConwaySymbol (Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram
      (ChordDiagram.OnCircles.mk ![[0, 1, 0, 1]] (by decide)))) = 1 := by
  rw [alexanderConwaySymbol_ofChordDiagram, if_pos]
  decide

/-- Value. `S_A` is `0` on the chord diagram with two parallel chords. -/
theorem alexanderConwaySymbol_parallel :
    alexanderConwaySymbol (Jacobi.TangleSpace.of ℚ _ (Jacobi.ofChordDiagram
      (ChordDiagram.OnCircles.mk ![[0, 0, 1, 1]] (by decide)))) = 0 := by
  rw [alexanderConwaySymbol_ofChordDiagram, if_neg]
  decide

/-- Property. `S_A` is multiplicative for the connected sum of closed diagrams, as the symbol of
a power series invariant that is multiplicative for the connected sum of knots. -/
theorem alexanderConwaySymbol_mul (x y : Jacobi.ClosedSpace ℚ) :
    alexanderConwaySymbol (x * y) = alexanderConwaySymbol x * alexanderConwaySymbol y := by
  rw [alexanderConwaySymbol_eq_conwayWeight]
  exact Jacobi.conwayWeight_mul ℚ x y

/-- Property. On the class of a connected closed diagram `S_MM + S_A = 0`: the Melvin–Morton
conjecture for the two weight systems on primitive elements. -/
theorem highestOrderSymbol_add_alexanderConwaySymbol_of_connected (D : Jacobi.TangleDiagram Unit)
    (hD : D.graph.Connected) :
    highestOrderSymbol (Jacobi.TangleSpace.of ℚ _ D) +
      alexanderConwaySymbol (Jacobi.TangleSpace.of ℚ _ D) = 0 := by
  rw [highestOrderSymbol_of_connected D hD, alexanderConwaySymbol_eq_conwayWeight, neg_add_cancel]

/-- Value. `S_A` is `-2` on the wheel with two spokes. -/
theorem alexanderConwaySymbol_closedWheel_two :
    alexanderConwaySymbol (Jacobi.closedWheel ℚ 2) = -2 := by
  rw [alexanderConwaySymbol_eq_conwayWeight]
  exact Jacobi.conwayWeight_closedWheel ℚ 1 le_rfl

/-- Value. `S_MM` is `2` on the wheel with two spokes. -/
theorem highestOrderSymbol_closedWheel_two :
    highestOrderSymbol (Jacobi.closedWheel ℚ 2) = 2 := by
  rw [highestOrderSymbol_eq_convInverse]
  exact convInverse_conwayWeight_closedWheel 1 le_rfl

/-- Non-example. The two weight systems are different, and neither is zero. -/
theorem highestOrderSymbol_ne_alexanderConwaySymbol :
    highestOrderSymbol ≠ alexanderConwaySymbol ∧ highestOrderSymbol ≠ 0 ∧
      alexanderConwaySymbol ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := highestOrderSymbol_closedWheel_two
    rw [h, alexanderConwaySymbol_closedWheel_two] at h1
    norm_num at h1
  · have h1 := highestOrderSymbol_closedWheel_two
    rw [h, LinearMap.zero_apply] at h1
    norm_num at h1
  · have h1 := alexanderConwaySymbol_closedWheel_two
    rw [h, LinearMap.zero_apply] at h1
    norm_num at h1

end WeightSystems

end MelvinMorton.SymbolSanity
