/-
Chords between consecutive arcs of the rim of the disc.
-/
import Canon.Lemmas.SkeinStructure.Guts.ChordCells
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Chords between consecutive arcs

Disjoint arcs on the circle are ordered from any point not inside them.  Two marks on each of
them, the earlier for the chord from the arc before and the later for the chord to the arc after,
give chords between consecutive arcs that do not cross.

## Main results

* `SkeinStructure.Guts.exists_consecutive_marks`.
-/

open Set Metric Topology
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- The mark at one third. -/
def thirdMark : I := ⟨1 / 3, by norm_num⟩

/-- The mark at two thirds. -/
def twoThirdsMark : I := ⟨2 / 3, by norm_num⟩

/-- Disjoint arcs of the circle have marks whose chords between consecutive arcs do not cross. -/
theorem exists_consecutive_marks {ι : Type*} (s : Finset ι) (a : ι → I → ℂ)
    (ha : ∀ e ∈ s, Continuous (a e)) (hnorm : ∀ e ∈ s, ∀ u, ‖a e u‖ = 1)
    (hinj : ∀ e ∈ s, Function.Injective (a e))
    (hd : (s : Set ι).PairwiseDisjoint fun e => range (a e)) :
    ∃ (e : Fin s.card → ι) (out inn : Fin s.card → I), Function.Injective e ∧ (∀ i, e i ∈ s) ∧
      (∀ i, out i ≠ inn i ∧ (out i = thirdMark ∨ out i = twoThirdsMark) ∧
        (inn i = thirdMark ∨ inn i = twoThirdsMark)) ∧
      ∀ i i' j j' : Fin s.card, (i' : ℕ) = i + 1 → (j' : ℕ) = j + 1 → i ≠ j →
        0 < chordMap (a (e i) (out i)) (a (e i') (inn i')) (a (e j) (out j)) *
          chordMap (a (e i) (out i)) (a (e i') (inn i')) (a (e j') (inn j')) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hlr : thirdMark ≠ twoThirdsMark := fun h => by
    norm_num [thirdMark, twoThirdsMark, Subtype.ext_iff] at h
  -- angles from the start of one arc
  set z₀ := a e₀ 0
  have hz₀ : ‖z₀‖ = 1 := hnorm e₀ he₀ 0
  have hz₀' : z₀ ≠ 0 := fun h => by simp [h] at hz₀
  have hoff : ∀ e ∈ s, ∀ u : I, u ≠ 0 → a e u ≠ z₀ := by
    intro e he u hu h
    rcases eq_or_ne e e₀ with rfl | hne
    · exact hu (hinj e he h)
    · exact disjoint_left.1 (hd he he₀ hne) ⟨u, h⟩ ⟨0, rfl⟩
  let θ : ι → I → ℝ := fun e u => Complex.arg (-(a e u / z₀))
  have hrot : ∀ e ∈ s, ∀ u : I,
      (Circle.exp (θ e u + (Complex.arg z₀ + π)) : ℂ) = a e u := by
    intro e he u
    have hn : ‖-(a e u / z₀)‖ = 1 := by rw [norm_neg, norm_div, hnorm e he u, hz₀, div_one]
    rw [Circle.coe_exp, Complex.ofReal_add, Complex.ofReal_add, add_mul, add_mul, Complex.exp_add,
      Complex.exp_add, Complex.exp_pi_mul_I]
    have h1 := Complex.norm_mul_exp_arg_mul_I (-(a e u / z₀))
    have h2 := Complex.norm_mul_exp_arg_mul_I z₀
    rw [hn, Complex.ofReal_one, one_mul] at h1
    rw [hz₀, Complex.ofReal_one, one_mul] at h2
    rw [show θ e u = Complex.arg (-(a e u / z₀)) from rfl, h1, h2]
    field_simp
  have hθi : ∀ e ∈ s, ∀ e' ∈ s, ∀ u u' : I, θ e u = θ e' u' → e = e' ∧ u = u' := by
    intro e he e' he' u u' h
    have hau : a e u = a e' u' := by rw [← hrot e he u, h, hrot e' he' u']
    have hee : e = e' := by
      by_contra hne
      exact disjoint_left.1 (hd he he' hne) ⟨u, rfl⟩ ⟨u', hau.symm⟩
    exact ⟨hee, hinj e he (hee ▸ hau)⟩
  have hθc : ∀ e ∈ s, ContinuousOn (θ e) {0}ᶜ := by
    intro e he u hu
    have hn : ‖-(a e u / z₀)‖ = 1 := by rw [norm_neg, norm_div, hnorm e he u, hz₀, div_one]
    refine ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 ?_)).comp
      (f := fun v => -(a e v / z₀)) ((ha e he).div_const z₀).neg.continuousAt).continuousWithinAt
    by_contra! hs
    have hw : -(a e u / z₀) = -1 := by
      have hre : |(-(a e u / z₀)).re| = 1 := by
        rw [← hn]
        exact (Complex.abs_re_eq_norm.2 hs.2)
      refine Complex.ext ?_ (by simpa using hs.2)
      rw [abs_of_nonpos hs.1] at hre
      simpa using (neg_eq_iff_eq_neg.1 hre)
    refine hoff e he u hu ?_
    rwa [neg_inj, div_eq_one_iff_eq hz₀'] at hw
  have hconn : ∀ e ∈ s, ∀ u v : I, u ≠ 0 → v ≠ 0 → uIcc (θ e u) (θ e v) ⊆ θ e '' {0}ᶜ := by
    intro e he u v hu hv
    have hpre : IsPreconnected ({0}ᶜ : Set I) := by
      rw [show ({0}ᶜ : Set I) = Ioi 0 from Set.ext fun w =>
        ⟨fun h => lt_of_le_of_ne w.2.1 fun e => h (Subtype.ext e.symm), fun h => h.ne'⟩]
      exact isPreconnected_Ioi
    exact (hpre.image _ (hθc e he)).ordConnected.uIcc_subset (mem_image_of_mem _ hu)
      (mem_image_of_mem _ hv)
  -- the arcs in their order
  set S : Finset ℝ := s.image fun e => θ e thirdMark
  have hnz : thirdMark ≠ 0 ∧ twoThirdsMark ≠ 0 := ⟨fun h => by
    simpa [thirdMark] using congrArg Subtype.val h, fun h => by
    simpa [twoThirdsMark] using congrArg Subtype.val h⟩
  have hcard : S.card = s.card :=
    Finset.card_image_of_injOn fun e he e' he' h => (hθi e he e' he' _ _ h).1
  let ord := S.orderIsoOfFin hcard
  have hmem : ∀ i, ∃ e ∈ s, θ e thirdMark = (ord i : ℝ) := fun i => Finset.mem_image.1 (ord i).2
  choose e hes heθ using hmem
  let inn : Fin s.card → I := fun i =>
    if θ (e i) thirdMark < θ (e i) twoThirdsMark then thirdMark else twoThirdsMark
  let out : Fin s.card → I := fun i =>
    if θ (e i) thirdMark < θ (e i) twoThirdsMark then twoThirdsMark else thirdMark
  have hlow : ∀ i, θ (e i) (inn i) < θ (e i) (out i) := by
    intro i
    by_cases h : θ (e i) thirdMark < θ (e i) twoThirdsMark
    · simp only [inn, out, if_pos h]
      exact h
    · simp only [inn, out, if_neg h]
      exact (not_lt.1 h).lt_of_ne fun h' => hlr (hθi _ (hes i) _ (hes i) _ _ h').2.symm
  have hin : ∀ i, inn i ≠ 0 ∧ out i ≠ 0 := fun i => by
    simp only [inn, out]; split_ifs <;> exact ⟨by tauto, by tauto⟩
  have hlt : ∀ i j, i < j → ∀ u v : I, u ≠ 0 → v ≠ 0 → θ (e i) u < θ (e j) v := by
    intro i j hij u v hu hv
    have hne : e i ≠ e j := fun h => hij.ne <| ord.injective <| Subtype.ext <| by
      rw [← heθ i, ← heθ j, h]
    have hord : θ (e i) thirdMark < θ (e j) thirdMark := by
      rw [heθ, heθ]
      exact Subtype.coe_lt_coe.2 (ord.strictMono hij)
    by_contra! hle
    have key : ∀ w w' : I, w ≠ 0 → w' ≠ 0 → ∀ x, x ∈ uIcc (θ (e i) w) (θ (e i) w') →
        ∀ y : I, y ≠ 0 → θ (e j) y ≠ x := by
      intro w w' hw hw' x hx y hy h
      obtain ⟨y', -, hy'⟩ := hconn _ (hes i) w w' hw hw' hx
      exact hne (hθi _ (hes i) _ (hes j) y' y (hy'.trans h.symm)).1
    rcases le_or_gt (θ (e i) u) (θ (e j) thirdMark) with h | h
    · obtain ⟨y', hy', hy''⟩ := hconn _ (hes j) v thirdMark hv hnz.1
        (mem_uIcc.2 (Or.inl ⟨hle, h⟩))
      exact key u u hu hu _ left_mem_uIcc y' hy' hy''
    · exact key u thirdMark hu hnz.1 _ (mem_uIcc.2 (Or.inr ⟨hord.le, h.le⟩)) thirdMark hnz.1 rfl
  refine ⟨e, out, inn, fun i j h => ?_, hes, fun i => ⟨fun h => (hlow i).ne (by rw [h]), ?_⟩, ?_⟩
  · exact ord.injective (Subtype.ext (by rw [← heθ i, ← heθ j, h]))
  · simp only [inn, out]; split_ifs <;> tauto
  intro i i' j j' hi hj hij
  have hp : ∀ {i i' : Fin s.card}, (i' : ℕ) = i + 1 → θ (e i) (out i) < θ (e i') (inn i') :=
    fun {i i'} h => hlt i i' (Fin.lt_def.2 (by omega)) _ _ (hin i).2 (hin i').1
  set A := θ (e i) (out i) + (Complex.arg z₀ + π)
  set B := θ (e i') (inn i') + (Complex.arg z₀ + π)
  have hAB : A < B := by simp only [A, B]; linarith [hp hi]
  have hrange : ∀ k u, -π < θ (e k) u ∧ θ (e k) u ≤ π := fun k u =>
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hB2 : B < A + 2 * π := by
    simp only [A, B]
    linarith [(hrange i (out i)).1, (hrange i' (inn i')).2]
  have hpos : ∀ k w, a (e k) w ≠ a (e i) (out i) → a (e k) w ≠ a (e i') (inn i') →
      (θ (e k) w < θ (e i) (out i) ∨ θ (e i') (inn i') < θ (e k) w) →
      0 < chordMap (a (e i) (out i)) (a (e i') (inn i')) (a (e k) w) := by
    intro k w hne hne' hcase
    have hne0 := chordMap_ne_zero (hnorm _ (hes i) (out i)) (hnorm _ (hes i') (inn i'))
      (fun h => by
        have h' : θ (e i) (out i) = θ (e i') (inn i') := by simp only [θ, h]
        exact absurd h' (hp hi).ne) (hnorm _ (hes k) w) hne hne'
    refine lt_of_le_of_ne (not_lt.1 fun hneg => ?_) hne0.symm
    rw [← hrot _ (hes i), ← hrot _ (hes i')] at hneg
    obtain ⟨c, hc, hcA, hcA'⟩ : ∃ c, (Circle.exp c : ℂ) = a (e k) w ∧ A ≤ c ∧ c < A + 2 * π ∧
        ¬ c < B := by
      rcases hcase with h | h
      · refine ⟨θ (e k) w + (Complex.arg z₀ + π) + 2 * π, ?_, ?_, ?_, ?_⟩
        · rw [Circle.exp_add_two_pi, hrot _ (hes k)]
        all_goals
          simp only [A, B]
          linarith [(hrange i (out i)).2, (hrange k w).1, (hrange i' (inn i')).2]
      · refine ⟨θ (e k) w + (Complex.arg z₀ + π), hrot _ (hes k) w, ?_, ?_, ?_⟩
        all_goals
          simp only [A, B]
          linarith [hp hi, (hrange i (out i)).1, (hrange k w).2]
    rw [← hc] at hneg
    exact hcA'.2 ((chordMap_exp_neg_iff hAB hB2 hcA hcA'.1).1 hneg).2
  have hne : ∀ {k : Fin s.card} {w : I} {l : Fin s.card} {v : I}, θ (e k) w ≠ θ (e l) v →
      a (e k) w ≠ a (e l) v := fun h h' => h (by simp only [θ, h'])
  rcases hij.lt_or_gt with h | h
  · have h1 : θ (e i') (inn i') < θ (e j) (out j) := by
      rcases (Fin.le_def.2 (by have := Fin.lt_def.1 h; omega) : i' ≤ j).lt_or_eq with h' | h'
      · exact hlt _ _ h' _ _ (hin _).1 (hin _).2
      · exact h' ▸ hlow i'
    have h2 := hp hj
    have h3 := hp hi
    exact mul_pos (hpos j _ (hne (by linarith)) (hne (by linarith)) (Or.inr h1))
      (hpos j' _ (hne (by linarith)) (hne (by linarith)) (Or.inr (by linarith)))
  · have h1 : θ (e j') (inn j') < θ (e i) (out i) := by
      rcases (Fin.le_def.2 (by have := Fin.lt_def.1 h; omega) : j' ≤ i).lt_or_eq with h' | h'
      · exact hlt _ _ h' _ _ (hin _).1 (hin _).2
      · exact h' ▸ hlow j'
    have h2 := hp hj
    have h3 := hp hi
    exact mul_pos (hpos j _ (hne (by linarith)) (hne (by linarith)) (Or.inl (by linarith)))
      (hpos j' _ (hne (by linarith)) (hne (by linarith)) (Or.inl h1))

end SkeinStructure.Guts

end
