/-
Chords of the triangle through cyclically glued sides, in general position.
-/
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Chords in general position

A cyclic sequence of steps `(f j, a j, b j)`, the side `b j` of `f j` being glued to the side
`a (next j)` of `f (next j)`, is given chords: the parameter `σ j` on the side at which step `j`
starts determines its first end and, reversed, the second end of the step before.  The parameters
can be chosen so that all ends differ and no three chords of one triangle have a common point.

## Main definitions

* `Surface.IsStepCycle`: cyclic sequences of steps.
* `Surface.chordStart`, `chordStop`, `chordSpot`: the chords.

## Main statements

* `Surface.IsStepCycle.exists_generalPosition`: parameters in general position.
* `Surface.eq_of_common_points`, `Surface.linearIndependent_of_meet`: two chords with different
  ends meet at one point at most, and transversally.
-/

open Set

noncomputable section

namespace Surface

variable {F E : Type*} {m : ℕ}

/-- The step after `j` in a cyclic sequence of `m` steps. -/
def next (j : Fin m) : Fin m := finRotate m j

/-- The steps `(f j, a j, b j)` form a cycle in which no step turns back: `a j ≠ b j`, and the
side `b j` of `f j` and the side `a (next j)` of `f (next j)` are different and on one edge. -/
structure IsStepCycle (side : F → Fin 3 → E) (f : Fin m → F) (a b : Fin m → Fin 3) : Prop where
  /-- No edge is a side three times. -/
  side_le_two : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 →
    side q.1 q.2 = side r.1 r.2 → p = q ∨ q = r ∨ p = r
  /-- A step joins two different sides. -/
  ne : ∀ j, a j ≠ b j
  /-- Consecutive steps lie on different sides. -/
  next_ne : ∀ j, (f j, b j) ≠ (f (next j), a (next j))
  /-- Consecutive steps lie on one edge. -/
  next_side : ∀ j, side (f j) (b j) = side (f (next j)) (a (next j))

variable {f : Fin m → F} {a b : Fin m → Fin 3}

/-- The first end of the chord `j`. -/
def chordStart (a : Fin m → Fin 3) (σ : Fin m → ℝ) (j : Fin m) : Fin 3 → ℝ :=
  sideAt (a j) (σ j)

/-- The second end of the chord `j`. -/
def chordStop (b : Fin m → Fin 3) (σ : Fin m → ℝ) (j : Fin m) : Fin 3 → ℝ :=
  sideAt (b j) (1 - σ (next j))

/-- The point of the chord from `P` to `Q` at the parameter `θ`. -/
def chordSpot (P Q : Fin 3 → ℝ) (θ : ℝ) : Fin 3 → ℝ := P + θ • (Q - P)

/-- The points of the sides of a triangle with parameters in `(0, 1)`: `P` on the side `k` and
`Q` on the side `l ≠ k`. -/
structure IsChordEnds (k l : Fin 3) (P Q : Fin 3 → ℝ) : Prop where
  /-- The first end is a point of the triangle. -/
  left_mem : P ∈ idealTriangle
  /-- The second end is a point of the triangle. -/
  right_mem : Q ∈ idealTriangle
  /-- The first end lies on the side `k`. -/
  left_side : P (k + 2) = 0
  /-- The second end lies on the side `l`. -/
  right_side : Q (l + 2) = 0
  /-- The sides differ. -/
  ne : k ≠ l

namespace IsChordEnds

variable {k l k' l' : Fin 3} {P Q P' Q' : Fin 3 → ℝ}

/-- The second end lies above the first side. -/
theorem right_pos (h : IsChordEnds k l P Q) : 0 < Q (k + 2) := by
  rcases (idealTriangle_nonneg h.right_mem (k + 2)).eq_or_lt with h0 | h0
  · exact absurd (side_unique h.right_mem h0.symm h.right_side) h.ne
  · exact h0

/-- The first end lies above the second side. -/
theorem left_pos (h : IsChordEnds k l P Q) : 0 < P (l + 2) := by
  rcases (idealTriangle_nonneg h.left_mem (l + 2)).eq_or_lt with h0 | h0
  · exact absurd (side_unique h.left_mem h.left_side h0.symm) h.ne
  · exact h0

/-- The points of the open chord lie in the open triangle. -/
theorem pos (h : IsChordEnds k l P Q) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (i : Fin 3) :
    0 < chordSpot P Q θ i := by
  have hP := idealTriangle_nonneg h.left_mem i
  have hQ := idealTriangle_nonneg h.right_mem i
  have hpos : 0 < P i ∨ 0 < Q i := by
    rcases hP.eq_or_lt with h2 | h2
    · right
      by_cases hi : i = k + 2
      · exact hi ▸ h.right_pos
      · have hik : i = k ∨ i = k + 1 := by fin_cases i <;> fin_cases k <;> simp at hi ⊢
        obtain ⟨hA, hB⟩ := idealTriangle_pos_of_side h.left_mem h.left_side
        rcases hik with rfl | rfl
        · exact absurd h2.symm hA.ne'
        · exact absurd h2.symm hB.ne'
    · exact Or.inl h2
  show 0 < (P + θ • (Q - P)) i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rcases hpos with h2 | h2 <;> nlinarith

/-- A point of the line of a chord which is a point of a side of the triangle is an end of the
chord. -/
theorem eq_or_eq_of_mem_side (h : IsChordEnds k l P Q) {θ : ℝ}
    (hm : chordSpot P Q θ ∈ idealTriangle) {i : Fin 3} (hi : chordSpot P Q θ i = 0) :
    chordSpot P Q θ = P ∨ chordSpot P Q θ = Q := by
  have h0 : 0 ≤ θ := by
    have h1 := idealTriangle_nonneg hm (k + 2)
    simp only [chordSpot, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      h.left_side] at h1
    have := h.right_pos
    nlinarith
  have h2 : θ ≤ 1 := by
    have h1 := idealTriangle_nonneg hm (l + 2)
    simp only [chordSpot, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      h.right_side] at h1
    have := h.left_pos
    nlinarith
  rcases h0.eq_or_lt with h3 | h3
  · exact Or.inl (by simp [chordSpot, ← h3])
  rcases h2.eq_or_lt with h4 | h4
  · exact Or.inr (by simp [chordSpot, h4])
  · exact absurd hi (h.pos h3 h4 i).ne'

/-- **Two chords with different ends cross transversally.** -/
theorem linearIndependent_of_meet (h : IsChordEnds k l P Q) (h' : IsChordEnds k' l' P' Q')
    (hPP : P' ≠ P) (hPQ : P' ≠ Q) {θ θ' : ℝ} (he : chordSpot P Q θ = chordSpot P' Q' θ') :
    LinearIndependent ℝ ![Q - P, Q' - P'] := by
  rw [LinearIndependent.pair_iff]
  intro c c' hc
  by_contra hne
  have hc' : c' ≠ 0 := by
    intro h0
    refine hne ⟨?_, h0⟩
    have h1 := congrFun hc (k + 2)
    simp only [h0, zero_smul, add_zero, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, h.left_side,
      sub_zero, Pi.zero_apply, mul_eq_zero] at h1
    exact h1.resolve_right h.right_pos.ne'
  have hD : Q' - P' = (-c / c') • (Q - P) := by
    funext i
    have h1 := congrFun hc i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 ⊢
    field_simp
    linarith
  have hP' : P' = chordSpot P Q (θ - θ' * (-c / c')) := by
    simp only [chordSpot] at he ⊢
    have h1 : P' = P + θ • (Q - P) - θ' • (Q' - P') := by rw [he]; abel
    rw [h1, hD, smul_smul, sub_smul]
    abel
  rcases h.eq_or_eq_of_mem_side (hP' ▸ h'.left_mem) (i := k' + 2) (hP' ▸ h'.left_side)
    with h1 | h1
  · exact hPP (hP'.trans h1)
  · exact hPQ (hP'.trans h1)

/-- Two chords with different ends have one common point at most. -/
theorem eq_of_common_points (h : IsChordEnds k l P Q) (h' : IsChordEnds k' l' P' Q')
    (hPP : P' ≠ P) (hPQ : P' ≠ Q) {θ θ' η η' : ℝ}
    (he : chordSpot P Q θ = chordSpot P' Q' θ')
    (he' : chordSpot P Q η = chordSpot P' Q' η') : chordSpot P Q θ = chordSpot P Q η := by
  have h1 : (θ - η) • (Q - P) + (η' - θ') • (Q' - P') = 0 := by
    simp only [chordSpot] at he he'
    have h2 : θ • (Q - P) - η • (Q - P) = θ' • (Q' - P') - η' • (Q' - P') := by
      have := congrArg₂ (· - ·) he he'
      simpa using this
    rw [sub_smul, sub_smul, h2]
    abel
  have h2 := LinearIndependent.pair_iff.1 (linearIndependent_of_meet h h' hPP hPQ he) _ _ h1
  rw [sub_eq_zero.1 h2.1]

end IsChordEnds

/-- The parameters allowed for the chords: different numbers between `0` and `1/2`. -/
def IsParams (σ : Fin m → ℝ) : Prop :=
  Function.Injective σ ∧ ∀ j, σ j ∈ Ioo (0 : ℝ) (1 / 2)

/-- The chords `i`, `j` and `k` have a common point. -/
def HaveCommonPoint (a b : Fin m → Fin 3) (σ : Fin m → ℝ) (i j k : Fin m) : Prop :=
  ∃ θ : unitInterval × unitInterval × unitInterval, chordSpot (chordStart a σ i) (chordStop b σ i) θ.1 =
      chordSpot (chordStart a σ j) (chordStop b σ j) θ.2.1 ∧
    chordSpot (chordStart a σ j) (chordStop b σ j) θ.2.1 =
      chordSpot (chordStart a σ k) (chordStop b σ k) θ.2.2

variable {σ : Fin m → ℝ}

/-- The ends of a chord are points of two different sides. -/
theorem isChordEnds (hab : ∀ j, a j ≠ b j) (hσ : IsParams σ) (j : Fin m) :
    IsChordEnds (a j) (b j) (chordStart a σ j) (chordStop b σ j) :=
  have h1 := hσ.2 j
  have h2 := hσ.2 (next j)
  ⟨sideAt_mem _ h1.1 (by linarith [h1.2]),
    sideAt_mem _ (by linarith [h2.2]) (by linarith [h2.1]), sideAt_add_two _ _, sideAt_add_two _ _,
    hab j⟩

/-- Points of two sides with the same coordinates are the same point of the same side. -/
theorem sideAt_inj {k l : Fin 3} {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (h : sideAt k s = sideAt l t) : k = l ∧ s = t := by
  have hk : k = l := side_unique (sideAt_mem k hs0 hs1) (sideAt_add_two k s)
    (by rw [h]; exact sideAt_add_two l t)
  subst hk
  refine ⟨rfl, ?_⟩
  have h1 := congrFun h (k + 1)
  rwa [sideAt_add_one, sideAt_add_one] at h1

/-- The first ends of the chords differ. -/
theorem chordStart_ne (hσ : IsParams σ) {i j : Fin m} (h : i ≠ j) :
    chordStart a σ i ≠ chordStart a σ j := fun he =>
  h (hσ.1 (sideAt_inj (hσ.2 i).1 (by linarith [(hσ.2 i).2]) he).2)

/-- A first end is no second end. -/
theorem chordStart_ne_chordStop (hσ : IsParams σ) (i j : Fin m) :
    chordStart a σ i ≠ chordStop b σ j := fun he => by
  have h1 := (sideAt_inj (hσ.2 i).1 (by linarith [(hσ.2 i).2]) he).2
  linarith [(hσ.2 i).2, (hσ.2 (next j)).2]

/-- The second ends of the chords differ. -/
theorem chordStop_ne (hσ : IsParams σ) {i j : Fin m} (h : i ≠ j) :
    chordStop b σ i ≠ chordStop b σ j := fun he => by
  have h2 := hσ.2 (next i)
  have h1 := (sideAt_inj (by linarith [h2.2]) (by linarith [h2.1]) he).2
  exact h ((finRotate m).injective (hσ.1 (sub_right_inj.1 h1)))

/-- The parameters without a common point of three given chords form an open set. -/
theorem isOpen_not_haveCommonPoint (i j k : Fin m) :
    IsOpen {σ : Fin m → ℝ | ¬ HaveCommonPoint a b σ i j k} := by
  have hc : IsClosed {z : (Fin m → ℝ) × (unitInterval × unitInterval × unitInterval) |
      chordSpot (chordStart a z.1 i) (chordStop b z.1 i) z.2.1 =
        chordSpot (chordStart a z.1 j) (chordStop b z.1 j) z.2.2.1 ∧
      chordSpot (chordStart a z.1 j) (chordStop b z.1 j) z.2.2.1 =
        chordSpot (chordStart a z.1 k) (chordStop b z.1 k) z.2.2.2} := by
    have hs : ∀ (l : Fin 3), Continuous fun t : ℝ => sideAt l t := fun l => continuous_pi fun i => by
      simp only [sideAt]
      split_ifs <;> fun_prop
    have h1 : ∀ l : Fin m, Continuous fun σ : Fin m → ℝ => chordStart a σ l := fun l =>
      (hs _).comp (continuous_apply l)
    have h2 : ∀ l : Fin m, Continuous fun σ : Fin m → ℝ => chordStop b σ l := fun l =>
      (hs _).comp (continuous_const.sub (continuous_apply _))
    have hp : ∀ (l : Fin m) (g : (Fin m → ℝ) × (unitInterval × unitInterval × unitInterval) → unitInterval), Continuous g →
        Continuous fun z => chordSpot (chordStart a z.1 l) (chordStop b z.1 l) (g z) := by
      intro l g hg
      unfold chordSpot
      exact ((h1 l).comp continuous_fst).add ((continuous_subtype_val.comp hg).smul
        (((h2 l).comp continuous_fst).sub ((h1 l).comp continuous_fst)))
    exact (isClosed_eq (hp i _ (by fun_prop)) (hp j _ (by fun_prop))).inter
      (isClosed_eq (hp j _ (by fun_prop)) (hp k _ (by fun_prop)))
  convert (isClosedMap_fst_of_compactSpace _ hc).isOpen_compl using 1
  ext σ
  simp [HaveCommonPoint]

/-- The allowed parameters form an open set. -/
theorem isOpen_isParams : IsOpen {σ : Fin m → ℝ | IsParams σ} := by
  simp only [IsParams, ofPred_and, ofPred_forall]
  refine IsOpen.inter ?_ (isOpen_iInter_of_finite fun j =>
    isOpen_Ioo.preimage (continuous_apply j))
  have : {σ : Fin m → ℝ | Function.Injective σ} = ⋂ p : {p : Fin m × Fin m // p.1 ≠ p.2},
      {σ | σ p.1.1 ≠ σ p.1.2} := by
    ext σ
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h p e => p.2 (h e), fun h i j e => by_contra fun hne => h ⟨(i, j), hne⟩ e⟩
  rw [this]
  exact isOpen_iInter_of_finite fun p => isOpen_ne_fun (continuous_apply _) (continuous_apply _)

/-- If the end `next i` of the chord `i` belongs to no other of the three chords, a small move of
it removes a common point. -/
private theorem exists_not_common {W : Set (Fin m → ℝ)} (hW : IsOpen W)
    (hWp : ∀ τ ∈ W, IsParams τ) (hab : ∀ j, a j ≠ b j) (hσ : σ ∈ W) {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hj : j ≠ next i) (hk : k ≠ next i) :
    ∃ τ ∈ W, ¬ HaveCommonPoint a b τ i j k := by
  by_contra hcon
  push Not at hcon
  obtain ⟨θ, he1, he2⟩ := hcon σ hσ
  -- a nearby value of the parameter
  have hev : ∀ᶠ s in nhds (σ (next i)), Function.update σ (next i) s ∈ W :=
    ((continuous_const.update (next i) continuous_id).continuousAt).preimage_mem_nhds
      (hW.mem_nhds (by simpa using hσ))
  obtain ⟨s, hsW, hs⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {σ (next i)}ᶜ))).exists
  obtain ⟨η, he1', he2'⟩ := hcon _ hsW
  set τ := Function.update σ (next i) s
  have hσ' := hWp σ hσ
  have hτ' := hWp τ hsW
  have hsame : ∀ l, l ≠ next i → τ l = σ l := fun l hl => Function.update_of_ne hl _ _
  have hnj : next j ≠ next i := fun e => hij ((finRotate m).injective e).symm
  have hnk : next k ≠ next i := fun e => hik ((finRotate m).injective e).symm
  have hPj : chordStart a τ j = chordStart a σ j := congrArg (sideAt _) (hsame j hj)
  have hQj : chordStop b τ j = chordStop b σ j := by rw [chordStop, chordStop, hsame _ hnj]
  have hPk : chordStart a τ k = chordStart a σ k := congrArg (sideAt _) (hsame k hk)
  have hQk : chordStop b τ k = chordStop b σ k := by rw [chordStop, chordStop, hsame _ hnk]
  rw [hPj, hQj, hPk, hQk] at he2'
  rw [hPj, hQj] at he1'
  have hJ := isChordEnds hab hσ' j
  -- the common point does not move
  have hX : chordSpot (chordStart a τ i) (chordStop b τ i) η.1 =
      chordSpot (chordStart a σ i) (chordStop b σ i) θ.1 :=
    he1'.trans ((IsChordEnds.eq_of_common_points hJ (isChordEnds hab hσ' k)
      (chordStart_ne hσ' hjk.symm) (chordStart_ne_chordStop hσ' k j) he2' he2).trans he1.symm)
  have hI := isChordEnds hab hσ' i
  have hI' := isChordEnds hab hτ' i
  by_cases hfix : next i = i
  · -- a single chord is closed up
    exact hij (by
      have : m ≤ 1 := by
        by_contra hm
        have h2 : (next i : Fin m) ≠ i := by
          obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
          simp only [next, finRotate_apply, ne_eq, add_eq_left]
          exact fun h0 => absurd (congrArg Fin.val h0) (by simp; omega)
        exact h2 hfix
      exact Fin.ext (by have := i.isLt; have := j.isLt; omega))
  have hPi : chordStart a τ i = chordStart a σ i :=
    congrArg (sideAt _) (hsame i (Ne.symm hfix))
  rw [hPi] at hX hI'
  -- at the height of the first end above the second side
  have h1 := congrFun hX (b i + 2)
  simp only [chordSpot, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hI'.right_side,
    hI.right_side] at h1
  have hθ : (η.1 : ℝ) = θ.1 := by
    have := hI.left_pos
    nlinarith
  have h0 : (θ.1 : ℝ) ≠ 0 := by
    intro h0
    have hP : chordStart a σ i = chordSpot (chordStart a σ j) (chordStop b σ j) θ.2.1 := by
      rw [← he1, chordSpot, h0, zero_smul, add_zero]
    rcases hJ.eq_or_eq_of_mem_side (hP ▸ hI.left_mem) (i := a i + 2) (hP ▸ hI.left_side)
      with h2 | h2
    · exact chordStart_ne hσ' hij (hP.trans h2)
    · exact chordStart_ne_chordStop hσ' i j (hP.trans h2)
  rw [hθ] at hX
  have h2 : chordStop b τ i = chordStop b σ i := by
    have h3 := congrArg (fun v => (θ.1 : ℝ)⁻¹ • (v - chordStart a σ i)) hX
    simp only [chordSpot, add_sub_cancel_left, inv_smul_smul₀ h0] at h3
    exact sub_left_inj.1 h3
  have h4 := (sideAt_inj (by linarith [(hτ'.2 (next i)).2]) (by linarith [(hτ'.2 (next i)).1])
    h2).2
  exact hs (by simpa [τ] using h4)

/-- Two chords from the side `k` to the side `k + 1`, the first nearer to the vertex `k + 1` at
both ends, are disjoint; likewise from `k` to `k + 2` with the vertex `k`. -/
private theorem chordSpot_ne_of_nested {w z : Fin 3} {P Q P' Q' : Fin 3 → ℝ} (hQ : Q w = 0)
    (hQ' : Q' w = 0) (hP : P z = 0) (hP' : P' z = 0) (h1 : P w < P' w) (h2 : Q z < Q' z)
    (hP0 : 0 ≤ P w) (hQ0 : 0 ≤ Q z) {θ θ' : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hθ' : θ' ∈ Icc (0 : ℝ) 1) : chordSpot P Q θ ≠ chordSpot P' Q' θ' := by
  intro he
  have e1 := congrFun he w
  have e2 := congrFun he z
  simp only [chordSpot, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hQ, hQ', hP,
    hP'] at e1 e2
  rcases hθ'.1.eq_or_lt with h0 | h0
  · subst h0
    nlinarith [mul_nonneg hθ.1 hP0]
  rcases le_or_gt θ θ' with h3 | h3
  · nlinarith [mul_lt_mul_of_pos_left h2 h0, mul_le_mul_of_nonneg_right h3 hQ0]
  · nlinarith [mul_lt_mul_of_pos_left h1 (show (0:ℝ) < 1 - θ' by linarith [hθ.2]),
      mul_le_mul_of_nonneg_right h3.le hP0]

namespace IsStepCycle

variable {side : F → Fin 3 → E} (h : IsStepCycle side f a b)
include h

/-- If the three steps of a cycle of three lie in one face, they all join the same two sides. -/
private theorem constant_of_one_face (hm : m = 3) (hf : ∀ i j, f i = f j) (i j : Fin m) :
    a i = a j ∧ b i = b j := by
  have key : ∀ i, a (next i) = a i := by
    intro i
    -- two pairs of glued sides of one face are the same pair
    have pairs : ∀ i j, (b i = b j ∧ a (next i) = a (next j)) ∨
        (b i = a (next j) ∧ a (next i) = b j) := by
      intro i j
      have hni : b i ≠ a (next i) := fun e => h.next_ne i (by rw [e, hf i (next i)])
      have hnj : b j ≠ a (next j) := fun e => h.next_ne j (by rw [e, hf j (next j)])
      have si := h.next_side i
      have sj := h.next_side j
      rw [hf (next i) i] at si
      rw [hf (next j) i, hf j i] at sj
      have glue : ∀ p q r : Fin 3, side (f i) p = side (f i) q → side (f i) q = side (f i) r →
          p = q ∨ q = r ∨ p = r := by
        intro p q r e1 e2
        simpa using h.side_le_two (f i, p) (f i, q) (f i, r) e1 e2
      have hin : ∀ r, side (f i) r = side (f i) (b i) → r = b i ∨ r = a (next i) := by
        intro r e
        rcases glue r (b i) (a (next i)) e si with e1 | e1 | e1
        · exact Or.inl e1
        · exact absurd e1 hni
        · exact Or.inr e1
      -- three sides cannot make two disjoint pairs
      have hmeet : b j = b i ∨ b j = a (next i) ∨ a (next j) = b i ∨ a (next j) = a (next i) := by
        revert hni hnj
        generalize b i = p
        generalize a (next i) = q
        generalize b j = r
        generalize a (next j) = s
        revert p q r s
        decide
      have hcl : side (f i) (b j) = side (f i) (b i) := by
        rcases hmeet with e | e | e | e
        · rw [e]
        · rw [e, ← si]
        · rw [sj, e]
        · rw [sj, e, ← si]
      rcases hin _ hcl with e1 | e1 <;> rcases hin _ (sj.symm.trans hcl) with e2 | e2
      · exact absurd (e1.trans e2.symm) hnj
      · exact Or.inl ⟨e1.symm, e2.symm⟩
      · exact Or.inr ⟨e2.symm, e1.symm⟩
      · exact absurd (e1.trans e2.symm) hnj
    obtain ⟨j, hj⟩ : ∃ j, next j = i := ⟨(finRotate m).symm i, (finRotate m).apply_symm_apply i⟩
    have hne := h.ne i
    have hni : b i ≠ a (next i) := fun e => h.next_ne i (by rw [e, hf i (next i)])
    rcases pairs j i with ⟨-, e⟩ | ⟨-, e⟩
    · rw [hj] at e
      exact e.symm
    · rw [hj] at e
      exact absurd e hne
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨2, hm⟩
  obtain rfl : n = 2 := by omega
  have hn : ∀ i : Fin 3, next i = i + 1 := fun i => finRotate_apply i
  simp only [hn] at key
  have ha : ∀ i : Fin 3, a i = a 0 := by
    intro i
    fin_cases i
    · rfl
    · exact key 0
    · exact (key 1).trans (key 0)
  refine ⟨(ha i).trans (ha j).symm, ?_⟩
  -- the side glued to `a 0`
  have hb : ∀ l, b l = b 0 := by
    intro l
    have e1 := h.next_side l
    have e2 := h.next_side 0
    rw [hf (next l) 0, ha (next l), hf l 0] at e1
    rw [hf (next (0 : Fin 3)) 0, ha (next (0 : Fin 3))] at e2
    have n1 : b l ≠ a 0 := fun e => h.next_ne l (by rw [hf (next l) l, ha (next l), e])
    have n2 : b 0 ≠ a 0 := fun e => h.next_ne 0 (by rw [hf (next (0 : Fin 3)) 0, ha (next _), e])
    rcases h.side_le_two (f 0, b l) (f 0, a 0) (f 0, b 0) e1 e2.symm with e | e | e
    · exact absurd (congrArg Prod.snd e) n1
    · exact absurd (congrArg Prod.snd e).symm n2
    · exact congrArg Prod.snd e
  exact (hb i).trans (hb j).symm

open Fin.NatCast in
/-- **Chords in general position.**  The parameters can be chosen so that the ends of the chords
differ and no three chords of one face have a common point. -/
theorem exists_generalPosition :
    ∃ σ : Fin m → ℝ, IsParams σ ∧ ∀ i j k, i ≠ j → i ≠ k → j ≠ k → f i = f j → f j = f k →
      ¬ HaveCommonPoint a b σ i j k := by
  classical
  -- increasing parameters
  let σ₀ : Fin m → ℝ := fun j => ((j : ℕ) + 1) / (2 * (m + 1))
  have hσ₀ : IsParams σ₀ := by
    refine ⟨fun i j e => Fin.ext ?_, fun j => ⟨by positivity, ?_⟩⟩
    · have e' := (div_left_inj' (by positivity : (2 * ((m : ℝ) + 1)) ≠ 0)).1 e
      exact_mod_cast add_right_cancel e'
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : ((j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
      linarith
  by_cases hbad : m = 3 ∧ ∀ i j, f i = f j
  · -- a cycle of three steps in one face: the first two chords are disjoint
    obtain ⟨hm, hf⟩ := hbad
    refine ⟨σ₀, hσ₀, fun i j k hij hik hjk _ _ => ?_⟩
    rintro ⟨θ, he1, he2⟩
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨2, hm⟩
    obtain rfl : n = 2 := by omega
    have hc := h.constant_of_one_face hm hf
    have hdis : ∀ t t' : unitInterval, chordSpot (chordStart a σ₀ 0) (chordStop b σ₀ 0) t ≠
        chordSpot (chordStart a σ₀ 1) (chordStop b σ₀ 1) t' := by
      intro t t'
      have e0 : next (0 : Fin 3) = 1 := finRotate_apply 0
      have e1 : next (1 : Fin 3) = 2 := finRotate_apply 1
      have hab := h.ne 0
      simp only [chordStart, chordStop, e0, e1, (hc 1 0).1, (hc 1 0).2]
      generalize a 0 = A at hab ⊢
      generalize b 0 = B at hab ⊢
      obtain rfl | rfl : B = A + 1 ∨ B = A + 2 := by
        revert A B
        decide
      · refine (chordSpot_ne_of_nested (w := A) (z := A + 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t'.2
          t.2).symm
        all_goals fin_cases A <;> simp [sideAt, σ₀] <;> norm_num
      · refine chordSpot_ne_of_nested (w := A + 1) (z := A + 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t.2 t'.2
        all_goals fin_cases A <;> simp [sideAt, σ₀] <;> norm_num
    have hd := hdis
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
        | exact hij rfl
        | exact hik rfl
        | exact hjk rfl
        | exact hd _ _ he1
        | exact hd _ _ he1.symm
        | exact hd _ _ he2
        | exact hd _ _ he2.symm
        | exact hd _ _ (he1.trans he2)
        | exact hd _ _ (he1.trans he2).symm
  -- otherwise the triples are treated one by one
  let T := {p : Fin m × Fin m × Fin m // p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
    f p.1 = f p.2.1 ∧ f p.2.1 = f p.2.2}
  suffices H : ∀ s : Finset T, ∃ W : Set (Fin m → ℝ), IsOpen W ∧ W.Nonempty ∧
      (∀ τ ∈ W, IsParams τ) ∧
      ∀ p ∈ s, ∀ τ ∈ W, ¬ HaveCommonPoint a b τ p.1.1 p.1.2.1 p.1.2.2 by
    obtain ⟨W, -, ⟨τ, hτ⟩, hWp, hW⟩ := H Finset.univ
    exact ⟨τ, hWp τ hτ, fun i j k h1 h2 h3 h4 h5 =>
      hW ⟨(i, j, k), h1, h2, h3, h4, h5⟩ (Finset.mem_univ _) τ hτ⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨_, isOpen_isParams, ⟨σ₀, hσ₀⟩, fun τ hτ => hτ, by simp⟩
  | insert p s hp ih =>
    obtain ⟨W, hW, ⟨σ, hσ⟩, hWp, hWs⟩ := ih
    obtain ⟨⟨i, j, k⟩, hij, hik, hjk, hfij, hfjk⟩ := p
    suffices ∃ τ ∈ W, ¬ HaveCommonPoint a b τ i j k by
      obtain ⟨τ, hτ, hn⟩ := this
      refine ⟨W ∩ {τ | ¬ HaveCommonPoint a b τ i j k}, hW.inter (isOpen_not_haveCommonPoint i j k),
        ⟨τ, hτ, hn⟩, fun x hx => hWp x hx.1, fun q hq x hx => ?_⟩
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact hx.2
      · exact hWs q hq x hx.1
    have perm : ∀ i' j' k', (∀ τ, HaveCommonPoint a b τ i j k → HaveCommonPoint a b τ i' j' k') →
        (∃ τ ∈ W, ¬ HaveCommonPoint a b τ i' j' k') → ∃ τ ∈ W, ¬ HaveCommonPoint a b τ i j k :=
      fun i' j' k' hh ⟨τ, h1, h2⟩ => ⟨τ, h1, fun h3 => h2 (hh τ h3)⟩
    -- one of the three steps is followed by a fourth
    by_cases hi : j ≠ next i ∧ k ≠ next i
    · exact exists_not_common hW hWp h.ne hσ hij hik hjk hi.1 hi.2
    by_cases hj : i ≠ next j ∧ k ≠ next j
    · exact perm j i k (fun τ ⟨θ, e1, e2⟩ => ⟨(θ.2.1, θ.1, θ.2.2), e1.symm, e1.trans e2⟩)
        (exists_not_common hW hWp h.ne hσ hij.symm hjk hik hj.1 hj.2)
    by_cases hk : i ≠ next k ∧ j ≠ next k
    · exact perm k i j (fun τ ⟨θ, e1, e2⟩ => ⟨(θ.2.2, θ.1, θ.2.1), (e1.trans e2).symm, e1⟩)
        (exists_not_common hW hWp h.ne hσ hik.symm hjk.symm hij hk.1 hk.2)
    -- the three steps are all
    exfalso
    apply hbad
    have hcl : ∀ l ∈ ({i, j, k} : Finset (Fin m)), next l ∈ ({i, j, k} : Finset (Fin m)) := by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl ⊢
      rcases hl with rfl | rfl | rfl <;> tauto
    have hall : ∀ l : Fin m, l ∈ ({i, j, k} : Finset (Fin m)) := by
      intro l
      have hit : ∀ n : ℕ, (next^[n]) i ∈ ({i, j, k} : Finset (Fin m)) := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn => rw [Function.iterate_succ_apply']; exact hcl _ ihn
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := i.isLt; omega⟩
      have hnext : ∀ (q : ℕ) (x : Fin (n + 1)), (next^[q]) x = x + (q : Fin (n + 1)) := by
        intro q x
        induction q with
        | zero => simp
        | succ q ihq =>
          rw [Function.iterate_succ_apply', ihq, next, finRotate_apply, Nat.cast_succ,
            add_assoc]
      have h1 := hit (l - i).val
      rwa [hnext, Fin.cast_val_eq_self, add_sub_cancel] at h1
    refine ⟨?_, fun x y => ?_⟩
    · have hu : (Finset.univ : Finset (Fin m)) = {i, j, k} :=
        Finset.ext fun l => ⟨fun _ => hall l, fun _ => Finset.mem_univ l⟩
      have := congrArg Finset.card hu
      rw [Finset.card_univ, Fintype.card_fin] at this
      rw [this, Finset.card_eq_three]
      exact ⟨i, j, k, hij, hik, hjk, rfl⟩
    · have hfx : ∀ l, f l = f i := by
        intro l
        have := hall l
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · rfl
        · exact hfij.symm
        · exact (hfij.trans hfjk).symm
      rw [hfx x, hfx y]

end IsStepCycle

end Surface
