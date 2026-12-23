/-
Helper lemmas for the infinite image of the quantum representations: the middle curves of the
picture with both pairs of turn-backs across the bridge, off the zone of the finger.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeFingerCores
import Canon.Lemmas.Skein.TripleTwistFinger

/-!
# The middle curves of the picture off the zone of the finger

The link with both pairs of turn-backs across the bridge of the standard handlebody is the
third band with a thin finger round the hole `0`.  The finger lies in a zone which is seen in
two charts: the model chart of the bridge arm and a tube chart round the hole `0`, periodic in
the height.  This file shows that off this zone the middle curves of the picture are the middle
curve of the third band.

## Main statements

* `Surface.StandardModel.exists_far_core_of_core`: a point of a middle curve of the picture
  with both pairs of turn-backs which is not the image of a point of the zone of the finger is
  a point of the middle curve of the third band.
-/

open Set Function QuantumRep.InfiniteImage
open Complex (I exp)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.StripTube Skein.TripleTwist

variable {g : ℕ} {ε : ℝ} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}

/-- A map of `ℝ³` which is periodic in the height with the period `P` is unchanged by a shift of
the height by an integer multiple of `P`. -/
theorem apply_add_single_int_mul {α : Type*} {T : EuclideanSpace ℝ (Fin 3) → α} {P : ℝ}
    (hT : ∀ p, T (p + EuclideanSpace.single 0 P) = T p) (k : ℤ)
    (p : EuclideanSpace ℝ (Fin 3)) : T (p + EuclideanSpace.single 0 (k * P)) = T p := by
  have hadd : ∀ (p : EuclideanSpace ℝ (Fin 3)) (r r' : ℝ),
      p + EuclideanSpace.single 0 (r + r') =
        p + EuclideanSpace.single 0 r + EuclideanSpace.single 0 r' := by
    intro p r r'
    ext j
    fin_cases j <;> simp [add_assoc]
  induction k using Int.induction_on with
  | zero =>
    have e : p + EuclideanSpace.single 0 (((0 : ℤ) : ℝ) * P) = p := by
      ext j
      fin_cases j <;> simp
    rw [e]
  | succ n ih =>
    have e : ((n + 1 : ℤ) : ℝ) * P = (n : ℤ) * P + P := by push_cast; ring
    rw [e, hadd, hT]
    exact ih
  | pred n ih =>
    have e : ((-(n : ℤ) : ℤ) : ℝ) * P = ((-(n : ℤ) - 1 : ℤ) : ℝ) * P + P := by
      push_cast
      ring
    rw [e, hadd, hT] at ih
    exact ih

/-- Every real number has a translate by an integer multiple of the period `P > 0` in the
window `[y₀, y₀ + P)`. -/
theorem exists_int_mul_mem_window {P : ℝ} (hP : 0 < P) (y₀ y : ℝ) :
    ∃ k : ℤ, y₀ ≤ y + k * P ∧ y + k * P < y₀ + P := by
  refine ⟨-⌊(y - y₀) / P⌋, ?_, ?_⟩
  · have h := Int.floor_le ((y - y₀) / P)
    rw [le_div_iff₀ hP] at h
    push_cast
    linarith
  · have h := Int.lt_floor_add_one ((y - y₀) / P)
    rw [div_lt_iff₀ hP] at h
    push_cast
    linarith

/-- **The cores of the picture off the zone of the finger are cores of the band `far`.**  In
the setting of the full twist of three strands across the bridge, with a tube chart `T` round
the hole `0`, a core point `x` of the bands of the picture with both pairs of turn-backs which
is not the image of a point of the zone of the finger — under the model chart of the bridge arm
for the points of height at most `11 a / 12`, under the tube chart for the points with
`p 1 ≤ 0` — is a core point of the third band. -/
theorem exists_far_core_of_core (hg : 2 ≤ g) {s a w δ : ℝ}
    (hs : s = 1 / (20 * (g : ℝ))) (ha : a = 1 / (12 * (g : ℝ)))
    (hws : 32 * w ≤ s) (hwa : 560 * w ≤ 3 * a) (hδ : a < δ) (hδ' : δ ≤ 1 / (10 * g))
    {c : EuclideanSpace ℝ (Fin 3) → U} {c' : U → EuclideanSpace ℝ (Fin 3)} {O : Set U}
    {β : Fin 3 → ℝ × ℝ → U}
    (hS : IsTripleSetting c c' (twistBall (1 / (9 * g)) (4 + ε)) O β s w δ)
    (hc : ∀ p ∈ twistBall (1 / (9 * g)) (4 + ε),
      (c p : EuclideanSpace ℝ (Fin 3)) = bridgeModelChart g p)
    (hcore : ∀ (i : Fin 3) (x : ℝ), ∃ σ : ℝ, (β i (x, 0) : EuclideanSpace ℝ (Fin 3)) =
      sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
        (ringBand (tripleCentre g i)
          (bulge (tripleSide i) (tripleInner g i) (tripleNear g w i))
          (bulge (tripleSide i) (tripleOuter g i) (tripleFar g w i)) (σ, 0),
          tripleLevel g i))))
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hTper : ∀ p, T (p + EuclideanSpace.single 0 (2 / (5 * (g : ℝ)))) = T p)
    (hTbox : ∀ p ∈ bridgeTube g, |p 0| ≤ 1 / (10 * g) → T p = bridgeModelChart g p)
    (hTout : T '' {p | p 1 = -(3 / (20 * (g : ℝ))) ∧ p 2 = 0} =
      range fun σ : ℝ => sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
        (ringBand (tripleCentre g 0) (bulge (tripleSide 0) (tripleInner g 0) (tripleNear g w 0))
          (bulge (tripleSide 0) (tripleOuter g 0) (tripleFar g w 0)) (σ, 0),
          tripleLevel g 0))))
    (hTinn : T '' {p | p 1 = 0 ∧ p 2 = 1 / (5 * (g : ℝ))} =
      range fun σ : ℝ => sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
        (ringBand (tripleCentre g 1) (bulge (tripleSide 1) (tripleInner g 1) (tripleNear g w 1))
          (bulge (tripleSide 1) (tripleOuter g 1) (tripleFar g w 1)) (σ, 0),
          tripleLevel g 1))))
    {n₄ : ℕ} {β₄ : Fin n₄ → ℝ × ℝ → U}
    (hcores : ∀ x : U, (∃ i t, β₄ i (t, 0) = x) ↔
        ((∃ i t, β i (t, 0) = x) ∧ x ∉ c '' (tubeA s a ∪ tubeB s a)) ∨
          x ∈ c '' (aff (-(a / 2)) (midA s) (exp (tilt * I)) ''
            TwoStrand.turnBackCores (5 * s / 2) (2 * w) (3 * a / 8)) ∨
          x ∈ c '' (aff (a / 2) (midB s) (exp (-(tilt : ℂ) * I)) ''
            TwoStrand.turnBackCores (5 * s / 2) (2 * w) (3 * a / 8)))
    {x : U} (h : ∃ i t, β₄ i (t, 0) = x)
    (hx : ∀ p : EuclideanSpace ℝ (Fin 3), -(a / 2) + 16 * w ≤ p 0 →
      p 0 ≤ 8 * s - a / 2 - 16 * w → -(3 * s) ≤ p 1 → p 1 ≤ 3 * s → 0 ≤ p 2 → p 2 ≤ 4 * s →
      (p 0 ≤ 11 * a / 12 → (x : EuclideanSpace ℝ (Fin 3)) ≠ bridgeModelChart g p) ∧
        (p 1 ≤ 0 → (x : EuclideanSpace ℝ (Fin 3)) ≠ T p)) :
    ∃ t, β 2 (t, 0) = x := by
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg0
  have hs0 : 0 < s := hS.s_pos
  have hw0 : 0 < w := hS.w_pos
  -- the constants
  have has : a = 5 * s / 3 := by rw [ha, hs]; field_simp; norm_num
  have e2 : (1 : ℝ) / (10 * g) = 2 * s := by rw [hs]; field_simp; norm_num
  have e8 : (2 : ℝ) / (5 * g) = 8 * s := by rw [hs]; field_simp; norm_num
  have e3 : (3 : ℝ) / (20 * g) = 3 * s := by rw [hs]; field_simp
  have e4 : (1 : ℝ) / (5 * g) = 4 * s := by rw [hs]; field_simp; norm_num
  have e6 : (1 : ℝ) / (6 * g) = 10 * s / 3 := by rw [hs]; field_simp; norm_num
  have e30 : (1 : ℝ) / (30 * g) = 2 * s / 3 := by rw [hs]; field_simp; norm_num
  rw [e8] at hTper
  rw [e2] at hTbox hδ'
  rw [e3] at hTout
  rw [e4] at hTinn
  have ha0 : 0 < a := by rw [has]; positivity
  -- the chart of the setting is the model chart on the cylinder
  have hcyl : ∀ q ∈ cyl (Icc (-δ) δ) (16 * s),
      (c q : EuclideanSpace ℝ (Fin 3)) = bridgeModelChart g q :=
    fun q hq => hc q (hS.subset hq)
  have hAc := tubeA_subset_cyl (δ := δ) hs0.le ha0.le hδ.le
  have hBc := tubeB_subset_cyl (δ := δ) hs0.le ha0.le hδ.le
  have htube : ∀ q : EuclideanSpace ℝ (Fin 3), -(10 * s / 3) < q 1 → q 1 < 2 * s / 3 →
      q ∈ bridgeTube g := by
    intro q h1 h2
    show -(1 / (6 * (g : ℝ))) < q 1 ∧ q 1 < 1 / (30 * (g : ℝ))
    rw [e6, e30]
    exact ⟨h1, h2⟩
  -- on the part of the cylinder inside the tube, the tube chart is the chart of the setting
  have hTc : ∀ q ∈ cyl (Icc (-δ) δ) (16 * s), -(10 * s / 3) < q 1 → q 1 < 2 * s / 3 →
      T q = c q := fun q hq h1 h2 =>
    (hTbox q (htube q h1 h2) (abs_le.2 ⟨by linarith [hq.1.1], hq.1.2.trans hδ'⟩)).trans
      (hcyl q hq).symm
  -- the coordinates of a shifted point
  have f0 : ∀ (p : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
      (p + EuclideanSpace.single (0 : Fin 3) r : EuclideanSpace ℝ (Fin 3)) 0 = p 0 + r :=
    fun p r => by simp
  have f1 : ∀ (p : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
      (p + EuclideanSpace.single (0 : Fin 3) r : EuclideanSpace ℝ (Fin 3)) 1 = p 1 :=
    fun p r => by simp
  have f2 : ∀ (p : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
      (p + EuclideanSpace.single (0 : Fin 3) r : EuclideanSpace ℝ (Fin 3)) 2 = p 2 :=
    fun p r => by simp
  -- a point of the tube chart on the line `out` or `inn` is not `x`
  have hline : ∀ q : EuclideanSpace ℝ (Fin 3), T q = x →
      x ∉ c '' (tubeA s a ∪ tubeB s a) →
      ¬ ((q 1 = -(3 * s) ∧ q 2 = 0) ∨ (q 1 = 0 ∧ q 2 = 4 * s)) := by
    intro q hq hnot hq12
    -- move the height into one period
    obtain ⟨k, hk1, hk2⟩ := exists_int_mul_mem_window (show (0 : ℝ) < 8 * s by positivity)
      (-(7 * a / 8)) (q 0)
    set q₁ : EuclideanSpace ℝ (Fin 3) := q + EuclideanSpace.single 0 (k * (8 * s)) with hq₁
    have hTq₁ : T q₁ = x := (apply_add_single_int_mul hTper k q).trans hq
    have h0 : q₁ 0 = q 0 + k * (8 * s) := f0 _ _
    have h1 : q₁ 1 = q 1 := f1 _ _
    have h2 : q₁ 2 = q 2 := f2 _ _
    rw [← h0] at hk1 hk2
    rw [← h1, ← h2] at hq12
    clear_value q₁
    have hb1 : -(10 * s / 3) < q₁ 1 ∧ q₁ 1 < 2 * s / 3 ∧ -(3 * s) ≤ q₁ 1 ∧ q₁ 1 ≤ 0 ∧
        0 ≤ q₁ 2 ∧ q₁ 2 ≤ 4 * s ∧ ‖cx q₁‖ ≤ 16 * s := by
      rcases hq12 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have e : cx q₁ = outPos s := by
          apply Complex.ext <;> simp [cx, outPos, e1, e2]
        rw [e, norm_outPos hs0.le, e1, e2]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
      · have e : cx q₁ = innPos s := by
          apply Complex.ext <;> simp [cx, innPos, e1, e2]
        rw [e, norm_innPos hs0.le, e1, e2]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hb1
    -- the point is the image under the chart of the setting of a point of the tubes
    have hin : |q₁ 0| ≤ 7 * a / 8 → q₁ ∉ tubeA s a ∪ tubeB s a := by
      intro habs hmem
      obtain ⟨l1, l2⟩ := abs_le.1 habs
      have hqc : q₁ ∈ cyl (Icc (-δ) δ) (16 * s) := ⟨⟨by linarith, by linarith⟩, b7⟩
      exact hnot ⟨q₁, hmem, Subtype.ext ((hTc q₁ hqc b1 b2).symm.trans hTq₁)⟩
    by_cases hzone : -(a / 8) < q₁ 0 ∧ ((q₁ 1 = 0 ∧ q₁ 2 = 4 * s) →
        q₁ 0 < a / 8 ∨ 7 * a / 8 < q₁ 0)
    · -- the point lies in the zone of the finger
      exact (hx q₁ (by linarith) (by linarith) b3 (by linarith) b5 b6).2 b4 hTq₁.symm
    · rcases le_or_gt (q₁ 0) (-(a / 8)) with hle | hgt
      · -- the point lies in the tube of the zone `A`
        refine hin (by rw [abs_le]; constructor <;> linarith) (Or.inl ⟨⟨hk1, hle⟩, ?_⟩)
        rcases hq12 with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · have e : cx q₁ = outPos s := by
            apply Complex.ext <;> simp [cx, outPos, e1, e2]
          rw [e, norm_outPos_sub_midA hs0.le]
          linarith
        · have e : cx q₁ = innPos s := by
            apply Complex.ext <;> simp [cx, innPos, e1, e2]
          rw [e, norm_innPos_sub_midA hs0.le]
          linarith
      · -- the point lies in the tube of the zone `B`
        rw [not_and, Classical.not_imp, not_or, not_lt, not_lt] at hzone
        obtain ⟨⟨e1, e2⟩, l1, l2⟩ := hzone hgt
        refine hin (by rw [abs_le]; constructor <;> linarith) (Or.inr ⟨⟨l1, l2⟩, ?_⟩)
        have e : cx q₁ = innPos s := by
          apply Complex.ext <;> simp [cx, innPos, e1, e2]
        rw [e, norm_innPos_sub_midB hs0.le]
        linarith
  rcases (hcores x).1 h with ⟨⟨i, t, hit⟩, hnot⟩ | ⟨p', ⟨q, hq, rfl⟩, hpe⟩ |
    ⟨p', ⟨q, hq, rfl⟩, hpe⟩
  · -- a core point of the three bands off the two tubes
    obtain ⟨σ, hσ⟩ := hcore i t
    rw [hit] at hσ
    fin_cases i
    · exfalso
      have hmem : (x : EuclideanSpace ℝ (Fin 3)) ∈ T '' {p | p 1 = -(3 * s) ∧ p 2 = 0} := by
        rw [hTout]
        exact ⟨σ, hσ.symm⟩
      obtain ⟨q, hq12, hq⟩ := hmem
      exact hline q hq hnot (Or.inl hq12)
    · exfalso
      have hmem : (x : EuclideanSpace ℝ (Fin 3)) ∈ T '' {p | p 1 = 0 ∧ p 2 = 4 * s} := by
        rw [hTinn]
        exact ⟨σ, hσ.symm⟩
      obtain ⟨q, hq12, hq⟩ := hmem
      exact hline q hq hnot (Or.inr hq12)
    · exact ⟨t, hit⟩
  · -- a point of the centre lines of the turn-backs of the zone `A`
    exfalso
    have hqA : aff (-(a / 2)) (midA s) (exp (tilt * I)) q ∈ tubeA s a :=
      capA_subset_tubeA hw0 hws
        (image_mono (TwoStrand.turnBackCores_subset (by linarith) le_rfl) ⟨q, hq, rfl⟩)
    have hqc := hAc hqA
    have hxq := hcyl _ hqc
    rw [hpe] at hxq
    obtain ⟨hq2, hq8, hqδ, -⟩ := id hq
    have hq1 := abs_le.1 (TwoStrand.abs_le_of_mem_turnBackCores (by linarith) (by linarith) hq)
    rw [aff_midA_eq s a hq2] at hxq hqc
    set p : EuclideanSpace ℝ (Fin 3) :=
      !₂[-(a / 2) + q 0, -(3 * s / 2) + 3 / 5 * q 1, 2 * s + 4 / 5 * q 1] with hp
    have p0 : p 0 = -(a / 2) + q 0 := rfl
    have p1 : p 1 = -(3 * s / 2) + 3 / 5 * q 1 := rfl
    have p2 : p 2 = 2 * s + 4 / 5 * q 1 := rfl
    clear_value p
    rcases lt_or_ge 0 (q 0) with h0 | h0
    · -- the upper half: the point lies in the zone, in the model chart
      rw [abs_of_pos h0] at hq8 hqδ
      exact (hx p (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith)).1 (by linarith) hxq
    · -- the lower half: the point lies in the zone one period higher, in the tube chart
      rw [abs_of_nonpos h0] at hq8 hqδ
      have hT : T (p + EuclideanSpace.single 0 (8 * s)) = x := by
        rw [hTper, hxq, hTc p hqc (by linarith) (by linarith)]
        exact hcyl p hqc
      refine (hx (p + EuclideanSpace.single 0 (8 * s)) ?_ ?_ ?_ ?_ ?_ ?_).2 ?_ hT.symm
      · rw [f0]; linarith
      · rw [f0]; linarith
      · rw [f1]; linarith
      · rw [f1]; linarith
      · rw [f2]; linarith
      · rw [f2]; linarith
      · rw [f1]; linarith
  · -- a point of the centre lines of the turn-backs of the zone `B`
    exfalso
    have hqB : aff (a / 2) (midB s) (exp (-(tilt : ℂ) * I)) q ∈ tubeB s a :=
      capB_subset_tubeB hw0 hws
        (image_mono (TwoStrand.turnBackCores_subset (by linarith) le_rfl) ⟨q, hq, rfl⟩)
    have hxq := hcyl _ (hBc hqB)
    rw [hpe] at hxq
    obtain ⟨hq2, hq8, hqδ, -⟩ := id hq
    have hq1 := abs_le.1 (TwoStrand.abs_le_of_mem_turnBackCores (by linarith) (by linarith) hq)
    obtain ⟨l1, l2⟩ := abs_le.1 hqδ
    rw [aff_midB_eq s a hq2] at hxq
    set p : EuclideanSpace ℝ (Fin 3) :=
      !₂[a / 2 + q 0, 3 * s / 2 + 3 / 5 * q 1, 2 * s - 4 / 5 * q 1] with hp
    have p0 : p 0 = a / 2 + q 0 := rfl
    have p1 : p 1 = 3 * s / 2 + 3 / 5 * q 1 := rfl
    have p2 : p 2 = 2 * s - 4 / 5 * q 1 := rfl
    clear_value p
    exact (hx p (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)).1 (by linarith) hxq

end Surface.StandardModel
