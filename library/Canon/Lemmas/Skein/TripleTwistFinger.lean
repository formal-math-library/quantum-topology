/-
The cores of the picture with both pairs of turn-backs, in unwrapped coordinates.
-/
import Canon.Lemmas.Skein.TripleTwistCores
import Canon.Lemmas.Skein.Fibred.FingerCores

/-!
# The cores of the picture with both pairs of turn-backs are the cores of the finger

The bands of the picture with the turn-backs both of `out`, `inn` and of `far`, `inn`
(`Skein.TripleTwist.IsTripleSetting.exists_bands_picAB`) have, inside the cylinder, the cores
of the finger `Skein.Fibred.fingerCores` in the unwrapped coordinates: the three centre lines
off the two zones and the centre lines of the two pairs of turn-backs, the part below the gap
of the zone `A` being seen one period higher
(`Skein.TripleTwist.IsTripleSetting.cores_picAB_mem_fingerCores`).
-/

open Set Function
open Complex (I exp)
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TripleTwist

open StripTube

/-- The map of the turn-backs of the zone `A` in coordinates, on the plane of the turn-backs. -/
theorem aff_midA_eq (s a : ℝ) {q : EuclideanSpace ℝ (Fin 3)} (hq : q 2 = 0) :
    aff (-(a / 2)) (midA s) (exp (tilt * I)) q =
      !₂[-(a / 2) + q 0, -(3 * s / 2) + 3 / 5 * q 1, 2 * s + 4 / 5 * q 1] := by
  rw [ext_iff]
  refine ⟨rfl, ?_⟩
  rw [cx_aff, exp_tilt]
  apply Complex.ext
  · simp [cx, midA, hq]
    ring
  · simp [cx, midA, hq]
    ring

/-- The map of the turn-backs of the zone `B` in coordinates, on the plane of the turn-backs. -/
theorem aff_midB_eq (s a : ℝ) {q : EuclideanSpace ℝ (Fin 3)} (hq : q 2 = 0) :
    aff (a / 2) (midB s) (exp (-(tilt : ℂ) * I)) q =
      !₂[a / 2 + q 0, 3 * s / 2 + 3 / 5 * q 1, 2 * s - 4 / 5 * q 1] := by
  rw [ext_iff]
  refine ⟨rfl, ?_⟩
  rw [cx_aff, exp_neg_tilt]
  apply Complex.ext
  · simp [cx, midB, hq]
  · simp [cx, midB, hq]
    ring

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {c : EuclideanSpace ℝ (Fin 3) → U} {c' : U → EuclideanSpace ℝ (Fin 3)}
  {Z : Set (EuclideanSpace ℝ (Fin 3))} {O : Set U} {n : ℕ} {b : Fin n → ℝ × ℝ → U}
  {s w δ a : ℝ}

/-- **The cores of `picAB` in the cylinder are the cores of the finger.**  Let `β₄` be bands
whose core points are the core points of the bands `b` of the setting off the tubes of the zones
`A` and `B`, together with the images of the centre lines of the turn-backs.  Then a point `p`
of the cylinder whose image is a core point of `β₄` lies on the unwrapped cores of the finger
if it is above the gap of the zone `A`, and its translate by the period `P` does if it is below
the gap. -/
theorem IsTripleSetting.cores_picAB_mem_fingerCores (hS : IsTripleSetting c c' Z O b s w δ)
    (ha : 0 < a) (haδ : a < δ) (hws : 32 * w ≤ s) (hwa : 560 * w ≤ 3 * a) {P : ℝ}
    (hP : δ + 2 * a ≤ P) {n₄ : ℕ} {β₄ : Fin n₄ → ℝ × ℝ → U}
    (hcores : ∀ x : U, (∃ i t, β₄ i (t, 0) = x) ↔
        ((∃ i t, b i (t, 0) = x) ∧ x ∉ c '' (tubeA s a ∪ tubeB s a)) ∨
          x ∈ c '' (aff (-(a / 2)) (midA s) (exp (tilt * I)) ''
            TwoStrand.turnBackCores (5 * s / 2) (2 * w) (3 * a / 8)) ∨
          x ∈ c '' (aff (a / 2) (midB s) (exp (-(tilt : ℂ) * I)) ''
            TwoStrand.turnBackCores (5 * s / 2) (2 * w) (3 * a / 8)))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ cyl (Icc (-δ) δ) (16 * s))
    (h : ∃ i t, β₄ i (t, 0) = c p) :
    (-(a / 2) + 8 * w < p 0 → p ∈ Fibred.fingerCores s (2 * w) a P) ∧
      (p 0 < -(a / 2) - 8 * w →
        p + EuclideanSpace.single 0 P ∈ Fibred.fingerCores s (2 * w) a P) := by
  have hs := hS.s_pos
  have hw := hS.w_pos
  have hinj : InjOn c (cyl (Icc (-δ) δ) (16 * s)) := hS.chart.injOn.mono hS.subset
  have hAc := tubeA_subset_cyl (δ := δ) hs.le ha.le haδ.le
  have hBc := tubeB_subset_cyl (δ := δ) hs.le ha.le haδ.le
  have hlo : -δ ≤ p 0 := hp.1.1
  have hhi : p 0 ≤ δ := hp.1.2
  have e0 : (p + EuclideanSpace.single (0 : Fin 3) P : EuclideanSpace ℝ (Fin 3)) 0 = p 0 + P := by
    simp
  have e1 : (p + EuclideanSpace.single (0 : Fin 3) P : EuclideanSpace ℝ (Fin 3)) 1 = p 1 := by
    simp
  have e2 : (p + EuclideanSpace.single (0 : Fin 3) P : EuclideanSpace ℝ (Fin 3)) 2 = p 2 := by
    simp
  -- a height off the zone `B` is far from its middle
  have habs : p 0 ∉ Icc (a / 8) (7 * a / 8) → 3 * a / 8 ≤ |p 0 - a / 2| := fun hy => by
    rcases lt_or_ge (p 0) (a / 8) with h1 | h1
    · rw [abs_of_neg (by linarith)]
      linarith
    · have h2 : 7 * a / 8 < p 0 := not_le.1 fun h2 => hy ⟨h1, h2⟩
      rw [abs_of_pos (by linarith)]
      linarith
  have habs' : 3 * a / 8 ≤ |p 0 + P - a / 2| := by
    rw [abs_of_pos (by linarith)]
    linarith
  rcases (hcores (c p)).1 h with ⟨hb, hnot⟩ | ⟨p', ⟨q, hq, rfl⟩, hpe⟩ | ⟨p', ⟨q, hq, rfl⟩, hpe⟩
  · -- a core point of the bands of the setting off the two tubes
    obtain ⟨k, hk⟩ := hS.core_mem_image_cyl hp hb
    have hpA : p ∉ tubeA s a := fun h => hnot (mem_image_of_mem c (Or.inl h))
    have hpB : p ∉ tubeB s a := fun h => hnot (mem_image_of_mem c (Or.inr h))
    have hre : p 1 = (pos s k).re := congrArg Complex.re hk
    have him : p 2 = (pos s k).im := congrArg Complex.im hk
    fin_cases k
    · -- `out`
      have h1 : p 1 = -(3 * s) := by simpa [outPos] using hre
      have h2 : p 2 = 0 := by simpa [outPos] using him
      have hy : p 0 ∉ Icc (-(7 * a / 8)) (-(a / 8)) := fun hy => hpA ⟨hy, by
        rw [hk]
        show ‖outPos s - midA s‖ ≤ _
        rw [norm_outPos_sub_midA hs.le]
        linarith⟩
      refine ⟨fun h0 => ?_, fun h0 => ?_⟩
      · have h3 : -(a / 8) ≤ p 0 := by
          by_contra h3
          exact hy ⟨by linarith, (not_le.1 h3).le⟩
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, h2, h3, by linarith⟩)))
      · have h3 : p 0 < -(7 * a / 8) := by
          by_contra h3
          exact hy ⟨not_lt.1 h3, by linarith⟩
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨e1.trans h1, e2.trans h2, by rw [e0]; linarith,
          by rw [e0]; linarith⟩)))
    · -- `far`
      have h1 : p 1 = 3 * s := by simpa [farPos] using hre
      have h2 : p 2 = 0 := by simpa [farPos] using him
      have hy : p 0 ∉ Icc (a / 8) (7 * a / 8) := fun hy => hpB ⟨hy, by
        rw [hk]
        show ‖farPos s - midB s‖ ≤ _
        rw [norm_farPos_sub_midB hs.le]
        linarith⟩
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨h1, h2, habs hy⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨e1.trans h1, e2.trans h2, by
          rw [e0]; exact habs'⟩))))
    · -- `inn`
      have h1 : p 1 = 0 := by simpa [innPos] using hre
      have h2 : p 2 = 4 * s := by simpa [innPos] using him
      have hyA : p 0 ∉ Icc (-(7 * a / 8)) (-(a / 8)) := fun hy => hpA ⟨hy, by
        rw [hk]
        show ‖innPos s - midA s‖ ≤ _
        rw [norm_innPos_sub_midA hs.le]
        linarith⟩
      have hyB : p 0 ∉ Icc (a / 8) (7 * a / 8) := fun hy => hpB ⟨hy, by
        rw [hk]
        show ‖innPos s - midB s‖ ≤ _
        rw [norm_innPos_sub_midB hs.le]
        linarith⟩
      refine ⟨fun h0 => ?_, fun h0 => ?_⟩
      · have h3 : -(a / 8) ≤ p 0 := by
          by_contra h3
          exact hyA ⟨by linarith, (not_le.1 h3).le⟩
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, h2, habs hyB, h3, by linarith⟩))))
      · have h3 : p 0 < -(7 * a / 8) := by
          by_contra h3
          exact hyA ⟨not_lt.1 h3, by linarith⟩
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨e1.trans h1, e2.trans h2, by
          rw [e0]; exact habs', by rw [e0]; linarith, by rw [e0]; linarith⟩))))
  · -- a point of the centre lines of the turn-backs of the zone `A`
    have hqA : aff (-(a / 2)) (midA s) (exp (tilt * I)) q ∈ tubeA s a :=
      capA_subset_tubeA hw hws
        (image_mono (TwoStrand.turnBackCores_subset (by linarith) le_rfl) ⟨q, hq, rfl⟩)
    have hpq := hinj (hAc hqA) hp hpe
    obtain ⟨hq2, hq8, -, -⟩ := id hq
    have hp0 : p 0 = -(a / 2) + q 0 := by rw [← hpq]; rfl
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · refine Or.inl (Or.inr ⟨q, ⟨hq, show (0 : ℝ) < q 0 by linarith⟩, ?_⟩)
      rw [← hpq, aff_midA_eq s a hq2]
    · have hq0 : q 0 < 0 := by linarith
      refine Or.inr ⟨q, ⟨hq, hq0⟩, ?_⟩
      rw [← hpq, aff_midA_eq s a hq2]
      ext i
      fin_cases i <;> simp
      ring
  · -- a point of the centre lines of the turn-backs of the zone `B`
    have hqB : aff (a / 2) (midB s) (exp (-(tilt : ℂ) * I)) q ∈ tubeB s a :=
      capB_subset_tubeB hw hws
        (image_mono (TwoStrand.turnBackCores_subset (by linarith) le_rfl) ⟨q, hq, rfl⟩)
    have hpq := hinj (hBc hqB) hp hpe
    obtain ⟨hq2, -, hqδ, -⟩ := id hq
    have hp0 : p 0 = a / 2 + q 0 := by rw [← hpq]; rfl
    refine ⟨fun _ => ?_, fun h0 => ?_⟩
    · refine Or.inl (Or.inl (Or.inr ⟨q, hq, ?_⟩))
      rw [← hpq, aff_midB_eq s a hq2]
    · have := (abs_le.1 hqδ).1
      linarith

end Skein.TripleTwist
