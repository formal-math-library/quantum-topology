/-
The chart of a square whose sides are glued by translations.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Glue
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.PairedDisc
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ReImTopology

/-!
# From a square to a chart

A paired disc seen as a square with opposite sides glued by translations, the upper one moved by
`σ`, is the quotient of the plane by a lattice: the plane is sent into the square by a translation
of the lattice and on by the map of the disc.  This gives a chart with periods `1` and `Complex.I`
with boundedly many pieces on the unit square, and a section.

## Main definitions and results

* `LowDimensionalTopology.Tower.shearMap`, `LowDimensionalTopology.Tower.squareReduction`.
* `LowDimensionalTopology.Tower.PairedDisc.exists_chart_of_square`.
-/

open Set Metric Relation Complex

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The plane with the unit square as parameters sent to the lattice of the square glued with
shift `σ`. -/
def shearMap (σ : ℤ) (z : ℂ) : ℝ × ℝ := (2 * z.re + σ * z.im, 2 * z.im)

/-- The inverse of the shear. -/
def shearInv (σ : ℤ) (P : ℝ × ℝ) : ℂ := ⟨(P.1 - σ * (P.2 / 2)) / 2, P.2 / 2⟩

/-- The shear inverts its inverse. -/
@[simp]
theorem shearMap_shearInv (σ : ℤ) (P : ℝ × ℝ) : shearMap σ (shearInv σ P) = P := by
  ext <;> simp [shearMap, shearInv] <;> ring

/-- The inverse undoes the shear. -/
@[simp]
theorem shearInv_shearMap (σ : ℤ) (z : ℂ) : shearInv σ (shearMap σ z) = z := by
  apply Complex.ext <;> simp [shearMap, shearInv]

/-- The lattice translation that moves a point of the parameters into the square. -/
def squareShift (σ : ℤ) (z : ℂ) : ℤ × ℤ :=
  (⌊z.re + σ * (z.im - ⌊z.im + 1 / 2⌋) / 2 + 1 / 2⌋, ⌊z.im + 1 / 2⌋)

/-- A point of the parameters moved into the square. -/
def squareReduction (σ : ℤ) (z : ℂ) : ℝ × ℝ :=
  shearMap σ (z - ((squareShift σ z).1 + (squareShift σ z).2 * I))

/-- The moved point is in the square. -/
theorem squareReduction_mem (σ : ℤ) (z : ℂ) :
    squareReduction σ z ∈ closedBall (0 : ℝ × ℝ) 1 := by
  set m := ⌊z.im + 1 / 2⌋ with hm
  set k := ⌊z.re + σ * (z.im - m) / 2 + 1 / 2⌋ with hk
  have h1 := Int.floor_le (z.im + 1 / 2)
  have h2 := Int.lt_floor_add_one (z.im + 1 / 2)
  have h3 := Int.floor_le (z.re + σ * (z.im - m) / 2 + 1 / 2)
  have h4 := Int.lt_floor_add_one (z.re + σ * (z.im - m) / 2 + 1 / 2)
  rw [← hm] at h1 h2
  rw [← hk] at h3 h4
  simp only [squareReduction, squareShift, shearMap, ← hm, ← hk, mem_closedBall_zero_iff,
    Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The translations used on the parameters near the unit square are small. -/
theorem squareShift_mem {σ : ℤ} (hσ : σ = 0 ∨ σ = 1) {z : ℂ}
    (hz : z ∈ Icc (-1 : ℝ) 2 ×ℂ Icc (-1 : ℝ) 2) :
    squareShift σ z ∈ Finset.Icc (-3 : ℤ) 4 ×ˢ Finset.Icc (-3 : ℤ) 4 := by
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := mem_reProdIm.1 hz
  set m := ⌊z.im + 1 / 2⌋ with hm
  have h1 := Int.floor_le (z.im + 1 / 2)
  have h2 := Int.lt_floor_add_one (z.im + 1 / 2)
  rw [← hm] at h1 h2
  have hm' : -3 ≤ m ∧ m ≤ 4 :=
    ⟨Int.le_floor.2 (by push_cast; linarith),
      by exact_mod_cast (show (m : ℝ) ≤ 4 by linarith)⟩
  have hb : -1 ≤ (σ : ℝ) * (z.im - m) ∧ (σ : ℝ) * (z.im - m) ≤ 1 := by
    rcases hσ with rfl | rfl <;> constructor <;> push_cast <;> linarith
  have h3 := Int.floor_le (z.re + σ * (z.im - m) / 2 + 1 / 2)
  simp only [squareShift, ← hm, Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨Int.le_floor.2 (by push_cast; linarith), ?_⟩, hm'⟩
  exact_mod_cast (show ((⌊z.re + σ * (z.im - m) / 2 + 1 / 2⌋ : ℤ) : ℝ) ≤ 4 by linarith)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {T : Set W} {n K L : ℕ}

/-- **The chart.**  A paired disc seen as a square glued by translations gives a chart. -/
theorem PairedDisc.exists_chart_of_square (D : PairedDisc T n K) {σ : ℤ} (hσ : σ = 0 ∨ σ = 1)
    {R R' : ℝ × ℝ → ℝ × ℝ} (hR'c : Continuous R') (hR'R : ∀ y, R' (R y) = y)
    (hRR' : ∀ y, R (R' y) = y) (hRn : ∀ y, ‖R y‖ = ‖y‖) (hR'n : ∀ y, ‖R' y‖ = ‖y‖)
    (hRK : HasPiecesOn L R univ) (hR'K : HasPiecesOn L R' univ)
    (hh : ∀ y ∈ Icc (-1 : ℝ) 1, D.map (R' (1, y)) = D.map (R' (-1, y)))
    (hv : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1, ∀ i : ℤ, x' - x = σ + 2 * i →
      D.map (R' (x, -1)) = D.map (R' (x', 1)))
    (hrel : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∃ a b : ℤ, shearInv σ (R (side n i s)) -
      shearInv σ (R (side n (D.pair i) (1 - s))) = a + b * I) :
    ∃ (c : ℂ → W) (d : W → ℂ), Continuous c ∧ range c = T ∧
      (∀ z w, c z = c w ↔ ∃ a b : ℤ, z - w = a + b * I) ∧
      HasPiecesOn (64 * (K * L)) c (Icc 0 1 ×ℂ Icc 0 1) ∧ HasPiecesOn (4 * (L * K)) d T ∧
      ∀ x ∈ T, c (d x) = x ∧ d x ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := by
  have hball : ∀ {f : ℝ × ℝ → ℝ × ℝ}, (∀ y, ‖f y‖ = ‖y‖) →
      MapsTo f (closedBall 0 1) (closedBall 0 1) := fun hf y hy => by simpa [hf] using hy
  let F : ℝ × ℝ → W := D.map ∘ R'
  have hFc : ContinuousOn F (closedBall 0 1) :=
    D.continuousOn_map.comp hR'c.continuousOn (hball hR'n)
  have hFK : HasPiecesOn (K * L) F (closedBall 0 1) :=
    D.hasPiecesOn_map.comp (hR'K.mono_set (subset_univ _)) (hball hR'n)
  let c : ℂ → W := fun z => F (squareReduction σ z)
  have hwd : ∀ z w : ℂ, shearMap σ z ∈ closedBall (0 : ℝ × ℝ) 1 →
      shearMap σ w ∈ closedBall (0 : ℝ × ℝ) 1 → (∃ a b : ℤ, z - w = a + b * I) →
        F (shearMap σ z) = F (shearMap σ w) := by
    intro z w hz hw ⟨a, b, hab⟩
    have hre := congrArg Complex.re hab
    have him := congrArg Complex.im hab
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im] at hre him
    simp only [shearMap, mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      abs_le] at hz hw ⊢
    obtain ⟨⟨x0, x1⟩, y0, y1⟩ := hz
    obtain ⟨⟨x0', x1'⟩, y0', y1'⟩ := hw
    have hb : -1 ≤ b ∧ b ≤ 1 := ⟨by exact_mod_cast (show (-1 : ℝ) ≤ b by linarith),
      by exact_mod_cast (show (b : ℝ) ≤ 1 by linarith)⟩
    show D.map (R' _) = D.map (R' _)
    rcases (show b = -1 ∨ b = 0 ∨ b = 1 by omega) with rfl | rfl | rfl
    · push_cast at him
      rw [show (2 * z.im : ℝ) = -1 by linarith, show (2 * w.im : ℝ) = 1 by linarith]
      refine hv _ ⟨?_, ?_⟩ _ ⟨?_, ?_⟩ (-a) ?_ <;> try linarith
      push_cast
      rw [show z.im = w.im - 1 by linarith, show z.re = w.re + a by linarith]
      ring
    · push_cast at him
      have ha : -1 ≤ a ∧ a ≤ 1 := by
        have e : (σ : ℝ) * z.im = σ * w.im := by rw [show z.im = w.im by linarith]
        exact ⟨by exact_mod_cast (show (-1 : ℝ) ≤ a by linarith),
          by exact_mod_cast (show (a : ℝ) ≤ 1 by linarith)⟩
      have e : (σ : ℝ) * z.im = σ * w.im := by rw [show z.im = w.im by linarith]
      rw [show (2 * z.im : ℝ) = 2 * w.im by linarith]
      rcases (show a = -1 ∨ a = 0 ∨ a = 1 by omega) with rfl | rfl | rfl <;> push_cast at hre
      · rw [show 2 * z.re + σ * z.im = -1 by linarith, show 2 * w.re + σ * w.im = 1 by linarith]
        exact (hh _ ⟨y0', y1'⟩).symm
      · rw [show 2 * z.re + σ * z.im = 2 * w.re + σ * w.im by linarith]
      · rw [show 2 * z.re + σ * z.im = 1 by linarith, show 2 * w.re + σ * w.im = -1 by linarith]
        exact hh _ ⟨y0', y1'⟩
    · push_cast at him
      rw [show (2 * z.im : ℝ) = 1 by linarith, show (2 * w.im : ℝ) = -1 by linarith]
      refine (hv _ ⟨?_, ?_⟩ _ ⟨?_, ?_⟩ a ?_).symm <;> try linarith
      rw [show z.im = w.im + 1 by linarith, show z.re = w.re + a by linarith]
      ring
  have hc : ∀ z (p : ℤ × ℤ), shearMap σ (z - (p.1 + p.2 * I)) ∈ closedBall (0 : ℝ × ℝ) 1 →
      c z = F (shearMap σ (z - (p.1 + p.2 * I))) := fun z p hp =>
    hwd _ _ (squareReduction_mem σ z) hp ⟨p.1 - (squareShift σ z).1, p.2 - (squareShift σ z).2,
      by push_cast; ring⟩
  have hper : ∀ z (a b : ℤ), c (z + (a + b * I)) = c z := fun z a b =>
    hwd _ _ (squareReduction_mem σ _) (squareReduction_mem σ z)
      ⟨a - (squareShift σ (z + (a + b * I))).1 + (squareShift σ z).1,
        b - (squareShift σ (z + (a + b * I))).2 + (squareShift σ z).2, by push_cast; ring⟩
  let Q : Set ℂ := Icc (-1 : ℝ) 2 ×ℂ Icc (-1 : ℝ) 2
  let J : Finset (ℤ × ℤ) := Finset.Icc (-3 : ℤ) 4 ×ˢ Finset.Icc (-3 : ℤ) 4
  let cell : J → Set ℂ := fun p =>
    (fun z => shearMap σ (z - ((p.1.1 : ℂ) + p.1.2 * I))) ⁻¹' closedBall 0 1
  have hshear : Continuous (shearMap σ) := by unfold shearMap; fun_prop
  have hcover : Q ⊆ ⋃ p, cell p := fun z hz =>
    mem_iUnion.2 ⟨⟨_, squareShift_mem hσ hz⟩, squareReduction_mem σ z⟩
  have hQc : ContinuousOn c Q :=
    ((locallyFinite_of_finite cell).continuousOn_iUnion
      (fun p => isClosed_closedBall.preimage (hshear.comp (by fun_prop)))
      fun p => (hFc.comp (hshear.comp (by fun_prop)).continuousOn (mapsTo_preimage _ _)).congr
        fun z hz => hc z p.1 hz).mono hcover
  have hcont : Continuous c := continuous_iff_continuousAt.2 fun z₀ => by
    let t : ℂ := ((⌊z₀.re⌋ : ℤ) : ℂ) + ((⌊z₀.im⌋ : ℤ) : ℂ) * I
    have e : c = fun z => c (z - t) := funext fun z => by
      have := hper (z - t) ⌊z₀.re⌋ ⌊z₀.im⌋
      rw [sub_add_cancel] at this
      exact this
    rw [e]
    refine ((hQc.continuousAt ?_).comp (f := fun z => z - t) (by fun_prop))
    refine Filter.mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds (?_ : z₀ - t ∈
      Ioo (-1 : ℝ) 2 ×ℂ Ioo (-1 : ℝ) 2)) fun z hz => ?_
    · simp only [t, mem_reProdIm, mem_Ioo, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        Complex.I_re, Complex.I_im]
      have := Int.floor_le z₀.re
      have := Int.lt_floor_add_one z₀.re
      have := Int.floor_le z₀.im
      have := Int.lt_floor_add_one z₀.im
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · exact mem_reProdIm.2 ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  let d : W → ℂ := fun x =>
    let w := shearInv σ (R (D.sect x))
    w - ((⌊w.re⌋ : ℤ) + (⌊w.im⌋ : ℤ) * I)
  have hcd : ∀ x ∈ T, c (d x) = x := fun x hx => by
    set P := R (D.sect x)
    have hP : P ∈ closedBall (0 : ℝ × ℝ) 1 := hball hRn (D.mapsTo_sect hx)
    have : c (d x) = c (shearInv σ P) := by
      have := hper (d x) ⌊(shearInv σ P).re⌋ ⌊(shearInv σ P).im⌋
      simp only [d] at this ⊢
      rw [sub_add_cancel] at this
      exact this.symm
    rw [this, hc _ (0, 0) (by simpa using hP)]
    simp [F, P, hR'R, D.map_sect x hx]
  refine ⟨c, d, hcont, ?_, fun z w => ⟨fun h => ?_, ?_⟩, ?_, ?_, fun x hx => ⟨hcd x hx, ?_⟩⟩
  · refine subset_antisymm ?_ fun x hx => ⟨d x, hcd x hx⟩
    rintro _ ⟨z, rfl⟩
    exact D.mapsTo_map (hball hR'n (squareReduction_mem σ z))
  · let rel : ℂ → ℂ → Prop := fun u v => ∃ a b : ℤ, u - v = a + b * I
    have he : Equivalence rel := ⟨fun u => ⟨0, 0, by simp⟩,
      fun ⟨a, b, e⟩ => ⟨-a, -b, by rw [← neg_sub, e]; push_cast; ring⟩,
      fun ⟨a, b, e⟩ ⟨a', b', e'⟩ => ⟨a + a', b + b', by
        rw [← sub_add_sub_cancel, e, e']; push_cast; ring⟩⟩
    have key := eqvGen_map (r' := rel) (f := fun y => shearInv σ (R y))
      (fun u v huv => by
        obtain ⟨i, s, hs, rfl, rfl⟩ := huv
        exact .rel _ _ (hrel i s hs))
      (D.eqvGen_of_map_eq _ (hball hR'n (squareReduction_mem σ z)) _
        (hball hR'n (squareReduction_mem σ w)) h)
    rw [he.eqvGen_iff] at key
    obtain ⟨a, b, e⟩ := key
    simp only [hRR', squareReduction, shearInv_shearMap] at e
    exact ⟨a + (squareShift σ z).1 - (squareShift σ w).1,
      b + (squareShift σ z).2 - (squareShift σ w).2, by push_cast; linear_combination e⟩
  · rintro ⟨a, b, e⟩
    rw [show z = w + (a + b * I) by rw [← e]; ring, hper]
  · let pos : Fin 64 → ℤ × ℤ := fun i =>
      ((((i : ℕ) % 8 : ℕ) : ℤ) - 3, (((i : ℕ) / 8 : ℕ) : ℤ) - 3)
    let S : Fin 64 → Set ℂ := fun i =>
      (fun z => shearMap σ (z - ((pos i).1 + (pos i).2 * I))) ⁻¹' closedBall 0 1
    refine (HasPiecesOn.iUnion (P := S) fun i => ?_).mono_set fun z hz => ?_
    · let A : ℂ →ᵃ[ℝ] ℝ × ℝ :=
        ((2 : ℝ) • Complex.reLm.toAffineMap + (σ : ℝ) • Complex.imLm.toAffineMap +
            AffineMap.const ℝ ℂ (-(2 * (pos i).1 + σ * (pos i).2) : ℝ)).prod
          ((2 : ℝ) • Complex.imLm.toAffineMap + AffineMap.const ℝ ℂ (-(2 * (pos i).2) : ℝ))
      have hA : ∀ z, A z = shearMap σ (z - ((pos i).1 + (pos i).2 * I)) := fun z => by
        simp [A, shearMap]
        constructor <;> ring
      refine ((hFK.comp (hasPiecesOn_affine A (S i)) fun z hz => ?_).congr fun z hz => ?_).mono
        (mul_one _).le
      · rw [hA]; exact hz
      · rw [Function.comp_apply, hA]; exact (hc z _ hz).symm
    · obtain ⟨⟨ha0, ha1⟩, hb0, hb1⟩ := mem_reProdIm.1 hz
      have hm := squareShift_mem hσ (z := z)
        (mem_reProdIm.2 ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
      simp only [Finset.mem_product, Finset.mem_Icc] at hm
      refine mem_iUnion.2 ⟨⟨((squareShift σ z).1 + 3).toNat + 8 * ((squareShift σ z).2 + 3).toNat,
        by omega⟩, ?_⟩
      show shearMap σ _ ∈ closedBall 0 1
      rw [show pos _ = squareShift σ z from Prod.ext (by simp only [pos]; omega)
        (by simp only [pos]; omega)]
      exact squareReduction_mem σ z
  · let B : Fin 4 → ℝ × ℝ →ᵃ[ℝ] ℂ := fun j =>
      ((LinearMap.toSpanSingleton ℝ ℂ ((1 / 2 : ℝ) : ℂ)).comp (LinearMap.fst ℝ ℝ ℝ) +
        (LinearMap.toSpanSingleton ℝ ℂ ⟨-(σ : ℝ) / 4, 1 / 2⟩).comp
          (LinearMap.snd ℝ ℝ ℝ)).toAffineMap +
      AffineMap.const ℝ (ℝ × ℝ) ⟨((j : ℕ) % 2 : ℕ), ((j : ℕ) / 2 : ℕ)⟩
    have hB : ∀ j P, B j P = shearInv σ P + ⟨((j : ℕ) % 2 : ℕ), ((j : ℕ) / 2 : ℕ)⟩ := fun j P => by
      apply Complex.ext <;> simp [B, shearInv] <;> ring
    have h4 : HasPiecesOn 4 (fun P => shearInv σ P -
        ((⌊(shearInv σ P).re⌋ : ℤ) + (⌊(shearInv σ P).im⌋ : ℤ) * I)) (closedBall 0 1) := by
      refine ⟨B, fun P hP => ?_⟩
      simp only [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
        abs_le] at hP
      have hre : -1 ≤ (shearInv σ P).re ∧ (shearInv σ P).re < 1 := by
        simp only [shearInv]
        rcases hσ with rfl | rfl <;> push_cast <;> constructor <;> linarith
      have him : -1 ≤ (shearInv σ P).im ∧ (shearInv σ P).im < 1 := by
        simp only [shearInv]; constructor <;> linarith
      have i1 : -1 ≤ ⌊(shearInv σ P).re⌋ ∧ ⌊(shearInv σ P).re⌋ ≤ 0 :=
        ⟨Int.le_floor.2 (by push_cast; exact hre.1), Int.lt_add_one_iff.1
          (Int.floor_lt.2 (by push_cast; linarith [hre.2]))⟩
      have i2 : -1 ≤ ⌊(shearInv σ P).im⌋ ∧ ⌊(shearInv σ P).im⌋ ≤ 0 :=
        ⟨Int.le_floor.2 (by push_cast; exact him.1), Int.lt_add_one_iff.1
          (Int.floor_lt.2 (by push_cast; linarith [him.2]))⟩
      rcases (show ⌊(shearInv σ P).re⌋ = -1 ∨ ⌊(shearInv σ P).re⌋ = 0 by omega) with a | a <;>
        rcases (show ⌊(shearInv σ P).im⌋ = -1 ∨ ⌊(shearInv σ P).im⌋ = 0 by omega) with b | b <;>
          simp only [a, b, hB]
      exacts [⟨3, by apply Complex.ext <;> simp⟩, ⟨1, by apply Complex.ext <;> simp⟩,
        ⟨2, by apply Complex.ext <;> simp⟩, ⟨0, by apply Complex.ext <;> simp⟩]
    exact h4.comp ((hRK.mono_set (subset_univ _)).comp D.hasPiecesOn_sect D.mapsTo_sect)
      ((hball hRn).comp D.mapsTo_sect)
  · simp [d, mem_reProdIm, Int.self_sub_floor, Int.fract_nonneg, (Int.fract_lt_one _).le]

end LowDimensionalTopology.Tower
