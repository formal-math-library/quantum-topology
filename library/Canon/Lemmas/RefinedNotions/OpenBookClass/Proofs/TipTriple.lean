/-
The triple of taking one direction out of a winding, with any basepoint.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.Realisation
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ThetaAdmissible

/-!
# The triple of taking one direction out of a winding

The lower circles of a winding frame, a winding and the winding with one direction less form a
triple.  Its basepoint can be any point off the bands.  The wound circle of the direction meets the
straight one in one point, and each of the others meets its translate in two, so the triple is in
subordinate position.

## Main definition

* `RefinedNotions.OpenBookClass.pointMulti`: a diagram with its basepoint elsewhere.

## Main results

* `RefinedNotions.OpenBookClass.hasSubordinatePosition_family`: the position.
-/

open scoped Manifold ContDiff Real
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerTheory.TorsionNonvanishing
open FloerAnalysis.Surgery (graphCircle isBand_shear)

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- The diagram `D`, which has one basepoint, with the basepoint `v`. -/
def pointMulti {n : ℕ} (D : MultiDiagram n) (hk : D.k = 1) {v : D.Surface}
    (hv : ∀ i, v ∉ ⋃ c, range (D.curve i c)) : MultiDiagram n :=
  have hs : Subsingleton (Fin D.k) := hk ▸ inferInstance
  { D with
    w := fun _ => v
    w_injective := injective_of_subsingleton _
    w_notMem := fun _ i => hv i
    component := fun i p hp => by
      obtain ⟨m, hm, -⟩ := D.component i p hp
      obtain ⟨m', hm', -⟩ := D.component i v (hv i)
      obtain rfl := hs.elim m m'
      refine ⟨m, ?_, fun _ _ => hs.elim _ _⟩
      rw [connectedComponentIn_eq hm, ← connectedComponentIn_eq hm']
      exact mem_connectedComponentIn (hv i) }

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  {F : WindFrame X d k} {A : Finset (Fin k)} {j : Fin k} {n : ℤ} {h : Fin d → ℝ → ℝ} {η ψ : ℝ}

/-- The circles off the direction meet their translates at the two ends of a diameter. -/
theorem range_family_inter_family (hs : F.IsThetaShift A j n h η ψ) {l : Fin d}
    (hl : l ≠ F.idx j) :
    range (F.family (A.erase j) n (F.shiftHeights j h η ψ) l) ∩ range (F.family A n h l) =
      {F.windBand A n l (ψ, h l ψ), F.windBand A n l (ψ + π, h l (ψ + π))} := by
  have hmem (m : ℤ) : F.windBand A n l (ψ + m * π, h l (ψ + m * π)) ∈
      range (F.family (A.erase j) n (F.shiftHeights j h η ψ) l) ∩ range (F.family A n h l) := by
    refine ⟨⟨Circle.exp (ψ + m * π), ?_⟩, Circle.exp (ψ + m * π),
      F.family_exp A n (hs.small.periodic l) _⟩
    rw [hs.erase_exp hl, add_sub_cancel_left, Real.sin_int_mul_pi, mul_zero, add_zero]
  refine Subset.antisymm (fun x ⟨hx', hx⟩ => ?_) (insert_subset_iff.2
    ⟨by simpa using hmem 0, singleton_subset_iff.2 (by simpa using hmem 1)⟩)
  obtain ⟨-, ⟨h1, -⟩ | ⟨-, m, rfl⟩⟩ := hs.eq_or_eq_of_mem hx hx'
  · exact absurd h1 hl
  · have hper (q : ℤ) (s : ℝ) : F.windBand A n l (s + q * (2 * π), h l (s + q * (2 * π))) =
        F.windBand A n l (s, h l s) := by
      rw [(hs.small.periodic l).int_mul q s, (F.isBand_windBand A n l).periodic_int]
    rcases Int.even_or_odd' m with ⟨q, rfl | rfl⟩
    · left
      rw [← hper q ψ]
      push_cast
      ring_nf
    · right
      rw [mem_singleton_iff, ← hper q (ψ + π)]
      push_cast
      ring_nf

/-- **The winding with one direction less is in subordinate position** to the winding, for all
basepoints off the bands: the straight circle of the direction is the meridian, the wound one its
framing, and the others are small translates. -/
theorem hasSubordinatePosition_family (hs : F.IsThetaShift A j n h η ψ)
    (hb : ∀ q s, |h q s| + 2 * |η| ≤ 1) {v : X}
    (hvb : ∀ q (p : ℝ × ℝ), |p.2| < 1 → F.windBand A n q p ≠ v) :
    HasSubordinatePosition (F.family (A.erase j) n (F.shiftHeights j h η ψ)) (F.family A n h) v
      1 := by
  have hη : (0 : ℝ) < 2 * |η| := mul_pos two_pos (abs_pos.2 hs.ne_zero)
  refine ⟨1, {F.idx j}, rfl, fun i l hil => disjoint_left.2 fun x hx' hx =>
    hil (hs.eq_or_eq_of_mem hx hx').1.symm, fun i hi => ?_, fun i hi => ?_⟩
  · obtain rfl := Finset.mem_singleton.1 hi
    refine ncard_eq_one.2 ⟨F.dual j (F.windAngle n h j (-3 / 4), -3 / 4), Subset.antisymm
      (fun x ⟨hx', hx⟩ => ?_) (singleton_subset_iff.2 ⟨⟨_, hs.erase_idx_exp _⟩,
        (hs.small.dual_mem_family_iff hs.mem (p := (F.windAngle n h j (-3 / 4), -3 / 4))
          (by norm_num)).2 ⟨0, by simp⟩⟩)⟩
    exact (hs.eq_or_eq_of_mem hx hx').2.elim (fun h => h.2) fun h => absurd rfl h.1
  · rw [Finset.mem_singleton] at hi
    have hB := F.isBand_windBand A n i
    rw [Equiv.Perm.one_apply, range_family_inter_family hs hi]
    refine ⟨ncard_pair fun he => ?_, ?_⟩
    · obtain ⟨-, m, hm⟩ := hB.injective _ _ (hs.small.abs_lt i _) (hs.small.abs_lt i _) he
      have h1 : (-1 : ℝ) = 2 * m := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      have h2 : (-1 : ℤ) = 2 * m := by exact_mod_cast h1
      omega
    · set G : ℝ × ℝ → X := fun p => F.windBand A n i (p.1, h i p.1 + 2 * |η| * p.2) with hG'
      have hG : Isotopy.IsBand G :=
        isBand_shear hB (hs.small.contDiff i) (hs.small.periodic i) hη (hb i)
      set f : ℝ → ℝ := fun s => η / (2 * |η|) * Real.sin (s - ψ) with hf'
      have hf : Continuous f := by fun_prop
      have hper : Periodic f (2 * π) := fun s => by
        simp only [hf', add_sub_right_comm, Real.sin_add_two_pi]
      have hex (r s : ℝ) : graphCircle G (fun x => r * f x) (Circle.exp s) =
          F.windBand A n i (s, h i s + r * (η * Real.sin (s - ψ))) := by
        rw [graphCircle, Manifold.circleDescent_exp (hG.periodic_graph
          (h := fun x => r * f x) fun x => congrArg (r * ·) (hper x))]
        simp only [hG', hf']
        congr 3
        have := abs_ne_zero.2 hs.ne_zero
        field_simp
      have hlt {r : ℝ} (hr : |r| ≤ 1) (s : ℝ) : |h i s + r * (η * Real.sin (s - ψ))| < 1 := by
        have h1 : |r * (η * Real.sin (s - ψ))| ≤ |η| := by
          rw [abs_mul, abs_mul]
          exact (mul_le_of_le_one_left (by positivity) hr).trans
            (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
        linarith [abs_add_le (h i s) (r * (η * Real.sin (s - ψ))), hb i s]
      have h1 : (fun u => graphCircle G (fun x => (1 - ((1 : unitInterval) : ℝ)) * f x) u) =
          F.family A n h i := funext fun u => by
        obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        rw [hex, Icc.coe_one, sub_self, zero_mul, add_zero, F.family_exp A n (hs.small.periodic i)]
      refine ⟨fun p => graphCircle G (fun x => (1 - (p.1 : ℝ)) * f x) p.2,
        (WindFrame.continuous_graphCircle_mul hG hf hper).comp ((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd), fun u => ?_,
        h1 ▸ (hs.small.isCurveFamily A).injective i, congrArg range h1, ?_⟩
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        exact (hex _ s).trans (by rw [Icc.coe_zero, sub_zero, one_mul, hs.erase_exp hi])
      · rintro ⟨r, u⟩
        obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        have hr := hlt (r := 1 - (r : ℝ)) (abs_le.2 ⟨by linarith [r.2.2], by linarith [r.2.1]⟩) s
        simp only [hex]
        rintro (hm | hm | hm)
        · exact hvb i _ hr hm
        · simp only [otherCircles, empty_union, mem_iUnion] at hm
          obtain ⟨l, hl, w, hw⟩ := hm
          obtain ⟨t, rfl⟩ := Circle.exp_surjective w
          rcases eq_or_ne l (F.idx j) with rfl | hl'
          · rw [hs.erase_idx_exp] at hw
            exact hi (F.eq_idx_of_windBand_eq_dual hr (by norm_num) hw.symm)
          · rw [hs.erase_exp hl'] at hw
            have := hs.small_shift.abs_lt l t
            rw [F.shiftHeights_of_ne hl'] at this
            exact hl (F.windBand_disjoint A n this hr hw)
        · simp only [otherCircles, empty_union, mem_iUnion] at hm
          obtain ⟨l, hl, w, hw⟩ := hm
          obtain ⟨t, rfl⟩ := Circle.exp_surjective w
          rw [F.family_exp A n (hs.small.periodic l)] at hw
          exact hl (F.windBand_disjoint A n (hs.small.abs_lt l t) hr hw)

end RefinedNotions.OpenBookClass
