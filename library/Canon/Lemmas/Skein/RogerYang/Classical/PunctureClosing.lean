/-
Closing an arc at a puncture, and the puncture relation from two identities between band values.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.PunctureSurgery
import Canon.Lemmas.Skein.RogerYangStack

/-!
# Closing an arc at a puncture

When the two ends of a link at a puncture belong to one arc, each resolution has a closed band in
its place, along the arc and the turning ribbon.  Together with the surgery on two arcs this
reduces the puncture-skein relation for a product of band values to an identity for two arcs and
one for an arc and two knots.

## Main statements

* `Skein.RogerYang.IsPunctureSetting.exists_knot`: surgery on one arc.
* `Skein.RogerYang.linkValue_punctureTriple`: the puncture relation from the two identities.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang

variable {M : Type*} {φ : EuclideanSpace ℝ (Fin 3) → M} {lam e : ℝ} {A : ℝ × ℝ → M}

/-- The strip has period `1`. -/
theorem resolutionStrip_add_one (s t : ℝ) :
    resolutionStrip φ lam e A (s + 1, t) = resolutionStrip φ lam e A (s, t) := by
  simp only [resolutionStrip, show s + 1 + 1 / 2 = s + 1 / 2 + 1 by ring, Int.fract_add_one]

/-- Nearer than `lam` to an integer the strip is the turning ribbon. -/
theorem resolutionStrip_middle (hlam : lam ≤ 1 / 4) {s : ℝ} {k : ℤ} (h : |s - k| ≤ lam)
    (t : ℝ) : resolutionStrip φ lam e A (s, t) =
      φ (resolutionPoint e (-(5 / 2 / lam * (s - k)), t)) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hf : Int.fract (s + 1 / 2) - 1 / 2 = s - k := by
    rw [Int.fract, Int.floor_eq_iff.2 (show (k : ℝ) ≤ s + 1 / 2 ∧ s + 1 / 2 < k + 1 from
      ⟨by linarith, by linarith⟩)]
    ring
  simp only [resolutionStrip, hf]
  rw [if_pos h]

/-- Every time is near an integer or away from the integers. -/
theorem exists_int_near_or_side (s : ℝ) :
    (∃ k : ℤ, |s - k| < lam * (2 / 5)) ∨
      ∃ k : ℤ, s - k ∈ Icc (lam * (2 / 5)) (1 - lam * (2 / 5)) := by
  by_cases h1 : Int.fract s < lam * (2 / 5)
  · exact Or.inl ⟨⌊s⌋, by rw [← Int.fract, abs_of_nonneg (Int.fract_nonneg s)]; exact h1⟩
  by_cases h2 : 1 - lam * (2 / 5) < Int.fract s
  · refine Or.inl ⟨⌊s⌋ + 1, ?_⟩
    have := Int.fract_lt_one s
    rw [Int.fract] at h2 this
    push_cast
    rw [abs_lt]
    constructor <;> linarith
  exact Or.inr ⟨⌊s⌋, not_lt.1 h1, not_lt.1 h2⟩

/-- Away from the integers the strip of a band that runs along both strands is the band. -/
theorem IsStrandEnd.resolutionStrip_side (hu : IsStrandEnd φ 1 lam A)
    (hl : IsStrandEnd φ (-1) lam (A ∘ endFlip true)) (hlam : lam ∈ Ioc (0 : ℝ) (1 / 4))
    {s t : ℝ} {k : ℤ} (h : s - k ∈ Icc (lam * (2 / 5)) (1 - lam * (2 / 5)))
    (ht : t ∈ Icc (-1 : ℝ) 1) : resolutionStrip φ lam e A (s, t) = A (s - k, t) := by
  have hc : 0 < 5 / 2 / lam := div_pos (by norm_num) hlam.1
  have hc1 : 5 / 2 / lam * (lam * (2 / 5)) = 1 := by field_simp [hlam.1.ne']
  have hmem : s - k ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h.1, hlam.1], by linarith [h.2, hlam.1]⟩
  have hlt : s - k < 1 := by linarith [h.2, hlam.1]
  have hfr : Int.fract s = s - k := by
    rw [Int.fract, Int.floor_eq_iff.2 (show (k : ℝ) ≤ s ∧ s < k + 1 from
      ⟨by linarith [hmem.1], by linarith⟩)]
  by_cases hnear : |Int.fract (s + 1 / 2) - 1 / 2| ≤ lam
  · rcases lt_or_ge (s - k) (1 / 2) with hh | hh
    · have hf : Int.fract (s + 1 / 2) - 1 / 2 = s - k := by
        rw [Int.fract, Int.floor_eq_iff.2 (show (k : ℝ) ≤ s + 1 / 2 ∧ s + 1 / 2 < k + 1 from
          ⟨by linarith [hmem.1], by linarith⟩)]
        ring
      rw [hf] at hnear
      rw [resolutionStrip_middle hlam.2 hnear, resolutionPoint_of_le e (by
        have := mul_le_mul_of_nonneg_left h.1 hc.le
        linarith)]
      simp only [neg_neg]
      exact (hu (s - k, t) ⟨hmem, ht⟩ (abs_le.1 hnear).2).symm
    · have hf : Int.fract (s + 1 / 2) - 1 / 2 = s - ((k + 1 : ℤ) : ℝ) := by
        push_cast
        rw [Int.fract, Int.floor_eq_iff.2 (show ((k + 1 : ℤ) : ℝ) ≤ s + 1 / 2 ∧
          s + 1 / 2 < ((k + 1 : ℤ) : ℝ) + 1 from ⟨by push_cast; linarith, by push_cast; linarith⟩)]
        push_cast
        ring
      rw [hf] at hnear
      have e' : -(5 / 2 / lam * (s - ((k + 1 : ℤ) : ℝ))) = 5 / 2 / lam * (1 - (s - k)) := by
        push_cast
        ring
      rw [resolutionStrip_middle hlam.2 hnear, e', resolutionPoint_of_ge e (by
        have := mul_le_mul_of_nonneg_left
          (show lam * (2 / 5) ≤ 1 - (s - k) by linarith [h.2]) hc.le
        linarith)]
      refine (hl (1 - (s - k), t) ⟨⟨by linarith, by linarith [hmem.1]⟩, ht⟩ ?_).symm.trans ?_
      · have := (abs_le.1 hnear).1
        push_cast at this
        linarith
      · simp [endFlip]
  · simp only [resolutionStrip, if_neg hnear, hfr]

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
  {o : Manifold.Orientation (𝓡 2) Sbar} {v : Sbar}

namespace IsPunctureSetting

variable {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ} {j₁ : Fin m} {η₁ : Bool}
  (hS : IsPunctureSetting o V v φ c a j₁ j₁ η₁ (!η₁) lam)
include hS

omit [T2Space Sbar] in
/-- Read from the other end the arc is the arc read backwards. -/
theorem endFlip_not (q : ℝ × ℝ) : (endFlip (!η₁) q).1 = 1 - (endFlip η₁ q).1 := by
  cases η₁ <;> simp [endFlip]

omit [T2Space Sbar] in
/-- Away from the integers the strip is the arc. -/
theorem resolutionStrip_side {s t : ℝ} {k : ℤ}
    (h : s - k ∈ Icc (lam * (2 / 5)) (1 - lam * (2 / 5))) (ht : t ∈ Icc (-1 : ℝ) 1) :
    resolutionStrip φ lam e (a j₁ ∘ endFlip η₁) (s, t) = a j₁ (endFlip η₁ (s - k, t)) := by
  have hflip : (a j₁ ∘ endFlip η₁) ∘ endFlip true = a j₁ ∘ endFlip (!η₁) := by
    funext q
    cases η₁ <;> simp [endFlip]
  exact hS.upper.resolutionStrip_side (hflip ▸ hS.lower) hS.lam_mem h ht

omit [T2Space Sbar] in
/-- **The closed band.**  A smooth band of period `1` agrees with the strip. -/
theorem exists_closedBand (he : |e| = 1) :
    ∃ β : ℝ × ℝ → Sbar × ℝ,
      IsLinkParam V (fun _ : Fin 1 => β) (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ) ∧
      EqOn β (resolutionStrip φ lam e (a j₁ ∘ endFlip η₁)) (univ ×ˢ Icc (-1) 1) := by
  have hlam := hS.lam_mem
  have hc : 0 < 5 / 2 / lam := div_pos (by norm_num) hlam.1
  have hh : 0 < lam * (2 / 5) := by linarith [hlam.1]
  have hc1 : 5 / 2 / lam * (lam * (2 / 5)) = 1 := by field_simp [hlam.1.ne']
  have hA := (hS.param.isArcParam j₁).comp_endFlip η₁
  set A := a j₁ ∘ endFlip η₁ with hAdef
  set F := resolutionStrip φ lam e A with hF
  have hmiddle : ∀ k : ℤ, ∀ q : ℝ × ℝ, |q.1 - k| ≤ lam →
      F q = φ (resolutionPoint e (5 / 2 / lam * k + -(5 / 2 / lam) * q.1, q.2)) := fun k q hq => by
    rw [show F q = _ from resolutionStrip_middle hlam.2 hq q.2]
    congr 3
    ring
  have hloc : ∀ s t : ℝ, |t| ≤ 1 → (∃ k : ℤ, |s - k| < lam) ∨
      ∃ k : ℤ, s - k ∈ Ioo (lam * (2 / 5)) (1 - lam * (2 / 5)) := by
    intro s t _
    rcases exists_int_near_or_side (lam := lam) s with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inl ⟨k, hk.trans (by linarith)⟩
    rcases hk.1.eq_or_lt with h | h
    · exact Or.inl ⟨k, by rw [← h, abs_of_pos hh]; linarith⟩
    rcases hk.2.eq_or_lt with h' | h'
    · refine Or.inl ⟨k + 1, ?_⟩
      push_cast
      rw [abs_of_nonpos (by linarith)]
      linarith
    · exact Or.inr ⟨k, h, h'⟩
  obtain ⟨β, hβ, hβper, hβF⟩ := exists_contMDiff_periodic_eqOn_strip
    (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) F (fun s t _ => resolutionStrip_add_one s t)
    (fun s t _ => BoundarylessManifold.isInteriorPoint) fun s t ht => by
      rcases hloc s t ht with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨{q : ℝ × ℝ | |q.1 - k| < lam},
          (isOpen_lt (by fun_prop) continuous_const).mem_nhds hk,
          fun q => φ (resolutionPoint e (5 / 2 / lam * k + -(5 / 2 / lam) * q.1, q.2)),
          (hS.ball.1.1.comp ((contDiff_resolutionPoint e).comp (by fun_prop : ContDiff ℝ ∞
            fun q : ℝ × ℝ => (5 / 2 / lam * k + -(5 / 2 / lam) * q.1, q.2))).contMDiff).contMDiffOn,
          fun q hq _ => hmiddle k q hq.le⟩
      · obtain ⟨O, hO, R, hR, hRA⟩ := RibbonSurgery.exists_extension_of_contMDiffOn_rect
          hA.contMDiffOn (u := 0) (v := 1) (x := s - k) (t := t)
          ⟨by linarith [hk.1], by linarith [hk.2]⟩ (abs_le.1 ht)
          BoundarylessManifold.isInteriorPoint
        let T : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 - k, q.2)
        have hT : ContDiff ℝ ∞ T := by fun_prop
        refine ⟨T ⁻¹' O ∩ {q | q.1 - k ∈ Ioo (lam * (2 / 5)) (1 - lam * (2 / 5))},
          Filter.inter_mem (hT.continuous.continuousAt.preimage_mem_nhds hO)
            ((isOpen_Ioo.preimage (by fun_prop)).mem_nhds hk),
          R ∘ T, hR.comp hT.contMDiff.contMDiffOn (fun q hq => hq.1), fun q hq hq2 => ?_⟩
        exact (hS.resolutionStrip_side (Ioo_subset_Icc_self hq.2.out) (abs_le.1 hq2)).trans
          (hRA _ hq.1 hq2)
  have hEq : EqOn β F (univ ×ˢ Icc (-1) 1) := fun q hq => hβF q.1 q.2 (abs_le.2 hq.2)
  -- the two kinds of points
  have hnear : ∀ s t : ℝ, ∀ k : ℤ, |t| ≤ 1 → |s - k| < lam * (2 / 5) →
      β (s, t) = φ (resolutionPoint e (-(5 / 2 / lam * (s - k)), t)) ∧
        |-(5 / 2 / lam * (s - k))| < 1 := fun s t k ht hk => by
    refine ⟨(hβF s t ht).trans (resolutionStrip_middle hlam.2 (by linarith) t), ?_⟩
    rw [abs_neg, abs_mul, abs_of_pos hc]
    exact (mul_lt_mul_of_pos_left hk hc).trans_eq hc1
  have hside : ∀ s t : ℝ, ∀ k : ℤ, |t| ≤ 1 →
      s - k ∈ Icc (lam * (2 / 5)) (1 - lam * (2 / 5)) →
      β (s, t) = A (s - k, t) ∧ (s - k, t) ∈ bandRect := fun s t k ht hk =>
    ⟨(hβF s t ht).trans (hS.resolutionStrip_side hk (abs_le.1 ht)),
      ⟨by linarith [hk.1], by linarith [hk.2]⟩, abs_le.1 ht⟩
  have hmemL : ∀ q ∈ bandRect, A q ∈ bandSystemSet c a := fun q hq =>
    Or.inr (mem_iUnion.2 ⟨j₁, mem_image_of_mem _ (mapsTo_endFlip η₁ hq)⟩)
  refine ⟨β, ⟨⟨fun _ => hβ, fun _ => hβper, fun _ s t ht => ?_, ?_,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩, ?_, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, by simp [arcBandSet]⟩,
    hEq⟩
  · -- immersed
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) (s, t) :=
      (uniqueDiffOn_strip _ ⟨mem_univ _, abs_le.1 ht⟩).uniqueMDiffWithinAt
    rw [← mfderivWithin_eq_mfderiv hu (hβ.mdifferentiableAt (by simp))]
    rcases hloc s t ht with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine (contMDiffWithinAt_and_injective_of_eqOn (G := EuclideanSpace ℝ (Fin 3)) (D' := univ)
        (g := fun q => resolutionPoint e (5 / 2 / lam * k + -(5 / 2 / lam) * q.1, q.2))
        hS.ball.1.1.contMDiffOn uniqueDiffOn_strip
        ((contDiff_resolutionPoint e).comp (by fun_prop)) ⟨mem_univ _, abs_le.1 ht⟩
        (injective_fderiv_resolutionPoint_affine e (neg_ne_zero.2 hc.ne') _)
        (by rw [mfderivWithin_univ]; exact (hS.ball.1.bijective_mfderiv _).1)
        (U := {q | |q.1 - k| < lam}) ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hk)
        (mapsTo_univ _ _) fun q hq => ?_).2
      exact (hEq hq.1).trans (hmiddle k q hq.2.out.le)
    · have hkI : (s - k, t) ∈ bandRect :=
        ⟨⟨by linarith [hk.1], by linarith [hk.2]⟩, abs_le.1 ht⟩
      refine (contMDiffWithinAt_and_injective_of_eqOn (g := fun q => (-(k : ℝ) + 1 * q.1, q.2))
        hA.contMDiffOn uniqueDiffOn_strip (by fun_prop) ⟨mem_univ _, abs_le.1 ht⟩
        (injective_fderiv_affine one_ne_zero _)
        (hA.injective_mfderivWithin _ (by simpa [neg_add_eq_sub] using hkI))
        (U := {q | q.1 - k ∈ Ioo (lam * (2 / 5)) (1 - lam * (2 / 5))})
        ((isOpen_Ioo.preimage (by fun_prop)).mem_nhds hk) (fun q hq => ?_) fun q hq => ?_).2
      · exact ⟨⟨by linarith [hq.2.out.1], by linarith [hq.2.out.2]⟩, hq.1.2⟩
      · refine (hEq hq.1).trans
          ((hS.resolutionStrip_side (Ioo_subset_Icc_self hq.2.out) hq.1.2).trans ?_)
        simp only [hAdef, comp_apply]
        congr 3
        ring
  · rintro i i' s t s' t' ht ht' heq
    refine ⟨Subsingleton.elim i i', ?_⟩
    replace heq : β (s, t) = β (s', t') := heq
    rcases exists_int_near_or_side (lam := lam) s with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
      rcases exists_int_near_or_side (lam := lam) s' with ⟨k', hk'⟩ | ⟨k', hk'⟩
    · obtain ⟨e1, b1⟩ := hnear s t k ht hk
      obtain ⟨e2, b2⟩ := hnear s' t' k' ht' hk'
      rw [e1, e2] at heq
      have h := injective_resolutionPoint e (hS.injOn
        (resolutionPoint_mem_standardBall he (p := (-(5 / 2 / lam * (s - k)), t))
          (b1.le.trans (by norm_num)) ht)
        (resolutionPoint_mem_standardBall he (p := (-(5 / 2 / lam * (s' - k')), t'))
          (b2.le.trans (by norm_num)) ht') heq)
      simp only [Prod.mk.injEq, neg_inj, mul_eq_mul_left_iff, hc.ne', or_false] at h
      exact ⟨h.2, k' - k, by push_cast; linarith [h.1]⟩
    · obtain ⟨e1, b1⟩ := hnear s t k ht hk
      obtain ⟨e2, b2⟩ := hside s' t' k' ht' hk'
      rw [e1, e2] at heq
      exact absurd (heq ▸ hmemL _ b2)
        (hS.resolution_notMem he (p := (-(5 / 2 / lam * (s - k)), t)) b1 ht)
    · obtain ⟨e1, b1⟩ := hside s t k ht hk
      obtain ⟨e2, b2⟩ := hnear s' t' k' ht' hk'
      rw [e1, e2] at heq
      exact absurd (heq.symm ▸ hmemL _ b1)
        (hS.resolution_notMem he (p := (-(5 / 2 / lam * (s' - k')), t')) b2 ht')
    · obtain ⟨e1, b1⟩ := hside s t k ht hk
      obtain ⟨e2, b2⟩ := hside s' t' k' ht' hk'
      rw [e1, e2] at heq
      have h := hA.injOn b1 b2 heq
      simp only [Prod.mk.injEq] at h
      exact ⟨h.2, k' - k, by push_cast; linarith [h.1]⟩
  · rintro _ ⟨i, s, t, ht, rfl⟩
    show (β (s, t)).1 ∉ V
    rcases exists_int_near_or_side (lam := lam) s with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨e1, b1⟩ := hnear s t k ht hk
      rw [e1]
      exact hS.resolution_fst_notMem he (p := (-(5 / 2 / lam * (s - k)), t))
        (b1.le.trans (by norm_num)) ht
    · obtain ⟨e1, b1⟩ := hside s t k ht hk
      rw [e1, hA.mem_iff _ b1]
      rintro (h | h) <;> simp only at h <;> linarith [hk.1, hk.2]

omit [T2Space Sbar] in
/-- The strip sweeps out the kept part of the arc and the near part of the turning ribbon. -/
theorem image_resolutionStrip :
    resolutionStrip φ lam e (a j₁ ∘ endFlip η₁) '' (univ ×ˢ Icc (-1) 1) =
      a j₁ '' {q ∈ bandRect | lam * (2 / 5) ≤ (endFlip η₁ q).1 ∧
        lam * (2 / 5) ≤ (endFlip (!η₁) q).1} ∪
        (fun p => φ (resolutionPoint e p)) '' (Ioo (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have hlam := hS.lam_mem
  have hc : 0 < 5 / 2 / lam := div_pos (by norm_num) hlam.1
  have hc1 : 5 / 2 / lam * (lam * (2 / 5)) = 1 := by field_simp [hlam.1.ne']
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    rcases exists_int_near_or_side (lam := lam) s with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [resolutionStrip_middle hlam.2 (k := k) (by linarith [hlam.1])]
      refine Or.inr ⟨(-(5 / 2 / lam * (s - k)), t), ⟨abs_lt.1 ?_, ht⟩, rfl⟩
      show |(-(5 / 2 / lam * (s - k)))| < 1
      rw [abs_neg, abs_mul, abs_of_pos hc]
      exact (mul_lt_mul_of_pos_left hk hc).trans_eq hc1
    · rw [hS.resolutionStrip_side hk ht]
      have hm : (s - k, t) ∈ bandRect :=
        ⟨⟨by linarith [hk.1, hlam.1], by linarith [hk.2, hlam.1]⟩, ht⟩
      refine Or.inl (mem_image_of_mem _ ⟨mapsTo_endFlip η₁ hm, ?_, ?_⟩)
      · rw [endFlip_endFlip]; exact hk.1
      · rw [hS.endFlip_not, endFlip_endFlip]; linarith [hk.2]
  · rintro y (⟨q, ⟨hq, h1, h2⟩, rfl⟩ | ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩)
    · have hm := mapsTo_endFlip η₁ hq
      rw [hS.endFlip_not] at h2
      refine ⟨endFlip η₁ q, ⟨mem_univ _, hm.2⟩, ?_⟩
      rw [show endFlip η₁ q = ((endFlip η₁ q).1, (endFlip η₁ q).2) from rfl,
        hS.resolutionStrip_side (k := 0) (by push_cast; rw [sub_zero]; exact ⟨h1, by linarith⟩)
          hm.2]
      simp only [Int.cast_zero, sub_zero, Prod.mk.eta, endFlip_endFlip]
    · refine ⟨(-(x * (lam * (2 / 5))), t), ⟨mem_univ _, ht⟩, ?_⟩
      rw [resolutionStrip_middle hlam.2 (k := 0) (by
        rw [Int.cast_zero, sub_zero, abs_neg, abs_le]
        constructor <;> nlinarith [hx.1, hx.2, hlam.1])]
      congr 2
      refine Prod.ext ?_ rfl
      simp only [Int.cast_zero, sub_zero]
      field_simp [hlam.1.ne']

/-- **Surgery on one arc.**  A product of band values takes, up to one common factor, the value
of the arc on the link and the value of a closed band on each resolution. -/
theorem exists_knot {F : Type*} [CommMonoid F] {kv av : (ℝ × ℝ → Sbar × ℝ) → F} {W : Link V → F}
    (hW : ∀ (L : Link V) (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
      (a : Fin m → ℝ × ℝ → Sbar × ℝ), IsLinkParam V c a → L.1 = bandSystemSet c a →
        W L = (∏ i, kv (c i)) * ∏ j, av (a j))
    {L : Link V} (hL : L.1 = bandSystemSet c a) :
    ∃ K : F, W L = K * av (a j₁) ∧ ∀ e : ℝ, |e| = 1 → ∃ β : ℝ × ℝ → Sbar × ℝ,
      IsLinkParam V (fun _ : Fin 1 => β) (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ) ∧
      EqOn β (resolutionStrip φ lam e (a j₁ ∘ endFlip η₁)) (univ ×ˢ Icc (-1) 1) ∧
      ∀ L' : Link V, L'.1 = L.1 \ φ '' standardBall ∪
          φ '' (punctureResolution e ∩ standardBall) → W L' = K * kv β := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := j₁.isLt; omega⟩
  have hsub : IsLinkParam V c (fun i => a (j₁.succAbove i)) :=
    hS.param.comp_injective Fin.succAbove_right_injective
  refine ⟨(∏ i, kv (c i)) * ∏ i, av (a (j₁.succAbove i)), ?_, fun e he => ?_⟩
  · rw [hW L n _ c a hS.param hL, Fin.prod_univ_succAbove _ j₁, mul_assoc,
      mul_comm (av (a j₁))]
  obtain ⟨β, hβ, hβeq⟩ := hS.exists_closedBand he
  refine ⟨β, hβ, hβeq, fun L' hL' => ?_⟩
  have hband : bandSystemSet (fun _ : Fin 1 => β) (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ) =
      β '' (univ ×ˢ Icc (-1) 1) := by
    refine Subset.antisymm ?_ ?_
    · rintro y (⟨-, s, t, ht, rfl⟩ | hy)
      · exact ⟨(s, t), ⟨mem_univ _, abs_le.1 ht⟩, rfl⟩
      · exact (mem_iUnion.1 hy).choose.elim0
    · rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact Or.inl ⟨0, s, t, abs_le.2 ht, rfl⟩
  have himg := hS.image_resolutionStrip (e := e)
  rw [← hβeq.image_eq, ← hband] at himg
  have hother : ∀ i q, q ∈ bandRect → a (j₁.succAbove i) q ∉ a j₁ '' bandRect := by
    rintro i q hq ⟨q', hq', e'⟩
    exact Fin.succAbove_ne j₁ i (hS.param.2.2.2.2.1 _ _ _ hq' _ hq e').1.symm
  have hdis : Disjoint (bandSystemSet c fun i => a (j₁.succAbove i))
      (bandSystemSet (fun _ : Fin 1 => β) (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ)) := by
    rw [himg, disjoint_left]
    rintro y hy (⟨q, ⟨hq, -⟩, rfl⟩ | ⟨p, ⟨hx, ht⟩, rfl⟩)
    · rcases hy with hy | hy
      · exact disjoint_left.1 hS.param.2.2.2.2.2.2.2.2 hy
          (mem_iUnion.2 ⟨j₁, mem_image_of_mem _ hq⟩)
      · obtain ⟨i, q', hq', e'⟩ := mem_iUnion.1 hy
        exact hother i q' hq' ⟨q, hq, e'.symm⟩
    · refine hS.resolution_notMem he (abs_lt.2 hx) (abs_le.2 ht) ?_
      rcases hy with hy | hy
      · exact Or.inl hy
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        exact Or.inr (mem_iUnion.2 ⟨_, hi⟩)
  have hnew := hsub.append hβ hdis
  have hset : L'.1 = bandSystemSet (Fin.append c fun _ : Fin 1 => β)
      (Fin.append (fun i => a (j₁.succAbove i)) (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ)) := by
    rw [TangleStack.bandSystemSet_append, hL', hL, hS.union_resolution_eq he, himg]
    refine Subset.antisymm ?_ ?_
    · rintro y (⟨hy, hk⟩ | hy)
      · rcases hy with hy | hy
        · exact Or.inl (Or.inl hy)
        · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hy
          obtain ⟨h1, h2⟩ := hS.le_of_arc_mem_keptSet hq ⟨Or.inr (mem_iUnion.2
            ⟨j, mem_image_of_mem _ hq⟩), hk⟩
          by_cases hj : j = j₁
          · exact Or.inr (Or.inl ⟨q, ⟨hq, h1 hj, h2 hj⟩, by rw [hj]⟩)
          · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
            exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hq⟩))
      · exact Or.inr (Or.inr hy)
    · rintro y ((hy | hy) | (⟨q, ⟨hq, h1, h2⟩, rfl⟩ | hy))
      · exact Or.inl (hS.bandSet_subset_keptSet hy)
      · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hy
        exact Or.inl (hS.arc_mem_keptSet hq (fun h => absurd h (Fin.succAbove_ne j₁ i))
          fun h => absurd h (Fin.succAbove_ne j₁ i))
      · exact Or.inl (hS.arc_mem_keptSet hq (fun _ => h1) fun _ => h2)
      · exact Or.inr hy
  rw [hW L' _ _ _ _ hnew hset, Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Finset.univ_unique, Finset.prod_singleton,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [mul_right_comm]

end IsPunctureSetting

/-- **The puncture relation from two identities.**  A product of band values whose arc values do
not change under reversal satisfies the puncture-skein relation with the factor `h` as soon as,
for arcs along the standard strands, `h` times the product of two arcs is the sum of the two
joined arcs and `h` times one arc is the sum of the two closed bands. -/
theorem linkValue_punctureTriple {F : Type*} [CommRing F] {kv av : (ℝ × ℝ → Sbar × ℝ) → F}
    {W : Link V → F}
    (hW : ∀ (L : Link V) (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
      (a : Fin m → ℝ × ℝ → Sbar × ℝ), IsLinkParam V c a → L.1 = bandSystemSet c a →
        W L = (∏ i, kv (c i)) * ∏ j, av (a j))
    (hrev : ∀ A : ℝ × ℝ → Sbar × ℝ,
      IsLinkParam V (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ) (fun _ : Fin 1 => A) →
        av (A ∘ endFlip true) = av A)
    (h : F)
    (hjoin : ∀ (φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (lam : ℝ) (A₁ A₂ : ℝ × ℝ → Sbar × ℝ),
      IsPunctureBall o V v φ → lam ∈ Ioc (0 : ℝ) (1 / 4) →
      IsLinkParam V (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ) (fun _ : Fin 1 => A₁) →
      IsLinkParam V (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ) (fun _ : Fin 1 => A₂) →
      IsStrandEnd φ 1 lam A₁ → IsStrandEnd φ (-1) lam A₂ →
      (∀ e : ℝ, |e| = 1 → IsLinkParam V (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ)
        (fun _ : Fin 1 => resolutionArc φ lam e A₁ A₂)) →
      h * (av A₁ * av A₂) =
        av (resolutionArc φ lam 1 A₁ A₂) + av (resolutionArc φ lam (-1) A₁ A₂))
    (hclose : ∀ (φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (lam : ℝ)
      (A β β' : ℝ × ℝ → Sbar × ℝ),
      IsPunctureBall o V v φ → lam ∈ Ioc (0 : ℝ) (1 / 4) →
      IsLinkParam V (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ) (fun _ : Fin 1 => A) →
      IsStrandEnd φ 1 lam A → IsStrandEnd φ (-1) lam (A ∘ endFlip true) →
      IsLinkParam V (fun _ : Fin 1 => β) (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ) →
      IsLinkParam V (fun _ : Fin 1 => β') (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ) →
      EqOn β (resolutionStrip φ lam 1 A) (univ ×ˢ Icc (-1) 1) →
      EqOn β' (resolutionStrip φ lam (-1) A) (univ ×ˢ Icc (-1) 1) →
      h * av A = kv β + kv β')
    {Lp Ll Lr : Link V} (htri : IsPunctureTriple o v Lp Ll Lr) :
    h * W Lp = W Ll + W Lr := by
  obtain ⟨φ, hB, hp, hl, hr, hol, hor⟩ := htri
  obtain ⟨n, m, c, a, hca, hLp⟩ := Lp.2
  obtain ⟨a', j₁, j₂, η₁, η₂, lam, hlam, hne, hca', hset', hu, hlo⟩ :=
    exists_isStrandEnd hB hca (hLp ▸ hp)
  rw [← hset'] at hLp
  have hS : IsPunctureSetting o V v φ c a' j₁ j₂ η₁ η₂ lam :=
    ⟨hB, hca', hLp ▸ hp, hlam, hne, hu, hlo⟩
  have hres : ∀ {L' : Link V} {e : ℝ},
      L'.1 ∩ φ '' standardBall = φ '' (punctureResolution e ∩ standardBall) →
      Lp.1 \ φ '' standardBall = L'.1 \ φ '' standardBall →
      L'.1 = Lp.1 \ φ '' standardBall ∪ φ '' (punctureResolution e ∩ standardBall) :=
    fun {L' e} hin hout => by rw [hout, ← hin, sdiff_union_inter]
  have hsingle : ∀ j η, IsLinkParam V (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ)
      (fun _ : Fin 1 => a' j ∘ endFlip η) := fun j η =>
    (hca'.single_rect j).comp_endFlip fun _ => η
  have hav : ∀ j η, av (a' j ∘ endFlip η) = av (a' j) := fun j η => by
    cases η
    · rfl
    · exact hrev _ (hca'.single_rect j)
  rcases eq_or_ne j₁ j₂ with rfl | hj
  · obtain rfl : η₂ = !η₁ := by
      cases η₁ <;> cases η₂ <;> first | rfl | exact absurd rfl hne
    obtain ⟨K, hK, hknot⟩ := hS.exists_knot hW hLp
    obtain ⟨β, hβ, hβeq, hβW⟩ := hknot 1 (by simp)
    obtain ⟨β', hβ', hβeq', hβW'⟩ := hknot (-1) (by simp)
    have hflip : (a' j₁ ∘ endFlip η₁) ∘ endFlip true = a' j₁ ∘ endFlip (!η₁) := by
      funext q
      cases η₁ <;> simp [endFlip]
    have key := hclose φ lam _ β β' hB hlam (hsingle j₁ η₁) hu (hflip ▸ hlo) hβ hβ' hβeq hβeq'
    rw [hav] at key
    rw [hK, hβW Ll (hres hl hol), hβW' Lr (hres hr hor), mul_left_comm, key, mul_add]
  · obtain ⟨K, hK, harc⟩ := hS.exists_arc hW hj hLp
    have key := hjoin φ lam _ _ hB hlam (hsingle j₁ η₁) (hsingle j₂ η₂) hu hlo
      fun e he => (harc e he).1
    rw [hav, hav] at key
    rw [hK, (harc 1 (by simp)).2 Ll (hres hl hol), (harc (-1) (by simp)).2 Lr (hres hr hor),
      mul_left_comm, key, mul_add]

end Skein.RogerYang

end
