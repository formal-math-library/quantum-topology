import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabVerticalisation
import Canon.Other.Proofs.Lemmas.Knot.Tangle.StraightIsotopy

/-!
# Slab bands are straightened

A band that is vertical near its ends is moved there to the standard boundary points. Together
with the blend of `SlabVerticalisation` this straightens every slab band by a homotopy, and a
smooth family between two straight bands becomes a straight framed motion between their tangles.

## Main results

* `Canon.IsSlabBand.exists_straight`
* `Canon.SlabHomotopic.exists_motion`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}

/-- Within `δ` of its ends the band is vertical with unit speed and framed by the line of sight. -/
def IsVerticalNear (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m) (δ : ℝ) (γ W : Fin a ⊕ Fin l → ℝ → E) :
    Prop :=
  ∀ i (b : Fin 2), ∀ t ∈ Icc (0 : ℝ) 1, slabEndParam b t ≤ δ →
    γ (.inl i) t = γ (.inl i) ((b : ℕ) : ℝ) +
        EuclideanSpace.single 2 (faceSign (e (i, b)) * slabEndParam b t) ∧
      W (.inl i) t = sightVector

/-- The full blend is vertical where its cutoff is one. -/
lemma isVerticalNear_verticalCurve {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    IsVerticalNear e (slowRadius ε) (verticalCurve e ε 1 γ) (verticalField ε 1 W) := by
  intro i b t ht hb
  obtain ⟨e₁, e₂⟩ := verticalCurve_eq_of_lt (e := e) (γ := γ) (W := W) (r := 1) (i := i) hε
    (b := b) (t := t) (by linarith [slowRadius_lt (ε := ε) hε])
  obtain ⟨e₃, -⟩ := verticalCurve_eq_of_lt (e := e) (γ := γ) (W := W) (r := 1) (i := i) hε
    (b := b) (t := ((b : ℕ) : ℝ)) (by rw [slabEndParam_self]; linarith)
  have hw : ∀ x, slabEndParam b x ≤ slowRadius ε → endWeight ε 1 b x = 1 := fun x hx => by
    rw [endWeight, slowCutoff_eq_one hε hx, one_mul]
  simp only [e₁, e₂, e₃, hw t hb, hw _ ((slabEndParam_self b).trans_le (slowRadius_pos hε).le),
    one_smul, add_sub_cancel, slabEndParam_self, mul_zero]
  simp

/-- The weight of the shift at an end. -/
def shiftWeight (δ r : ℝ) (b : Fin 2) (t : ℝ) : ℝ :=
  r * Real.smoothTransition (2 - 4 * slabEndParam b t / δ)

lemma contDiff_shiftWeight (δ r : ℝ) (b : Fin 2) : ContDiff ℝ ∞ (shiftWeight δ r b) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul (contDiff_slabEndParam b)).div_const δ)))

lemma shiftWeight_eq_zero {δ r : ℝ} {b : Fin 2} {t : ℝ} (hδ : 0 < δ)
    (h : δ / 2 ≤ slabEndParam b t) :
    shiftWeight δ r b t = 0 := by
  rw [shiftWeight, Real.smoothTransition.zero_of_nonpos, mul_zero]
  rw [sub_nonpos, le_div_iff₀ hδ]
  linarith

lemma shiftWeight_eq {δ r : ℝ} {b : Fin 2} {t : ℝ} (hδ : 0 < δ) (h : slabEndParam b t ≤ δ / 4) :
    shiftWeight δ r b t = r := by
  rw [shiftWeight, Real.smoothTransition.one_of_one_le, mul_one]
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hδ]
  linarith

/-- The band with its ends moved towards the standard points. -/
def shiftCurve (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m) (δ r : ℝ) (γ : Fin a ⊕ Fin l → ℝ → E) :
    Fin a ⊕ Fin l → ℝ → E
  | .inl i, t => γ (.inl i) t + ∑ b : Fin 2, shiftWeight δ r b t •
      (tangleBoundaryPoint (e (i, b)) - γ (.inl i) ((b : ℕ) : ℝ))
  | .inr i, t => γ (.inr i) t

/-- Away from the other end only one shift takes part. -/
lemma shiftCurve_eq_of_lt {δ r : ℝ} (hδ : 0 < δ) {i : Fin a} {b : Fin 2} {t : ℝ}
    (h : slabEndParam b t ≤ 1 - δ) :
    shiftCurve e δ r γ (.inl i) t = γ (.inl i) t + shiftWeight δ r b t •
      (tangleBoundaryPoint (e (i, b)) - γ (.inl i) ((b : ℕ) : ℝ)) := by
  simp only [shiftCurve]
  rw [Finset.sum_eq_single b (fun b' _ hb => ?_) (by simp)]
  rw [shiftWeight_eq_zero hδ (by linarith [slabEndParam_add_slabEndParam hb t]), zero_smul]

/-- Away from both ends nothing changes. -/
lemma shiftCurve_eq_self {δ r : ℝ} (hδ : 0 < δ) {i : Fin a} {t : ℝ}
    (h : ∀ b, δ / 2 ≤ slabEndParam b t) : shiftCurve e δ r γ (.inl i) t = γ (.inl i) t := by
  simp [shiftCurve, fun b => shiftWeight_eq_zero (r := r) hδ (h b)]

/-- A band vertical near its ends, with the rest away from the faces, stays a band when its ends
are shifted. -/
theorem IsSlabBand.shifted (h : IsSlabBand e γ W) {δ₀ δ c₀ r : ℝ} (hv : IsVerticalNear e δ₀ γ W)
    (hδ₀ : δ₀ ≤ 1 / 4) (hδ : 0 < δ) (hδδ : δ ≤ δ₀) (hδc : δ / 2 < c₀)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (∀ b, δ₀ ≤ slabEndParam b t) →
      γ (.inl i) t 2 ∈ Icc c₀ (1 - c₀))
    (hcirc : ∀ i t, γ (.inr i) t 2 ∈ Icc c₀ (1 - c₀)) (hr : r ∈ Icc (0 : ℝ) 1) :
    IsSlabBand e (shiftCurve e δ r γ) W := by
  have hbI : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  have hbp : ∀ i b, tangleBoundaryPoint (e (i, b)) 2 = γ (.inl i) ((b : ℕ) : ℝ) 2 := fun i b =>
    (h.end_height i b).symm
  have hwin : ∀ i b t, t ∈ Icc (0 : ℝ) 1 → slabEndParam b t ≤ δ₀ →
      shiftCurve e δ r γ (.inl i) t = γ (.inl i) ((b : ℕ) : ℝ) +
        EuclideanSpace.single 2 (faceSign (e (i, b)) * slabEndParam b t) +
        shiftWeight δ r b t • (tangleBoundaryPoint (e (i, b)) - γ (.inl i) ((b : ℕ) : ℝ)) := by
    intro i b t ht hb
    rw [shiftCurve_eq_of_lt hδ (show slabEndParam b t ≤ 1 - δ by linarith), (hv i b t ht hb).1]
  have hz : ∀ i b t, t ∈ Icc (0 : ℝ) 1 → slabEndParam b t ≤ δ₀ →
      shiftCurve e δ r γ (.inl i) t 2 =
        tangleBoundaryPoint (e (i, b)) 2 + faceSign (e (i, b)) * slabEndParam b t := by
    intro i b t ht hb
    rw [hwin i b t ht hb]
    simp [hbp]
  have hend : ∀ i (b : Fin 2), shiftCurve e δ r γ (.inl i) ((b : ℕ) : ℝ) =
      γ (.inl i) ((b : ℕ) : ℝ) +
        r • (tangleBoundaryPoint (e (i, b)) - γ (.inl i) ((b : ℕ) : ℝ)) := by
    intro i b
    rw [hwin i b _ (hbI b) (by simpa using hδ.le.trans hδδ), shiftWeight_eq hδ (by simp; linarith)]
    simp
  have hmono : ∀ (i : Fin a) (b : Fin 2) (j : Fin a) (b' : Fin 2) (x : ℝ), x ∈ Icc (0 : ℝ) 1 →
      γ (.inl i) ((b : ℕ) : ℝ) 0 < γ (.inl j) ((b' : ℕ) : ℝ) 0 →
      tangleBoundaryPoint (e (i, b)) 0 < tangleBoundaryPoint (e (j, b')) 0 →
      (1 - x) * γ (.inl i) ((b : ℕ) : ℝ) 0 + x * tangleBoundaryPoint (e (i, b)) 0 <
        (1 - x) * γ (.inl j) ((b' : ℕ) : ℝ) 0 + x * tangleBoundaryPoint (e (j, b')) 0 := by
    intro i b j b' x hx h1 h2
    rcases hx.2.eq_or_lt with rfl | hlt
    · simpa using h2
    · nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 h1), mul_le_mul_of_nonneg_left h2.le hx.1]
  have hord : ∀ i (b : Fin 2) j (b' : Fin 2), faceSign (e (i, b)) = faceSign (e (j, b')) →
      e (i, b) ≠ e (j, b') →
      γ (.inl i) ((b : ℕ) : ℝ) 0 < γ (.inl j) ((b' : ℕ) : ℝ) 0 ∧
          tangleBoundaryPoint (e (i, b)) 0 < tangleBoundaryPoint (e (j, b')) 0 ∨
        γ (.inl j) ((b' : ℕ) : ℝ) 0 < γ (.inl i) ((b : ℕ) : ℝ) 0 ∧
          tangleBoundaryPoint (e (j, b')) 0 < tangleBoundaryPoint (e (i, b)) 0 := by
    intro i b j b' hf hne
    have key : ∀ p q : Fin n ⊕ Fin m, faceSign p = faceSign q → p ≠ q →
        γ (.inl (e.symm p).1) (((e.symm p).2 : ℕ) : ℝ) 0 <
            γ (.inl (e.symm q).1) (((e.symm q).2 : ℕ) : ℝ) 0 ∧
          tangleBoundaryPoint p 0 < tangleBoundaryPoint q 0 ∨
        γ (.inl (e.symm q).1) (((e.symm q).2 : ℕ) : ℝ) 0 <
            γ (.inl (e.symm p).1) (((e.symm p).2 : ℕ) : ℝ) 0 ∧
          tangleBoundaryPoint q 0 < tangleBoundaryPoint p 0 := by
      rintro (k | k) (k' | k') hf hne <;> simp [faceSign] at hf <;> (try norm_num at hf)
      · rcases lt_or_gt_of_ne (fun hk : k = k' => hne (hk ▸ rfl)) with hk | hk
        · exact .inl ⟨h.bottom_strictMono hk, by simpa [tangleBoundaryPoint] using hk⟩
        · exact .inr ⟨h.bottom_strictMono hk, by simpa [tangleBoundaryPoint] using hk⟩
      · rcases lt_or_gt_of_ne (fun hk : k = k' => hne (hk ▸ rfl)) with hk | hk
        · exact .inl ⟨h.top_strictMono hk, by simpa [tangleBoundaryPoint] using hk⟩
        · exact .inr ⟨h.top_strictMono hk, by simpa [tangleBoundaryPoint] using hk⟩
    simpa using key (e (i, b)) (e (j, b')) hf hne
  have hderiv : ∀ i b t, t ∈ Icc (0 : ℝ) 1 → slabEndParam b t < δ₀ →
      ∃ v : E, HasDerivWithinAt (shiftCurve e δ r γ (.inl i)) v (Icc 0 1) t ∧
        v 2 = endDir b * faceSign (e (i, b)) := by
    intro i b t ht hb
    have hlin : HasDerivAt (fun x => EuclideanSpace.single (2 : Fin 3)
        (faceSign (e (i, b)) * slabEndParam b x))
        (endDir b • EuclideanSpace.single 2 (faceSign (e (i, b)))) t := by
      simp only [single_two_mul]
      exact (hasDerivAt_slabEndParam b t).smul_const _
    have hw := ((contDiff_shiftWeight δ r b).differentiable (by simp) t).hasDerivAt.smul_const
      (tangleBoundaryPoint (e (i, b)) - γ (.inl i) ((b : ℕ) : ℝ))
    refine ⟨_, ((hlin.const_add (γ (.inl i) ((b : ℕ) : ℝ))).add hw).hasDerivWithinAt
      |>.congr_of_eventuallyEq ?_ (hwin i b t ht hb.le), ?_⟩
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((contDiff_slabEndParam b).continuous.continuousAt.eventually_lt continuousAt_const hb)]
        with x hx hx'
      exact hwin i b x hx hx'.le
    · simp [hbp]
  have hout : ∀ i t, t ∈ Icc (0 : ℝ) 1 → (∀ b, δ / 2 < slabEndParam b t) →
      shiftCurve e δ r γ (.inl i) =ᶠ[𝓝[Icc 0 1] t] γ (.inl i) := by
    intro i t ht hb
    filter_upwards [eventually_all.2 fun b => nhdsWithin_le_nhds (continuousAt_const.eventually_lt
      (contDiff_slabEndParam b).continuous.continuousAt (hb b))] with x hx
    exact shiftCurve_eq_self hδ fun b => (hx b).le
  refine
    { smooth := fun c => ?_
      smooth_field := h.smooth_field
      periodic := fun i => h.periodic i
      periodic_field := h.periodic_field
      independent := fun c t ht => ?_
      eq_imp := ?_
      arc_mem_slab := fun i t ht => ?_
      circle_mem_slab := fun i => h.circle_mem_slab i
      end_height := fun i b => by rw [hend]; simp [hbp]
      bottom_strictMono := fun j k hjk => ?_
      top_strictMono := fun j k hjk => ?_
      transverse := fun i b => ?_
      end_field := h.end_field }
  · rcases c with i | i
    · exact ContDiffOn.add (h.smooth (.inl i)) (ContDiffOn.sum fun b _ =>
        ((contDiff_shiftWeight δ r b).smul contDiff_const).contDiffOn)
    · exact h.smooth (.inr i)
  · rcases c with i | i
    · simp only [slabTimes, Sum.elim_inl] at ht ⊢
      by_cases hb : ∃ b, slabEndParam b t < δ₀
      · obtain ⟨b, hb⟩ := hb
        obtain ⟨v, hv', hv2⟩ := hderiv i b t ht hb
        rw [hv'.derivWithin (uniqueDiffOn_Icc_zero_one t ht), (hv i b t ht hb.le).2]
        refine linearIndependent_of_det ?_
        have h₂ : (sightVector : E) 2 = 0 ∧ (sightVector : E) 0 - (sightVector : E) 1 = 1 := by
          simp [sightVector]
        rw [h₂.1, h₂.2, hv2, zero_mul, sub_zero, mul_one]
        exact mul_ne_zero (left_ne_zero_of_mul_eq_one (endDir_mul_self b))
          (left_ne_zero_of_mul_eq_one (faceSign_mul_self _))
      · push Not at hb
        have h' := h.independent (.inl i) t ht
        simp only [slabTimes, Sum.elim_inl] at h'
        rwa [(hout i t ht fun b => by linarith [hb b]).derivWithin_eq
          (shiftCurve_eq_self hδ fun b => by linarith [hb b])]
    · exact h.independent (.inr i) t ht
  · -- injectivity
    have main : ∀ c, ∀ s ∈ slabTimes c, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ b, slabEndParam b t < δ / 2 →
        shiftCurve e δ r γ c s = shiftCurve e δ r γ (.inl i) t → c = .inl i ∧ s = t := by
      intro c s hs i t ht b hb he
      have hz2 := congrArg (fun x : E => x 2) he
      simp only [hz i b t ht (by linarith)] at hz2
      have h0 := (slabEndParam_mem_Icc (b := b) ht).1
      have hclose : ¬ shiftCurve e δ r γ c s 2 ∈ Icc c₀ (1 - c₀) := by
        rw [hz2]
        rcases e (i, b) with j | j <;> simp [tangleBoundaryPoint, faceSign] <;> intros <;> linarith
      rcases c with j | j
      · simp only [slabTimes, Sum.elim_inl] at hs
        by_cases hw : ∃ b', slabEndParam b' s < δ₀
        · obtain ⟨b', hb'⟩ := hw
          rw [hz j b' s hs hb'.le] at hz2
          have h0' := (slabEndParam_mem_Icc (b := b') hs).1
          have hx := congrArg (fun x : E => x 0) he
          simp only [hwin j b' s hs hb'.le,
            hwin i b t ht (show slabEndParam b t ≤ δ₀ by linarith)] at hx
          have hface : slabEndParam b' s = slabEndParam b t ∧
              faceSign (e (j, b')) = faceSign (e (i, b)) := by
            revert hz2
            rcases e (j, b') with k | k <;> rcases e (i, b) with k' | k' <;>
              simp [tangleBoundaryPoint, faceSign] <;> intros <;>
              (try constructor) <;> linarith
          have hw' : shiftWeight δ r b' s = shiftWeight δ r b t := by
            simp [shiftWeight, hface.1]
          have hx' : (1 - shiftWeight δ r b t) * γ (.inl j) ((b' : ℕ) : ℝ) 0 +
              shiftWeight δ r b t * tangleBoundaryPoint (e (j, b')) 0 =
              (1 - shiftWeight δ r b t) * γ (.inl i) ((b : ℕ) : ℝ) 0 +
              shiftWeight δ r b t * tangleBoundaryPoint (e (i, b)) 0 := by
            simp [hw'] at hx
            linarith
          have hwI : shiftWeight δ r b t ∈ Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg hr.1 (Real.smoothTransition.nonneg _),
              mul_le_one₀ hr.2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
          have hee : e (j, b') = e (i, b) := by
            by_contra hne
            rcases hord j b' i b hface.2 hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact absurd hx' (ne_of_lt (hmono j b' i b _ hwI h1 h2))
            · exact absurd hx' (ne_of_gt (hmono i b j b' _ hwI h1 h2))
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (e.injective hee)
          exact ⟨rfl, by simpa using congrArg (endTimeAt b') hface.1⟩
        · push Not at hw
          refine absurd ?_ hclose
          rw [shiftCurve_eq_self hδ fun b' => by linarith [hw b']]
          exact harc j s hs hw
      · exact absurd (hcirc j s) hclose
    have hsmall : ∀ i x, (∃ b, slabEndParam b x < δ / 2) ∨
        shiftCurve e δ r γ (.inl i) x = γ (.inl i) x := fun i x => by
      by_cases hb : ∃ b, slabEndParam b x < δ / 2
      · exact .inl hb
      · push Not at hb
        exact .inr (shiftCurve_eq_self hδ hb)
    intro c d s hs t ht he
    rcases c with i | i <;> rcases d with j | j
    · rcases hsmall j t with ⟨b, hb⟩ | hj
      · obtain ⟨e', rfl⟩ := main _ s hs j t ht b hb he
        exact ⟨e', .inl rfl⟩
      · rcases hsmall i s with ⟨b, hb⟩ | hi
        · obtain ⟨e', rfl⟩ := main _ t ht i s hs b hb he.symm
          exact ⟨e'.symm, .inl rfl⟩
        · exact h.eq_imp _ _ s hs t ht (by rw [← hi, ← hj, he])
    · rcases hsmall i s with ⟨b, hb⟩ | hi
      · exact absurd (main _ t ht i s hs b hb he.symm).1 (by simp)
      · exact h.eq_imp _ _ s hs t ht (by rw [← hi]; exact he)
    · rcases hsmall j t with ⟨b, hb⟩ | hj
      · exact absurd (main _ s hs j t ht b hb he).1 (by simp)
      · exact h.eq_imp _ _ s hs t ht (by rw [← hj]; exact he)
    · exact h.eq_imp _ _ s hs t ht he
  · by_cases hb : ∀ b, δ / 2 ≤ slabEndParam b t
    · rw [shiftCurve_eq_self hδ hb]
      exact h.arc_mem_slab i t ht
    push Not at hb
    obtain ⟨b, hb⟩ := hb
    rw [hz i b t (Ioo_subset_Icc_self ht) (by linarith)]
    have hs0 : 0 < slabEndParam b t := by
      have := ht.1; have := ht.2
      fin_cases b <;> norm_num [slabEndParam, endDir] <;> linarith
    rcases e (i, b) with j | j <;> simp [tangleBoundaryPoint, faceSign] <;> constructor <;> linarith
  · simp only [hend, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Prod.mk.eta, Equiv.apply_symm_apply]
    have h1 := hmono (e.symm (.inl j)).1 (e.symm (.inl j)).2 (e.symm (.inl k)).1
      (e.symm (.inl k)).2 r hr (h.bottom_strictMono hjk)
      (by simp [tangleBoundaryPoint]; exact_mod_cast hjk)
    simp only [Prod.mk.eta, Equiv.apply_symm_apply] at h1
    linarith
  · simp only [hend, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Prod.mk.eta, Equiv.apply_symm_apply]
    have h1 := hmono (e.symm (.inr j)).1 (e.symm (.inr j)).2 (e.symm (.inr k)).1
      (e.symm (.inr k)).2 r hr (h.top_strictMono hjk)
      (by simp [tangleBoundaryPoint]; exact_mod_cast hjk)
    simp only [Prod.mk.eta, Equiv.apply_symm_apply] at h1
    linarith
  · obtain ⟨v, hv', hv2⟩ := hderiv i b _ (hbI b) (by simp; linarith)
    rw [hv'.derivWithin (uniqueDiffOn_Icc_zero_one _ (hbI b)), hv2]
    rcases e (i, b) with j | j <;> fin_cases b <;> norm_num [faceSign, endDir]

/-- The curves continued beyond the unit interval by the vertical lines at the standard points. -/
def extendEnds (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m) (γ : Fin a ⊕ Fin l → ℝ → E) :
    Fin a ⊕ Fin l → ℝ → E
  | .inl i, t => if t < 0 then endLine (e (i, 0)) (slabEndParam 0 t)
      else if 1 < t then endLine (e (i, 1)) (slabEndParam 1 t) else γ (.inl i) t
  | .inr i, t => γ (.inr i) t

/-- The field continued beyond the unit interval by the line of sight. -/
def extendSlabField (W : Fin a ⊕ Fin l → ℝ → E) : Fin a ⊕ Fin l → ℝ → E
  | .inl i, t => if t < 0 then sightVector else if 1 < t then sightVector else W (.inl i) t
  | .inr i, t => W (.inr i) t

lemma extendEnds_eqOn (c : Fin a ⊕ Fin l) : EqOn (extendEnds e γ c) (γ c) (slabTimes c) := by
  rcases c with i | i
  · intro t ht
    simp [extendEnds, not_lt.2 ht.1, not_lt.2 ht.2]
  · intro t _
    rfl

lemma extendSlabField_eqOn (c : Fin a ⊕ Fin l) :
    EqOn (extendSlabField W c) (W c) (slabTimes c) := by
  rcases c with i | i
  · intro t ht
    simp [extendSlabField, not_lt.2 ht.1, not_lt.2 ht.2]
  · intro t _
    rfl

/-- A family on the line of times and parameters that is on the unit interval a smooth function
and constant near its edges is smooth once continued by these constants. -/
lemma contDiff_extension {f A B : ℝ × ℝ → E} (hf : ContDiffOn ℝ ∞ f (univ ×ˢ Icc (0 : ℝ) 1))
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) {η : ℝ} (hη : 0 < η) (hη1 : η < 1 / 2)
    (h0 : ∀ u, ∀ t ∈ Ico (0 : ℝ) η, f (u, t) = A (u, t))
    (h1 : ∀ u, ∀ t ∈ Ioc (1 - η) 1, f (u, t) = B (u, t)) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => if p.2 < 0 then A p else if 1 < p.2 then B p else f p := by
  refine contDiff_iff_contDiffAt.2 fun ⟨u, t⟩ => ?_
  rcases lt_or_ge t η with ht | ht
  · refine hA.contDiffAt.congr_of_eventuallyEq
      (eventually_of_mem ((isOpen_Iio.preimage continuous_snd).mem_nhds ht) fun p hp => ?_)
    have hp' : p.2 < η := hp
    dsimp only
    split_ifs with h h'
    · rfl
    · linarith
    · exact h0 p.1 p.2 ⟨not_lt.1 h, hp'⟩
  rcases lt_or_ge (1 - η) t with ht' | ht'
  · refine hB.contDiffAt.congr_of_eventuallyEq
      (eventually_of_mem ((isOpen_Ioi.preimage continuous_snd).mem_nhds ht') fun p hp => ?_)
    have hp' : 1 - η < p.2 := hp
    dsimp only
    split_ifs with h h'
    · linarith
    · rfl
    · exact h1 p.1 p.2 ⟨hp', not_lt.1 h'⟩
  have hmem : (univ ×ˢ Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) ∈ 𝓝 (u, t) :=
    (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, by linarith, by linarith⟩
  refine (hf.contDiffAt (mem_of_superset hmem (Set.prod_mono subset_rfl Ioo_subset_Icc_self))
    ).congr_of_eventuallyEq (eventually_of_mem hmem fun p hp => ?_)
  simp [not_lt.2 hp.2.1.le, not_lt.2 hp.2.2.le]

lemma contDiff_endLine (p : Fin n ⊕ Fin m) : ContDiff ℝ ∞ (endLine p) := by
  have h : endLine p = fun s => tangleBoundaryPoint p + s • EuclideanSpace.single 2 (faceSign p) :=
    funext fun s => by rw [endLine, single_two_mul]
  rw [h]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

lemma slabEndParam_le_of_abs {b : Fin 2} {t η : ℝ} (h : |t - ((b : ℕ) : ℝ)| < η) :
    slabEndParam b t ≤ η := by
  refine (le_abs_self _).trans ?_
  rw [slabEndParam, abs_mul, show |endDir b| = 1 by fin_cases b <;> norm_num [endDir], one_mul]
  exact h.le

/-- The band is straight within some distance of its ends on the unit interval. -/
def IsStraightNear (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m) (γ W : Fin a ⊕ Fin l → ℝ → E) : Prop :=
  ∃ η > (0 : ℝ), ∀ i (b : Fin 2), ∀ t ∈ Icc (0 : ℝ) 1, |t - ((b : ℕ) : ℝ)| < η →
    γ (.inl i) t = endLine (e (i, b)) (slabEndParam b t) ∧ W (.inl i) t = sightVector

lemma IsStraightBand.straightNear (h : IsStraightBand e γ W) : IsStraightNear e γ W := by
  obtain ⟨η, hη, hs⟩ := h.straight
  exact ⟨η, hη, fun i b t _ => hs i b t⟩

lemma IsStraightNear.congr {γ' W' : Fin a ⊕ Fin l → ℝ → E} (h : IsStraightNear e γ W)
    (hγ : ∀ c, EqOn (γ' c) (γ c) (slabTimes c)) (hW : ∀ c, EqOn (W' c) (W c) (slabTimes c)) :
    IsStraightNear e γ' W' := by
  obtain ⟨η, hη, hs⟩ := h
  exact ⟨η, hη, fun i b t ht h' => by rw [hγ (.inl i) ht, hW (.inl i) ht]; exact hs i b t ht h'⟩

/-- A band that is straight near its ends is not moved by a narrow blend. -/
lemma IsStraightNear.vertical_eq (h : IsStraightNear e γ W) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∀ r : ℝ, ∀ c, EqOn (verticalCurve e ε r γ c) (γ c) (slabTimes c) ∧
      EqOn (verticalField ε r W c) (W c) (slabTimes c) := by
  obtain ⟨η, hη, hs⟩ := h
  have hbI : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  filter_upwards [Ioo_mem_nhdsGT (lt_min hη (half_pos one_pos))] with ε hε r c
  have hε0 : 0 < ε := hε.1
  have hεη : ε < η := hε.2.trans_le (min_le_left _ _)
  rcases c with i | i
  · have key : ∀ t ∈ Icc (0 : ℝ) 1, verticalCurve e ε r γ (.inl i) t = γ (.inl i) t ∧
        verticalField ε r W (.inl i) t = W (.inl i) t := by
      intro t ht
      by_cases hb : ∀ b, ε ≤ slabEndParam b t
      · exact verticalCurve_eq_self hε0 hb
      push Not at hb
      obtain ⟨b, hb⟩ := hb
      have hlt : slabEndParam b t ≤ 1 - ε := by
        linarith [hε.2.trans_le (min_le_right η (1 / 2))]
      obtain ⟨e₁, e₂⟩ := verticalCurve_eq_of_lt (e := e) (γ := γ) (W := W) (r := r) (i := i) hε0 hlt
      have habs : |t - ((b : ℕ) : ℝ)| < η := by
        have h0 := (slabEndParam_mem_Icc (b := b) ht).1
        fin_cases b <;> norm_num [slabEndParam, endDir] at hb h0 ⊢
        · rw [abs_of_nonneg ht.1]; linarith
        · rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]; linarith
      obtain ⟨h1, h2⟩ := hs i b t ht habs
      obtain ⟨h3, -⟩ := hs i b ((b : ℕ) : ℝ) (hbI b) (by simpa using hη)
      rw [e₁, e₂, h2, h1, h3]
      simp [endLine]
    exact ⟨fun t ht => (key t ht).1, fun t ht => (key t ht).2⟩
  · exact ⟨fun t _ => rfl, fun t _ => rfl⟩

/-- A band that is straight near its ends is not moved by a shift. -/
lemma IsStraightNear.shift_eq (h : IsStraightNear e γ W) (δ r : ℝ) (c : Fin a ⊕ Fin l) :
    EqOn (shiftCurve e δ r γ c) (γ c) (slabTimes c) := by
  obtain ⟨η, hη, hs⟩ := h
  rcases c with i | i
  · intro t _
    show γ (.inl i) t + ∑ b : Fin 2, shiftWeight δ r b t •
      (tangleBoundaryPoint (e (i, b)) - γ (.inl i) ((b : ℕ) : ℝ)) = γ (.inl i) t
    rw [Finset.sum_eq_zero fun b _ => ?_, add_zero]
    rw [(hs i b ((b : ℕ) : ℝ) (by fin_cases b <;> simp) (by simpa using hη)).1]
    simp [endLine]
  · exact fun t _ => rfl

namespace IsSlabFamily

variable {F G : Fin a ⊕ Fin l → ℝ × ℝ → E}

lemma contDiffOn_verticalCurve (h : IsSlabFamily e F G) {ε : ℝ} (hε : 0 < ε) {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (c : Fin a ⊕ Fin l) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => verticalCurve e ε (ψ p.1) (fun c t => F c (φ p.1, t)) c p.2)
        (univ ×ˢ slabTimes c) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => verticalField ε (ψ p.1) (fun c t => G c (φ p.1, t)) c p.2)
        (univ ×ˢ slabTimes c) := by
  have hm : ContDiff ℝ ∞ fun p : ℝ × ℝ => (φ p.1, p.2) := (hφ.comp contDiff_fst).prodMk contDiff_snd
  rcases c with i | i
  · have hI : MapsTo (fun p : ℝ × ℝ => (φ p.1, p.2)) (univ ×ˢ slabTimes (a := a) (l := l) (.inl i))
        (univ ×ˢ slabTimes (a := a) (l := l) (.inl i)) := fun p hp => ⟨mem_univ _, hp.2⟩
    have h1 := (h.smooth (.inl i)).comp hm.contDiffOn hI
    have h2 := (h.smooth_field (.inl i)).comp hm.contDiffOn hI
    have hend : ∀ b : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F (.inl i) (φ p.1, ((b : ℕ) : ℝ)))
        (univ ×ˢ slabTimes (a := a) (l := l) (.inl i)) := fun b =>
      (h.smooth (.inl i)).comp ((hφ.comp contDiff_fst).prodMk contDiff_const).contDiffOn
        fun p _ => ⟨mem_univ _, by fin_cases b <;> simp [slabTimes]⟩
    have hw : ∀ b : Fin 2, ContDiff ℝ ∞ fun p : ℝ × ℝ => endWeight ε (ψ p.1) b p.2 := fun b =>
      (hψ.comp contDiff_fst).mul
        (((contDiff_slowCutoff hε).comp (contDiff_slabEndParam b)).comp contDiff_snd)
    refine ⟨h1.add (ContDiffOn.sum fun b _ => (hw b).contDiffOn.smul
      (((hend b).add (ContDiff.contDiffOn ?_)).sub h1)),
      h2.add (ContDiffOn.sum fun b _ => (hw b).contDiffOn.smul (contDiffOn_const.sub h2))⟩
    simp only [single_two_mul]
    exact ((contDiff_slabEndParam b).comp contDiff_snd).smul contDiff_const
  · exact ⟨(h.smooth (.inr i)).comp hm.contDiffOn fun p hp => ⟨mem_univ _, hp.2⟩,
      (h.smooth_field (.inr i)).comp hm.contDiffOn fun p hp => ⟨mem_univ _, hp.2⟩⟩

lemma contDiffOn_shiftCurve (h : IsSlabFamily e F G) (δ : ℝ) {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (c : Fin a ⊕ Fin l) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => shiftCurve e δ (ψ p.1) (fun c t => F c (φ p.1, t)) c p.2)
      (univ ×ˢ slabTimes c) := by
  have hm : ContDiff ℝ ∞ fun p : ℝ × ℝ => (φ p.1, p.2) := (hφ.comp contDiff_fst).prodMk contDiff_snd
  rcases c with i | i
  · refine ((h.smooth (.inl i)).comp hm.contDiffOn fun p hp => ⟨mem_univ _, hp.2⟩).add
      (ContDiffOn.sum fun b _ => ((hψ.comp contDiff_fst).mul
        ((Real.smoothTransition.contDiff.comp (contDiff_const.sub
          ((contDiff_const.mul (contDiff_slabEndParam b)).div_const δ))).comp
            contDiff_snd)).contDiffOn.smul
      (contDiffOn_const.sub ((h.smooth (.inl i)).comp
        ((hφ.comp contDiff_fst).prodMk contDiff_const).contDiffOn fun p _ => ⟨mem_univ _, ?_⟩)))
    fin_cases b <;> simp [slabTimes]
  · exact (h.smooth (.inr i)).comp hm.contDiffOn fun p hp => ⟨mem_univ _, hp.2⟩

/-- Outside windows at the ends a family keeps away from the faces, uniformly in compact times. -/
lemma exists_faceDistance (h : IsSlabFamily e F G) {η : ℝ} (hη : 0 < η) :
    ∃ c₀ > 0, ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (∀ b, η ≤ slabEndParam b t) →
        F (.inl i) (u, t) 2 ∈ Icc c₀ (1 - c₀)) ∧
      ∀ i t, F (.inr i) (u, t) 2 ∈ Icc c₀ (1 - c₀) := by
  let J : Fin a ⊕ Fin l → Set ℝ :=
    Sum.elim (fun _ => {t | t ∈ Icc (0 : ℝ) 1 ∧ ∀ b, η ≤ slabEndParam b t}) fun _ => Icc 0 1
  have hJ : ∀ c, IsCompact (J c) ∧ J c ⊆ Icc (0 : ℝ) 1 ∧
      ∀ u, ∀ t ∈ J c, F c (u, t) 2 ∈ Ioo (0 : ℝ) 1 := by
    rintro (i | i)
    · refine ⟨isCompact_Icc.inter_right ?_, fun t ht => ht.1, fun u t ht => ?_⟩
      · show IsClosed {t : ℝ | ∀ b, η ≤ slabEndParam b t}
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun b =>
            isClosed_le continuous_const (contDiff_slabEndParam b).continuous
      · have h0 := ht.2 0
        have h1 := ht.2 1
        norm_num [slabEndParam, endDir] at h0 h1
        exact (h.band u).arc_mem_slab i t ⟨by linarith, by linarith⟩
    · exact ⟨isCompact_Icc, subset_rfl, fun u t _ => (h.band u).circle_mem_slab i t⟩
  have key : ∀ c, ∀ᶠ c₀ in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ J c,
      F c x 2 ∈ Icc c₀ (1 - c₀) := by
    intro c
    set K := Icc (0 : ℝ) 1 ×ˢ J c
    have hK : IsCompact K := isCompact_Icc.prod (hJ c).1
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact .of_forall fun c₀ x hx => by simp [hKe] at hx
    have hcont : ContinuousOn (fun x => F c x 2) K :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn
        ((h.smooth c).continuousOn.mono fun x hx =>
          ⟨mem_univ _, Icc_subset_slabTimes c ((hJ c).2.1 hx.2)⟩))
    obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hKne hcont
    obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hKne hcont
    have hxy : 0 < min (F c x 2) (1 - F c y 2) :=
      lt_min ((hJ c).2.2 x.1 x.2 hx.2).1 (sub_pos.2 ((hJ c).2.2 y.1 y.2 hy.2).2)
    filter_upwards [Ioo_mem_nhdsGT hxy] with c₀ hc₀ z hz
    have := hc₀.2.trans_le (min_le_left _ _)
    have := hc₀.2.trans_le (min_le_right _ _)
    exact ⟨by linarith [isMinOn_iff.1 hmin z hz], by linarith [isMaxOn_iff.1 hmax z hz]⟩
  obtain ⟨c₀, hc, hc₀⟩ := ((eventually_all.2 key).and eventually_mem_nhdsWithin).exists
  refine ⟨c₀, hc₀, fun u hu => ⟨fun i t ht hb => hc (.inl i) (u, t) ⟨hu, ht, hb⟩, fun i t => ?_⟩⟩
  have e₁ : F (.inr i) (u, t) = F (.inr i) (u, Int.fract t) := by
    rw [← Int.self_sub_floor]
    simpa using (((h.band u).periodic i).sub_int_mul_eq ⌊t⌋ (x := t)).symm
  rw [e₁]
  exact hc (.inr i) (u, Int.fract t) ⟨hu, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

/-- A smooth family is made vertical near its ends, with times taken through a smooth step. The
members at the times `0` and `1` change by homotopies, and stay if they are straight near their
ends. -/
theorem exists_verticalised_family (h : IsSlabFamily e F G) :
    ∃ (A B : Fin a ⊕ Fin l → ℝ × ℝ → E) (δ₀ : ℝ), IsSlabFamily e A B ∧
      (0 < δ₀ ∧ δ₀ ≤ 1 / 4) ∧
      (∀ u, IsVerticalNear e δ₀ (fun c t => A c (u, t)) fun c t => B c (u, t)) ∧
      ∀ u₀ ∈ ({0, 1} : Set ℝ),
        SlabHomotopic e (fun c t => F c (u₀, t), fun c t => G c (u₀, t))
            (fun c t => A c (u₀, t), fun c t => B c (u₀, t)) ∧
          (IsStraightNear e (fun c t => F c (u₀, t)) (fun c t => G c (u₀, t)) →
            ∀ c, ∀ t ∈ slabTimes c, A c (u₀, t) = F c (u₀, t) ∧ B c (u₀, t) = G c (u₀, t)) := by
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσI : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have z : σ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have o : σ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hst : ∀ u₀ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsStraightNear e (fun c t => F c (u₀, t)) (fun c t => G c (u₀, t)) → ∀ r : ℝ, ∀ c,
        EqOn (verticalCurve e ε r (fun c t => F c (u₀, t)) c)
            (fun t => F c (u₀, t)) (slabTimes c) ∧
          EqOn (verticalField ε r (fun c t => G c (u₀, t)) c) (fun t => G c (u₀, t))
            (slabTimes c) := fun u₀ => by
    by_cases hs : IsStraightNear e (fun c t => F c (u₀, t)) fun c t => G c (u₀, t)
    · exact hs.vertical_eq.mono fun ε hε _ => hε
    · exact .of_forall fun ε hs' => absurd hs' hs
  obtain ⟨ε, ⟨⟨hε, hε4⟩, hε0⟩, hS0, hS1⟩ := ((h.eventually_verticalised.and (show ∀ᶠ ε in
    𝓝[>] (0 : ℝ), ε ≤ 1 / 4 from nhdsWithin_le_nhds (eventually_le_nhds (by norm_num)))).and
      eventually_mem_nhdsWithin |>.and ((hst 0).and (hst 1))).exists
  set A : Fin a ⊕ Fin l → ℝ × ℝ → E := fun c p =>
    verticalCurve e ε 1 (fun c t => F c (σ p.1, t)) c p.2
  set B : Fin a ⊕ Fin l → ℝ × ℝ → E := fun c p =>
    verticalField ε 1 (fun c t => G c (σ p.1, t)) c p.2
  have hδ₀ : 0 < slowRadius ε ∧ slowRadius ε ≤ 1 / 4 :=
    ⟨slowRadius_pos hε0, by linarith [slowRadius_lt (ε := ε) hε0]⟩
  refine ⟨A, B, slowRadius ε,
    ⟨fun c => (h.contDiffOn_verticalCurve hε0 hσ (contDiff_const (c := (1 : ℝ))) c).1,
      fun c => (h.contDiffOn_verticalCurve hε0 hσ (contDiff_const (c := (1 : ℝ))) c).2,
      fun u => hε (σ u) (hσI u) 1 ⟨zero_le_one, le_rfl⟩⟩, hδ₀, fun u i b t ht hb => ?_,
    fun u₀ hu₀ => ?_⟩
  · exact isVerticalNear_verticalCurve (γ := fun c t => F c (σ u, t))
      (W := fun c t => G c (σ u, t)) hε0 hε4 i b t ht hb
  have hu : σ u₀ = u₀ := by rcases hu₀ with rfl | rfl <;> assumption
  have huI : u₀ ∈ Icc (0 : ℝ) 1 := hu ▸ hσI u₀
  refine ⟨⟨fun c p => verticalCurve e ε (σ p.1) (fun c t => F c (u₀, t)) c p.2,
      fun c p => verticalField ε (σ p.1) (fun c t => G c (u₀, t)) c p.2,
      ⟨fun c => (h.contDiffOn_verticalCurve hε0 contDiff_const hσ c).1,
        fun c => (h.contDiffOn_verticalCurve hε0 contDiff_const hσ c).2,
        fun u => hε u₀ huI (σ u) (hσI u)⟩, fun c t _ => ?_⟩, fun hs c t ht => ?_⟩
  · rcases c with i | i <;> simp [A, B, hu, z, o, verticalCurve, verticalField, endWeight]
  · have key : ∀ r : ℝ, ∀ c,
        EqOn (verticalCurve e ε r (fun c t => F c (u₀, t)) c) (fun t => F c (u₀, t))
            (slabTimes c) ∧
          EqOn (verticalField ε r (fun c t => G c (u₀, t)) c) (fun t => G c (u₀, t))
            (slabTimes c) := by
      rcases hu₀ with rfl | rfl
      exacts [hS0 hs, hS1 hs]
    show verticalCurve e ε 1 (fun c t => F c (σ u₀, t)) c t = _ ∧
      verticalField ε 1 (fun c t => G c (σ u₀, t)) c t = _
    rw [hu]
    exact ⟨(key 1 c).1 ht, (key 1 c).2 ht⟩

/-- A family vertical near its ends is moved to the standard points, with times taken through a
smooth step. The members at the times `0` and `1` change by homotopies, and stay if they are
straight near their ends. -/
theorem exists_standardised_family (h : IsSlabFamily e F G) {δ₀ : ℝ} (hδ₀ : 0 < δ₀ ∧ δ₀ ≤ 1 / 4)
    (hvert : ∀ u, IsVerticalNear e δ₀ (fun c t => F c (u, t)) fun c t => G c (u, t)) :
    ∃ (S V : Fin a ⊕ Fin l → ℝ × ℝ → E) (η : ℝ), IsSlabFamily e S V ∧ (0 < η ∧ η < 1 / 2) ∧
      (∀ u i b t, t ∈ Icc (0 : ℝ) 1 → slabEndParam b t ≤ η →
        S (.inl i) (u, t) = endLine (e (i, b)) (slabEndParam b t) ∧
          V (.inl i) (u, t) = sightVector) ∧
      ∀ u₀ ∈ ({0, 1} : Set ℝ),
        SlabHomotopic e (fun c t => F c (u₀, t), fun c t => G c (u₀, t))
            (fun c t => S c (u₀, t), fun c t => V c (u₀, t)) ∧
          (IsStraightNear e (fun c t => F c (u₀, t)) (fun c t => G c (u₀, t)) →
            ∀ c, ∀ t ∈ slabTimes c, S c (u₀, t) = F c (u₀, t) ∧ V c (u₀, t) = G c (u₀, t)) := by
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσI : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have z : σ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have o : σ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  obtain ⟨c₀, hc₀, hfar⟩ := h.exists_faceDistance hδ₀.1
  set δ := min δ₀ c₀
  have hδ : 0 < δ ∧ δ ≤ δ₀ ∧ δ / 2 < c₀ :=
    ⟨lt_min hδ₀.1 hc₀, min_le_left _ _, by linarith [min_le_right δ₀ c₀]⟩
  have hshift : ∀ u ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1,
      IsSlabBand e (shiftCurve e δ r fun c t => F c (u, t)) fun c t => G c (u, t) :=
    fun u hu r hr => (h.band u).shifted (hvert u) hδ₀.2 hδ.1 hδ.2.1 hδ.2.2 (hfar u hu).1
      (hfar u hu).2 hr
  refine ⟨fun c p => shiftCurve e δ 1 (fun c t => F c (σ p.1, t)) c p.2,
    fun c p => G c (σ p.1, p.2), δ / 4,
    ⟨fun c => h.contDiffOn_shiftCurve δ hσ (contDiff_const (c := (1 : ℝ))) c, fun c =>
      (h.smooth_field c).comp ((hσ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
        fun p hp => ⟨mem_univ _, hp.2⟩,
      fun u => hshift (σ u) (hσI u) 1 ⟨zero_le_one, le_rfl⟩⟩,
    ⟨by linarith [hδ.1], by linarith [hδ₀.2, hδ.2.1]⟩, fun u i b t ht hb => ?_, fun u₀ hu₀ => ?_⟩
  · obtain ⟨h1, h2⟩ := hvert (σ u) i b t ht (by linarith [hδ.1, hδ.2.1])
    refine ⟨?_, h2⟩
    show shiftCurve e δ 1 (fun c t => F c (σ u, t)) (.inl i) t = _
    rw [shiftCurve_eq_of_lt hδ.1 (by linarith [hδ₀.2, hδ.2.1]), shiftWeight_eq hδ.1 hb]
    simp only [h1, endLine]
    rw [one_smul]
    abel
  have hu : σ u₀ = u₀ := by rcases hu₀ with rfl | rfl <;> assumption
  have huI : u₀ ∈ Icc (0 : ℝ) 1 := hu ▸ hσI u₀
  refine ⟨⟨fun c p => shiftCurve e δ (σ p.1) (fun c t => F c (u₀, t)) c p.2,
      fun c p => G c (u₀, p.2),
      ⟨fun c => h.contDiffOn_shiftCurve δ contDiff_const hσ c, fun c =>
        (h.smooth_field c).comp (contDiff_const.prodMk contDiff_snd).contDiffOn
          fun p hp => ⟨mem_univ _, hp.2⟩,
        fun u => hshift u₀ huI (σ u) (hσI u)⟩, fun c t _ => ?_⟩, fun hs c t ht => ?_⟩
  · rcases c with i | i <;> simp [hu, z, o, shiftCurve, shiftWeight]
  · simp only [hu]
    exact ⟨hs.shift_eq δ 1 c ht, trivial⟩

/-- A smooth family is straightened into a globally smooth family of straight bands, homotopic to
it at the times `0` and `1` and equal to it there where it is straight near its ends. -/
theorem exists_straightened (h : IsSlabFamily e F G) :
    ∃ F' G' : Fin a ⊕ Fin l → ℝ × ℝ → E, (∀ c, ContDiff ℝ ∞ (F' c)) ∧ (∀ c, ContDiff ℝ ∞ (G' c)) ∧
      (∃ η > (0 : ℝ), ∀ u i (b : Fin 2) t, |t - ((b : ℕ) : ℝ)| < η →
        F' (.inl i) (u, t) = endLine (e (i, b)) (slabEndParam b t) ∧
          G' (.inl i) (u, t) = sightVector) ∧
      (∀ u, IsStraightBand e (fun c t => F' c (u, t)) fun c t => G' c (u, t)) ∧
      ∀ u₀ ∈ ({0, 1} : Set ℝ),
        SlabHomotopic e (fun c t => F c (u₀, t), fun c t => G c (u₀, t))
            (fun c t => F' c (u₀, t), fun c t => G' c (u₀, t)) ∧
          (IsStraightNear e (fun c t => F c (u₀, t)) (fun c t => G c (u₀, t)) →
            ∀ c, ∀ t ∈ slabTimes c, F' c (u₀, t) = F c (u₀, t) ∧ G' c (u₀, t) = G c (u₀, t)) := by
  obtain ⟨A, B, δ₀, hA, hδ₀, hvert, hAe⟩ := h.exists_verticalised_family
  obtain ⟨S, V, η, hS, hη, hwin, hSe⟩ := hA.exists_standardised_family hδ₀ hvert
  set F' : Fin a ⊕ Fin l → ℝ × ℝ → E := fun c p => extendEnds e (fun c t => S c (p.1, t)) c p.2
  set G' : Fin a ⊕ Fin l → ℝ × ℝ → E := fun c p => extendSlabField (fun c t => V c (p.1, t)) c p.2
  have hIco : ∀ t ∈ Ico (0 : ℝ) η, t ∈ Icc (0 : ℝ) 1 ∧ slabEndParam 0 t ≤ η := fun t ht => by
    norm_num [slabEndParam, endDir]
    exact ⟨⟨ht.1, by linarith [ht.2, hη.2]⟩, ht.2.le⟩
  have hIoc : ∀ t ∈ Ioc (1 - η) 1, t ∈ Icc (0 : ℝ) 1 ∧ slabEndParam 1 t ≤ η := fun t ht => by
    norm_num [slabEndParam, endDir]
    exact ⟨⟨by linarith [ht.1, hη.2], ht.2⟩, by linarith [ht.1]⟩
  have hF' : ∀ c, ContDiff ℝ ∞ (F' c) := by
    rintro (i | i)
    · exact contDiff_extension (hS.smooth (.inl i))
        ((contDiff_endLine (e (i, 0))).comp ((contDiff_slabEndParam 0).comp contDiff_snd))
        ((contDiff_endLine (e (i, 1))).comp ((contDiff_slabEndParam 1).comp contDiff_snd)) hη.1 hη.2
        (fun u t ht => (hwin u i 0 t (hIco t ht).1 (hIco t ht).2).1)
        (fun u t ht => (hwin u i 1 t (hIoc t ht).1 (hIoc t ht).2).1)
    · exact contDiffOn_univ.1 ((hS.smooth (.inr i)).mono fun x _ => ⟨mem_univ _, mem_univ _⟩)
  have hG' : ∀ c, ContDiff ℝ ∞ (G' c) := by
    rintro (i | i)
    · exact contDiff_extension (hS.smooth_field (.inl i)) contDiff_const contDiff_const hη.1 hη.2
        (fun u t ht => (hwin u i 0 t (hIco t ht).1 (hIco t ht).2).2)
        (fun u t ht => (hwin u i 1 t (hIoc t ht).1 (hIoc t ht).2).2)
    · exact contDiffOn_univ.1
        ((hS.smooth_field (.inr i)).mono fun x _ => ⟨mem_univ _, mem_univ _⟩)
  have hw : ∀ u i (b : Fin 2) t, |t - ((b : ℕ) : ℝ)| < η →
      F' (.inl i) (u, t) = endLine (e (i, b)) (slabEndParam b t) ∧
        G' (.inl i) (u, t) = sightVector := by
    intro u i b t ht
    have ht' := abs_lt.1 ht
    show extendEnds e (fun c t => S c (u, t)) (.inl i) t = _ ∧
      extendSlabField (fun c t => V c (u, t)) (.inl i) t = _
    simp only [extendEnds, extendSlabField]
    obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at ht'
      simp only [if_neg (show ¬ 1 < t by linarith [hη.2])]
      by_cases h0 : t < 0
      · simp [h0]
      · simp only [if_neg h0]
        exact hwin u i 0 t ⟨not_lt.1 h0, by linarith [hη.2]⟩ (hIco t ⟨not_lt.1 h0, ht'.2⟩).2
    · simp only [Fin.val_one, Nat.cast_one] at ht'
      simp only [if_neg (show ¬ t < 0 by linarith [hη.2])]
      by_cases h1 : 1 < t
      · simp [h1]
      · simp only [if_neg h1]
        exact hwin u i 1 t ⟨by linarith [hη.2], not_lt.1 h1⟩
          (hIoc t ⟨by linarith, not_lt.1 h1⟩).2
  have hcs : ∀ u, ContDiff ℝ ∞ fun t : ℝ => ((u, t) : ℝ × ℝ) := fun u =>
    contDiff_const.prodMk contDiff_id
  have hband : ∀ u, IsSlabBand e (fun c t => F' c (u, t)) fun c t => G' c (u, t) := fun u =>
    (hS.band u).congr (fun c => extendEnds_eqOn (γ := fun c t => S c (u, t)) c)
      fun c => extendSlabField_eqOn (W := fun c t => V c (u, t)) c
  refine ⟨F', G', hF', hG', ⟨η, hη.1, hw⟩, fun u =>
    ⟨hband u, fun c => (hF' c).comp (hcs u), fun c => (hG' c).comp (hcs u),
      η, hη.1, fun i b t ht => hw u i b t ht⟩, fun u₀ hu₀ => ?_⟩
  obtain ⟨hh₁, hst₁⟩ := hAe u₀ hu₀
  obtain ⟨hh₂, hst₂⟩ := hSe u₀ hu₀
  refine ⟨hh₁.trans (hh₂.trans (SlabHomotopic.of_eqOn (hS.band u₀)
    (fun c => extendEnds_eqOn (γ := fun c t => S c (u₀, t)) c)
      fun c => extendSlabField_eqOn (W := fun c t => V c (u₀, t)) c)), fun hs c t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hst₁ hs c t ht
  obtain ⟨h3, h4⟩ := hst₂
    (hs.congr (fun c t ht => (hst₁ hs c t ht).1) fun c t ht => (hst₁ hs c t ht).2) c t ht
  exact ⟨(extendEnds_eqOn c ht).trans (h3.trans h1),
      (extendSlabField_eqOn c ht).trans (h4.trans h2)⟩

end IsSlabFamily

/-- Every slab band is homotopic to a straight one. -/
theorem IsSlabBand.exists_straight (h : IsSlabBand e γ W) :
    ∃ γ' W', IsStraightBand e γ' W' ∧ SlabHomotopic e (γ, W) (γ', W') := by
  obtain ⟨F, G, hF, h0⟩ := SlabHomotopic.refl (p := (γ, W)) (e := e) h
  obtain ⟨F', G', -, -, -, hs, hh⟩ := hF.exists_straightened
  refine ⟨_, _, hs 0, SlabHomotopic.trans ?_ (hh 0 (by simp)).1⟩
  exact SlabHomotopic.of_eqOn h (fun c t ht => (h0 c t ht).1.1) fun c t ht => (h0 c t ht).1.2

/-- Two homotopic straight bands are the ends of a straight framed motion of the first tangle. -/
theorem SlabHomotopic.exists_motion {p q : (Fin a ⊕ Fin l → ℝ → E) × (Fin a ⊕ Fin l → ℝ → E)}
    (hp : IsStraightBand e p.1 p.2) (hq : IsStraightBand e q.1 q.2) (h : SlabHomotopic e p q) :
    ∃ (G : hp.tangle.Motion) (W : hp.tangle.Component → ℝ × ℝ → E) (η : ℝ)
      (v : Fin hp.tangle.numArcs × Fin 2 → ℝ), G.IsStraight η v ∧ G.IsFramed η W ∧
      ∀ c, ∀ t ∈ slabTimes c,
        (G.curve c (0, t) = p.1 c t ∧ W c (0, t) = p.2 c t) ∧
          G.curve c (1, t) = q.1 c t ∧ W c (1, t) = q.2 c t := by
  obtain ⟨F, K, hF, hpq⟩ := h
  obtain ⟨F', K', hF', hK', ⟨η₀, hη₀, hwin⟩, hs, hh⟩ := hF.exists_straightened
  have hmem : ∀ u, IsStraightBand e (fun c t => F' c (u, t)) fun c t => K' c (u, t) := hs
  have hsub : ∀ u c, ∀ t ∈ slabTimes c,
      deriv (fun t => F' c (u, t)) t = derivWithin (fun t => F' c (u, t)) (slabTimes c) t :=
    fun u c t ht => ((hmem u).derivWithin_eq c ht).symm
  let G : hp.tangle.Motion :=
    { curve := F'
      contDiff := hF'
      admits := fun u _ =>
        { contDiff := fun c => (hmem u).contDiff c
          periodic := fun i => (hmem u).periodic i
          deriv_ne_zero := fun c t ht => (hsub u c t (Icc_subset_slabTimes c ht)).trans_ne
            ((hmem u).deriv_ne_zero c (Icc_subset_slabTimes c ht))
          eq_imp := fun c d s hs' t ht he => by
            obtain ⟨hcd, h'⟩ := (hmem u).eq_imp c d s (Icc_subset_slabTimes c hs') t
              (Icc_subset_slabTimes d ht) he
            refine ⟨hcd, ?_⟩
            rcases h' with rfl | ⟨⟨i, rfl⟩, j, rfl⟩
            · exact ⟨0, Tangle.isPeriod_zero, by simp⟩
            · exact ⟨j, trivial, rfl⟩
          arc_mem_slab := fun i => (hmem u).arc_mem_slab i
          circle_mem_slab := fun i => (hmem u).circle_mem_slab i
          arc_endpoint := fun i b => (hmem u).tangle.arc_endpoint i b
          vertical := fun i b => (hmem u).tangle.vertical_near_endpoint i b }
      fixed := by
        refine ⟨η₀, hη₀, fun i u _ t ht hor => ?_⟩
        rcases hor with h0 | h1
        · have hb : |t - (((0 : Fin 2) : ℕ) : ℝ)| < η₀ := by
            simpa [abs_of_nonneg ht.1] using h0
          exact (hwin u i 0 t hb).1.trans (hwin 0 i 0 t hb).1.symm
        · have hb : |t - (((1 : Fin 2) : ℕ) : ℝ)| < η₀ := by
            simp only [Fin.val_one, Nat.cast_one]
            rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
            linarith
          exact (hwin u i 1 t hb).1.trans (hwin 0 i 1 t hb).1.symm }
  set v : Fin hp.tangle.numArcs × Fin 2 → ℝ := fun x => faceSign (e x) * endDir x.2
  obtain ⟨η₁, hη₁⟩ := G.exists_isStraight hη₀ (v := v)
    (fun x => mul_ne_zero (left_ne_zero_of_mul_eq_one (faceSign_mul_self _))
      (left_ne_zero_of_mul_eq_one (endDir_mul_self _)))
    (fun i b u t ht => by
      refine (hwin u i b t ht).1.trans ?_
      show endLine (e (i, b)) (slabEndParam b t) = tangleBoundaryPoint (e (i, b)) + _
      simp [endLine, slabEndParam, v, mul_assoc]
      rfl)
  refine ⟨G, K', min η₀ η₁, v, ?_, ⟨hK', fun u _ => ?_⟩, fun c t ht => ?_⟩
  · exact
    { pos := lt_min hη₀ hη₁.pos
      lt := (min_le_right _ _).trans_lt hη₁.lt
      velocity_ne := hη₁.velocity_ne
      curve_eq := fun i b u t h => hη₁.curve_eq i b u t (h.trans_le (min_le_right _ _))
      eq_of_plane_eq := fun u hu i b t ht h =>
        hη₁.eq_of_plane_eq u hu i b t ht (h.trans_le (min_le_right _ _)) }
  · exact ⟨fun c => (hmem u).contDiff_field c, fun i => (hmem u).periodic_field i,
      fun c t ht r => hsub u c t (Icc_subset_slabTimes c ht) ▸
        (hmem u).ne_smul c (Icc_subset_slabTimes c ht) r,
      fun i b t h => (hwin u i b t (h.trans_le (min_le_left _ _))).2⟩
  · have h0 := (hh 0 (by simp)).2 (hp.straightNear.congr (fun c t ht => (hpq c t ht).1.1)
      fun c t ht => (hpq c t ht).1.2) c t ht
    have h1 := (hh 1 (by simp)).2 (hq.straightNear.congr (fun c t ht => (hpq c t ht).2.1)
      fun c t ht => (hpq c t ht).2.2) c t ht
    exact ⟨⟨h0.1.trans (hpq c t ht).1.1, h0.2.trans (hpq c t ht).1.2⟩,
      h1.1.trans (hpq c t ht).2.1, h1.2.trans (hpq c t ht).2.2⟩

end Canon
