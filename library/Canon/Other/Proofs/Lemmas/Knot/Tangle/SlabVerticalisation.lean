import Canon.Other.Proofs.Lemmas.Analysis.SlopeWithin
import Canon.Other.Proofs.Lemmas.Analysis.SlowCutoff
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBand
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.Openness

/-!
# Making slab bands vertical near their ends

Near each end a band is blended, with a cutoff of small logarithmic slope, into the vertical line
through the end run through with unit speed, and its field into the line of sight. For small widths
of the cutoff every stage of the blend is a slab band, uniformly in a smooth family.
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ}

/-- The parameter with a given distance from an end. -/
def endTimeAt (b : Fin 2) (s : ℝ) : ℝ := ((b : ℕ) : ℝ) + endDir b * s

@[simp] lemma slabEndParam_endTimeAt (b : Fin 2) (s : ℝ) : slabEndParam b (endTimeAt b s) = s := by
  rw [slabEndParam, endTimeAt, add_sub_cancel_left, ← mul_assoc, endDir_mul_self, one_mul]

@[simp] lemma endTimeAt_slabEndParam (b : Fin 2) (t : ℝ) : endTimeAt b (slabEndParam b t) = t := by
  rw [endTimeAt, slabEndParam, ← mul_assoc, endDir_mul_self]
  ring

lemma slabEndParam_mem_Icc {b : Fin 2} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    slabEndParam b t ∈ Icc (0 : ℝ) 1 := by
  constructor <;> fin_cases b <;> norm_num [slabEndParam, endDir] <;> linarith [ht.1, ht.2]

lemma endTimeAt_mem_Icc {b : Fin 2} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    endTimeAt b s ∈ Icc (0 : ℝ) 1 := by
  constructor <;> fin_cases b <;> norm_num [endTimeAt, endDir] <;> linarith [hs.1, hs.2]

lemma slabEndParam_add_slabEndParam {b b' : Fin 2} (h : b ≠ b') (t : ℝ) :
    slabEndParam b t + slabEndParam b' t = 1 := by
  fin_cases b <;> fin_cases b' <;> first
    | exact absurd rfl h
    | (norm_num [slabEndParam, endDir])

lemma hasDerivAt_slabEndParam (b : Fin 2) (t : ℝ) : HasDerivAt (slabEndParam b) (endDir b) t := by
  have h := ((hasDerivAt_id' t).sub_const ((b : ℕ) : ℝ)).const_mul (endDir b)
  rw [mul_one] at h
  exact h

lemma hasDerivAt_endTimeAt (b : Fin 2) (s : ℝ) : HasDerivAt (endTimeAt b) (endDir b) s := by
  have h := ((hasDerivAt_id' s).const_mul (endDir b)).const_add ((b : ℕ) : ℝ)
  rw [mul_one] at h
  exact h

lemma contDiff_slabEndParam (b : Fin 2) : ContDiff ℝ ∞ (slabEndParam b) :=
  contDiff_const.mul (contDiff_id.sub contDiff_const)

lemma contDiff_endTimeAt (b : Fin 2) : ContDiff ℝ ∞ (endTimeAt b) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

lemma single_two_mul (x y : ℝ) :
    (EuclideanSpace.single 2 (x * y) : E) = y • EuclideanSpace.single 2 x := by
  ext j
  fin_cases j <;> simp [mul_comm]

/-- Two vectors are independent when their components along the third coordinate and along the
difference of the first two have non-zero determinant. -/
lemma linearIndependent_of_det {v w : E}
    (h : v 2 * (w 0 - w 1) - w 2 * (v 0 - v 1) ≠ 0) : LinearIndependent ℝ ![v, w] := by
  refine LinearIndependent.pair_iff.2 fun r s he => ?_
  have e : ∀ j : Fin 3, r * v j + s * w j = 0 := fun j => by
    simpa using congrArg (fun x : E => x j) he
  have hr : r * (v 2 * (w 0 - w 1) - w 2 * (v 0 - v 1)) = 0 := by
    linear_combination (w 0 - w 1) * e 2 - w 2 * e 0 + w 2 * e 1
  have hs : s * (v 2 * (w 0 - w 1) - w 2 * (v 0 - v 1)) = 0 := by
    linear_combination v 2 * e 0 - v 2 * e 1 - (v 0 - v 1) * e 2
  exact ⟨(mul_eq_zero.1 hr).resolve_right h, (mul_eq_zero.1 hs).resolve_right h⟩

/-- The weight of the line at an end in the blend. -/
def endWeight (ε r : ℝ) (b : Fin 2) (t : ℝ) : ℝ := r * slowCutoff ε (slabEndParam b t)

lemma contDiff_endWeight {ε : ℝ} (hε : 0 < ε) (r : ℝ) (b : Fin 2) :
    ContDiff ℝ ∞ (endWeight ε r b) :=
  contDiff_const.mul ((contDiff_slowCutoff hε).comp (contDiff_slabEndParam b))

lemma endWeight_eq_zero {ε r : ℝ} {b : Fin 2} {t : ℝ} (hε : 0 < ε) (h : ε ≤ slabEndParam b t) :
    endWeight ε r b t = 0 := by simp [endWeight, slowCutoff_eq_zero hε h]

/-- The blend of a band into the vertical lines at its ends. -/
def verticalCurve (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m) (ε r : ℝ) (γ : Fin a ⊕ Fin l → ℝ → E) :
    Fin a ⊕ Fin l → ℝ → E
  | .inl i, t => γ (.inl i) t + ∑ b : Fin 2, endWeight ε r b t •
      (γ (.inl i) ((b : ℕ) : ℝ) + EuclideanSpace.single 2 (faceSign (e (i, b)) * slabEndParam b t) -
        γ (.inl i) t)
  | .inr i, t => γ (.inr i) t

/-- The blend of a field into the line of sight at the ends. -/
def verticalField (ε r : ℝ) (W : Fin a ⊕ Fin l → ℝ → E) : Fin a ⊕ Fin l → ℝ → E
  | .inl i, t => W (.inl i) t + ∑ b : Fin 2, endWeight ε r b t • (sightVector - W (.inl i) t)
  | .inr i, t => W (.inr i) t

variable {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E} {ε r : ℝ}

/-- Away from the other end only one line takes part. -/
lemma verticalCurve_eq_of_lt (hε : 0 < ε) {i : Fin a} {b : Fin 2} {t : ℝ}
    (h : slabEndParam b t ≤ 1 - ε) :
    verticalCurve e ε r γ (.inl i) t = γ (.inl i) t + endWeight ε r b t •
        (γ (.inl i) ((b : ℕ) : ℝ) + 
          EuclideanSpace.single 2 (faceSign (e (i, b)) * slabEndParam b t) -
          γ (.inl i) t) ∧
      verticalField ε r W (.inl i) t =
        W (.inl i) t + endWeight ε r b t • (sightVector - W (.inl i) t) := by
  have hz : ∀ b', b' ≠ b → endWeight ε r b' t = 0 := fun b' hb => endWeight_eq_zero hε (by
    linarith [slabEndParam_add_slabEndParam hb t])
  constructor <;>
    simp only [verticalCurve, verticalField] <;>
    rw [Finset.sum_eq_single b (fun b' _ hb => by simp [hz b' hb]) (by simp)]

/-- Away from both ends nothing changes. -/
lemma verticalCurve_eq_self (hε : 0 < ε) {i : Fin a} {t : ℝ} (h : ∀ b, ε ≤ slabEndParam b t) :
    verticalCurve e ε r γ (.inl i) t = γ (.inl i) t ∧
      verticalField ε r W (.inl i) t = W (.inl i) t := by
  simp [verticalCurve, verticalField, fun b => endWeight_eq_zero (r := r) hε (h b)]

namespace IsSlabFamily

variable {F G : Fin a ⊕ Fin l → ℝ × ℝ → E}

/-- A family read from one end of an arc. -/
lemma contDiffOn_fromEnd (h : IsSlabFamily e F G) (i : Fin a) (b : Fin 2) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => F (.inl i) (q.1, endTimeAt b q.2)) (univ ×ˢ Icc (0 : ℝ) 1) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => G (.inl i) (q.1, endTimeAt b q.2))
        (univ ×ˢ Icc (0 : ℝ) 1) := by
  have hm : MapsTo (fun q : ℝ × ℝ => (q.1, endTimeAt b q.2)) (univ ×ˢ Icc (0 : ℝ) 1)
      (univ ×ˢ slabTimes (a := a) (l := l) (.inl i)) :=
    fun q hq => ⟨mem_univ _, endTimeAt_mem_Icc hq.2⟩
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, endTimeAt b q.2) :=
    contDiff_fst.prodMk ((contDiff_endTimeAt b).comp contDiff_snd)
  exact ⟨(h.smooth (.inl i)).comp hc.contDiffOn hm,
    (h.smooth_field (.inl i)).comp hc.contDiffOn hm⟩

/-- Near each end, uniformly in compact times, the blends are transversal and framed, and the
points have moved by at most a multiple of the distance from the end. -/
lemma exists_end_window (h : IsSlabFamily e F G) (i : Fin a) (b : Fin 2) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ C : ℝ, ∃ g D : ℝ × ℝ → E,
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) η,
        F (.inl i) (u, endTimeAt b s) = F (.inl i) (u, ((b : ℕ) : ℝ)) + s • g (u, s) ∧
        HasDerivWithinAt (fun s => F (.inl i) (u, endTimeAt b s)) (D (u, s)) (Icc 0 1) s ∧
        ‖EuclideanSpace.single 2 (faceSign (e (i, b))) - g (u, s)‖ ≤ C ∧ ‖g (u, s)‖ ≤ C ∧
        ∀ r ∈ Icc (0 : ℝ) 1, ∀ k : ℝ, |k| ≤ η →
          let v := (1 - r) • D (u, s) + r • EuclideanSpace.single 2 (faceSign (e (i, b))) +
            k • (EuclideanSpace.single 2 (faceSign (e (i, b))) - g (u, s))
          let w := (1 - r) • G (.inl i) (u, endTimeAt b s) + r • sightVector
          0 < faceSign (e (i, b)) * v 2 ∧
            0 < faceSign (e (i, b)) * (v 2 * (w 0 - w 1) - w 2 * (v 0 - v 1)) := by
  set κ := faceSign (e (i, b))
  set q : ℝ → E := fun u => F (.inl i) (u, ((b : ℕ) : ℝ))
  set f : ℝ × ℝ → E := fun x => F (.inl i) (x.1, endTimeAt b x.2) with hf
  have hfs := (h.contDiffOn_fromEnd i b).1
  have hK : UniqueDiffOn ℝ (univ ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have h0 : endTimeAt b 0 = ((b : ℕ) : ℝ) := by simp [endTimeAt]
  have hq : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => q x.1) (univ ×ˢ Icc (0 : ℝ) 1) := by
    refine (hfs.comp (contDiff_fst.prodMk contDiff_const).contDiffOn
      (t := univ ×ˢ Icc (0 : ℝ) 1) fun x _ => ⟨mem_univ _, le_rfl, zero_le_one⟩).congr
      fun x _ => ?_
    simp [q, h0]
  obtain ⟨g, hgs, hfg, hg0⟩ := exists_eq_smul_slope (J := (univ : Set ℝ)) convex_univ
    uniqueDiffOn_univ one_pos (f := fun x => f x - q x.1)
    ((hfs.sub hq).mono (Set.prod_mono subset_rfl Ico_subset_Icc_self))
    (fun u _ => by simp [f, q, h0])
  set D : ℝ × ℝ → E := fun x => fderivWithin ℝ f (univ ×ˢ Icc (0 : ℝ) 1) x ((0 : ℝ), (1 : ℝ))
  have hD : ∀ u, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => f (u, s)) (D (u, s)) (Icc 0 1) s := fun u s hs =>
    (hfs.differentiableOn (by simp) (u, s)
      ⟨mem_univ _, hs⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
      (f := fun z => (u, z)) s ((hasDerivWithinAt_const s _ u).prodMk (hasDerivWithinAt_id s _))
      fun z hz => ⟨mem_univ _, hz⟩
  have hDc : ContinuousOn D (univ ×ˢ Icc (0 : ℝ) 1) :=
    (hfs.continuousOn_fderivWithin hK (by simp)).clm_apply continuousOn_const
  have hD0 : ∀ u, g (u, 0) = D (u, 0) := fun u => by
    rw [hg0 u (mem_univ u)]
    refine (((hD u 0 ⟨le_rfl, zero_le_one⟩).sub_const (q u)).mono
      Ico_subset_Icc_self).derivWithin (uniqueDiffOn_Ico 0 1 0 ⟨le_rfl, one_pos⟩)
  -- the values on the line `s = 0`
  have hpos : ∀ u, ∀ r ∈ Icc (0 : ℝ) 1,
      0 < κ * ((1 - r) • D (u, 0) + r • EuclideanSpace.single 2 κ : E) 2 ∧
      0 < κ * (((1 - r) • D (u, 0) + r • EuclideanSpace.single 2 κ : E) 2 *
          (((1 - r) • G (.inl i) (u, endTimeAt b 0) + r • sightVector : E) 0 -
            ((1 - r) • G (.inl i) (u, endTimeAt b 0) + r • sightVector : E) 1) -
        ((1 - r) • G (.inl i) (u, endTimeAt b 0) + r • sightVector : E) 2 *
          (((1 - r) • D (u, 0) + r • EuclideanSpace.single 2 κ : E) 0 -
            ((1 - r) • D (u, 0) + r • EuclideanSpace.single 2 κ : E) 1)) := by
    intro u r hr
    have hB := h.band u
    have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    have hDz : 0 < κ * D (u, 0) 2 := by
      have hcomp := ((hD u 0 ⟨le_rfl, zero_le_one⟩).scomp_of_eq ((b : ℕ) : ℝ)
        ((hasDerivAt_slabEndParam b _).hasDerivWithinAt (s := Icc (0 : ℝ) 1))
        (fun t ht => slabEndParam_mem_Icc ht) (slabEndParam_self b).symm).congr
        (f₁ := fun t => F (.inl i) (u, t)) (fun t _ => by simp [f]) (by simp [f, h0])
      have ht := hB.transverse i b
      rw [hcomp.derivWithin (uniqueDiffOn_Icc_zero_one _ hb)] at ht
      simpa [κ, ← mul_assoc, mul_comm, mul_left_comm, endDir_mul_self] using ht
    obtain ⟨hw2, hw⟩ := hB.end_field i b
    have hz : 0 < (1 - r) * (κ * D (u, 0) 2) + r := by
      rcases hr.2.eq_or_lt with rfl | hlt
      · simp
      · have := mul_pos (sub_pos.2 hlt) hDz
        linarith [hr.1]
    have hv : κ * ((1 - r) • D (u, 0) + r • EuclideanSpace.single 2 κ : E) 2 =
        (1 - r) * (κ * D (u, 0) 2) + r := by
      simp; linear_combination r * faceSign_mul_self (e (i, b))
    refine ⟨hv ▸ hz, ?_⟩
    rw [mul_sub, ← mul_assoc, hv]
    rw [show ((1 - r) • G (.inl i) (u, endTimeAt b 0) + r • sightVector : E) 2 = 0 by
      simp [h0, hw2, sightVector]]
    simp only [zero_mul, mul_zero, sub_zero]
    refine mul_pos hz ?_
    simp only [h0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sightVector]
    norm_num
    have hN : 0 < G (.inl i) (u, ((b : ℕ) : ℝ)) 0 - G (.inl i) (u, ((b : ℕ) : ℝ)) 1 := by
      linarith
    rcases hr.2.eq_or_lt with rfl | hlt
    · linarith
    · nlinarith [mul_pos (sub_pos.2 hlt) hN, hr.1]
  -- continuity
  set K := (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1
  have hgc : ContinuousOn g (univ ×ˢ Ico (0 : ℝ) 1) := hgs.continuousOn
  set S : Set ((ℝ × ℝ) × ℝ × ℝ) := (univ ×ˢ Ico (0 : ℝ) 1) ×ˢ univ
  set vf : (ℝ × ℝ) × ℝ × ℝ → E := fun x => (1 - x.2.1) • D x.1 + x.2.1 • EuclideanSpace.single 2 κ +
    x.2.2 • (EuclideanSpace.single 2 κ - g x.1)
  set wf : (ℝ × ℝ) × ℝ × ℝ → E := fun x =>
    (1 - x.2.1) • G (.inl i) (x.1.1, endTimeAt b x.1.2) + x.2.1 • sightVector
  have hfst : MapsTo (fun x : (ℝ × ℝ) × ℝ × ℝ => x.1) S K := fun x hx =>
    ⟨mem_univ _, Ico_subset_Icc_self hx.1.2⟩
  have hr₁ : ContinuousOn (fun x : (ℝ × ℝ) × ℝ × ℝ => x.2.1) S :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hvc : ContinuousOn vf S :=
    (((continuousOn_const.sub hr₁).smul (hDc.comp continuous_fst.continuousOn hfst)).add
      (hr₁.smul continuousOn_const)).add
      ((continuous_snd.comp continuous_snd).continuousOn.smul (continuousOn_const.sub
        (hgc.comp continuous_fst.continuousOn fun x hx => hx.1)))
  have hwc : ContinuousOn wf S :=
    ((continuousOn_const.sub hr₁).smul
      ((h.contDiffOn_fromEnd i b).2.continuousOn.comp continuous_fst.continuousOn hfst)).add
      (hr₁.smul continuousOn_const)
  have hp : ∀ j : Fin 3, Continuous fun x : E => x j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have hA : ContinuousOn (fun x => κ * vf x 2) S :=
    continuousOn_const.mul ((hp 2).comp_continuousOn hvc)
  have hB : ContinuousOn (fun x => κ * (vf x 2 * (wf x 0 - wf x 1) -
      wf x 2 * (vf x 0 - vf x 1))) S :=
    continuousOn_const.mul ((((hp 2).comp_continuousOn hvc).mul
      (((hp 0).comp_continuousOn hwc).sub ((hp 1).comp_continuousOn hwc))).sub
      (((hp 2).comp_continuousOn hwc).mul
        (((hp 0).comp_continuousOn hvc).sub ((hp 1).comp_continuousOn hvc))))
  have key : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      z.1 ∈ Ico (0 : ℝ) 1 → 0 < κ * vf ((x.1, z.1), x.2, z.2) 2 ∧
        0 < κ * (vf ((x.1, z.1), x.2, z.2) 2 *
            (wf ((x.1, z.1), x.2, z.2) 0 - wf ((x.1, z.1), x.2, z.2) 1) -
          wf ((x.1, z.1), x.2, z.2) 2 *
            (vf ((x.1, z.1), x.2, z.2) 0 - vf ((x.1, z.1), x.2, z.2) 1)) := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun (z : ℝ × ℝ) (x : ℝ × ℝ) => z.1 ∈ Ico (0 : ℝ) 1 → _) fun x hx => ?_
    have hm : ((x.1, (0 : ℝ)), x.2, (0 : ℝ)) ∈ S := ⟨⟨mem_univ _, le_rfl, one_pos⟩, mem_univ _⟩
    obtain ⟨h1, h2⟩ := hpos x.1 x.2 hx.2
    have e1 := ((hA _ hm).tendsto.eventually_const_lt (u := 0) (by simpa [vf] using h1)).and
      ((hB _ hm).tendsto.eventually_const_lt (u := 0) (by simpa [vf, wf] using h2))
    have hc : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => ((p.2.1, p.1.1), p.2.2, p.1.2) := by fun_prop
    filter_upwards [(hc.tendsto ((0, 0), x)).eventually (eventually_nhdsWithin_iff.1 e1)]
      with p hp hp1
    exact hp ⟨⟨mem_univ _, hp1⟩, mem_univ _⟩
  obtain ⟨η₀, hη₀, hη⟩ := Metric.eventually_nhds_iff.1 key
  refine eventually_of_mem (Ioo_mem_nhdsGT (lt_min hη₀ (half_pos one_pos))) fun η hη' => ?_
  have hη1 : η < η₀ ∧ η < 1 / 2 := ⟨hη'.2.trans_le (min_le_left _ _),
    hη'.2.trans_le (min_le_right _ _)⟩
  have hsub : Icc (0 : ℝ) η ⊆ Ico 0 1 := fun s hs => ⟨hs.1, by linarith [hs.2, hη1.2]⟩
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((continuousOn_const (c := EuclideanSpace.single (2 : Fin 3) κ)).sub
      (hgc.mono (s := univ ×ˢ Ico (0 : ℝ) 1)
        (show Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) η ⊆ _ from Set.prod_mono (subset_univ _) hsub)))
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hgc.mono (s := univ ×ˢ Ico (0 : ℝ) 1)
      (show Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) η ⊆ _ from Set.prod_mono (subset_univ _) hsub))
  refine ⟨max C₁ C₂, g, D, fun u hu s hs => ⟨?_, hD u s (Ico_subset_Icc_self (hsub hs)),
    (hC₁ (u, s) ⟨hu, hs⟩).trans (le_max_left _ _),
    (hC₂ (u, s) ⟨hu, hs⟩).trans (le_max_right _ _), fun r hr k hk => ?_⟩⟩
  · rw [← hfg u (mem_univ u) s (hsub hs)]
    simp [f, q]
  · have hd : dist (s, k) ((0 : ℝ), (0 : ℝ)) < η₀ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact max_lt (by rw [abs_of_nonneg hs.1]; linarith [hs.2]) (by linarith)
    exact hη hd (u, r) ⟨hu, hr⟩ (hsub hs)

/-- Every point outside a window at an end keeps away from that end, uniformly in compact
times. -/
lemma exists_separation (h : IsSlabFamily e F G) (i : Fin a) (b : Fin 2) {η : ℝ} (hη : 0 < η) :
    ∃ d > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ c, ∀ t ∈ Icc (0 : ℝ) 1,
      (c = .inl i → η ≤ slabEndParam b t) →
        d ≤ dist (F c (u, t)) (F (.inl i) (u, ((b : ℕ) : ℝ))) := by
  classical
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
  have key : ∀ c, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (c = .inl i → η ≤ slabEndParam b t) →
        d ≤ dist (F c (u, t)) (F (.inl i) (u, ((b : ℕ) : ℝ))) := by
    intro c
    set K : Set (ℝ × ℝ) := {x | x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      (c = .inl i → η ≤ slabEndParam b x.2)}
    have hK : IsCompact K := by
      refine (isCompact_Icc.prod isCompact_Icc).inter_right
        (show IsClosed {x : ℝ × ℝ | c = .inl i → η ≤ slabEndParam b x.2} from ?_)
      by_cases hc : c = .inl i
      · simp only [hc, forall_const]
        exact isClosed_le continuous_const
          ((contDiff_slabEndParam b).continuous.comp continuous_snd)
      · simp [hc]
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact .of_forall fun d u hu t ht hc => absurd (show (u, t) ∈ K from ⟨⟨hu, ht⟩, hc⟩) (by
        simp [hKe])
    have hcont : ContinuousOn (fun x : ℝ × ℝ => dist (F c x) (F (.inl i) (x.1, ((b : ℕ) : ℝ))))
        K := by
      refine continuous_dist.comp_continuousOn (((h.smooth c).continuousOn.mono fun x hx =>
        ⟨mem_univ _, Icc_subset_slabTimes c hx.1.2⟩).prodMk ?_)
      exact ((h.smooth (.inl i)).continuousOn.comp
        (continuous_fst.prodMk continuous_const).continuousOn fun x _ => ⟨mem_univ _, hb⟩)
    obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hKne hcont
    have hpos : 0 < dist (F c x) (F (.inl i) (x.1, ((b : ℕ) : ℝ))) := by
      refine dist_pos.2 fun he => ?_
      obtain ⟨rfl, h'⟩ := (h.band x.1).eq_imp c (.inl i) x.2 (Icc_subset_slabTimes c hx.1.2)
        ((b : ℕ) : ℝ) hb he
      rcases h' with h' | ⟨⟨j, hj⟩, -⟩
      · have := hx.2 rfl
        rw [h', slabEndParam_self] at this
        linarith
      · exact absurd hj (by simp)
    filter_upwards [Ioo_mem_nhdsGT hpos] with d hd u hu t ht hc
    exact hd.2.le.trans (hmin (show (u, t) ∈ K from ⟨⟨hu, ht⟩, hc⟩))
  obtain ⟨d, hd, hd'⟩ := ((eventually_all.2 key).and eventually_mem_nhdsWithin).exists
  exact ⟨d, hd', fun u hu c t ht hc => hd c u hu t ht hc⟩

end IsSlabFamily

/-- A window at an end: there the blended arcs are transversal and framed, and move by at most `C`
times the distance from the end. -/
def IsEndWindow (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m) (γ W : Fin a ⊕ Fin l → ℝ → E) (i : Fin a)
    (b : Fin 2) (η C : ℝ) (g D : ℝ → E) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) η,
    γ (.inl i) (endTimeAt b s) = γ (.inl i) ((b : ℕ) : ℝ) + s • g s ∧
    HasDerivWithinAt (fun s => γ (.inl i) (endTimeAt b s)) (D s) (Icc 0 1) s ∧
    ‖EuclideanSpace.single 2 (faceSign (e (i, b))) - g s‖ ≤ C ∧ ‖g s‖ ≤ C ∧
    ∀ r ∈ Icc (0 : ℝ) 1, ∀ k : ℝ, |k| ≤ η →
      let v := (1 - r) • D s + r • EuclideanSpace.single 2 (faceSign (e (i, b))) +
        k • (EuclideanSpace.single 2 (faceSign (e (i, b))) - g s)
      let w := (1 - r) • W (.inl i) (endTimeAt b s) + r • sightVector
      0 < faceSign (e (i, b)) * v 2 ∧
        0 < faceSign (e (i, b)) * (v 2 * (w 0 - w 1) - w 2 * (v 0 - v 1))

namespace IsEndWindow

variable {i : Fin a} {b : Fin 2} {η C : ℝ} {g D : ℝ → E}

/-- The velocity of the blend in a window, read from the end. -/
lemma hasDerivWithinAt (h : IsEndWindow e γ W i b η C g D) (hε : 0 < ε) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) η) (hη1 : η + ε < 1) :
    HasDerivWithinAt (fun s => verticalCurve e ε r γ (.inl i) (endTimeAt b s))
      ((1 - r * slowCutoff ε s) • D s +
        (r * slowCutoff ε s) • EuclideanSpace.single 2 (faceSign (e (i, b))) +
        (r * (s * deriv (slowCutoff ε) s)) •
          (EuclideanSpace.single 2 (faceSign (e (i, b))) - g s))
      (Icc 0 1) s := by
  obtain ⟨hg, hd, -⟩ := h s hs
  set κ := faceSign (e (i, b))
  set P := γ (.inl i) ((b : ℕ) : ℝ)
  have hρ := ((contDiff_slowCutoff hε).differentiable (by simp) s).hasDerivAt.hasDerivWithinAt
    (s := Icc (0 : ℝ) 1)
  have hlin : HasDerivWithinAt (fun s : ℝ => P + s • EuclideanSpace.single (2 : Fin 3) κ)
      (EuclideanSpace.single 2 κ) (Icc 0 1) s := by
    simpa using (((hasDerivAt_id s).smul_const (EuclideanSpace.single (2 : Fin 3) κ)).const_add
      P).hasDerivWithinAt
  have hmain := hd.add ((hρ.const_mul r).smul (hlin.sub hd))
  refine (hmain.congr_deriv ?_).congr_of_eventuallyEq ?_ ?_
  · show _ = _
    simp only [Pi.sub_apply, hg]
    module
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show s < 1 - ε by linarith [hs.2]))]
      with x hx
    rw [(verticalCurve_eq_of_lt (γ := γ) (W := W) hε (b := b)
      (by rw [slabEndParam_endTimeAt]; exact le_of_lt hx)).1, slabEndParam_endTimeAt]
    simp [endWeight, κ, P, single_two_mul]
  · rw [(verticalCurve_eq_of_lt (γ := γ) (W := W) hε (b := b)
      (by rw [slabEndParam_endTimeAt]; linarith [hs.2])).1, slabEndParam_endTimeAt]
    simp [endWeight, κ, P, single_two_mul]

/-- In a window the blend moves monotonically away from the face. -/
lemma strictMonoOn (h : IsEndWindow e γ W i b η C g D) (hε : 0 < ε) (hεη : 2 * ε ≤ η)
    (hη : η ≤ 1 / 4) (hr : r ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun s => faceSign (e (i, b)) * verticalCurve e ε r γ (.inl i) (endTimeAt b s) 2)
      (Icc 0 η) := by
  have hz : ∀ s ∈ Icc (0 : ℝ) η, HasDerivWithinAt
      (fun s => faceSign (e (i, b)) * verticalCurve e ε r γ (.inl i) (endTimeAt b s) 2)
      (faceSign (e (i, b)) * ((1 - r * slowCutoff ε s) • D s +
        (r * slowCutoff ε s) • EuclideanSpace.single 2 (faceSign (e (i, b))) +
        (r * (s * deriv (slowCutoff ε) s)) •
          (EuclideanSpace.single 2 (faceSign (e (i, b))) - g s) : E) 2) (Icc 0 η) s :=
    fun s hs => (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt s
      ((h.hasDerivWithinAt hε hs (by linarith)).mono
        (Icc_subset_Icc_right (by linarith)))).const_mul _)
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 η) (fun s hs => (hz s hs).continuousWithinAt)
    fun s hs => ?_
  rw [interior_Icc] at hs
  rw [((hz s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv]
  refine ((h s (Ioo_subset_Icc_self hs)).2.2.2.2 _ ⟨mul_nonneg hr.1 slowCutoff_nonneg,
    mul_le_one₀ hr.2 slowCutoff_nonneg slowCutoff_le_one⟩ _ ?_).1
  rw [abs_mul, abs_of_nonneg hr.1]
  exact ((mul_le_of_le_one_left (abs_nonneg _) hr.2).trans
    (abs_mul_deriv_slowCutoff_le hε hs.1.le)).trans hεη

end IsEndWindow

/-- When there is a window at every end and everything outside keeps away from the ends, the blend
is a slab band. -/
theorem IsSlabBand.verticalised (h : IsSlabBand e γ W) {η C d : ℝ} (hε : 0 < ε)
    (hεη : 2 * ε ≤ η) (hη : η ≤ 1 / 4) (hεd : 2 * (ε * C) < d) (hC : 1 ≤ C)
    (hw : ∀ i b, ∃ g D, IsEndWindow e γ W i b η C g D)
    (hsep : ∀ i (b : Fin 2), ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, (c = .inl i → η ≤ slabEndParam b t) →
      d ≤ dist (γ c t) (γ (.inl i) ((b : ℕ) : ℝ)))
    (hr : r ∈ Icc (0 : ℝ) 1) :
    IsSlabBand e (verticalCurve e ε r γ) (verticalField ε r W) := by
  have hε1 : η + ε < 1 := by linarith
  have hcirc : ∀ i, verticalCurve e ε r γ (.inr i) = γ (.inr i) ∧
      verticalField ε r W (.inr i) = W (.inr i) := fun i => ⟨rfl, rfl⟩
  have hbI : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  have hend : ∀ i (b : Fin 2), verticalCurve e ε r γ (.inl i) ((b : ℕ) : ℝ) =
        γ (.inl i) ((b : ℕ) : ℝ) ∧
      verticalField ε r W (.inl i) ((b : ℕ) : ℝ) =
        (1 - r) • W (.inl i) ((b : ℕ) : ℝ) + r • sightVector := by
    intro i b
    obtain ⟨e₁, e₂⟩ := verticalCurve_eq_of_lt (e := e) (γ := γ) (W := W) (r := r) (i := i) hε
      (b := b) (t := ((b : ℕ) : ℝ)) (by simp; linarith)
    rw [e₁, e₂]
    simp [endWeight, slowCutoff_eq_one hε (slowRadius_pos hε).le]
    module
  have hwindow : ∀ i b t, t ∈ Icc (0 : ℝ) 1 → slabEndParam b t ≤ η →
      ∃ v, HasDerivWithinAt (verticalCurve e ε r γ (.inl i)) v (Icc 0 1) t ∧
        0 < faceSign (e (i, b)) * (endDir b * v 2) ∧
        LinearIndependent ℝ ![v, verticalField ε r W (.inl i) t] := by
    intro i b t ht hbt
    obtain ⟨g, D, hW⟩ := hw i b
    have hs : slabEndParam b t ∈ Icc (0 : ℝ) η := ⟨(slabEndParam_mem_Icc ht).1, hbt⟩
    have hd := ((hW.hasDerivWithinAt (r := r) hε hs hε1).scomp t
      ((hasDerivAt_slabEndParam b t).hasDerivWithinAt (s := Icc (0 : ℝ) 1))
      fun x hx => slabEndParam_mem_Icc hx).congr (f₁ := verticalCurve e ε r γ (.inl i))
      (fun x _ => by simp) (by simp)
    refine ⟨_, hd, ?_⟩
    have hρ : r * slowCutoff ε (slabEndParam b t) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hr.1 slowCutoff_nonneg, mul_le_one₀ hr.2 slowCutoff_nonneg slowCutoff_le_one⟩
    have hk : |r * (slabEndParam b t * deriv (slowCutoff ε) (slabEndParam b t))| ≤ η := by
      rw [abs_mul, abs_of_nonneg hr.1]
      exact ((mul_le_of_le_one_left (abs_nonneg _) hr.2).trans
        (abs_mul_deriv_slowCutoff_le hε hs.1)).trans hεη
    obtain ⟨h1, h2⟩ := (hW _ hs).2.2.2.2 _ hρ _ hk
    simp only [endTimeAt_slabEndParam] at h2
    constructor
    · rw [PiLp.smul_apply, smul_eq_mul, ← mul_assoc (endDir b), endDir_mul_self, one_mul]
      exact h1
    · rw [(verticalCurve_eq_of_lt (e := e) (γ := γ) (i := i) hε (b := b)
        (show slabEndParam b t ≤ 1 - ε by linarith)).2]
      have hnz : endDir b ≠ 0 := fun h0 => by simpa [h0] using endDir_mul_self b
      refine linearIndependent_of_det fun h0 => (ne_of_gt h2) ?_
      have e₀ : W (.inl i) t + endWeight ε r b t • (sightVector - W (.inl i) t) =
          (1 - r * slowCutoff ε (slabEndParam b t)) • W (.inl i) t +
            (r * slowCutoff ε (slabEndParam b t)) • sightVector := by
        rw [endWeight]; module
      rw [e₀] at h0
      simp only [PiLp.smul_apply, smul_eq_mul] at h0 ⊢
      refine mul_eq_zero.2 (.inr ((mul_eq_zero (a := endDir b)).1 ?_ |>.resolve_left hnz))
      linear_combination h0
  have hout : ∀ i t, t ∈ Icc (0 : ℝ) 1 → (∀ b, η < slabEndParam b t) →
      verticalCurve e ε r γ (.inl i) =ᶠ[𝓝[Icc 0 1] t] γ (.inl i) ∧
        verticalCurve e ε r γ (.inl i) t = γ (.inl i) t ∧
        verticalField ε r W (.inl i) t = W (.inl i) t := by
    intro i t ht hb
    have hev : ∀ᶠ x in 𝓝[Icc (0 : ℝ) 1] t, ∀ b, ε ≤ slabEndParam b x := eventually_all.2 fun b =>
      nhdsWithin_le_nhds ((continuousAt_const.eventually_lt
        (contDiff_slabEndParam b).continuous.continuousAt
        (show ε < slabEndParam b t by linarith [hb b])).mono fun _ hx => le_of_lt hx)
    exact ⟨hev.mono fun x hx => (verticalCurve_eq_self (W := W) hε hx).1,
      verticalCurve_eq_self hε fun b => by linarith [hb b]⟩
  have hcase : ∀ t, (∃ b, slabEndParam b t ≤ η) ∨ ∀ b, η < slabEndParam b t := fun t => by
    by_cases hx : ∃ b, slabEndParam b t ≤ η
    · exact .inl hx
    · exact .inr fun b => not_le.1 fun hle => hx ⟨b, hle⟩
  have hmove : ∀ i t, t ∈ Icc (0 : ℝ) 1 →
      dist (verticalCurve e ε r γ (.inl i) t) (γ (.inl i) t) ≤ ε * C ∧
      ((∀ b, ε ≤ slabEndParam b t) → verticalCurve e ε r γ (.inl i) t = γ (.inl i) t) := by
    intro i t ht
    refine ⟨?_, fun hb => (verticalCurve_eq_self (W := W) hε hb).1⟩
    by_cases hb : ∀ b, ε ≤ slabEndParam b t
    · rw [(verticalCurve_eq_self (W := W) hε hb).1, dist_self]
      exact mul_nonneg hε.le (zero_le_one.trans hC)
    push Not at hb
    obtain ⟨b, hb⟩ := hb
    obtain ⟨g, D, hW⟩ := hw i b
    obtain ⟨hg, -, hC1, -⟩ := hW (slabEndParam b t) ⟨(slabEndParam_mem_Icc ht).1, by linarith⟩
    rw [endTimeAt_slabEndParam] at hg
    rw [(verticalCurve_eq_of_lt (W := W) hε (b := b) (show slabEndParam b t ≤ 1 - ε by linarith)).1,
      dist_eq_norm, add_sub_cancel_left, endWeight]
    have e₁ : γ (.inl i) ((b : ℕ) : ℝ) +
        EuclideanSpace.single 2 (faceSign (e (i, b)) * slabEndParam b t) - γ (.inl i) t =
        slabEndParam b t •
          (EuclideanSpace.single 2 (faceSign (e (i, b))) - g (slabEndParam b t)) := by
      rw [hg, smul_sub, single_two_mul]
      abel
    rw [e₁, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hr.1 slowCutoff_nonneg), abs_of_nonneg (slabEndParam_mem_Icc ht).1]
    calc r * slowCutoff ε (slabEndParam b t) * (slabEndParam b t * _)
        ≤ 1 * (ε * C) := mul_le_mul (mul_le_one₀ hr.2 slowCutoff_nonneg slowCutoff_le_one)
          (mul_le_mul hb.le hC1 (norm_nonneg _) hε.le)
          (mul_nonneg (slabEndParam_mem_Icc ht).1 (norm_nonneg _)) zero_le_one
      _ = ε * C := one_mul _
  refine
    { smooth := fun c => ?_
      smooth_field := fun c => ?_
      periodic := fun i => h.periodic i
      periodic_field := fun i => h.periodic_field i
      independent := fun c t ht => ?_
      eq_imp := ?_
      arc_mem_slab := fun i t ht => ?_
      circle_mem_slab := fun i => h.circle_mem_slab i
      end_height := fun i b => by rw [(hend i b).1]; exact h.end_height i b
      bottom_strictMono := fun j k hjk => by
        simp only [(hend _ _).1]; exact h.bottom_strictMono hjk
      top_strictMono := fun j k hjk => by
        simp only [(hend _ _).1]; exact h.top_strictMono hjk
      transverse := fun i b => ?_
      end_field := fun i b => ?_ }
  · rcases c with i | i
    · have hI : ContDiffOn ℝ ∞ (γ (.inl i)) (Icc 0 1) := h.smooth (.inl i)
      refine hI.add (ContDiffOn.sum fun b _ => (contDiff_endWeight hε r b).contDiffOn.smul
        ((contDiffOn_const.add (ContDiff.contDiffOn ?_)).sub hI))
      have he : (fun x =>
          EuclideanSpace.single (2 : Fin 3) (faceSign (e (i, b)) * slabEndParam b x)) =
          fun x =>
            (faceSign (e (i, b)) * slabEndParam b x) • EuclideanSpace.single (2 : Fin 3) 1 := by
        funext x; ext j; fin_cases j <;> simp
      rw [he]
      exact (contDiff_const.mul (contDiff_slabEndParam b)).smul contDiff_const
    · exact h.smooth (.inr i)
  · rcases c with i | i
    · have hI : ContDiffOn ℝ ∞ (W (.inl i)) (Icc 0 1) := h.smooth_field (.inl i)
      exact hI.add (ContDiffOn.sum fun b _ => (contDiff_endWeight hε r b).contDiffOn.smul
        (contDiffOn_const.sub hI))
    · exact h.smooth_field (.inr i)
  · rcases c with i | i
    · rcases hcase t with ⟨b, hb⟩ | hb
      · obtain ⟨v, hv, -, hi⟩ := hwindow i b t ht hb
        simp only [slabTimes, Sum.elim_inl]
        rwa [hv.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
      · obtain ⟨he, he', hf⟩ := hout i t ht hb
        have h' := h.independent (.inl i) t ht
        simp only [slabTimes, Sum.elim_inl] at h' ⊢
        rwa [he.derivWithin_eq he', hf]
    · exact h.independent (.inr i) t ht
  · -- injectivity
    have main : ∀ (c : Fin a ⊕ Fin l), ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ b,
        slabEndParam b t < ε → verticalCurve e ε r γ c s = verticalCurve e ε r γ (.inl i) t →
          c = .inl i ∧ s = t := by
      intro c s hs i t ht b hb he
      obtain ⟨g, D, hW⟩ := hw i b
      obtain ⟨hg, -, -, hC2, -⟩ := hW (slabEndParam b t) ⟨(slabEndParam_mem_Icc ht).1, by linarith⟩
      rw [endTimeAt_slabEndParam] at hg
      by_cases hwin : c = .inl i ∧ slabEndParam b s < η
      · obtain ⟨rfl, hs'⟩ := hwin
        refine ⟨rfl, ?_⟩
        have := (hW.strictMonoOn (r := r) hε hεη hη hr).injOn
          (show slabEndParam b s ∈ Icc (0 : ℝ) η from ⟨(slabEndParam_mem_Icc hs).1, hs'.le⟩)
          (show slabEndParam b t ∈ Icc (0 : ℝ) η from ⟨(slabEndParam_mem_Icc ht).1, by linarith⟩)
          (by simp only [endTimeAt_slabEndParam, he])
        simpa using congrArg (endTimeAt b) this
      · exfalso
        have h1 : dist (γ (.inl i) t) (γ (.inl i) ((b : ℕ) : ℝ)) ≤ ε * C := by
          rw [hg, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (slabEndParam_mem_Icc ht).1]
          exact mul_le_mul hb.le hC2 (norm_nonneg _) hε.le
        have hd := hsep i b c s hs fun hc => not_lt.1 fun hlt => hwin ⟨hc, hlt⟩
        -- the blended point is close to the end, the other one is not
        have h2 : dist (verticalCurve e ε r γ (.inl i) t) (γ (.inl i) ((b : ℕ) : ℝ)) ≤
            ε * C := by
          rw [(verticalCurve_eq_of_lt (W := W) hε (b := b)
            (show slabEndParam b t ≤ 1 - ε by linarith)).1, dist_eq_norm, endWeight, hg]
          set ρ := r * slowCutoff ε (slabEndParam b t)
          have hρ : ρ ∈ Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg hr.1 slowCutoff_nonneg,
              mul_le_one₀ hr.2 slowCutoff_nonneg slowCutoff_le_one⟩
          have e₂ : γ (.inl i) ((b : ℕ) : ℝ) + slabEndParam b t • g (slabEndParam b t) + ρ •
              (γ (.inl i) ((b : ℕ) : ℝ) +
                EuclideanSpace.single 2 (faceSign (e (i, b)) * slabEndParam b t) -
                (γ (.inl i) ((b : ℕ) : ℝ) + slabEndParam b t • g (slabEndParam b t))) -
              γ (.inl i) ((b : ℕ) : ℝ) =
              slabEndParam b t • ((1 - ρ) • g (slabEndParam b t) +
                ρ • EuclideanSpace.single 2 (faceSign (e (i, b)))) := by
            rw [single_two_mul]
            module
          rw [e₂, norm_smul, Real.norm_eq_abs, abs_of_nonneg (slabEndParam_mem_Icc ht).1]
          refine mul_le_mul hb.le ?_ (norm_nonneg _) hε.le
          refine ((norm_add_le _ _).trans ?_)
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.2 hρ.2), abs_of_nonneg hρ.1, PiLp.norm_single]
          have hκ : ‖faceSign (e (i, b))‖ ≤ C := by
            rcases e (i, b) with j | j <;> simpa [faceSign] using hC
          calc (1 - ρ) * ‖g (slabEndParam b t)‖ + ρ * ‖faceSign (e (i, b))‖
              ≤ (1 - ρ) * C + ρ * C := add_le_add
                (mul_le_mul_of_nonneg_left hC2 (sub_nonneg.2 hρ.2))
                (mul_le_mul_of_nonneg_left hκ hρ.1)
            _ = C := by ring
        rcases c with j | j
        · obtain ⟨hm, -⟩ := hmove j s hs
          have := dist_triangle_left (γ (.inl j) s) (γ (.inl i) ((b : ℕ) : ℝ))
            (verticalCurve e ε r γ (.inl j) s)
          rw [he] at this hm
          linarith [dist_triangle_right (γ (.inl j) s) (γ (.inl i) ((b : ℕ) : ℝ))
            (verticalCurve e ε r γ (.inl i) t), dist_comm (γ (.inl j) s)
              (verticalCurve e ε r γ (.inl i) t)]
        · rw [show γ (.inr j) s = verticalCurve e ε r γ (.inr j) s from rfl, he] at hd
          linarith [mul_nonneg hε.le (zero_le_one.trans hC)]
    intro c d' s hs t ht he
    have hsmall : ∀ i x, x ∈ Icc (0 : ℝ) 1 → (∃ b, slabEndParam b x < ε) ∨
        verticalCurve e ε r γ (.inl i) x = γ (.inl i) x := fun i x hx => by
      by_cases hb : ∃ b, slabEndParam b x < ε
      · exact .inl hb
      · push Not at hb
        exact .inr ((hmove i x hx).2 hb)
    rcases c with i | i <;> rcases d' with j | j
    · rcases hsmall j t ht with ⟨b, hb⟩ | hj
      · obtain ⟨e', rfl⟩ := main _ s hs j t ht b hb he
        exact ⟨e', .inl rfl⟩
      · rcases hsmall i s hs with ⟨b, hb⟩ | hi
        · obtain ⟨e', rfl⟩ := main _ t ht i s hs b hb he.symm
          exact ⟨e'.symm, .inl rfl⟩
        · exact h.eq_imp _ _ s hs t ht (by rw [← hi, ← hj, he])
    · rcases hsmall i s hs with ⟨b, hb⟩ | hi
      · have hfr : verticalCurve e ε r γ (.inr j) (Int.fract t) =
            verticalCurve e ε r γ (.inr j) t := by
          show γ (.inr j) _ = γ (.inr j) _
          rw [← Int.self_sub_floor]
          simpa using (h.periodic j).sub_int_mul_eq ⌊t⌋ (x := t)
        exact absurd (main (.inr j) _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ i s hs b hb
          (hfr.trans he.symm)).1 (by simp)
      · exact h.eq_imp _ _ s hs t ht (by rw [← hi]; exact he)
    · rcases hsmall j t ht with ⟨b, hb⟩ | hj
      · have hfr : verticalCurve e ε r γ (.inr i) (Int.fract s) =
            verticalCurve e ε r γ (.inr i) s := by
          show γ (.inr i) _ = γ (.inr i) _
          rw [← Int.self_sub_floor]
          simpa using (h.periodic i).sub_int_mul_eq ⌊s⌋ (x := s)
        exact absurd (main (.inr i) _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ j t ht b hb
          (hfr.trans he)).1 (by simp)
      · exact h.eq_imp _ _ s hs t ht (by rw [← hj]; exact he)
    · exact h.eq_imp _ _ s hs t ht he
  · obtain hb | hb := em (∀ b, ε ≤ slabEndParam b t)
    · rw [(verticalCurve_eq_self (W := W) hε hb).1]
      exact h.arc_mem_slab i t ht
    push Not at hb
    obtain ⟨b, hb⟩ := hb
    rw [(verticalCurve_eq_of_lt (W := W) hε (b := b) (show slabEndParam b t ≤ 1 - ε by linarith)).1]
    have hz := h.arc_mem_slab i t ht
    have hs0 : 0 < slabEndParam b t := by
      have := ht.1; have := ht.2
      fin_cases b <;> norm_num [slabEndParam, endDir] <;> linarith
    have he2 : γ (.inl i) ((b : ℕ) : ℝ) 2 + faceSign (e (i, b)) * slabEndParam b t ∈
        Ioo (0 : ℝ) 1 := by
      rw [h.end_height i b]
      rcases e (i, b) with j | j <;> simp [tangleBoundaryPoint, faceSign] <;>
        constructor <;> linarith
    have hconv := convex_Ioo (0 : ℝ) 1 hz he2
      (sub_nonneg.2 (mul_le_one₀ hr.2 slowCutoff_nonneg slowCutoff_le_one) :
        0 ≤ 1 - r * slowCutoff ε (slabEndParam b t))
      (mul_nonneg hr.1 slowCutoff_nonneg) (sub_add_cancel _ _)
    convert hconv using 1
    simp [endWeight]
    ring
  · obtain ⟨v, hv, hpos, -⟩ := hwindow i b ((b : ℕ) : ℝ) (hbI b) (by simp; linarith)
    rwa [hv.derivWithin (uniqueDiffOn_Icc_zero_one _ (hbI b))]
  · obtain ⟨h2, h1⟩ := h.end_field i b
    rw [(hend i b).2]
    refine ⟨by simp [h2, sightVector], ?_⟩
    simp [sightVector]
    rcases hr.2.eq_or_lt with rfl | hlt
    · simp
    · nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 h1), hr.1]

/-- In a family, all small widths give slab bands at every stage, uniformly in compact times. -/
theorem IsSlabFamily.eventually_verticalised {F G : Fin a ⊕ Fin l → ℝ × ℝ → E}
    (h : IsSlabFamily e F G) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1,
      IsSlabBand e (verticalCurve e ε r fun c t => F c (u, t))
        (verticalField ε r fun c t => G c (u, t)) := by
  classical
  obtain ⟨η, hη, hη4, hη0⟩ := ((eventually_all.2 fun i => eventually_all.2 fun b =>
    h.exists_end_window i b).and ((show ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ 1 / 4 from
      nhdsWithin_le_nhds (eventually_le_nhds (by norm_num))).and eventually_mem_nhdsWithin)).exists
  choose C g D hw using hη
  have key : ∀ i b, ∃ d > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ c, ∀ t ∈ Icc (0 : ℝ) 1,
      (c = .inl i → η ≤ slabEndParam b t) →
        d ≤ dist (F c (u, t)) (F (.inl i) (u, ((b : ℕ) : ℝ))) := fun i b =>
    h.exists_separation i b hη0
  choose d hd hsep using key
  set C' : ℝ := 1 + ∑ i, ∑ b, |C i b|
  have hC : ∀ i b, C i b ≤ C' := fun i b => by
    have h1 := Finset.single_le_sum (f := fun b => |C i b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ b)
    have h2 := Finset.single_le_sum (f := fun i => ∑ b, |C i b|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [le_abs_self (C i b), h1.trans h2]
  have hC0 : 1 ≤ C' := le_add_of_nonneg_right (by positivity)
  obtain ⟨d', hd'0, hd'⟩ : ∃ d' > 0, ∀ i b, d' ≤ d i b := by
    have := (eventually_all.2 fun i => eventually_all.2 fun b =>
      (nhdsWithin_le_nhds (eventually_le_nhds (hd i b)) : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ d i b)).and
        eventually_mem_nhdsWithin
    obtain ⟨x, hx, hx0⟩ := this.exists
    exact ⟨x, hx0, hx⟩
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * ε ≤ η ∧ 2 * (ε * C') < d' :=
    nhdsWithin_le_nhds (((continuous_const.mul continuous_id).continuousAt.eventually_lt
      continuousAt_const (by simpa using hη0.out)).mono (fun _ hx => le_of_lt hx) |>.and
      ((continuous_const.mul (continuous_id.mul continuous_const)).continuousAt.eventually_lt
        continuousAt_const (by simpa using hd'0)))
  filter_upwards [hsmall, eventually_mem_nhdsWithin] with ε hε hε0 u hu r hr
  refine (h.band u).verticalised hε0 hε.1 hη4 hε.2 hC0
    (fun i b => ⟨fun s => g i b (u, s), fun s => D i b (u, s), fun s hs => ?_⟩)
    (fun i b c t ht hc => (hd' i b).trans (hsep i b u hu c t ht hc)) hr
  obtain ⟨h1, h2, h3, h4, h5⟩ := hw i b u hu s hs
  exact ⟨h1, h2, h3.trans (hC i b), h4.trans (hC i b), h5⟩

end Canon
