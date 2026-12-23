import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Joining
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.SameImage

/-!
# Stacking string links

Two string links that are straight near their ends are stacked into one. Any two string links on
distinct interior points have a composition, and it is unique up to isotopy.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.SurfaceStringLink

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] {n : ℕ} {x : Fin n → S}

/-- The arcs `γ` in the lower half followed by the arcs `γ'` in the upper half. -/
def stackArc (γ γ' : Fin n → ℝ → S × unitInterval) (i : Fin n) (t : ℝ) : S × unitInterval :=
  if t ≤ 1 / 2 then lowerHalf (γ i (2 * t)) else upperHalf (γ' i (2 * t - 1))

omit [TopologicalSpace S] in
lemma lowerHalf_eq (q : S × unitInterval) : lowerHalf q = cylinderPoint q.1 ((q.2 : ℝ) / 2) := rfl

omit [TopologicalSpace S] in
lemma upperHalf_eq (q : S × unitInterval) :
    upperHalf q = cylinderPoint q.1 ((1 + (q.2 : ℝ)) / 2) := rfl

omit [TopologicalSpace S] in
lemma lowerHalf_height (q : S × unitInterval) : ((lowerHalf q).2 : ℝ) = (q.2 : ℝ) / 2 := by
  rw [lowerHalf_eq]
  exact cylinderPoint_height _ ⟨by linarith [q.2.2.1], by linarith [q.2.2.2]⟩

omit [TopologicalSpace S] in
lemma upperHalf_height (q : S × unitInterval) : ((upperHalf q).2 : ℝ) = (1 + (q.2 : ℝ)) / 2 := by
  rw [upperHalf_eq]
  exact cylinderPoint_height _ ⟨by linarith [q.2.2.1], by linarith [q.2.2.2]⟩

omit [TopologicalSpace S] in
/-- In the middle of a stack of straight links the arcs are straight. -/
lemma stackArc_middle {γ γ' : Fin n → ℝ → S × unitInterval} {η : ℝ} (hη : η ≤ 1)
    (ht : StraightTop x γ η) (hb : StraightBottom x γ' η) (i : Fin n) {t : ℝ}
    (h : t ∈ Icc (1 / 2 - η / 2) (1 / 2 + η / 2)) :
    stackArc γ γ' i t = cylinderPoint (x i) t := by
  unfold stackArc
  split_ifs with h2
  · rw [ht i (2 * t) ⟨by linarith [h.1], by linarith⟩, lowerHalf_eq, cylinderPoint_fst,
      cylinderPoint_height _ ⟨by linarith [h.1], by linarith⟩, mul_div_cancel_left₀ _ two_ne_zero]
  · rw [hb i (2 * t - 1) ⟨by linarith, by linarith [h.2]⟩, upperHalf_eq, cylinderPoint_fst,
      cylinderPoint_height _ ⟨by linarith, by linarith [h.2]⟩]
    congr 1; ring

omit [TopologicalSpace S] in
/-- The arcs of a stack cover those of the two links squeezed into the halves. -/
lemma image_stackArc (γ γ' : Fin n → ℝ → S × unitInterval) (i : Fin n)
    (h : lowerHalf (γ i 1) = upperHalf (γ' i 0)) :
    stackArc γ γ' i '' Icc 0 1 =
      lowerHalf '' (γ i '' Icc 0 1) ∪ upperHalf '' (γ' i '' Icc 0 1) := by
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    unfold stackArc
    split_ifs with h2
    · exact .inl (mem_image_of_mem _ (mem_image_of_mem _ ⟨by linarith [ht.1], by linarith⟩))
    · exact .inr (mem_image_of_mem _ (mem_image_of_mem _ ⟨by linarith, by linarith [ht.2]⟩))
  · rintro (⟨_, ⟨t, ht, rfl⟩, rfl⟩ | ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
    · refine ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [stackArc, if_pos (by linarith [ht.2]), mul_div_cancel₀ _ two_ne_zero]
    · rcases eq_or_lt_of_le ht.1 with rfl | h0
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [stackArc, if_pos le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num, h]
      · refine ⟨(1 + t) / 2, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
        rw [stackArc, if_neg (by linarith), show 2 * ((1 + t) / 2) - 1 = t by ring]

variable [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

omit [IsManifold I ∞ S] [T2Space S] in
/-- The velocity of a curve followed at double speed does not vanish unless the curve's does. -/
lemma mfderivWithin_double_ne_zero {p q : ℝ → S} {t a : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
        (hp : MDifferentiableWithinAt 𝓘(ℝ) I p (Icc 0 1) (2 * t - a))
    (hA : Icc (a / 2) ((1 + a) / 2) ∈ 𝓝[Icc (0 : ℝ) 1] t)
    (hq : q =ᶠ[𝓝[Icc (0 : ℝ) 1] t] fun y => p (2 * y - a))
    (hv : mfderivWithin 𝓘(ℝ) I p (Icc 0 1) (2 * t - a) (1 : ℝ) ≠ 0) :
    mfderivWithin 𝓘(ℝ) I q (Icc 0 1) t (1 : ℝ) ≠ 0 := by
  have hd : HasDerivWithinAt (fun y : ℝ => 2 * y - a) 2 (Icc (a / 2) ((1 + a) / 2)) t := by
    simpa using (((hasDerivWithinAt_id t (Icc (a / 2) ((1 + a) / 2))).const_mul 2).sub_const a)
  have hm : MapsTo (fun y : ℝ => 2 * y - a) (Icc (a / 2) ((1 + a) / 2)) (Icc 0 1) := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hc := ((hp.hasMFDerivWithinAt.comp (u := Icc (0 : ℝ) 1) (s := Icc (a / 2) ((1 + a) / 2)) t
    hd.hasFDerivWithinAt.hasMFDerivWithinAt fun y hy => hm hy
    ).mono_of_mem_nhdsWithin hA).congr_of_eventuallyEq hq (mem_of_mem_nhdsWithin ht hq :)
  intro h0
  have h1 : (2 : ℝ) •
      (mfderivWithin 𝓘(ℝ) I p (Icc 0 1) (2 * t - a) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      (0 : EuclideanSpace ℝ (Fin 2)) := by
    refine Eq.trans ?_ h0
    rw [hc.mfderivWithin (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt]
    show _ = mfderivWithin 𝓘(ℝ) I p (Icc 0 1) (2 * t - a)
      (ContinuousLinearMap.toSpanSingleton ℝ (2 : ℝ) (1 : ℝ))
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    refine (ContinuousLinearMap.map_smul _ _ _).symm.trans (congrArg _ ?_)
    exact (smul_eq_mul (2 : ℝ) (1 : ℝ)).trans (mul_one (2 : ℝ))
  exact hv ((smul_eq_zero.1 h1).resolve_left two_ne_zero)

omit [IsManifold I ∞ S] [T2Space S] in
/-- The shadows and heights of a stack of straight links form a profile. -/
theorem isProfile_stackArc {γ γ' : Fin n → ℝ → S × unitInterval} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (P : IsProfile I x (fun i t => (γ i t).1) fun i t => ((γ i t).2 : ℝ))
    (P' : IsProfile I x (fun i t => (γ' i t).1) fun i t => ((γ' i t).2 : ℝ))
    (ht : StraightTop x γ η) (hb : StraightBottom x γ' η) :
    IsProfile I x (fun i t => (stackArc γ γ' i t).1) fun i t => ((stackArc γ γ' i t).2 : ℝ) := by
  set p := fun i t => (stackArc γ γ' i t).1
  set h := fun i t => ((stackArc γ γ' i t).2 : ℝ)
  -- the three regions
  have hmid : ∀ i, ∀ t ∈ Icc (1 / 2 - η / 2) (1 / 2 + η / 2), p i t = x i ∧ h i t = t :=
    fun i t hm => by
      have := stackArc_middle hη1 ht hb i hm
      simp only [p, h, this]
      exact ⟨rfl, cylinderPoint_height _ ⟨by linarith [hm.1], by linarith [hm.2]⟩⟩
  have hlo : ∀ i t, t ≤ 1 / 2 → p i t = (γ i (2 * t - 0)).1 ∧
      h i t = ((γ i (2 * t - 0)).2 : ℝ) / 2 := fun i t h2 => by
    simp only [p, h, stackArc, if_pos h2, lowerHalf_height, sub_zero]
    exact ⟨rfl, trivial⟩
  have hhi : ∀ i t, 1 / 2 < t → p i t = (γ' i (2 * t - 1)).1 ∧
      h i t = (1 + ((γ' i (2 * t - 1)).2 : ℝ)) / 2 := fun i t h2 => by
    simp only [p, h, stackArc, if_neg (not_le.2 h2), upperHalf_height]
    exact ⟨rfl, trivial⟩
  have cases3 : ∀ t ∈ Icc (0 : ℝ) 1,
      (t ∈ Icc (0 : ℝ) (1 / 2) ∧ ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] t, y ≤ 1 / 2) ∨
      (∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] t, y ∈ Icc (1 / 2 - η / 2) (1 / 2 + η / 2)) ∧
        t ∈ Icc (1 / 2 - η / 2) (1 / 2 + η / 2) ∨
      (t ∈ Ioc (1 / 2 : ℝ) 1 ∧ ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] t, 1 / 2 < y) := by
    intro t htI
    rcases lt_trichotomy t (1 / 2) with h2 | rfl | h2
    · exact .inl ⟨⟨htI.1, h2.le⟩,
        nhdsWithin_le_nhds ((gt_mem_nhds h2 : ∀ᶠ y in 𝓝 t, y < 1 / 2).mono fun y hy => hy.le)⟩
    · exact .inr (.inl ⟨nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)),
        ⟨by linarith, by linarith⟩⟩)
    · exact .inr (.inr ⟨⟨h2, htI.2⟩, nhdsWithin_le_nhds (lt_mem_nhds h2)⟩)
  have hA0 : ∀ t ∈ Icc (0 : ℝ) 1, (∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] t, y ≤ 1 / 2) →
      Icc ((0 : ℝ) / 2) ((1 + 0) / 2) ∈ 𝓝[Icc (0 : ℝ) 1] t := fun t _ he => by
    filter_upwards [he, self_mem_nhdsWithin] with y hy hy'
    exact ⟨by linarith [hy'.1], by linarith⟩
  have hA1 : ∀ t ∈ Icc (0 : ℝ) 1, (∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] t, 1 / 2 < y) →
      Icc ((1 : ℝ) / 2) ((1 + 1) / 2) ∈ 𝓝[Icc (0 : ℝ) 1] t := fun t _ he => by
    filter_upwards [he, self_mem_nhdsWithin] with y hy hy'
    exact ⟨hy.le, by linarith [hy'.2]⟩
  have hm2 : ∀ a : ℝ, MapsTo (fun y : ℝ => 2 * y - a) (Icc (a / 2) ((1 + a) / 2)) (Icc 0 1) :=
    fun a y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hd2 : ∀ a t : ℝ, HasDerivWithinAt (fun y : ℝ => 2 * y - a) 2
      (Icc (a / 2) ((1 + a) / 2)) t := fun a t => by
    simpa using (((hasDerivWithinAt_id t (Icc (a / 2) ((1 + a) / 2))).const_mul 2).sub_const a)
  have hsm : ∀ a t : ℝ, ContMDiffWithinAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun y : ℝ => 2 * y - a)
      (Icc (a / 2) ((1 + a) / 2)) t := fun a t =>
    ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff.contMDiffAt.contMDiffWithinAt
  have hsm' : ∀ a t : ℝ, ContDiffWithinAt ℝ ∞ (fun y : ℝ => 2 * y - a)
      (Icc (a / 2) ((1 + a) / 2)) t := fun a t =>
    ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffWithinAt
  have hderiv_lo : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ 1 / 2 →
      (∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] t, y ≤ 1 / 2) → derivWithin (h i) (Icc 0 1) t =
        derivWithin (fun t => ((γ i t).2 : ℝ)) (Icc 0 1) (2 * t - 0) := by
    intro i t htI h2 he
    have hd := ((((P.height_smooth i).differentiableOn (by simp) (2 * t - 0)
      ⟨by linarith [htI.1], by linarith⟩).hasDerivWithinAt.comp t (hd2 0 t) (hm2 0)).div_const 2
      ).mono_of_mem_nhdsWithin (hA0 t htI he)
    rw [(hd.congr_of_eventuallyEq (he.mono fun y hy => (hlo i y hy).2)
      (hlo i t h2).2).derivWithin (uniqueDiffOn_Icc zero_lt_one t htI)]
    ring
  have hderiv_hi : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 < t →
      (∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] t, 1 / 2 < y) → derivWithin (h i) (Icc 0 1) t =
        derivWithin (fun t => ((γ' i t).2 : ℝ)) (Icc 0 1) (2 * t - 1) := by
    intro i t htI h2 he
    have hd := (((((P'.height_smooth i).differentiableOn (by simp) (2 * t - 1)
      ⟨by linarith, by linarith [htI.2]⟩).hasDerivWithinAt.comp t (hd2 1 t) (hm2 1)).const_add 1
      ).div_const 2).mono_of_mem_nhdsWithin (hA1 t htI he)
    rw [(hd.congr_of_eventuallyEq (he.mono fun y hy => (hhi i y hy).2)
      (hhi i t h2).2).derivWithin (uniqueDiffOn_Icc zero_lt_one t htI)]
    ring
  have h00 : ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] 0, y ≤ 1 / 2 :=
    nhdsWithin_le_nhds (ge_mem_nhds (by norm_num))
  have h11 : ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] 1, 1 / 2 < y :=
    nhdsWithin_le_nhds (lt_mem_nhds (by norm_num))
  have hside : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (t < 1 / 2 → h i t < 1 / 2) ∧
      (t = 1 / 2 → h i t = 1 / 2) ∧ (1 / 2 < t → 1 / 2 < h i t) := by
    intro i t htI
    refine ⟨fun h2 => ?_, fun h2 => ?_, fun h2 => ?_⟩
    · rw [(hlo i t h2.le).2]
      rcases eq_or_lt_of_le htI.1 with rfl | h0
      · have := P.height_zero i
        simp only [mul_zero, sub_zero] at this ⊢
        rw [this]; norm_num
      · linarith [(P.height_mem i (2 * t - 0) ⟨by linarith, by linarith⟩).2]
    · rw [(hmid i t ⟨by linarith, by linarith⟩).2, h2]
    · rw [(hhi i t h2).2]
      rcases eq_or_lt_of_le htI.2 with rfl | h1
      · have := P'.height_one i
        norm_num at this ⊢
        rw [this]; norm_num
      · linarith [(P'.height_mem i (2 * t - 1) ⟨by linarith, by linarith⟩).1]
  refine ⟨fun i t htI => ?_, fun i t htI => ?_, fun i t htI => ?_, fun i => ?_, fun i => ?_,
    fun i t htI => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i t htI => ?_,
    fun i j s hs t ht' hp hh => ?_⟩
  · rcases cases3 t htI with ⟨h2, he⟩ | ⟨he, hm⟩ | ⟨h2, he⟩
    · exact ((((P.shadow_smooth i) (2 * t - 0) ⟨by linarith [h2.1], by linarith [h2.2]⟩).comp
        (g := fun u => (γ i u).1) t
        (hsm 0 t) (hm2 0)).mono_of_mem_nhdsWithin (hA0 t htI he)).congr_of_eventuallyEq
        (he.mono fun y hy => (hlo i y hy).1) (hlo i t h2.2).1
    · exact contMDiffWithinAt_const.congr_of_eventuallyEq (he.mono fun y hy => (hmid i y hy).1)
        (hmid i t hm).1
    · exact ((((P'.shadow_smooth i) (2 * t - 1) ⟨by linarith [h2.1], by linarith [h2.2]⟩).comp
        (g := fun u => (γ' i u).1) t
        (hsm 1 t) (hm2 1)).mono_of_mem_nhdsWithin (hA1 t htI he)).congr_of_eventuallyEq
        (he.mono fun y hy => (hhi i y hy).1) (hhi i t h2.1).1
  · rcases cases3 t htI with ⟨h2, he⟩ | ⟨he, hm⟩ | ⟨h2, he⟩
    · exact ((((P.height_smooth i) (2 * t - 0) ⟨by linarith [h2.1], by linarith [h2.2]⟩).comp
        (g := fun u => ((γ i u).2 : ℝ)) t
        (hsm' 0 t) (hm2 0)).div_const 2 |>.mono_of_mem_nhdsWithin
            (hA0 t htI he)).congr_of_eventuallyEq
        (he.mono fun y hy => (hlo i y hy).2) (hlo i t h2.2).2
    · exact contDiffWithinAt_id.congr_of_eventuallyEq (he.mono fun y hy => (hmid i y hy).2)
        (hmid i t hm).2
    · exact (((contDiffWithinAt_const.add (((P'.height_smooth i) (2 * t - 1)
          ⟨by linarith [h2.1], by linarith [h2.2]⟩).comp
        (g := fun u => ((γ' i u).2 : ℝ)) t (hsm' 1 t) (hm2 1))).div_const 2).mono_of_mem_nhdsWithin
            (hA1 t htI he)).congr_of_eventuallyEq
        (he.mono fun y hy => (hhi i y hy).2) (hhi i t h2.1).2
  · rcases le_or_gt t (1 / 2) with h2 | h2
    · rw [(hlo i t h2).1]
      exact P.shadow_interior i _ ⟨by linarith [htI.1], by linarith⟩
    · rw [(hhi i t h2).1]
      exact P'.shadow_interior i _ ⟨by linarith, by linarith [htI.2]⟩
  · rw [(hlo i 0 (by norm_num)).1]
    simpa using P.shadow_zero i
  · rw [(hhi i 1 (by norm_num)).1]
    norm_num
    exact P'.shadow_one i
  · rcases le_or_gt t (1 / 2) with h2 | h2
    · rw [(hlo i t h2).2]
      rcases eq_or_lt_of_le h2 with rfl | h2'
      · have := P.height_one i
        norm_num at this ⊢
        rw [this]; norm_num
      · have := P.height_mem i (2 * t - 0) ⟨by linarith [htI.1], by linarith⟩
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · rw [(hhi i t h2).2]
      have := P'.height_mem i (2 * t - 1) ⟨by linarith, by linarith [htI.2]⟩
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · rw [(hlo i 0 (by norm_num)).2]
    have := P.height_zero i
    simp only [mul_zero, sub_zero] at this ⊢
    rw [this, zero_div]
  · rw [(hhi i 1 (by norm_num)).2]
    have := P'.height_one i
    norm_num at this ⊢
    rw [this]; norm_num
  · rw [hderiv_lo i 0 (by simp) (by norm_num) h00, mul_zero, sub_zero]
    exact P.height_deriv_zero i
  · rw [hderiv_hi i 1 (by simp) (by norm_num) h11, show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    exact P'.height_deriv_one i
  · rcases cases3 t htI with ⟨h2, he⟩ | ⟨he, hm⟩ | ⟨h2, he⟩
    · have hu : 2 * t - 0 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h2.1], by linarith [h2.2]⟩
      rcases P.velocity i _ hu with hv | hv
      · exact .inl (by rw [hderiv_lo i t htI h2.2 he]; exact hv)
      · exact .inr (mfderivWithin_double_ne_zero htI
          ((P.shadow_smooth i _ hu).mdifferentiableWithinAt (by simp)) (hA0 t htI he)
          (he.mono fun y hy => (hlo i y hy).1) hv)
    · refine .inl ?_
      rw [Filter.EventuallyEq.derivWithin_eq_of_mem (f := fun y => y)
        (he.mono fun y hy => (hmid i y hy).2) htI,
        derivWithin_id' _ _ (uniqueDiffOn_Icc zero_lt_one t htI)]
      exact one_ne_zero
    · have hu : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h2.1], by linarith [h2.2]⟩
      rcases P'.velocity i _ hu with hv | hv
      · exact .inl (by rw [hderiv_hi i t htI h2.1 he]; exact hv)
      · exact .inr (mfderivWithin_double_ne_zero htI
          ((P'.shadow_smooth i _ hu).mdifferentiableWithinAt (by simp)) (hA1 t htI he)
          (he.mono fun y hy => (hhi i y hy).1) hv)
  · -- no point twice
    have Hs := hside i s hs
    have Ht := hside j t ht'
    rcases le_or_gt s (1 / 2) with a | a <;> rcases le_or_gt t (1 / 2) with b | b
    · rw [(hlo i s a).1, (hlo j t b).1] at hp
      rw [(hlo i s a).2, (hlo j t b).2] at hh
      obtain ⟨e, e'⟩ := P.injective i j _ ⟨by linarith [hs.1], by linarith⟩ _
        ⟨by linarith [ht'.1], by linarith⟩ hp (by linarith)
      exact ⟨e, by linarith⟩
    · rcases eq_or_lt_of_le a with a | a
      · linarith [Hs.2.1 a, Ht.2.2 b]
      · linarith [Hs.1 a, Ht.2.2 b]
    · rcases eq_or_lt_of_le b with b | b
      · linarith [Ht.2.1 b, Hs.2.2 a]
      · linarith [Ht.1 b, Hs.2.2 a]
    · rw [(hhi i s a).1, (hhi j t b).1] at hp
      rw [(hhi i s a).2, (hhi j t b).2] at hh
      obtain ⟨e, e'⟩ := P'.injective i j _ ⟨by linarith, by linarith [hs.2]⟩ _
        ⟨by linarith, by linarith [ht'.2]⟩ hp (by linarith)
      exact ⟨e, by linarith⟩

/-- Straightly joined pairs have joined stacks. -/
theorem joined_stackArc (hx : ∀ i, I.IsInteriorPoint (x i))
    {a b a' b' : Fin n → ℝ → S × unitInterval}
    (h : StraightJoined I x a b) (h' : StraightJoined I x a' b') :
    Joined I x (stackArc a a') (stackArc b b') := by
  obtain ⟨Ψ, η, hΨ, hη, hη2, hs, e⟩ := h
  obtain ⟨Ψ', η', hΨ', hη', -, hs', e'⟩ := h'
  set m := min η η'
  have hm : 0 < m := lt_min hη hη'
  have hm1 : m ≤ 1 := (min_le_left _ _).trans (by linarith)
  let Φ : Fin n → ℝ × ℝ → S × unitInterval := fun i q =>
    stackArc (fun i t => Ψ i (q.1, t)) (fun i t => Ψ' i (q.1, t)) i q.2
  have ht := fun u => (hs u).2.mono (η' := m) (min_le_left _ _)
  have hb := fun u => (hs' u).1.mono (η' := m) (min_le_right _ _)
  have hP := fun u => isProfile_stackArc hm hm1 (hΨ.profile hx u) (hΨ'.profile hx u) (ht u) (hb u)
  have hlink : ∀ u, IsProperLinkFamily (surfaceCylinderModel I) (fun i : Fin 0 => i.elim0)
      fun i t => Φ i (u, t) := fun u => by
    have := (hP u).isProperLinkFamily (fun i : Fin 0 => i.elim0)
    simpa only [cylinderPoint_coe] using this
  have hsmooth : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (surfaceCylinderModel I) ∞ (Φ i)
      (univ ×ˢ Icc 0 1) := by
    intro i
    have hlo : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (surfaceCylinderModel I) ∞
        (fun q : ℝ × ℝ => lowerHalf (Ψ i (q.1, 2 * q.2))) (univ ×ˢ Icc (0 : ℝ) (1 / 2)) := by
      have := contMDiffOn_cylinder_iff.1 (contMDiffOn_reparam (hΨ.smooth i)
        (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd) :
          ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, 2 * q.2))
        (B := univ ×ˢ Icc (0 : ℝ) (1 / 2)) fun q hq =>
          ⟨mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩)
      exact contMDiffOn_cylinderPoint this.1 (this.2.div_const 2) fun q _ =>
        ⟨by linarith [(Ψ i (q.1, 2 * q.2)).2.2.1], by linarith [(Ψ i (q.1, 2 * q.2)).2.2.2]⟩
    have hhi : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (surfaceCylinderModel I) ∞
        (fun q : ℝ × ℝ => upperHalf (Ψ' i (q.1, 2 * q.2 - 1)))
        (univ ×ˢ Icc (1 / 2 : ℝ) 1) := by
      have := contMDiffOn_cylinder_iff.1 (contMDiffOn_reparam (hΨ'.smooth i)
        (contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).sub contDiff_const) :
          ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, 2 * q.2 - 1))
        (B := univ ×ˢ Icc (1 / 2 : ℝ) 1) fun q hq =>
          ⟨mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩)
      exact contMDiffOn_cylinderPoint this.1 ((contDiffOn_const.add this.2).div_const 2) fun q _ =>
        ⟨by linarith [(Ψ' i (q.1, 2 * q.2 - 1)).2.2.1],
          by linarith [(Ψ' i (q.1, 2 * q.2 - 1)).2.2.2]⟩
    intro q hq
    rcases lt_trichotomy q.2 (1 / 2) with h2 | h2 | h2
    · refine (((hlo q ⟨hq.1, hq.2.1, h2.le⟩).congr (fun y hy => if_pos hy.2.2)
        (if_pos h2.le))).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((continuous_snd.tendsto q).eventually (gt_mem_nhds h2))] with y hy hy'
      exact ⟨hy.1, hy.2.1, hy'.le⟩
    · have hc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (surfaceCylinderModel I) ∞
          (fun y : ℝ × ℝ => cylinderPoint (x i) y.2) (univ ×ˢ Icc (0 : ℝ) 1) :=
        contMDiffOn_cylinderPoint contMDiffOn_const contDiff_snd.contDiffOn fun y hy => hy.2
      refine (hc q hq).congr_of_eventuallyEq ?_
        (stackArc_middle hm1 (ht q.1) (hb q.1) i ⟨by linarith, by linarith⟩)
      filter_upwards [nhdsWithin_le_nhds ((continuous_snd.tendsto q).eventually
        (Icc_mem_nhds (show 1 / 2 - m / 2 < q.2 by linarith)
          (show q.2 < 1 / 2 + m / 2 by linarith)))] with y hy
      exact stackArc_middle hm1 (ht y.1) (hb y.1) i hy
    · refine (hhi q ⟨hq.1, h2.le, hq.2.2⟩).mono_of_mem_nhdsWithin ?_ |>.congr_of_eventuallyEq ?_
        (if_neg (not_le.2 h2))
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds ((continuous_snd.tendsto q).eventually (lt_mem_nhds h2))] with y hy hy'
        exact ⟨hy.1, hy'.le, hy.2.2⟩
      · filter_upwards [nhdsWithin_le_nhds ((continuous_snd.tendsto q).eventually
          (lt_mem_nhds h2))] with y hy
        exact if_neg (not_le.2 hy)
  refine ⟨Φ, ⟨hsmooth, hlink, fun i u => ?_, fun i u => ?_⟩, fun i t htI => ⟨?_, ?_⟩⟩
  · show stackArc _ _ i 0 = _
    rw [stackArc, if_pos (by norm_num), mul_zero]
    simp [hΨ.start, lowerHalf]
  · show stackArc _ _ i 1 = _
    rw [stackArc, if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    simp [hΨ'.finish, upperHalf]
  · show stackArc _ _ i t = stackArc a a' i t
    unfold stackArc
    split_ifs with h2
    · exact congrArg lowerHalf (e i (2 * t) ⟨by linarith [htI.1], by linarith⟩).1
    · exact congrArg upperHalf (e' i (2 * t - 1) ⟨by linarith, by linarith [htI.2]⟩).1
  · show stackArc _ _ i t = stackArc b b' i t
    unfold stackArc
    split_ifs with h2
    · exact congrArg lowerHalf (e i (2 * t) ⟨by linarith [htI.1], by linarith⟩).2
    · exact congrArg upperHalf (e' i (2 * t - 1) ⟨by linarith, by linarith [htI.2]⟩).2

/-- Two straight string links have a stack. -/
theorem exists_stack (hx : ∀ i, I.IsInteriorPoint (x i)) (g g' : SurfaceStringLink I x)
    (hg : g.IsStraightNearEnds) (hg' : g'.IsStraightNearEnds) :
    ∃ G : SurfaceStringLink I x, (∀ i, EqOn (G.arcs i) (stackArc g.arcs g'.arcs i) (Icc 0 1)) ∧
      ∀ i, G.toProperLink.arc i '' Icc 0 1 = lowerHalf '' (g.toProperLink.arc i '' Icc 0 1) ∪
        upperHalf '' (g'.toProperLink.arc i '' Icc 0 1) := by
  obtain ⟨η, hη, hη2, hb, ht⟩ := exists_straight_of_isStraightNearEnds (γ := g.arcs) hg
  obtain ⟨η', hη', hη'2, hb', ht'⟩ := exists_straight_of_isStraightNearEnds (γ := g'.arcs) hg'
  have h : StraightJoined I x g.arcs g.arcs :=
    ⟨_, η, isLinkFamily_const g, hη, hη2, fun _ => ⟨hb, ht⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  have h' : StraightJoined I x g'.arcs g'.arcs :=
    ⟨_, η', isLinkFamily_const g', hη', hη'2, fun _ => ⟨hb', ht'⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  obtain ⟨Φ, hΦ, e⟩ := joined_stackArc hx h h'
  refine ⟨⟨⟨fun i => i.elim0, fun i t => Φ i (0, t), hΦ.link 0⟩, fun i => hΦ.start i 0,
    fun i => hΦ.finish i 0⟩, fun i t htI => (e i t htI).1, fun i => ?_⟩
  rw [image_congr fun t htI => (e i t htI).1]
  refine image_stackArc g.arcs g'.arcs i ?_
  simp only [arcs, g.arc_one, g'.arc_zero]
  simp [lowerHalf, upperHalf]

/-- Any two string links on distinct interior points have a composition. -/
theorem exists_isComposite (hx : ∀ i, I.IsInteriorPoint (x i)) (hxi : Function.Injective x)
    (γ γ' : SurfaceStringLink I x) : ∃ G, IsComposite γ γ' G := by
  obtain ⟨g, hγ, hg⟩ := exists_isStraightNearEnds hx hxi γ
  obtain ⟨g', hγ', hg'⟩ := exists_isStraightNearEnds hx hxi γ'
  obtain ⟨G, -, hG⟩ := exists_stack hx g g' hg hg'
  exact ⟨G, g, g', G, hγ, hγ', Relation.EqvGen.refl _, hg, hg', hG⟩

/-- The composition is well defined: compositions of isotopic string links are isotopic. -/
theorem IsComposite.isIsotopic (hx : ∀ i, I.IsInteriorPoint (x i)) (hxi : Function.Injective x)
    {γ₁ γ₁' G₁ γ₂ γ₂' G₂ : SurfaceStringLink I x} (h₁ : IsComposite γ₁ γ₁' G₁)
    (h₂ : IsComposite γ₂ γ₂' G₂) (h : γ₁.IsIsotopic γ₂) (h' : γ₁'.IsIsotopic γ₂') :
    G₁.IsIsotopic G₂ := by
  obtain ⟨a, a', A, ha, ha', hA, sa, sa', eA⟩ := h₁
  obtain ⟨b, b', B, hb, hb', hB, sb, sb', eB⟩ := h₂
  have key : ∀ {u v : SurfaceStringLink I x}, u.IsIsotopic v → u.IsStraightNearEnds →
      v.IsStraightNearEnds → StraightJoined I x u.arcs v.arcs := fun {u v} huv su sv => by
    obtain ⟨η, hη, hη2, hb, ht⟩ := exists_straight_of_isStraightNearEnds (γ := u.arcs) su
    obtain ⟨η', hη', -, hb', ht'⟩ := exists_straight_of_isStraightNearEnds (γ := v.arcs) sv
    exact straightJoined_of_joined hx hxi (joined_of_isIsotopic huv) (lt_min hη hη')
      ((min_le_left _ _).trans hη2) (hb.mono (min_le_left _ _)) (ht.mono (min_le_left _ _))
      (hb'.mono (min_le_right _ _)) (ht'.mono (min_le_right _ _))
  obtain ⟨SA, eSA, iSA⟩ := exists_stack hx a a' sa sa'
  obtain ⟨SB, eSB, iSB⟩ := exists_stack hx b b' sb sb'
  have same : ∀ {P Q : SurfaceStringLink I x},
      (∀ i, P.toProperLink.arc i '' Icc 0 1 = Q.toProperLink.arc i '' Icc 0 1) →
        P.IsIsotopic Q := fun {P Q} he =>
    ProperLink.isIsotopic_of_range_eq (fun i => i.elim0) fun i =>
      ⟨he i, (P.arc_zero i).trans (Q.arc_zero i).symm, (P.arc_one i).trans (Q.arc_one i).symm⟩
  have hS : SA.IsIsotopic SB := by
    obtain ⟨Φ, hΦ, e⟩ := joined_stackArc hx
      (key ((ha.symm _ _).trans _ _ _ (h.trans _ _ _ hb)) sa sb)
      (key ((ha'.symm _ _).trans _ _ _ (h'.trans _ _ _ hb')) sa' sb')
    exact isIsotopic_of_joined ⟨Φ, hΦ, fun i t htI =>
      ⟨(e i t htI).1.trans (eSA i htI).symm, (e i t htI).2.trans (eSB i htI).symm⟩⟩
  exact hA.trans _ _ _ ((same fun i => (eA i).trans (iSA i).symm).trans _ _ _
    (hS.trans _ _ _ ((same fun i => (iSB i).trans (eB i).symm).trans _ _ _ (hB.symm _ _))))

end Canon.SurfaceStringLink
