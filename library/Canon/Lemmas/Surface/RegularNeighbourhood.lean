/-
Compact subsets of the plane and of the torus that serve as examples of regular neighbourhoods.
-/
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.Surface.Curve
import Canon.Topology.DeformationRetract
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Examples around regular neighbourhoods in surfaces

The closed disc, the round annulus, two tangent discs and a band of the torus: their interiors,
frontiers and deformation retractions.
-/

open Set Filter Topology Metric Function
open scoped unitInterval

namespace Surface.NeighbourhoodExamples

variable {X : Type*} [TopologicalSpace X]

/-- A curve that leaves `N` at once starts outside its interior. -/
theorem notMem_interior {N : Set X} {γ : ℝ → X} (hγ : Continuous γ)
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∉ N) : γ 0 ∉ interior N := fun hi => by
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ N :=
    ((hγ.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (mem_interior_iff_mem_nhds.1 hi)
  obtain ⟨s, hs, hs'⟩ := (h.and h1).exists
  exact hs hs'

/-- A curve that enters `U` at once starts in its closure. -/
theorem mem_closure {U : Set X} {γ : ℝ → X} (hγ : Continuous γ)
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ U) : γ 0 ∈ closure U :=
  mem_closure_of_tendsto ((hγ.tendsto 0).mono_left nhdsWithin_le_nhds) h

/-- A deformation of `N` inside `X` gives a deformation retraction of the subspace `N`. -/
theorem isDeformationRetract_of_deformation {N K : Set X} (H : ℝ × X → X)
    (hc : ContinuousOn H (Icc 0 1 ×ˢ N)) (hN : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N, H (t, x) ∈ N)
    (h0 : ∀ x ∈ N, H (0, x) = x) (h1 : ∀ x ∈ N, H (1, x) ∈ K)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N, x ∈ K → H (t, x) = x) :
    IsDeformationRetract (Subtype.val ⁻¹' K : Set N) := by
  have hF : Continuous fun p : I × N =>
      (⟨H ((p.1 : ℝ), (p.2 : X)), hN _ p.1.2 _ p.2.2⟩ : N) :=
    (hc.comp_continuous (by fun_prop) fun p => ⟨p.1.2, p.2.2⟩).subtype_mk _
  refine ⟨⟨fun x : N => ⟨H ((1 : ℝ), (x : X)), hN _ (right_mem_Icc.2 zero_le_one) _ x.2⟩,
    hF.comp (Continuous.prodMk (continuous_const (y := (1 : I))) continuous_id)⟩,
    fun x => h1 _ x.2, ⟨?_⟩⟩
  exact
    { toContinuousMap := ⟨_, hF⟩
      map_zero_left := fun x => Subtype.ext (h0 _ x.2)
      map_one_left := fun x => rfl
      prop' := fun t x hx => Subtype.ext (hK _ t.2 _ x.2 hx) }

/-- A convex set deformation retracts onto each of its points. -/
theorem isDeformationRetract_point {N : Set ℂ} (hN : Convex ℝ N) {a : ℂ} (ha : a ∈ N) :
    IsDeformationRetract (Subtype.val ⁻¹' {a} : Set N) := by
  refine isDeformationRetract_of_deformation (fun p => (1 - p.1) • p.2 + p.1 • a)
    (by fun_prop) (fun t ht x hx => hN hx ha (by linarith [ht.2]) ht.1 (by ring))
    (fun x _ => by simp) (fun x _ => by simp) ?_
  rintro t - x - rfl
  rw [← add_smul, sub_add_cancel, one_smul]

/-- The round annulus `1/2 ≤ ‖z‖ ≤ 2`. -/
def annulus : Set ℂ :=
  {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}

/-- The annulus is compact. -/
theorem isCompact_annulus : IsCompact annulus :=
  (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    fun _ hz => mem_closedBall_zero_iff.2 hz.2

/-- A non-negative scalar multiplies the norm. -/
theorem norm_smul_of_mem {s : ℝ} {z : ℂ} (hs : 0 ≤ s) : ‖s • z‖ = s * ‖z‖ := by
  rw [norm_smul, Real.norm_of_nonneg hs]

/-- The interior of the annulus is the open annulus. -/
theorem interior_annulus : interior annulus = {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} := by
  refine Subset.antisymm (fun z hz => ?_) (interior_maximal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)))
  obtain ⟨h1, h2⟩ := interior_subset hz
  refine ⟨h1.lt_of_ne fun e => ?_, h2.lt_of_ne fun e => ?_⟩
  · refine absurd ?_ (notMem_interior (N := annulus) (γ := fun s : ℝ => (1 - s) • z) (by fun_prop) ?_)
    · simpa using hz
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs h
      have := h.1
      rw [norm_smul_of_mem (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s), ← e] at this
      linarith [hs.1]
  · refine absurd ?_ (notMem_interior (N := annulus) (γ := fun s : ℝ => (1 + s) • z) (by fun_prop) ?_)
    · simpa using hz
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs h
      have := h.2
      rw [norm_smul_of_mem (by linarith [hs.1] : (0 : ℝ) ≤ 1 + s), e] at this
      linarith [hs.1]

/-- The annulus is the closure of its interior. -/
theorem closure_interior_annulus : closure (interior annulus) = annulus := by
  refine Subset.antisymm (closure_minimal interior_subset isCompact_annulus.isClosed) fun z hz => ?_
  obtain ⟨h1, h2⟩ := hz
  have hpos : (0 : ℝ) < ‖z‖ := by linarith
  have h := mem_closure (U := interior annulus)
    (γ := fun s : ℝ => ((1 - s) + s / ‖z‖) • z) (by fun_prop) ?_
  · simpa using h
  filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
  have hd : 0 ≤ s / ‖z‖ := div_nonneg hs.1.le hpos.le
  rw [interior_annulus]
  simp only [mem_ofPred_eq, norm_smul_of_mem (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s + s / ‖z‖)]
  rw [add_mul, div_mul_cancel₀ _ hpos.ne']
  constructor <;> nlinarith [hs.1, hs.2]

/-- The frontier of the annulus is its two circles. -/
theorem frontier_annulus : frontier annulus = sphere (0 : ℂ) (1 / 2) ∪ sphere 0 2 := by
  rw [isCompact_annulus.isClosed.frontier_eq, interior_annulus]
  ext z
  simp only [Set.mem_sdiff, mem_ofPred_eq, mem_union, mem_sphere_zero_iff_norm, annulus]
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    by_contra hc
    push Not at hc
    exact h ⟨h1.lt_of_ne (Ne.symm hc.1), h2.lt_of_ne hc.2⟩
  · rintro (h | h) <;> refine ⟨⟨by linarith, by linarith⟩, fun h' => ?_⟩ <;> linarith [h'.1, h'.2]

/-- The unit circle is a deformation retract of the annulus. -/
theorem isDeformationRetract_annulus :
    IsDeformationRetract (Subtype.val ⁻¹' sphere (0 : ℂ) 1 : Set annulus) := by
  have hpos : ∀ x ∈ annulus, (0 : ℝ) < ‖x‖ := fun x hx => by linarith [hx.1]
  refine isDeformationRetract_of_deformation (fun p => ((1 - p.1) + p.1 / ‖p.2‖) • p.2) ?_
    (fun t ht x hx => ?_) (fun x _ => by simp) (fun x hx => ?_) fun t _ x _ hx => ?_
  · have hd : ContinuousOn (fun p : ℝ × ℂ => p.1 / ‖p.2‖) (Icc 0 1 ×ˢ annulus) :=
      continuous_fst.continuousOn.div continuous_snd.norm.continuousOn
        fun p hp => (hpos _ hp.2).ne'
    exact ((continuous_const.sub continuous_fst).continuousOn.add hd).smul
      continuous_snd.continuousOn
  · have hd : 0 ≤ t / ‖x‖ := div_nonneg ht.1 (hpos x hx).le
    simp only [annulus, mem_ofPred_eq,
      norm_smul_of_mem (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t + t / ‖x‖)]
    rw [add_mul, div_mul_cancel₀ _ (hpos x hx).ne']
    constructor <;> nlinarith [ht.1, ht.2, hx.1, hx.2]
  · simp only [sub_self, zero_add, mem_sphere_zero_iff_norm,
      norm_smul_of_mem (div_nonneg zero_le_one (hpos x hx).le)]
    rw [div_mul_cancel₀ _ (hpos x hx).ne']
  · rw [mem_sphere_zero_iff_norm] at hx
    simp [hx]

/-- Two closed discs of radius one that touch at the origin. -/
def twoDiscs : Set ℂ :=
  closedBall (-1) 1 ∪ closedBall 1 1

/-- The two tangent discs are compact. -/
theorem isCompact_twoDiscs : IsCompact twoDiscs :=
  (isCompact_closedBall _ _).union (isCompact_closedBall _ _)

/-- The two tangent discs are the closure of their interior. -/
theorem closure_interior_twoDiscs : closure (interior twoDiscs) = twoDiscs := by
  refine Subset.antisymm (closure_minimal interior_subset isCompact_twoDiscs.isClosed) ?_
  calc twoDiscs = closure (ball (-1 : ℂ) 1 ∪ ball 1 1) := by
        rw [closure_union, closure_ball _ one_ne_zero, closure_ball _ one_ne_zero]; rfl
    _ ⊆ closure (interior twoDiscs) := closure_mono <| interior_maximal
        (union_subset_union ball_subset_closedBall ball_subset_closedBall)
        (isOpen_ball.union isOpen_ball)

/-- Membership in a unit disc centred at `1` or `-1`, in coordinates. -/
theorem mem_closedBall_iff_re {c : ℝ} (hc : c ^ 2 = 1) (z : ℂ) :
    z ∈ closedBall (c : ℂ) 1 ↔ z.re ^ 2 + z.im ^ 2 ≤ 2 * c * z.re := by
  rw [mem_closedBall_iff_norm, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  constructor <;> intro h <;> nlinarith

/-- Membership in the left disc, in coordinates. -/
theorem mem_closedBall_neg_one (z : ℂ) :
    z ∈ closedBall (-1 : ℂ) 1 ↔ z.re ^ 2 + z.im ^ 2 ≤ -2 * z.re := by
  simpa using mem_closedBall_iff_re (c := -1) (by norm_num) z

/-- Membership in the right disc, in coordinates. -/
theorem mem_closedBall_one (z : ℂ) :
    z ∈ closedBall (1 : ℂ) 1 ↔ z.re ^ 2 + z.im ^ 2 ≤ 2 * z.re := by
  simpa using mem_closedBall_iff_re (c := 1) (by norm_num) z

/-- Membership in the two tangent discs, in coordinates. -/
theorem mem_twoDiscs_iff (z : ℂ) :
    z ∈ twoDiscs ↔ z.re ^ 2 + z.im ^ 2 ≤ -2 * z.re ∨ z.re ^ 2 + z.im ^ 2 ≤ 2 * z.re := by
  rw [twoDiscs, mem_union, mem_closedBall_neg_one, mem_closedBall_one]

/-- The frontier of the two tangent discs is their two circles. -/
theorem frontier_twoDiscs : frontier twoDiscs = sphere (-1 : ℂ) 1 ∪ sphere 1 1 := by
  rw [isCompact_twoDiscs.isClosed.frontier_eq]
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨hz, hi⟩
    have hb : z ∉ ball (-1 : ℂ) 1 ∧ z ∉ ball (1 : ℂ) 1 :=
      not_or.1 fun h => hi (interior_maximal (union_subset_union ball_subset_closedBall
        ball_subset_closedBall) (isOpen_ball.union isOpen_ball) h)
    rcases hz with h | h
    · exact Or.inl (le_antisymm h (not_lt.1 fun h' => hb.1 h'))
    · exact Or.inr (le_antisymm h (not_lt.1 fun h' => hb.2 h'))
  · intro z hz
    refine ⟨hz.imp (fun h => sphere_subset_closedBall h) (fun h => sphere_subset_closedBall h),
      fun hi => ?_⟩
    by_cases h0 : z = 0
    · subst h0
      refine absurd ?_ (notMem_interior (N := twoDiscs) (γ := fun s : ℝ => (s : ℂ) * Complex.I)
        (by fun_prop) ?_)
      · simpa using hi
      · filter_upwards [self_mem_nhdsWithin] with s (hs : (0 : ℝ) < s)
        simp [mem_twoDiscs_iff]
        positivity
    · have hsq : z.re ^ 2 + z.im ^ 2 = -2 * z.re ∨ z.re ^ 2 + z.im ^ 2 = 2 * z.re := by
        rcases hz with h | h <;> rw [mem_sphere_iff_norm] at h <;>
          have h' := congrArg (· ^ 2) h <;>
          simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
            Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im] at h'
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      have hre : z.re ≠ 0 := fun h => h0 (by
        rcases hsq with e | e <;> simp only [h] at e <;>
          exact Complex.ext (by simpa using h) (by simpa using e))
      refine absurd ?_ (notMem_interior (N := twoDiscs) (γ := fun s : ℝ => (1 + s) • z)
        (by fun_prop) ?_)
      · simpa using hi
      · filter_upwards [self_mem_nhdsWithin] with s (hs : (0 : ℝ) < s)
        simp only [mem_twoDiscs_iff, Complex.smul_re, Complex.smul_im, smul_eq_mul, not_or,
          not_le]
        constructor <;> rcases hsq with e | e <;>
          nlinarith [mul_pos hs (sq_pos_of_ne_zero hre), mul_nonneg hs.le (sq_nonneg z.im),
            mul_nonneg (sq_nonneg s) (sq_nonneg z.re), mul_nonneg (sq_nonneg s) (sq_nonneg z.im)]

/-- The two discs deformation retract onto the centre of the left one: first the right disc is
shrunk to the origin, then everything is pulled to the centre. -/
theorem isDeformationRetract_twoDiscs :
    IsDeformationRetract (Subtype.val ⁻¹' {-1} : Set twoDiscs) := by
  have hleft : Convex ℝ (closedBall (-1 : ℂ) 1) := convex_closedBall _ _
  have hright : Convex ℝ (closedBall (1 : ℂ) 1) := convex_closedBall _ _
  have h0l : (0 : ℂ) ∈ closedBall (-1 : ℂ) 1 := by simp
  have h0r : (0 : ℂ) ∈ closedBall (1 : ℂ) 1 := by simp
  have hnear : ∀ x ∈ twoDiscs, 0 < x.re → x ∈ closedBall (1 : ℂ) 1 := by
    intro x hx hp
    rw [mem_twoDiscs_iff] at hx
    rw [mem_closedBall_one]
    rcases hx with hx | hx <;> nlinarith
  have hfar : ∀ x ∈ twoDiscs, x.re ≤ 0 → x ∈ closedBall (-1 : ℂ) 1 := by
    intro x hx hp
    rw [mem_twoDiscs_iff] at hx
    rw [mem_closedBall_neg_one]
    rcases hx with hx | hx <;> nlinarith
  let q : ℝ × ℂ → ℂ := fun p => if p.2.re ≤ 0 then p.2 else (1 - min (2 * p.1) 1) • p.2
  have hq : ContinuousOn q (Icc 0 1 ×ˢ twoDiscs) := by
    refine ContinuousOn.if (g := fun p : ℝ × ℂ => (1 - min (2 * p.1) 1) • p.2) ?_
      (f := fun p : ℝ × ℂ => p.2) continuous_snd.continuousOn
      (by fun_prop : Continuous fun p : ℝ × ℂ => (1 - min (2 * p.1) 1) • p.2).continuousOn
    rintro p ⟨⟨-, hp⟩, hf⟩
    have hre : p.2.re = 0 :=
      frontier_le_subset_eq (f := fun p : ℝ × ℂ => p.2.re) (g := fun _ => 0)
        (by fun_prop) continuous_const hf
    have hz : p.2 = 0 := by
      rw [mem_twoDiscs_iff, hre] at hp
      exact Complex.ext (by simpa using hre) (by
        rcases hp with hp | hp <;> simp at hp ⊢ <;> nlinarith [sq_nonneg p.2.im])
    simp [hz]
  have hs : Continuous fun p : ℝ × ℂ => max (2 * p.1 - 1) 0 := by fun_prop
  refine isDeformationRetract_of_deformation
    (fun p => (1 - max (2 * p.1 - 1) 0) • q p + max (2 * p.1 - 1) 0 • (-1 : ℂ))
    (((continuous_const.sub hs).continuousOn.smul hq).add
      (hs.smul continuous_const).continuousOn) (fun t ht x hx => ?_)
    (fun x hx => ?_) (fun x hx => ?_) fun t _ x hx hxK => ?_
  · rcases le_total t (1 / 2) with h | h
    · rw [max_eq_right (by linarith)]
      simp only [q, sub_zero, one_smul, zero_smul, add_zero]
      split_ifs with hp
      · exact hx
      · refine Or.inr ?_
        have := hright (hnear x hx (not_le.1 hp)) h0r (a := 1 - min (2 * t) 1) (b := min (2 * t) 1)
          (by linarith [min_le_right (2 * t) 1]) (le_min (by linarith [ht.1]) zero_le_one) (by ring)
        simpa using this
    · rw [max_eq_left (by linarith)]
      simp only [q, min_eq_right (by linarith : (1 : ℝ) ≤ 2 * t), sub_self, zero_smul]
      refine Or.inl (hleft ?_ (mem_closedBall_self zero_le_one) (by linarith [ht.2]) (by linarith)
        (by ring))
      split_ifs with hp
      · exact hfar x hx hp
      · exact h0l
  · simp [q]
  · norm_num [q]
  · rw [mem_singleton_iff] at hxK
    subst hxK
    simp only [q, Complex.neg_re, Complex.one_re, neg_le_iff_add_nonneg, zero_add, zero_le_one,
      if_pos]
    rw [← add_smul, sub_add_cancel, one_smul]

/-- Two tangent circles are no union of disjoint simple closed curves. -/
theorem not_disjoint_curves_twoDiscs :
    ¬ ∃ (n : ℕ) (b : Fin n → Set ℂ), (∀ i, IsSimpleClosedCurve (b i)) ∧
      Pairwise (Disjoint on b) ∧ frontier twoDiscs = ⋃ i, b i := by
  rintro ⟨n, b, hb, hd, he⟩
  rw [frontier_twoDiscs] at he
  set F : Set ℂ := sphere (-1) 1 ∪ sphere 1 1
  have h0 : (0 : ℂ) ∈ F := Or.inl (by simp)
  have hconn : IsPreconnected F :=
    IsPreconnected.union 0 (by simp) (by simp)
      (isSimpleClosedCurve_sphere (-1) one_pos).isConnected.isPreconnected
      (isSimpleClosedCurve_sphere 1 one_pos).isConnected.isPreconnected
  obtain ⟨i, hi⟩ := mem_iUnion.1 (he ▸ h0)
  have hsub : F ⊆ b i := by
    intro x hx
    by_contra hxi
    have hclosed : IsClosed (⋃ (j) (_ : j ≠ i), b j) :=
      isClosed_iUnion_of_finite fun j =>
        isClosed_iUnion_of_finite fun _ => (hb j).isCompact.isClosed
    have hcov : F ⊆ b i ∪ ⋃ (j) (_ : j ≠ i), b j := fun y hy => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (he ▸ hy)
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩)
    obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hconn _ _ (hb i).isCompact.isClosed
      hclosed hcov ⟨0, h0, hi⟩ ⟨x, hx, (hcov hx).resolve_left hxi⟩
    obtain ⟨j, hj, hy''⟩ := mem_iUnion₂.1 hy'
    exact Set.disjoint_left.1 (hd hj) hy'' hy
  have hF : IsSimpleClosedCurve F := (hsub.antisymm (he ▸ subset_iUnion b i)) ▸ hb i
  have hpc := (hF.isConnected_diff_singleton h0).isPreconnected
  have hcov : F \ {0} ⊆ {z : ℂ | z.re < 0} ∪ {z : ℂ | 0 < z.re} := by
    rintro x ⟨hx, hx0⟩
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc
    have hre : x.re = 0 := le_antisymm hc.2 hc.1
    have h : x ∈ twoDiscs :=
      hx.imp (fun h => sphere_subset_closedBall h) (fun h => sphere_subset_closedBall h)
    rw [mem_twoDiscs_iff, hre] at h
    exact hx0 (Complex.ext (by simpa using hre) (by
      rcases h with h | h <;> simp at h ⊢ <;> nlinarith [sq_nonneg x.im]))
  obtain ⟨x, -, hx, hx'⟩ := hpc {z : ℂ | z.re < 0} {z : ℂ | 0 < z.re}
    (isOpen_lt Complex.continuous_re continuous_const)
    (isOpen_lt continuous_const Complex.continuous_re) hcov
    ⟨-2, ⟨Or.inl (by simp; norm_num), by simp⟩, by simp⟩
    ⟨2, ⟨Or.inr (by simp; norm_num), by simp⟩, by simp⟩
  exact lt_asymm (show x.re < 0 from hx) hx'

/-- The closed band of the torus around the meridian `w = 1`, where `Re w ≥ 0`. -/
def band : Set (Circle × Circle) :=
  {p | 0 ≤ (p.2 : ℂ).re}

/-- The band is compact. -/
theorem isCompact_band : IsCompact band :=
  (isClosed_le continuous_const (by fun_prop)).isCompact

/-- The real part of the exponential on the circle is the cosine. -/
theorem re_exp (x : ℝ) : (Circle.exp x : ℂ).re = Real.cos x := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The points of the circle with real part zero are the two quarter turns. -/
theorem exists_exp_of_re_eq_zero {w : Circle} (h : (w : ℂ).re = 0) :
    w = Circle.exp (Real.pi / 2) ∨ w = Circle.exp (-(Real.pi / 2)) := by
  have hn : Complex.normSq (w : ℂ) = 1 := Circle.normSq_coe w
  rw [Complex.normSq_apply, h, zero_mul, zero_add, mul_self_eq_one_iff] at hn
  rcases hn with e | e
  · exact Or.inl (Circle.ext (Complex.ext (by simp [h])
      (by rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two, e])))
  · exact Or.inr (Circle.ext (Complex.ext (by simp [h])
      (by rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_two, e])))

/-- The interior of the band is where the real part of the second coordinate is positive. -/
theorem interior_band : interior band = {p : Circle × Circle | 0 < (p.2 : ℂ).re} := by
  refine Subset.antisymm (fun p hp => ?_) (interior_maximal
    (fun p (hp : 0 < (p.2 : ℂ).re) => hp.le) (isOpen_lt continuous_const (by fun_prop)))
  have h0 : p ∈ band := interior_subset hp
  refine lt_of_le_of_ne (show 0 ≤ (p.2 : ℂ).re from h0) fun e => ?_
  rcases exists_exp_of_re_eq_zero e.symm with h | h
  · refine absurd ?_ (notMem_interior (N := band)
      (γ := fun s : ℝ => (p.1, Circle.exp (Real.pi / 2 + s))) (by fun_prop) ?_)
    · simpa [← h] using hp
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with s hs
      intro h'
      have h'' : 0 ≤ (Circle.exp (Real.pi / 2 + s) : ℂ).re := h'
      rw [re_exp, add_comm, Real.cos_add_pi_div_two] at h''
      linarith [Real.sin_pos_of_mem_Ioo hs]
  · refine absurd ?_ (notMem_interior (N := band)
      (γ := fun s : ℝ => (p.1, Circle.exp (-(Real.pi / 2) - s))) (by fun_prop) ?_)
    · simpa [← h] using hp
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with s hs
      intro h'
      have h'' : 0 ≤ (Circle.exp (-(Real.pi / 2) - s) : ℂ).re := h'
      rw [re_exp, show -(Real.pi / 2) - s = -(s + Real.pi / 2) by ring, Real.cos_neg,
        Real.cos_add_pi_div_two] at h''
      linarith [Real.sin_pos_of_mem_Ioo hs]

/-- The band is the closure of its interior. -/
theorem closure_interior_band : closure (interior band) = band := by
  refine Subset.antisymm (closure_minimal interior_subset isCompact_band.isClosed) fun p hp => ?_
  rcases eq_or_lt_of_le (show 0 ≤ (p.2 : ℂ).re from hp) with e | e
  · rw [interior_band]
    rcases exists_exp_of_re_eq_zero e.symm with h | h
    · have := mem_closure (U := {q : Circle × Circle | 0 < (q.2 : ℂ).re})
        (γ := fun s : ℝ => (p.1, Circle.exp (Real.pi / 2 - s))) (by fun_prop) ?_
      · simpa [← h] using this
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with s hs
      show 0 < (Circle.exp (Real.pi / 2 - s) : ℂ).re
      rw [re_exp, Real.cos_pi_div_two_sub]
      exact Real.sin_pos_of_mem_Ioo hs
    · have := mem_closure (U := {q : Circle × Circle | 0 < (q.2 : ℂ).re})
        (γ := fun s : ℝ => (p.1, Circle.exp (-(Real.pi / 2) + s))) (by fun_prop) ?_
      · simpa [← h] using this
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with s hs
      show 0 < (Circle.exp (-(Real.pi / 2) + s) : ℂ).re
      rw [re_exp, neg_add_eq_sub, Real.cos_sub_pi_div_two]
      exact Real.sin_pos_of_mem_Ioo hs
  · exact subset_closure (by rw [interior_band]; exact e)

/-- The frontier of the band is its two level circles. -/
theorem frontier_band : frontier band =
    {p : Circle × Circle | p.2 = Circle.exp (Real.pi / 2)} ∪
      {p : Circle × Circle | p.2 = Circle.exp (-(Real.pi / 2))} := by
  rw [isCompact_band.isClosed.frontier_eq, interior_band]
  ext p
  simp only [Set.mem_sdiff, mem_ofPred_eq, mem_union, band]
  constructor
  · rintro ⟨h1, h2⟩
    exact exists_exp_of_re_eq_zero (le_antisymm (not_lt.1 h2) h1)
  · rintro (h | h) <;> simp [h]

/-- A level circle of the torus is a simple closed curve. -/
theorem isSimpleClosedCurve_level (w : Circle) :
    IsSimpleClosedCurve {p : Circle × Circle | p.2 = w} := by
  refine ⟨fun z => (z, w), isEmbedding_prodMkLeft w, ?_⟩
  ext ⟨z, u⟩
  simp [eq_comm]

/-- The middle circle is a deformation retract of the band. -/
theorem isDeformationRetract_band :
    IsDeformationRetract (Subtype.val ⁻¹' {p : Circle × Circle | p.2 = 1} : Set band) := by
  have harg : ∀ p ∈ band, |Complex.arg (p.2 : ℂ)| ≤ Real.pi / 2 := fun p hp =>
    Complex.abs_arg_le_pi_div_two_iff.2 hp
  have hslit : ∀ p ∈ band, (p.2 : ℂ) ∈ Complex.slitPlane := fun p hp =>
    Complex.mem_slitPlane_iff_arg.2 ⟨fun e => by
      have := harg p hp; rw [e, abs_of_pos Real.pi_pos] at this; linarith [Real.pi_pos],
      Circle.coe_ne_zero p.2⟩
  refine isDeformationRetract_of_deformation
    (fun q => (q.2.1, Circle.exp ((1 - q.1) * Complex.arg (q.2.2 : ℂ)))) ?_
    (fun t ht p hp => ?_) (fun p _ => by simp) (fun p _ => by simp)
    fun t _ p _ hp => ?_
  · refine ContinuousOn.prodMk (by fun_prop) (Circle.exp.continuous.comp_continuousOn
      (ContinuousOn.mul (by fun_prop) ?_))
    intro q hq
    exact ((Complex.continuousAt_arg (hslit _ hq.2)).comp
      (f := fun q : ℝ × Circle × Circle => (q.2.2 : ℂ))
      ((by fun_prop : Continuous fun q : ℝ × Circle × Circle =>
        (q.2.2 : ℂ)).continuousAt)).continuousWithinAt
  · show 0 ≤ (Circle.exp _ : ℂ).re
    rw [re_exp]
    refine Real.cos_nonneg_of_mem_Icc (abs_le.1 ?_)
    rw [abs_mul, abs_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t)]
    nlinarith [harg p hp, abs_nonneg (Complex.arg (p.2 : ℂ)), ht.1]
  · obtain ⟨z, w⟩ := p
    obtain rfl : w = 1 := hp
    simp

/-- The whole torus retracts onto its meridian, although it does not deformation retract onto
it. -/
theorem exists_retraction_torus :
    ∃ r : C((univ : Set (Circle × Circle)), (univ : Set (Circle × Circle))),
      (∀ x, r x ∈ (Subtype.val ⁻¹' {p : Circle × Circle | p.2 = 1} :
        Set (univ : Set (Circle × Circle)))) ∧
        ∀ a ∈ (Subtype.val ⁻¹' {p : Circle × Circle | p.2 = 1} :
          Set (univ : Set (Circle × Circle))), r a = a :=
  ⟨⟨fun x => ⟨(x.1.1, 1), mem_univ _⟩, by fun_prop⟩, fun _ => rfl,
    fun a (ha : a.1.2 = 1) => Subtype.ext (Prod.ext rfl ha.symm)⟩

end Surface.NeighbourhoodExamples
