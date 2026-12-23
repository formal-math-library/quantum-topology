/-
Numbers of points of joined loops on hypersurfaces.
-/
import Canon.Lemmas.Manifold.HypersurfaceLoops
import Canon.Lemmas.Manifold.TubeIntersection.Count

/-!
# Joined loops and hypersurfaces

The number of points on a hypersurface adds up when two loops with one base point are joined.  The
loops rest near the base point, so that they are joined smoothly.

## Main definitions

* `Manifold.looped`: the closed curve of a curve on the unit interval.
* `Manifold.joinCurves`: two curves, one after the other.

## Main result

* `Manifold.loopCount_joinCurves`: the numbers of points add up.
-/

open Module Set Function Filter
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Manifold

section Curves

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] {f h : ℝ → N} {x : N} {ε δ : ℝ}

/-- The closed curve of a curve on the unit interval. -/
def looped (f : ℝ → N) (θ : ℝ) : N :=
  f (Int.fract θ)

omit [TopologicalSpace N] in
theorem looped_add_one (f : ℝ → N) (θ : ℝ) : looped f (θ + 1) = looped f θ :=
  congrArg f (Int.fract_add_one θ)

omit [TopologicalSpace N] in
/-- Between two integers the closed curve is the given one, shifted. -/
theorem looped_eventuallyEq {θ : ℝ} (h0 : Int.fract θ ≠ 0) :
    looped f =ᶠ[𝓝 θ] fun η => f (η - ⌊θ⌋) := by
  have h1 : (⌊θ⌋ : ℝ) < θ := lt_of_le_of_ne (Int.floor_le θ) fun h => h0 (by
    rw [Int.fract, ← h, Int.floor_intCast, sub_self])
  filter_upwards [Ioo_mem_nhds h1 (Int.lt_floor_add_one θ)] with η hη
  rw [looped, Int.fract, Int.floor_eq_iff.2 ⟨hη.1.le, hη.2⟩]

omit [TopologicalSpace N] in
/-- A curve that rests at its ends gives a closed curve that rests at the integers. -/
theorem looped_eventuallyEq_const (hε : 0 < ε) (h0 : ∀ t ≤ ε, f t = x)
    (h1 : ∀ t, 1 - ε ≤ t → f t = x) {θ : ℝ} (hθ : Int.fract θ = 0) :
    looped f =ᶠ[𝓝 θ] fun _ => x := by
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, (n : ℝ) = θ := ⟨⌊θ⌋, by
    rw [Int.fract, sub_eq_zero] at hθ
    exact hθ.symm⟩
  filter_upwards [Ioo_mem_nhds (show (n : ℝ) - min ε 1 < n by linarith [lt_min hε one_pos])
    (show (n : ℝ) < n + min ε 1 by linarith [lt_min hε one_pos])] with η hη
  have hm := min_le_left ε 1
  have hm1 := min_le_right ε 1
  rcases le_or_gt (n : ℝ) η with h | h
  · have : ⌊η⌋ = n := Int.floor_eq_iff.2 ⟨h, by linarith [hη.2]⟩
    exact h0 _ (by rw [Int.fract, this]; linarith [hη.2])
  · have : ⌊η⌋ = n - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith [hη.1], by
      push_cast; linarith⟩
    exact h1 _ (by rw [Int.fract, this]; push_cast; linarith [hη.1])

/-- A smooth curve that rests at its ends gives a smooth closed curve. -/
theorem contMDiff_looped (hf : ContMDiff 𝓘(ℝ, ℝ) IN ∞ f) (hε : 0 < ε) (h0 : ∀ t ≤ ε, f t = x)
    (h1 : ∀ t, 1 - ε ≤ t → f t = x) : ContMDiff 𝓘(ℝ, ℝ) IN ∞ (looped f) := fun θ => by
  by_cases hθ : Int.fract θ = 0
  · exact contMDiffAt_const.congr_of_eventuallyEq (looped_eventuallyEq_const hε h0 h1 hθ)
  · exact ((hf _).comp θ (contDiff_id.sub
      contDiff_const).contMDiff.contMDiffAt).congr_of_eventuallyEq (looped_eventuallyEq hθ)

/-- Two curves on the unit interval, one after the other. -/
def joinCurves (f h : ℝ → N) (t : ℝ) : N :=
  if t ≤ 1 / 2 then f (2 * t) else h (2 * t - 1)

/-- Smooth curves that rest at their common end are joined smoothly. -/
theorem contMDiff_joinCurves (hf : ContMDiff 𝓘(ℝ, ℝ) IN ∞ f) (hh : ContMDiff 𝓘(ℝ, ℝ) IN ∞ h)
    (hε : 0 < ε) (hδ : 0 < δ) (h1 : ∀ t, 1 - ε ≤ t → f t = x) (h0 : ∀ t ≤ δ, h t = x) :
    ContMDiff 𝓘(ℝ, ℝ) IN ∞ (joinCurves f h) := fun t => by
  rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
  · refine ((hf _).comp t (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt
      ).congr_of_eventuallyEq (f := fun s => f (2 * s)) ?_
    filter_upwards [Iio_mem_nhds ht] with s hs using if_pos hs.le
  · refine (contMDiffAt_const (c := x)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show 1 / 2 - ε / 2 < (1 / 2 : ℝ) by linarith)
      (show (1 / 2 : ℝ) < 1 / 2 + δ / 2 by linarith)] with s hs
    unfold joinCurves
    split_ifs
    · exact h1 _ (by linarith [hs.1])
    · exact h0 _ (by linarith [hs.2])
  · refine ((hh _).comp t ((contDiff_const.mul contDiff_id).sub contDiff_const
      ).contMDiff.contMDiffAt).congr_of_eventuallyEq (f := fun s => h (2 * s - 1)) ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs using if_neg (not_le.2 hs)

end Curves

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {S : Type*} [TopologicalSpace S] [ChartedSpace HB S] [IsManifold IB ∞ S]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {g : S → N} {G : Type*} [AddCommGroup G] {κ : S → G}

section Pieces

variable {c c' : ℝ → N} {a d θ : ℝ} {b : S} {x : N}

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ S] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] in
/-- Transversality after a change of parameter. -/
theorem surjective_sumDeriv_reparam (ha : a ≠ 0) (h : c' =ᶠ[𝓝 θ] fun η => c (a * η + d))
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) IN c (a * θ + d)) :
    Surjective (sumDeriv 𝓘(ℝ, ℝ) IB IN c' g θ b) ↔
      Surjective (sumDeriv 𝓘(ℝ, ℝ) IB IN c g (a * θ + d) b) := by
  have hσ : HasDerivAt (fun η => a * η + d) a θ := by
    simpa using ((hasDerivAt_id θ).const_mul a).add_const d
  have hd (v : ℝ) : (show EN from mfderiv 𝓘(ℝ, ℝ) IN c' θ v) =
      mfderiv 𝓘(ℝ, ℝ) IN c (a * θ + d) (a * v : ℝ) := by
    rw [h.mfderiv_eq]
    have h1 := mfderiv_comp θ hc hσ.differentiableAt.mdifferentiableAt
    refine (DFunLike.congr_fun h1 v).trans (congrArg (mfderiv 𝓘(ℝ, ℝ) IN c (a * θ + d)) ?_)
    rw [mfderiv_eq_fderiv, hσ.hasFDerivAt.fderiv]
    exact (mul_comm v a)
  refine ⟨fun hs y => ?_, fun hs y => ?_⟩
  · obtain ⟨⟨v, w⟩, hvw⟩ := hs y
    exact ⟨(a * v, w), (congrArg (· + (show EN from mfderiv IB IN g b w)) (hd v)).symm.trans hvw⟩
  · obtain ⟨⟨v, w⟩, hvw⟩ := hs y
    exact ⟨(a⁻¹ * v, w), (congrArg (· + (show EN from mfderiv IB IN g b w)) ((hd _).trans
      (congrArg (mfderiv 𝓘(ℝ, ℝ) IN c (a * θ + d)) (mul_inv_cancel_left₀ ha v)))).trans hvw⟩

/-- The sign after an increasing change of parameter. -/
theorem intersectionSign_reparam (oS : Orientation IB S) (oN : Orientation IN N) (ha : 0 < a)
    (h : c' =ᶠ[𝓝 θ] fun η => c (a * η + d)) (hc : MDifferentiableAt 𝓘(ℝ, ℝ) IN c (a * θ + d))
    (hg : MDifferentiableAt IB IN g b) :
    intersectionSign lineOrientation oS oN c' g θ b =
      intersectionSign lineOrientation oS oN c g (a * θ + d) b := by
  have hσ : HasDerivAt (fun η => a * η + d) a θ := by
    simpa using ((hasDerivAt_id θ).const_mul a).add_const d
  rw [intersectionSign_congr_of_eventuallyEq h]
  exact DiscEmbedding.intersectionSign_comp (σ := fun η => a * η + d) (τ := id) (a := θ) (b := b) oN
    (Orientation.preservesAt_real_of_deriv_pos rfl rfl (by rwa [hσ.deriv])) (oS.preservesAt_id b)
    hσ.differentiableAt.mdifferentiableAt mdifferentiableAt_id hc hg

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ S] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] in
/-- The differential of a resting curve adds nothing. -/
theorem surjective_sumDeriv_of_const {θ' : ℝ} (h : c =ᶠ[𝓝 θ] fun _ => x)
    (hs : Surjective (sumDeriv 𝓘(ℝ, ℝ) IB IN c g θ b)) :
    Surjective (sumDeriv 𝓘(ℝ, ℝ) IB IN c' g θ' b) := fun y => by
  obtain ⟨⟨v, w⟩, hvw⟩ := hs y
  have h0 : (show EN from mfderiv 𝓘(ℝ, ℝ) IN c θ v) = 0 := by
    rw [h.mfderiv_eq, mfderiv_const]
    rfl
  refine ⟨(0, w), Eq.trans ?_ hvw⟩
  refine congrArg (· + (show EN from mfderiv IB IN g b w)) (Eq.trans ?_ h0.symm)
  exact map_zero (mfderiv 𝓘(ℝ, ℝ) IN c' θ')

omit [FiniteDimensional ℝ EN] in
/-- A resting curve has no crossings with a sign. -/
theorem intersectionSign_of_const (oS : Orientation IB S) (oN : Orientation IN N)
    (h : c =ᶠ[𝓝 θ] fun _ => x) : intersectionSign lineOrientation oS oN c g θ b = 0 := by
  by_contra h1
  have h2 := (intersectionSign_ne_zero_iff.1 h1).2.1 (a₁ := (1, 0)) (a₂ := (0, 0)) (by
    refine congrArg (· + (show EN from mfderiv IB IN g b 0)) ?_
    rw [h.mfderiv_eq, mfderiv_const]
    rfl)
  exact one_ne_zero (congrArg Prod.fst h2)

end Pieces

section Join

variable [T2Space N] [IB.Boundaryless] {f h : ℝ → N} {x : N} {ε : ℝ}

/-- **The numbers of points of two loops add up** when the loops are joined. -/
theorem loopCount_joinCurves (oS : Orientation IB S) (oN : Orientation IN N) [IN.Boundaryless]
    (hdim : 1 + finrank ℝ EB = finrank ℝ EN) (hg : ContMDiff IB IN ∞ g) (hgp : IsProperMap g)
    (hf : ContMDiff 𝓘(ℝ, ℝ) IN ∞ f) (hh : ContMDiff 𝓘(ℝ, ℝ) IN ∞ h) (hε : 0 < ε)
    (f0 : ∀ t ≤ ε, f t = x) (f1 : ∀ t, 1 - ε ≤ t → f t = x) (h0 : ∀ t ≤ ε, h t = x)
    (h1 : ∀ t, 1 - ε ≤ t → h t = x)
    (ht : Transverse 𝓘(ℝ, ℝ) IB IN (looped (joinCurves f h)) g) :
    Transverse 𝓘(ℝ, ℝ) IB IN (looped f) g ∧ Transverse 𝓘(ℝ, ℝ) IB IN (looped h) g ∧
      loopCount g κ oS oN (looped (joinCurves f h)) =
        loopCount g κ oS oN (looped f) + loopCount g κ oS oN (looped h) := by
  set k := joinCurves f h with hk
  have hks : ContMDiff 𝓘(ℝ, ℝ) IN ∞ k := contMDiff_joinCurves hf hh hε hε f1 h0
  have k0 : ∀ t ≤ min (ε / 2) (1 / 2), k t = x := fun t h' => by
    rw [hk, joinCurves, if_pos (h'.trans (min_le_right _ _))]
    exact f0 _ (by linarith [h'.trans (min_le_left _ _)])
  have k1 : ∀ t, 1 - min (ε / 2) (1 / 4) ≤ t → k t = x := fun t h' => by
    have h2 := min_le_right (ε / 2) (1 / 4)
    have h3 := min_le_left (ε / 2) (1 / 4)
    rw [hk, joinCurves, if_neg (by linarith)]
    exact h1 _ (by linarith)
  have hε' : 0 < min (ε / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
  have k0' : ∀ t ≤ min (ε / 2) (1 / 4), k t = x := fun t h' =>
    k0 t (h'.trans (min_le_min le_rfl (by norm_num)))
  have hcf := contMDiff_looped hf hε f0 f1
  have hch := contMDiff_looped hh hε h0 h1
  have hck := contMDiff_looped hks hε' k0' k1
  have hgd := hg.mdifferentiable (by simp)
  -- the two halves
  have ef {θ : ℝ} (h' : θ ∈ Ioo (0 : ℝ) (1 / 2)) :
      looped k =ᶠ[𝓝 θ] fun η => looped f (2 * η + 0) := by
    filter_upwards [Ioo_mem_nhds h'.1 h'.2] with η hη
    rw [looped, looped, Int.fract_eq_self.2 ⟨hη.1.le, by linarith [hη.2]⟩,
      Int.fract_eq_self.2 ⟨by linarith [hη.1], by linarith [hη.2]⟩, add_zero]
    exact if_pos hη.2.le
  have eh {θ : ℝ} (h' : θ ∈ Ioo (1 / 2 : ℝ) 1) :
      looped k =ᶠ[𝓝 θ] fun η => looped h (2 * η + -1) := by
    filter_upwards [Ioo_mem_nhds h'.1 h'.2] with η hη
    rw [looped, looped, Int.fract_eq_self.2 ⟨by linarith [hη.1], hη.2⟩,
      Int.fract_eq_self.2 ⟨by linarith [hη.1], by linarith [hη.2]⟩]
    exact if_neg (not_le.2 hη.1)
  -- the curves rest at the integers
  have c0 : looped k =ᶠ[𝓝 0] fun _ => x := looped_eventuallyEq_const hε' k0' k1 Int.fract_zero
  have tr {f' : ℝ → N} (hf' : ContMDiff 𝓘(ℝ, ℝ) IN ∞ (looped f')) (f0' : ∀ t ≤ ε, f' t = x)
      (f1' : ∀ t, 1 - ε ≤ t → f' t = x) {d : ℝ}
      (e : ∀ τ ∈ Ioo (0 : ℝ) 1, looped k =ᶠ[𝓝 ((τ + d) / 2)] fun η => looped f' (2 * η + -d)) :
      Transverse 𝓘(ℝ, ℝ) IB IN (looped f') g := fun θ b hb => by
    by_cases hθ : Int.fract θ = 0
    · have h2 := looped_eventuallyEq_const hε f0' f1' hθ
      exact surjective_sumDeriv_of_const c0 (ht 0 b (c0.self_of_nhds.trans
        (h2.self_of_nhds.symm.trans hb)))
    · have hτ : Int.fract θ ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne (Int.fract_nonneg θ) (Ne.symm hθ), Int.fract_lt_one θ⟩
      have h2 := e _ hτ
      have h3 : 2 * ((Int.fract θ + d) / 2) + -d = Int.fract θ := by ring
      have h4 : looped f' (Int.fract θ) = looped f' θ := by rw [looped, looped, Int.fract_fract]
      have h5 := ht ((Int.fract θ + d) / 2) b (h2.self_of_nhds.trans
        ((congrArg (looped f') h3).trans (h4.trans hb)))
      rw [surjective_sumDeriv_reparam two_ne_zero h2 (hf'.mdifferentiableAt (by simp)), h3] at h5
      refine (surjective_sumDeriv_reparam (c := looped f') (a := 1) (d := -⌊θ⌋) one_ne_zero
        (Eventually.of_forall fun η => ?_) (hf'.mdifferentiableAt (by simp))).2 ?_
      · show f' _ = f' _
        rw [one_mul, ← Int.cast_neg, Int.fract_add_intCast]
      · rwa [one_mul, ← sub_eq_add_neg]
  have tf := tr hcf f0 f1 (d := 0) fun τ hτ => by
    simpa using ef (θ := (τ + 0) / 2) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have th := tr hch h0 h1 (d := 1) fun τ hτ => eh ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine ⟨tf, th, ?_⟩
  let F (q : ℝ × S) : G := intersectionSign lineOrientation oS oN (looped k) g q.1 q.2 • κ q.2
  have hF0 {q : ℝ × S} (h' : looped k =ᶠ[𝓝 q.1] fun _ => x) : F q = 0 := by
    simp only [F, intersectionSign_of_const oS oN h', zero_smul]
  have hfin : ((Icc (0 : ℝ) 1 ×ˢ (univ : Set S)) ∩ support F).Finite := by
    refine (ht.finite_inter_of_isCompact (hck.of_le (by simp)) (hg.of_le (by simp))
      (by rw [finrank_self, hdim]) (C := Icc (0 : ℝ) 1 ×ˢ (g ⁻¹' (looped k '' Icc (0 : ℝ) 1)))
      (isCompact_Icc.prod (hgp.isCompact_preimage (isCompact_Icc.image hck.continuous)))).subset ?_
    rintro ⟨θ, b⟩ ⟨⟨hθ, -⟩, hb⟩
    have h0 : intersectionSign lineOrientation oS oN (looped k) g θ b ≠ 0 := fun h0 => hb (by
      simp only [F, h0, zero_smul])
    have he := (intersectionSign_ne_zero_iff.1 h0).1
    exact ⟨⟨hθ, θ, hθ, he⟩, he⟩
  have h12 : looped k =ᶠ[𝓝 (1 / 2)] fun _ => x := by
    filter_upwards [looped_eventuallyEq (f := k) (θ := 1 / 2) (by norm_num [Int.fract]),
      Ioo_mem_nhds (show 1 / 2 - ε / 2 < (1 / 2 : ℝ) by linarith)
      (show (1 / 2 : ℝ) < 1 / 2 + ε / 2 by linarith)] with s hs hs'
    rw [hs, show ⌊(1 / 2 : ℝ)⌋ = 0 by norm_num, Int.cast_zero, sub_zero, hk, joinCurves]
    split_ifs
    · exact f1 _ (by linarith [hs'.1])
    · exact h0 _ (by linarith [hs'.2])
  have hsplit : loopCount g κ oS oN (looped k) =
      ∑ᶠ q ∈ Ioo (0 : ℝ) (1 / 2) ×ˢ (univ : Set S), F q +
        ∑ᶠ q ∈ Ioo (1 / 2 : ℝ) 1 ×ˢ (univ : Set S), F q := by
    rw [← finsum_mem_union']
    · refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun q => and_congr_left fun hq => ?_)
      simp only [mem_union, mem_prod, mem_univ, and_true]
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · have n0 : q.1 ≠ 0 := fun e => hq (hF0 (by rw [e]; exact c0))
        have n1 : q.1 ≠ 1 / 2 := fun e => hq (hF0 (by rw [e]; exact h12))
        rcases lt_or_gt_of_ne n1 with h2 | h2
        · exact .inl ⟨lt_of_le_of_ne h'.1 n0.symm, h2⟩
        · exact .inr ⟨h2, h'.2⟩
      · rcases h' with h' | h'
        · exact ⟨h'.1.le, by linarith [h'.2]⟩
        · exact ⟨by linarith [h'.1], h'.2⟩
    · refine disjoint_left.2 fun q h2 h3 => ?_
      linarith [h2.1.2, h3.1.1]
    · exact hfin.subset fun q h' => ⟨⟨⟨h'.1.1.1.le, by linarith [h'.1.1.2]⟩, trivial⟩, h'.2⟩
    · exact hfin.subset fun q h' => ⟨⟨⟨by linarith [h'.1.1.1], h'.1.1.2.le⟩, trivial⟩, h'.2⟩
  have half {f' : ℝ → N} (hf' : ContMDiff 𝓘(ℝ, ℝ) IN ∞ (looped f')) (f0' : ∀ t ≤ ε, f' t = x)
      (f1' : ∀ t, 1 - ε ≤ t → f' t = x) {d : ℝ}
      (e : ∀ θ ∈ Ioo (d / 2) ((1 + d) / 2), looped k =ᶠ[𝓝 θ] fun η => looped f' (2 * η + -d)) :
      ∑ᶠ q ∈ Ioo (d / 2) ((1 + d) / 2) ×ˢ (univ : Set S), F q =
        loopCount g κ oS oN (looped f') := by
    have h2 : loopCount g κ oS oN (looped f') = ∑ᶠ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set S),
        intersectionSign lineOrientation oS oN (looped f') g q.1 q.2 • κ q.2 := by
      refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun q => and_congr_left fun hq => ?_)
      simp only [mem_prod, mem_univ, and_true]
      refine ⟨fun h' => ⟨lt_of_le_of_ne h'.1 fun e0 => hq ?_, h'.2⟩, fun h' => ⟨h'.1.le, h'.2⟩⟩
      have := looped_eventuallyEq_const hε f0' f1' (θ := q.1) (by rw [← e0, Int.fract_zero])
      simp only [intersectionSign_of_const oS oN this, zero_smul]
    rw [h2]
    have hB : BijOn (fun η => 2 * η + -d) (Ioo (d / 2) ((1 + d) / 2)) (Ioo 0 1) := by
      refine ⟨fun η hη => ⟨?_, ?_⟩, fun a _ b _ hab => ?_,
        fun η hη => ⟨(η + d) / 2, ⟨by linarith [hη.1], by linarith [hη.2]⟩, ?_⟩⟩
      · show 0 < 2 * η + -d
        linarith [hη.1]
      · show 2 * η + -d < 1
        linarith [hη.2]
      · have : 2 * a + -d = 2 * b + -d := hab
        linarith
      · show 2 * ((η + d) / 2) + -d = η
        ring
    refine finsum_mem_eq_of_bijOn (Prod.map (fun η => 2 * η + -d) id) (hB.prodMap (bijOn_id _))
      fun q hq => ?_
    exact congrArg (· • κ q.2) (intersectionSign_reparam oS oN two_pos (e _ hq.1)
      (hf'.mdifferentiableAt (by simp)) (hgd _))
  rw [hsplit]
  refine congrArg₂ (· + ·) ?_ ?_
  · have := half hcf f0 f1 (d := 0) fun θ hθ => by
      simpa using ef (θ := θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    simpa using this
  · have := half hch h0 h1 (d := 1) fun θ hθ => eh ⟨hθ.1, by linarith [hθ.2]⟩
    rwa [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at this

end Join

end Manifold
