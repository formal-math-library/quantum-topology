/-
Vector bundles over open manifolds of the dimension of their rank have sections without zeros.
-/
import Canon.Lemmas.Supplements.BallOrder
import Canon.Lemmas.Manifold.GenericSection
import Mathlib.Analysis.Convex.Gauge
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Sections without zeros over open manifolds

A vector bundle whose rank is the dimension of a manifold without compact components has a section
without zeros: the zeros are pushed to infinity, from each ball to a later one.

## Main results

* `Supplements.exists_section_ne_zero_of_open`: the section.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Module Topology MeasureTheory

noncomputable section

namespace Supplements

variable {V : Type*} [NormedAddCommGroup V]

/-- **Cones.**  A continuous map on a sphere without zeros extends to a continuous map whose only
zero is a given point within the sphere. -/
theorem exists_extension_single_zero [NormedSpace ℝ V] [FiniteDimensional ℝ V] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : V → F} (hg : ContinuousOn g (sphere 0 1))
    (h0 : ∀ u ∈ sphere (0 : V) 1, g u ≠ 0) {y : V} (hy : y ∈ ball (0 : V) 1) :
    ∃ G : V → F, Continuous G ∧ (∀ u ∈ sphere 0 1, G u = g u) ∧ ∀ u, G u = 0 → u = y := by
  have := FiniteDimensional.proper_real V
  have hK : closedBall (-y) 1 ∈ 𝓝 (0 : V) := closedBall_mem_nhds_of_mem (by simpa using hy)
  have hKc : Convex ℝ (closedBall (-y) 1) := convex_closedBall _ _
  let m : V → ℝ := fun u => gauge (closedBall (-y) 1) (u - y)
  have hm : Continuous m := (continuous_gauge hKc hK).comp (continuous_id.sub continuous_const)
  have hm0 : ∀ u, u ≠ y → 0 < m u := fun u hu =>
    (gauge_pos (absorbent_nhds_zero hK) (NormedSpace.isVonNBounded_iff ℝ |>.2
      isBounded_closedBall)).2 (sub_ne_zero.2 hu)
  have hm1 : ∀ u, gauge (closedBall (-y) 1) u = 1 ↔ y + u ∈ sphere (0 : V) 1 := fun u => by
    rw [gauge_eq_one_iff_mem_frontier hKc hK, frontier_closedBall _ one_ne_zero,
      mem_sphere_iff_norm, mem_sphere_zero_iff_norm, sub_neg_eq_add, add_comm]
  let P : V → V := fun u => y + (m u)⁻¹ • (u - y)
  have hP : MapsTo P {y}ᶜ (sphere 0 1) := fun u hu => (hm1 _).1 (by
    rw [gauge_smul_of_nonneg (inv_nonneg.2 (hm0 u hu).le), smul_eq_mul]
    exact inv_mul_cancel₀ (hm0 u hu).ne')
  have hPc : ContinuousOn P {y}ᶜ := continuousOn_const.add
    ((hm.continuousOn.inv₀ fun u hu => (hm0 u hu).ne').smul
      (continuousOn_id.sub continuousOn_const))
  have hmy : m y = 0 := by simp [m]
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : V) 1).exists_bound_of_continuousOn hg
  refine ⟨fun u => m u • g (P u), continuous_iff_continuousAt.2 fun u => ?_, fun u hu => ?_,
    fun u hu => by_contra fun h => ?_⟩
  · by_cases hu : u = y
    · subst hu
      have h1 : Tendsto (fun z => C * m z) (𝓝 u) (𝓝 0) := by
        simpa [hmy] using (hm.tendsto u).const_mul C
      show Tendsto (fun z => m z • g (P z)) (𝓝 u) (𝓝 (m u • g (P u)))
      rw [hmy, zero_smul]
      refine squeeze_zero_norm (fun z => ?_) h1
      by_cases hz : z = u
      · simp [hz, hmy]
      · rw [norm_smul, Real.norm_of_nonneg (hm0 z hz).le, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC _ (hP hz)) (hm0 z hz).le
    · exact (hm.continuousOn.smul (hg.comp hPc hP)).continuousAt
        (isOpen_compl_singleton.mem_nhds hu)
  · have h1 : m u = 1 := (hm1 _).2 (by rwa [add_sub_cancel])
    simp [P, h1]
  · exact (smul_ne_zero (hm0 u h).ne' (h0 _ (hP h))) hu

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {κ : Type*} {O : κ → Set M}
  {T : κ → κ → M → V →ₗ[ℝ] V}

/-- The changes of frames of a vector bundle keep sections continuous. -/
theorem continuousOn_change (hTs : ∀ k l v, ContinuousOn (fun x => T k l x v) (O k ∩ O l))
    {k l : κ} {w : M → V} {S : Set M} (hS : S ⊆ O k ∩ O l) (hw : ContinuousOn w S) :
    ContinuousOn (fun x => T k l x (w x)) S := by
  have h : ContinuousOn (fun x => LinearMap.toContinuousLinearMap (T k l x)) (O k ∩ O l) :=
    continuousOn_clm_apply.2 fun v => hTs k l v
  exact (h.mono hS).clm_apply hw

/-- **Gathered zeros.**  A continuous section of a vector bundle without zeros on the sphere around
a ball can be changed within the ball so that a given point is its only zero there. -/
theorem exists_section_single_zero [T2Space M]
    (hT : ∀ k l m, ∀ x ∈ O k, x ∈ O l → x ∈ O m → ∀ v, T k l x (T l m x v) = T k m x v)
    (hT1 : ∀ k, ∀ x ∈ O k, T k k x = LinearMap.id)
    (hTs : ∀ k l v, ContinuousOn (fun x => T k l x v) (O k ∩ O l))
    {φ : V → M} (hφ : IsOpenEmbedding φ) {k : κ} (hφO : range φ ⊆ O k) {s : M → κ → V}
    (hs : ∀ l, ContinuousOn (fun x => s x l) (O l))
    (hsT : ∀ l m, ∀ x ∈ O l, x ∈ O m → T l m x (s x m) = s x l)
    (h0 : ∀ x ∈ φ '' sphere 0 1, s x k ≠ 0) {q : M} (hq : q ∈ φ '' ball 0 1) :
    ∃ s' : M → κ → V, (∀ l, ContinuousOn (fun x => s' x l) (O l)) ∧
      (∀ l m, ∀ x ∈ O l, x ∈ O m → T l m x (s' x m) = s' x l) ∧
      (∀ x ∉ φ '' ball 0 1, s' x = s x) ∧ ∀ x ∈ φ '' ball 0 1, s' x k = 0 → x = q := by
  classical
  have := FiniteDimensional.proper_real V
  obtain ⟨y, hy, rfl⟩ := hq
  obtain ⟨G, hG, hGs, hG0⟩ := exists_extension_single_zero (g := fun u => s (φ u) k)
    (((hs k).comp_continuous hφ.continuous fun u => hφO ⟨u, rfl⟩).continuousOn)
    (fun u hu => h0 _ ⟨u, hu, rfl⟩) hy
  let ψ := Function.invFun φ
  have hψ : ∀ u, ψ (φ u) = u := Function.leftInverse_invFun hφ.injective
  have hψc : ContinuousOn ψ (range φ) := by
    rintro _ ⟨u, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, ← hφ.map_nhds_eq, tendsto_map'_iff, hψ]
    exact tendsto_id.congr fun u => (hψ u).symm
  have hcl : closure (φ '' ball 0 1) ⊆ φ '' closedBall 0 1 := closure_minimal
    (image_mono ball_subset_closedBall) ((isCompact_closedBall _ _).image hφ.continuous).isClosed
  refine ⟨fun x l => if x ∈ φ '' ball 0 1 then T l k x (G (ψ x)) else s x l, fun l => ?_,
    fun l m x hl hm => ?_, fun x hx => funext fun l => if_neg hx, ?_⟩
  · refine ContinuousOn.if (fun x hx => ?_) (continuousOn_change hTs
      (fun x hx => ⟨hx.1, hφO (image_subset_range _ _ (hcl hx.2))⟩)
      (hG.comp_continuousOn (hψc.mono fun x hx => image_subset_range _ _ (hcl hx.2))))
      ((hs l).mono inter_subset_left)
    have h1 : x ∈ frontier (φ '' ball 0 1) := hx.2
    rw [(hφ.isOpenMap _ isOpen_ball).frontier_eq] at h1
    obtain ⟨u, hu, rfl⟩ := hcl h1.1
    have hu' : u ∈ sphere (0 : V) 1 := by
      rw [← closedBall_sdiff_ball]
      exact ⟨hu, fun h => h1.2 ⟨u, h, rfl⟩⟩
    rw [hψ, hGs u hu', hsT l k _ hx.1 (hφO ⟨u, rfl⟩)]
  · by_cases hx : x ∈ φ '' ball 0 1
    · simp only [if_pos hx]
      exact hT l m k x hl hm (hφO (image_subset_range _ _ hx)) _
    · simpa only [if_neg hx] using hsT l m x hl hm
  · rintro _ ⟨u, hu, rfl⟩ h
    simp only [if_pos (mem_image_of_mem φ hu), hT1 k _ (hφO ⟨u, rfl⟩), hψ] at h
    rw [hG0 u h]

variable [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

/-- **Sections without zeros on spheres.**  A vector bundle has a section without zeros on countably
many spheres, smooth images of the sphere in a space of the dimension of the fibre. -/
theorem exists_section_ne_zero_of_sphere (hO : ∀ k, IsOpen (O k)) (hcov : ∀ x, ∃ k, x ∈ O k)
    (hT1 : ∀ k, ∀ x ∈ O k, T k k x = LinearMap.id)
    (hT : ∀ k l m, ∀ x ∈ O k, x ∈ O l → x ∈ O m → ∀ v, T k l x (T l m x v) = T k m x v)
    (hTs : ∀ k l v, ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => T k l x v) (O k ∩ O l)) {α : Type*}
    [Countable α] {φ : α → V → M} (hφ : ∀ a, ContMDiff 𝓘(ℝ, V) I ∞ (φ a)) :
    ∃ s : M → κ → V, (∀ k, ContinuousOn (fun x => s x k) (O k)) ∧
      (∀ k l, ∀ x ∈ O k, x ∈ O l → T k l x (s x l) = s x k) ∧
      ∀ a, ∀ x ∈ φ a '' sphere 0 1, ∀ k, x ∈ O k → s x k ≠ 0 := by
  obtain ⟨s, hs, hsT, hne⟩ := Manifold.exists_section_forall (I := I) hO hcov hT1 hT hTs
    (Q := fun _ s x => ∀ a, x ∈ φ a '' sphere 0 1 → s x ≠ 0)
    (fun _ _ _ _ h h' => h.self_of_nhds ▸ h')
    (fun k s β hs hβ hsub => by
      borelize V
      -- the images of the spheres are of measure zero
      let f : α → V → V := fun a u => (β (φ a u))⁻¹ • s (φ a u)
      have h1 : (Measure.addHaar (G := V)) (⋃ a, f a '' {u ∈ sphere 0 1 | β (φ a u) ≠ 0}) = 0 :=
        measure_iUnion_null fun a => by
          refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ (fun u hu => ?_)
            (measure_mono_null (fun u hu => hu.1)
              (Measure.addHaar_sphere_of_ne_zero _ (0 : V) one_ne_zero))
          have h2 : ContMDiffAt I 𝓘(ℝ, V) ∞ (fun x => (β x)⁻¹ • s x) (φ a u) :=
            ((hβ _).inv₀ hu.2).smul (hs.contMDiffAt ((hO k).mem_nhds (hsub hu.2)))
          exact ((h2.comp u (hφ a u)).contDiffAt.differentiableAt (by simp)).differentiableWithinAt
      obtain ⟨y, hy⟩ := (measure_eq_zero_iff_ae_notMem.1 h1).exists
      refine ⟨y, ?_⟩
      rintro _ hx a ⟨u, hu, rfl⟩ h0
      exact hy (mem_iUnion.2 ⟨a, u, ⟨hu, hx⟩, by
        show (β (φ a u))⁻¹ • s (φ a u) = y
        rw [sub_eq_zero.1 h0, inv_smul_smul₀ hx]⟩))
    fun _ _ _ _ _ _ _ _ _ _ h0 h a hx => by simpa [h0] using h a hx
  refine ⟨fun x k => s k x, fun k => (hs k).continuousOn, hsT,
    fun a x hx k hk (h0 : s k x = 0) => ?_⟩
  obtain ⟨l, hl, h⟩ := hne x
  exact h a hx (by rw [← hsT l k x hl hk, h0, map_zero])

/-- **Zeros pushed to infinity.**  A vector bundle whose rank is the dimension of a manifold without
compact components has a continuous section without zeros. -/
theorem exists_continuous_section_ne_zero [BoundarylessManifold I M]
    (hdim : finrank ℝ E = finrank ℝ V) (hK : ∀ K : Set M, IsCompact K → IsOpen K → K = ∅)
    (hO : ∀ k, IsOpen (O k)) (hcov : ∀ x, ∃ k, x ∈ O k)
    (hT1 : ∀ k, ∀ x ∈ O k, T k k x = LinearMap.id)
    (hT : ∀ k l m, ∀ x ∈ O k, x ∈ O l → x ∈ O m → ∀ v, T k l x (T l m x v) = T k m x v)
    (hTs : ∀ k l v, ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => T k l x v) (O k ∩ O l)) :
    ∃ s : M → κ → V, (∀ k, ContinuousOn (fun x => s x k) (O k)) ∧
      (∀ k l, ∀ x ∈ O k, x ∈ O l → T k l x (s x l) = s x k) ∧ ∀ k, ∀ x ∈ O k, s x k ≠ 0 := by
  classical
  obtain ⟨α, ν, c, φ, q, hν, hφ, hfin, hballs, hq, hqs⟩ := exists_ballOrder (I := I)
    (ContinuousLinearEquiv.ofFinrankEq hdim.symm : V ≃L[ℝ] E) hK hO hcov
  have : Countable α := hν.countable
  let Sec := {s : M → κ → V // (∀ k, ContinuousOn (fun x => s x k) (O k)) ∧
    (∀ k l, ∀ x ∈ O k, x ∈ O l → T k l x (s x l) = s x k) ∧
    ∀ a, ∀ x ∈ φ a '' sphere 0 1, ∀ k, x ∈ O k → s x k ≠ 0}
  -- a section changes within a ball, where one zero is left
  have key : ∀ (s : Sec) a, ∃ s' : Sec, (∀ x ∉ φ a '' ball 0 1, s'.1 x = s.1 x) ∧
      ∀ x ∈ φ a '' ball 0 1, ∀ k, x ∈ O k → s'.1 x k = 0 → x = q a := by
    rintro ⟨s, hs, hsT, hs0⟩ a
    have hsub : ∀ {x S}, x ∈ φ a '' S → x ∈ O (c a) := fun hx =>
      (hφ a).2.2 (image_subset_range _ _ hx)
    obtain ⟨s', h1, h2, h3, h4⟩ := exists_section_single_zero hT hT1
      (fun k l v => (hTs k l v).continuousOn) (hφ a).1 (hφ a).2.2 hs hsT
      (fun x hx => hs0 a x hx _ (hsub hx)) (hq a).1
    have h5 : ∀ x ∈ φ a '' ball 0 1, ∀ k, x ∈ O k → s' x k = 0 → x = q a := fun x hx k hk h =>
      h4 x hx (by rw [← h2 _ k x (hsub hx) hk, h, map_zero])
    refine ⟨⟨s', h1, h2, fun b x hx k hk h => ?_⟩, h3, h5⟩
    by_cases hxa : x ∈ φ a '' ball 0 1
    · exact hqs a b (h5 x hxa k hk h ▸ hx)
    · exact hs0 b x hx k hk (by rw [← h3 x hxa, h])
  choose step hstep hstep0 using key
  -- all the changes one after the other, of which finitely many matter near each point
  obtain ⟨s₀, hs₀⟩ := exists_section_ne_zero_of_sphere hO hcov hT1 hT hTs fun a => (hφ a).2.1
  let s : ℕ → Sec := Nat.rec ⟨s₀, hs₀⟩ fun n s => (Function.partialInv ν n).elim s (step s)
  have hs : ∀ a, s (ν a + 1) = step (s (ν a)) a := fun a => by
    show (Function.partialInv ν (ν a)).elim _ _ = _
    rw [Function.partialInv_left hν, Option.elim_some]
  have hs0 : ∀ n, (∀ a, ν a ≠ n) → s (n + 1) = s n := fun n h => by
    show (Function.partialInv ν n).elim (s n) (step (s n)) = _
    rw [Function.partialInv, dif_neg fun h' => h _ h'.choose_spec, Option.elim_none]
  obtain ⟨F, hF⟩ := LocallyFinite.exists_forall_eventually_atTop_eventuallyEq
    (f := fun n => (s n).1) fun x => by
      obtain ⟨W, hW, hWf⟩ := hfin x
      refine ⟨W, hW, (hWf.image ν).subset ?_⟩
      rintro n ⟨z, hz, hzW⟩
      by_cases hn : ∀ a, ν a ≠ n
      · exact absurd (congrArg (fun t : Sec => t.1 z) (hs0 n hn)) hz
      · obtain ⟨a, rfl⟩ := not_forall_not.1 hn
        exact ⟨a, ⟨z, by_contra fun h => hz (by rw [hs, hstep _ _ _ h]), hzW⟩, rfl⟩
  -- a zero in a ball that has been treated is the point of a later one
  have hzero : ∀ n x k, x ∈ O k → (s n).1 x k = 0 → ∀ a, ν a < n → x ∈ φ a '' ball 0 1 →
      ∃ b, x = q b ∧ ν a ≤ ν b := fun n x k hk => by
    induction n with
    | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro h a ha hxa
      by_cases hn : ∃ b, ν b = n ∧ x ∈ φ b '' ball 0 1
      · obtain ⟨b, rfl, hxb⟩ := hn
        exact ⟨b, hstep0 _ _ x hxb k hk (by rw [← hs, h]), Nat.lt_succ_iff.1 ha⟩
      · refine ih ?_ a (lt_of_le_of_ne (Nat.lt_succ_iff.1 ha) fun h' => hn ⟨a, h', hxa⟩) hxa
        by_cases hn' : ∀ b, ν b ≠ n
        · rwa [hs0 n hn'] at h
        · obtain ⟨b, rfl⟩ := not_forall_not.1 hn'
          rwa [hs, hstep _ _ _ fun hxb => hn ⟨b, rfl, hxb⟩] at h
  refine ⟨F, fun k x hx => ?_, fun k l x hk hl => ?_, fun k x hk h => ?_⟩
  · obtain ⟨n, hn⟩ := (hF x).exists
    refine (((s n).2.1 k).continuousAt ((hO k).mem_nhds hx)).congr ?_ |>.continuousWithinAt
    filter_upwards [hn] with z hz
    rw [hz]
  · obtain ⟨n, hn⟩ := (hF x).exists
    rw [← hn.self_of_nhds]
    exact (s n).2.2.1 k l x hk hl
  · obtain ⟨a, hxa, ha⟩ := exists_max_image {a | x ∈ φ a '' ball 0 1} ν (hfin.point_finite x)
      (hballs x)
    obtain ⟨n, hn, hn'⟩ := ((hF x).and (eventually_gt_atTop (ν a))).exists
    obtain ⟨b, rfl, hab⟩ := hzero n x k hk (by rw [hn.self_of_nhds, h]) a hn' hxa
    obtain ⟨-, d, hbd, hd⟩ := hq b
    exact absurd (ha d hd) (not_le.2 (hab.trans_lt hbd))

/-- **Sections without zeros over open manifolds.**  Let `T k l` be the changes of frames, from `l`
to `k`, of a vector bundle with a metric whose rank is the dimension of a manifold without compact
components.  Then there is a section, given by its values `s k` in the frames, without zeros. -/
theorem exists_section_ne_zero_of_open [BoundarylessManifold I M]
    (hdim : finrank ℝ E = finrank ℝ V) (hK : ∀ K : Set M, IsCompact K → IsOpen K → K = ∅)
    (hO : ∀ k, IsOpen (O k)) (hcov : ∀ x, ∃ k, x ∈ O k)
    (hT1 : ∀ k, ∀ x ∈ O k, T k k x = LinearMap.id)
    (hT : ∀ k l m, ∀ x ∈ O k, x ∈ O l → x ∈ O m → ∀ v, T k l x (T l m x v) = T k m x v)
    (hTn : ∀ k l, ∀ x ∈ O k, x ∈ O l → ∀ v, ‖T k l x v‖ = ‖v‖)
    (hTs : ∀ k l v, ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => T k l x v) (O k ∩ O l)) :
    ∃ s : κ → M → V, (∀ k, ContMDiffOn I 𝓘(ℝ, V) ∞ (s k) (O k)) ∧ (∀ k, ∀ x ∈ O k, s k x ≠ 0) ∧
      ∀ k l, ∀ x ∈ O k, x ∈ O l → T k l x (s l x) = s k x := by
  obtain ⟨F, hF, hFT, hF0⟩ := exists_continuous_section_ne_zero hdim hK hO hcov hT1 hT hTs
  choose c hc using hcov
  -- near each point the section is close to a constant one
  let U : M → Set M := fun x => {z ∈ O (c x) | ‖F x (c x) - F z (c x)‖ < ‖F z (c x)‖}
  have hU : ∀ x, IsOpen (U x) := fun x => by
    have h := ((hF (c x)).norm.sub (continuousOn_const (c := F x (c x)).sub
      (hF (c x))).norm).isOpen_inter_preimage (hO (c x)) (isOpen_Ioi (a := 0))
    exact (congrArg IsOpen (Set.ext fun z => and_congr_right fun _ => sub_pos)).mp h
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hU fun x _ =>
    mem_iUnion.2 ⟨x, hc x, by simpa using hF0 _ x (hc x)⟩
  have hρU : ∀ {x z}, ρ x z ≠ 0 → z ∈ U x := fun h => hρ _ (subset_tsupport _ h)
  let s : κ → M → V := fun k z => ∑ᶠ x, ρ x z • T k (c x) z (F x (c x))
  refine ⟨s, fun k z hz => (ρ.contMDiffAt_finsum fun x hx => (hTs k (c x) _).contMDiffAt
    (((hO k).inter (hO _)).mem_nhds ⟨hz, (hρ x hx).1⟩)).contMDiffWithinAt, fun k z hz h => ?_,
    fun k l z hk hl => ?_⟩
  · have h1 : s k z ∈ ball (F z k) ‖F z k‖ := ρ.finsum_smul_mem_convex
      (g := fun x z => T k (c x) z (F x (c x))) (mem_univ z) (fun x hx => by
        have h2 := hρU hx
        rw [mem_ball_iff_norm, ← hFT k (c x) z hz h2.1, ← map_sub, hTn k _ z hz h2.1,
          hTn k _ z hz h2.1]
        exact h2.2) (convex_ball _ _)
    rw [h, mem_ball_iff_norm, zero_sub, norm_neg] at h1
    exact lt_irrefl _ h1
  · have hfin : (Function.support fun x => ρ x z • T l (c x) z (F x (c x))).Finite :=
      (ρ.locallyFinite.point_finite z).subset fun x hx => left_ne_zero_of_smul hx
    show T k l z (∑ᶠ x, _) = ∑ᶠ x, _
    rw [map_finsum _ hfin]
    refine finsum_congr fun x => ?_
    by_cases hx : ρ x z = 0
    · simp [hx]
    · rw [map_smul, hT k l _ z hk hl (hρU hx).1]

end Supplements
