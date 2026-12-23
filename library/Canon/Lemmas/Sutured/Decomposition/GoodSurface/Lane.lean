/-
Lanes: maps of the half-space that are charts along a segment of the boundary.
-/
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Window
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Lanes

A lane is a map of the half-space to `M` which, near the segment `A ≤ v ≤ B` of its line at depth
and position zero, is a smooth map with bijective differentials that keeps the boundary, and is
injective on the segment.  Squashing the half-space into a thin neighbourhood of the segment
makes a chart of it.

## Main definitions

* `Sutured.GoodSurface.IsLaneOn L A B`: `L` is a lane over `[A, B]`.
* `Sutured.GoodSurface.squash ε ψ`: the squashing.

## Main results

* `Sutured.GoodSurface.exists_profile`: heights with given affine germs and bounded range.
* `Sutured.GoodSurface.IsLaneOn.exists_chart`: the chart near the segment.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Sutured.GoodSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The map `L` is a chart near the segment `A ≤ v ≤ B` of its central line. -/
structure IsLaneOn (L : EuclideanHalfSpace 3 → M) (A B : ℝ) : Prop where
  /-- It is smooth near the segment. -/
  smooth : ∀ v ∈ Icc A B, ∀ᶠ x in 𝓝 (point 0 0 v), ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ L x
  /-- It keeps the boundary near the segment. -/
  boundary : ∀ v ∈ Icc A B, ∀ᶠ x in 𝓝 (point 0 0 v), x.1 0 = 0 → L x ∈ (𝓡∂ 3).boundary M
  /-- Its differentials on the segment are bijective. -/
  bijective : ∀ v ∈ Icc A B, Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) L (point 0 0 v))
  /-- It is injective on the segment. -/
  injOn : InjOn (fun v => L (point 0 0 v)) (Icc A B)

theorem IsLaneOn.mono {L : EuclideanHalfSpace 3 → M} {A B A' B' : ℝ} (h : IsLaneOn L A B)
    (hA : A ≤ A') (hB : B' ≤ B) : IsLaneOn L A' B' where
  smooth v hv := h.smooth v (Icc_subset_Icc hA hB hv)
  boundary v hv := h.boundary v (Icc_subset_Icc hA hB hv)
  bijective v hv := h.bijective v (Icc_subset_Icc hA hB hv)
  injOn := h.injOn.mono (Icc_subset_Icc hA hB)

/-- An injective smooth map with bijective differentials that keeps the boundary is a lane. -/
theorem IsLaneOn.of_embedding {L : EuclideanHalfSpace 3 → M} (hi : Injective L)
    (hs : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ L)
    (hd : ∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) L x))
    (hb : ∀ x, x.1 0 = 0 → L x ∈ (𝓡∂ 3).boundary M) (A B : ℝ) : IsLaneOn L A B where
  smooth _ _ := Eventually.of_forall fun x => hs x
  boundary _ _ := Eventually.of_forall hb
  bijective _ _ := hd _
  injOn := fun v _ w _ h => by
    have := congrArg (fun x : EuclideanHalfSpace 3 => x.1 2) (hi h)
    simpa using this

/-- Squashing the half-space onto a slab about the central line. -/
def squash (ε : ℝ) (ψ : ℝ → ℝ) (x : EuclideanHalfSpace 3) : EuclideanHalfSpace 3 :=
  point (ε * Real.arctan (x.1 0)) (ε * Real.arctan (x.1 1)) (ψ (x.1 2))

theorem val_squash {ε : ℝ} (hε : 0 ≤ ε) (ψ : ℝ → ℝ) (x : EuclideanHalfSpace 3) :
    (squash ε ψ x).1 = !₂[ε * Real.arctan (x.1 0), ε * Real.arctan (x.1 1), ψ (x.1 2)] := by
  rw [squash, val_point, max_eq_left]
  exact mul_nonneg hε (Real.arctan_nonneg.2 x.2)

theorem abs_squash_le {ε : ℝ} (hε : 0 ≤ ε) (ψ : ℝ → ℝ) (x : EuclideanHalfSpace 3) :
    |(squash ε ψ x).1 0| ≤ 2 * ε ∧ |(squash ε ψ x).1 1| ≤ 2 * ε := by
  have key : ∀ t, |ε * Real.arctan t| ≤ 2 * ε := fun t => by
    rw [abs_mul, abs_of_nonneg hε, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hε
    rw [abs_le]
    constructor <;> linarith [Real.arctan_lt_pi_div_two t, Real.neg_pi_div_two_lt_arctan t,
      Real.pi_le_four]
  rw [val_squash hε]
  exact ⟨key _, key _⟩

section Squash

variable {ε : ℝ} {ψ : ℝ → ℝ} (hε : 0 < ε) (hψ : ContDiff ℝ ∞ ψ) (hψ' : ∀ t, 0 < deriv ψ t)

include hε hψ hψ'

theorem squash_spec :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (squash ε ψ) ∧
      (∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (squash ε ψ) x)) ∧
      Topology.IsOpenEmbedding (squash ε ψ) := by
  set p : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
    !₂[ε * Real.arctan (y 0), ε * Real.arctan (y 1), ψ (y 2)]
  have hc : ∀ i, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => y i :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hp : ContDiff ℝ ∞ p := by
    refine (PiLp.contDiff_toLp).comp (contDiff_pi.2 fun i => ?_)
    fin_cases i
    exacts [contDiff_const.mul (Real.contDiff_arctan.comp (hc 0)),
      contDiff_const.mul (Real.contDiff_arctan.comp (hc 1)), hψ.comp (hc 2)]
  have hsq : squash ε ψ = (𝓡∂ 3).symm ∘ p ∘ Subtype.val := funext fun x => by
    have h : 0 ≤ p x.1 0 := mul_nonneg hε.le (Real.arctan_nonneg.2 x.2)
    exact Subtype.ext ((val_squash hε.le ψ x).trans (Manifold.HalfSpace.val_symm h).symm)
  have h0 : ∀ x : EuclideanHalfSpace 3, 0 ≤ p x.1 0 := fun x =>
    mul_nonneg hε.le (Real.arctan_nonneg.2 x.2)
  have hs : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (squash ε ψ) := hsq ▸
    Manifold.HalfSpace.contMDiff_symm_comp (hp.contMDiff.comp (𝓡∂ 3).contMDiff) h0
  have hd : ∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (squash ε ψ) x) := fun x => by
    have hx : DifferentiableAt ℝ p x.1 := (hp.differentiable (by simp)) x.1
    have h := Manifold.HalfSpace.hasMFDerivWithinAt_symm_comp (s := univ)
      ((hx.hasFDerivAt.hasMFDerivAt).comp x ((𝓡∂ 3).hasMFDerivAt (x := x))).hasMFDerivWithinAt
      (h0 x) fun y _ => h0 y
    rw [show mfderiv (𝓡∂ 3) (𝓡∂ 3) (squash ε ψ) x = _ from
      ((hsq.symm ▸ h.hasMFDerivAt Filter.univ_mem :
        HasMFDerivAt (𝓡∂ 3) (𝓡∂ 3) (squash ε ψ) x _)).mfderiv]
    have hinj : Injective (fderiv ℝ p x.1) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      have key : ∀ (i : Fin 3) (f : ℝ → ℝ), Differentiable ℝ f → (∀ y, p y i = f (y i)) →
          deriv f (x.1 i) ≠ 0 → w i = 0 := by
        intro i f hf hpf hne
        let π : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
        have h1 : HasFDerivAt (fun y => π (p y)) (π.comp (fderiv ℝ p x.1)) x.1 :=
          π.hasFDerivAt.comp x.1 hx.hasFDerivAt
        have h2 : HasFDerivAt (fun y => π (p y)) (deriv f (x.1 i) • π) x.1 := by
          have := (hf (x.1 i)).hasDerivAt.comp_hasFDerivAt x.1 π.hasFDerivAt
          exact this.congr_of_eventuallyEq (Eventually.of_forall fun y => hpf y)
        have h3 := DFunLike.congr_fun (h1.unique h2) w
        simp only [ContinuousLinearMap.comp_apply, hw, map_zero, smul_apply,
          smul_eq_mul] at h3
        exact (mul_eq_zero.1 h3.symm).resolve_left hne
      have harc : ∀ t, deriv (fun t => ε * Real.arctan t) t ≠ 0 := fun t => by
        rw [((Real.hasDerivAt_arctan t).const_mul ε).deriv]
        positivity
      have hd1 : Differentiable ℝ fun t => ε * Real.arctan t :=
        Real.differentiable_arctan.const_mul ε
      ext i
      fin_cases i
      exacts [key 0 _ hd1 (fun y => rfl) (harc _), key 1 _ hd1 (fun y => rfl) (harc _),
        key 2 ψ (hψ.differentiable (by simp)) (fun y => rfl) (hψ' _).ne']
    exact ⟨hinj, (fderiv ℝ p x.1).toLinearMap.injective_iff_surjective.1 hinj⟩
  have hb : ∀ x : EuclideanHalfSpace 3, x ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) →
      squash ε ψ x ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) := fun x hx => by
    rw [Manifold.HalfSpace.mem_boundary_iff] at hx ⊢
    simp [val_squash hε.le, hx]
  have hloc : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ (squash ε ψ) := fun x =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hs (hd x)
      (Eventually.of_forall hb)
  refine ⟨hs, hd, .of_continuous_injective_isOpenMap hs.continuous (fun x y h => ?_)
    hloc.isOpenMap⟩
  have h' := congrArg (fun z : EuclideanHalfSpace 3 => z.1) h
  simp only [val_squash hε.le] at h'
  have e : ∀ i, (!₂[ε * Real.arctan (x.1 0), ε * Real.arctan (x.1 1), ψ (x.1 2)] :
      EuclideanSpace ℝ (Fin 3)) i = !₂[ε * Real.arctan (y.1 0), ε * Real.arctan (y.1 1),
        ψ (y.1 2)] i := fun i => by rw [h']
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · exact Real.arctan_injective (mul_left_cancel₀ hε.ne' (by simpa using e 0))
  · exact Real.arctan_injective (mul_left_cancel₀ hε.ne' (by simpa using e 1))
  · exact (strictMono_of_deriv_pos hψ').injective (by simpa using e 2)

end Squash

variable [IsManifold (𝓡∂ 3) ∞ M]

/-- Near the segment a lane is injective, and then squashing gives a chart in any neighbourhood of
the segment. -/
theorem IsLaneOn.exists_chart {L : EuclideanHalfSpace 3 → M} [T2Space M] {A B : ℝ}
    (hL : IsLaneOn L A B) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ' : ∀ t, 0 < deriv ψ t)
    (hrange : ∀ t, ψ t ∈ Icc A B) {P : EuclideanHalfSpace 3 → Prop}
    (hP : ∀ v ∈ Icc A B, ∀ᶠ x in 𝓝 (point 0 0 v), P x) :
    ∃ ε > 0, ε ≤ 1 ∧ Topology.IsOpenEmbedding (L ∘ squash ε ψ) ∧
      ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (L ∘ squash ε ψ) ∧
      (∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (L ∘ squash ε ψ) x)) ∧
      ∀ x, P (squash ε ψ x) := by
  set seg : Set (EuclideanHalfSpace 3) := (fun v => point 0 0 v) '' Icc A B with hseg
  have hcont : Continuous fun v : ℝ => point 0 0 v := by
    refine (𝓡∂ 3).continuous_symm.comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => ?_))
    fin_cases i <;> simp <;> fun_prop
  have hsegc : IsCompact seg := isCompact_Icc.image hcont
  -- a good neighbourhood of every point of the segment
  have hgood : ∀ v ∈ Icc A B, ∀ᶠ x in 𝓝 (point 0 0 v), P x ∧
      ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ L x ∧ (x.1 0 = 0 → L x ∈ (𝓡∂ 3).boundary M) ∧
      Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) L x) := by
    intro v hv
    filter_upwards [hP v hv, hL.smooth v hv, hL.boundary v hv,
      Manifold.eventually_bijective_mfderiv
        ((hL.smooth v hv).self_of_nhds.of_le (by simp)) (hL.bijective v hv)] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  set G := {x | P x ∧ ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ L x ∧
    (x.1 0 = 0 → L x ∈ (𝓡∂ 3).boundary M) ∧ Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) L x)}
  have hGseg : G ∈ 𝓝ˢ seg := mem_nhdsSet_iff_forall.2 (by rintro _ ⟨v, hv, rfl⟩; exact hgood v hv)
  -- a thin slab about a segment of the line lies in a given neighbourhood
  have hthin : ∀ {a b : ℝ} {V : Set (EuclideanHalfSpace 3)},
      V ∈ 𝓝ˢ ((fun v => point 0 0 v) '' Icc a b) →
      ∃ ε > 0, ε ≤ 1 ∧ ∀ (φ : ℝ → ℝ), (∀ t, φ t ∈ Icc a b) → ∀ x, squash ε φ x ∈ V := by
    intro a b V hV
    obtain ⟨U, hU, hsU, hUV⟩ := mem_nhdsSet_iff_exists.1 hV
    let f : ℝ × ℝ × ℝ → EuclideanHalfSpace 3 := fun q => point q.1 q.2.1 q.2.2
    have hf : Continuous f := by
      refine (𝓡∂ 3).continuous_symm.comp ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i => ?_))
      fin_cases i <;> simp <;> fun_prop
    have haxis : Continuous fun v : ℝ => ((0 : ℝ), (0 : ℝ), v) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc.image haxis).exists_cthickening_subset_open
      (hU.preimage hf) (show (fun v : ℝ => ((0:ℝ), (0:ℝ), v)) '' Icc a b ⊆ f ⁻¹' U by
        rintro _ ⟨v, hv, rfl⟩; exact hsU ⟨v, hv, rfl⟩)
    refine ⟨min (δ / 3) 1, lt_min (by linarith) one_pos, min_le_right _ _, fun φ hφ x => hUV ?_⟩
    have hε : 0 ≤ min (δ / 3) 1 := (lt_min (by linarith) one_pos).le
    obtain ⟨h0, h1⟩ := abs_squash_le hε φ x
    have hx : squash (min (δ / 3) 1) φ x = f ((squash (min (δ / 3) 1) φ x).1 0,
        (squash (min (δ / 3) 1) φ x).1 1, φ (x.1 2)) := by
      conv_lhs => rw [← point_coords (squash (min (δ / 3) 1) φ x)]
      simp [f, val_squash hε]
    rw [hx]
    refine hsub (Metric.mem_cthickening_of_dist_le _ ((0:ℝ), (0:ℝ), φ (x.1 2)) _ _
      ⟨_, hφ _, rfl⟩ ?_)
    have hm := min_le_left (δ / 3) 1
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero]
    refine max_le (by linarith) (max_le (by linarith) hδ.le)
  -- squashed lanes are local diffeomorphisms
  have hlocal : ∀ {ε : ℝ} {φ : ℝ → ℝ}, 0 < ε → ContDiff ℝ ∞ φ → (∀ t, 0 < deriv φ t) →
      (∀ x, squash ε φ x ∈ G) → ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (L ∘ squash ε φ) ∧
        (∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (L ∘ squash ε φ) x)) ∧
        IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ (L ∘ squash ε φ) := by
    intro ε φ hε hφ hφ' hG
    obtain ⟨hs, hd, -⟩ := squash_spec hε hφ hφ'
    have hLs : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (L ∘ squash ε φ) := fun x => (hG x).2.1.comp x (hs x)
    have hLd : ∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (L ∘ squash ε φ) x) := fun x => by
      rw [mfderiv_comp x ((hG x).2.1.mdifferentiableAt (by simp))
        ((hs x).mdifferentiableAt (by simp))]
      exact (hG x).2.2.2.comp (hd x)
    refine ⟨hLs, hLd, fun x => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hLs
      (hLd x) (Eventually.of_forall fun y hy => (hG y).2.2.1 ?_)⟩
    rw [Manifold.HalfSpace.mem_boundary_iff] at hy
    simp [val_squash hε.le, hy]
  -- local injectivity
  have hloc : ∀ y ∈ seg, ∃ U ∈ 𝓝 y, InjOn L U := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨U, hU, hvU, hUG⟩ : ∃ U, IsOpen U ∧ point 0 0 v ∈ U ∧ U ⊆ G := by
      obtain ⟨U, hUG, hU, hvU⟩ := mem_nhds_iff.1 (hgood v hv)
      exact ⟨U, hU, hvU, hUG⟩
    have hpre : (fun w => point 0 0 w) ⁻¹' U ∈ 𝓝 v := (hU.preimage hcont).mem_nhds hvU
    obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hpre
    set m : ℝ := min r 1
    have hm : 0 < m := lt_min hr one_pos
    set φ : ℝ → ℝ := fun t => v + m / 2 * Real.arctan t
    have hφ : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)
    have hφ' : ∀ t, 0 < deriv φ t := fun t => by
      rw [(((Real.hasDerivAt_arctan t).const_mul (m / 2)).const_add v).deriv]
      positivity
    have hφm : ∀ t, φ t ∈ Icc (v - m) (v + m) := fun t => by
      have h1 := Real.arctan_lt_pi_div_two t
      have h2 := Real.neg_pi_div_two_lt_arctan t
      have h3 := Real.pi_le_four
      constructor <;> simp only [φ] <;> nlinarith
    obtain ⟨ε, hε, -, hεG⟩ := hthin (a := v - m) (b := v + m) (V := U)
      (hU.mem_nhdsSet.2 (by
        rintro _ ⟨w, hw, rfl⟩
        refine hrU ?_
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> linarith [hw.1, hw.2, min_le_left r 1]))
    obtain ⟨-, -, hloc⟩ := hlocal hε hφ hφ' fun x => hUG (hεG φ hφm x)
    obtain ⟨Φ, hxΦ, hΦ⟩ := hloc (point 0 0 0)
    refine ⟨squash ε φ '' Φ.source, ?_, ?_⟩
    · have h0 : squash ε φ (point 0 0 0) = point 0 0 v := by simp [squash, φ]
      show _ ∈ 𝓝 (point 0 0 v)
      rw [← h0]
      exact (squash_spec hε hφ hφ').2.2.isOpenMap.image_mem_nhds (Φ.open_source.mem_nhds hxΦ)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
      exact congrArg _ (Φ.injOn hx hy (by rw [← hΦ hx, ← hΦ hy]; exact h))
  have hLc : ∀ y ∈ seg, ContinuousAt L y := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hL.smooth v hv).self_of_nhds.continuousAt
  have hinj : InjOn L seg := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ h
    exact congrArg _ (hL.injOn hv hw h)
  obtain ⟨V, hV, hVinj⟩ := hinj.exists_mem_nhdsSet hsegc hLc hloc
  obtain ⟨ε, hε, hε1, hεV⟩ := hthin (inter_mem hV hGseg)
  obtain ⟨hs, hd, hld⟩ := hlocal hε hψ hψ' fun x => (hεV ψ hrange x).2
  exact ⟨ε, hε, hε1, .of_continuous_injective_isOpenMap hs.continuous
    (fun x y h => (squash_spec hε hψ hψ').2.2.injective
      (hVinj (hεV ψ hrange x).1 (hεV ψ hrange y).1 h)) hld.isOpenMap, hs, hd,
    fun x => (hεV ψ hrange x).2.1⟩

/-- A smooth increasing function of bounded range which is the identity on `[-L, L]`. -/
theorem exists_bounded_rise (L : ℝ) : ∃ β : ℝ → ℝ, ∃ C, ContDiff ℝ ∞ β ∧
    (∀ t, 0 < deriv β t) ∧ (∀ t, |β t| ≤ C) ∧ ∀ t, |t| ≤ L → β t = t := by
  obtain ⟨l, hl, hLl⟩ : ∃ l, (1 : ℝ) ≤ l ∧ L ≤ l := ⟨max 1 L, le_max_left _ _, le_max_right _ _⟩
  set T := Real.smoothTransition
  set g : ℝ → ℝ := fun t => l + 3 + Real.arctan t
  set g' : ℝ → ℝ := fun t => -(l + 3) + Real.arctan t
  set β : ℝ → ℝ := fun t => t + T (t - l) * (g t - t) + T (-t - l) * (g' t - t)
  have ha : ∀ t, |Real.arctan t| ≤ 2 := fun t => by
    rw [abs_le]
    constructor <;> linarith [Real.arctan_lt_pi_div_two t, Real.neg_pi_div_two_lt_arctan t,
      Real.pi_le_four]
  have hTs : ContDiff ℝ ∞ T := Real.smoothTransition.contDiff
  have hT' : ∀ t, 0 ≤ deriv T t := fun t => Real.smoothTransition.monotone.deriv_nonneg
  have hTd : ∀ t, HasDerivAt T (deriv T t) t := fun t =>
    (hTs.differentiable (by simp) t).hasDerivAt
  have hT1 : ∀ t, 1 < t → deriv T t = 0 := fun t ht => by
    have h : T =ᶠ[𝓝 t] fun _ => (1 : ℝ) := eventually_of_mem (Ioi_mem_nhds ht) fun u hu =>
      Real.smoothTransition.one_of_one_le (le_of_lt hu)
    rw [h.deriv_eq, deriv_const]
  refine ⟨β, 2 * l + 6, ?_, fun t => ?_, fun t => ?_, fun t ht => ?_⟩
  · have hg : ContDiff ℝ ∞ g := contDiff_const.add Real.contDiff_arctan
    have hg' : ContDiff ℝ ∞ g' := contDiff_const.add Real.contDiff_arctan
    exact (contDiff_id.add ((hTs.comp (contDiff_id.sub contDiff_const)).mul
      (hg.sub contDiff_id))).add
        ((hTs.comp (contDiff_id.neg.sub contDiff_const)).mul (hg'.sub contDiff_id))
  · have h1 : HasDerivAt (fun u => T (u - l)) (deriv T (t - l) * 1) t :=
      (hTd _).comp t ((hasDerivAt_id t).sub_const l)
    have h2 : HasDerivAt (fun u => T (-u - l)) (deriv T (-t - l) * -1) t :=
      (hTd _).comp t ((hasDerivAt_id t).neg.sub_const l)
    have hg : HasDerivAt g (1 / (1 + t ^ 2)) t := (Real.hasDerivAt_arctan t).const_add _
    have hg' : HasDerivAt g' (1 / (1 + t ^ 2)) t := (Real.hasDerivAt_arctan t).const_add _
    have hd := ((hasDerivAt_id t).add (h1.mul (hg.sub (hasDerivAt_id t)))).add
      (h2.mul (hg'.sub (hasDerivAt_id t)))
    simp only [id_eq, mul_one, Pi.sub_apply] at hd
    have hd' : HasDerivAt β _ t := hd
    rw [hd'.deriv]
    have hk : 0 < 1 / (1 + t ^ 2) := by positivity
    have ea : 0 ≤ deriv T (t - l) * (g t - t) := by
      rcases le_or_gt (t - l) 1 with h | h
      · exact mul_nonneg (hT' _) (by simp only [g]; linarith [(abs_le.1 (ha t)).1])
      · simp [hT1 _ h]
    have eb : 0 ≤ deriv T (-t - l) * -1 * (g' t - t) := by
      rcases le_or_gt (-t - l) 1 with h | h
      · rw [mul_assoc]
        exact mul_nonneg (hT' _) (by simp only [g']; linarith [(abs_le.1 (ha t)).2])
      · simp [hT1 _ h]
    have h01 := Real.smoothTransition.nonneg (t - l)
    have h11 := Real.smoothTransition.le_one (t - l)
    have h02 := Real.smoothTransition.nonneg (-t - l)
    have h12 := Real.smoothTransition.le_one (-t - l)
    rcases le_total t 0 with h | h
    · rw [show T (t - l) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]
      rcases eq_or_lt_of_le h12 with e | e
      · rw [show T (-t - l) = 1 from e]; linarith
      · nlinarith [mul_nonneg h02 hk.le]
    · rw [show T (-t - l) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]
      rcases eq_or_lt_of_le h11 with e | e
      · rw [show T (t - l) = 1 from e]; linarith
      · nlinarith [mul_nonneg h01 hk.le]
  · have := abs_le.1 (ha t)
    have h11 := Real.smoothTransition.le_one (t - l)
    have h01 := Real.smoothTransition.nonneg (t - l)
    have h12 := Real.smoothTransition.le_one (-t - l)
    have h02 := Real.smoothTransition.nonneg (-t - l)
    rw [abs_le]
    rcases le_total t 0 with h | h
    · simp only [β, show T (t - l) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]
      rcases le_or_gt 1 (-t - l) with e | e
      · simp only [show T (-t - l) = 1 from Real.smoothTransition.one_of_one_le e, g']
        constructor <;> linarith
      · simp only [g']
        constructor <;> nlinarith
    · simp only [β, show T (-t - l) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]
      rcases le_or_gt 1 (t - l) with e | e
      · simp only [show T (t - l) = 1 from Real.smoothTransition.one_of_one_le e, g]
        constructor <;> linarith
      · simp only [g]
        constructor <;> nlinarith
  · have := abs_le.1 ht
    simp [β, show T (t - l) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith),
      show T (-t - l) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]

/-- An increasing smooth function of bounded range with given values and one small slope at
finitely many increasing points. -/
theorem exists_profile {n : ℕ} {p q : ℕ → ℝ} (hp : ∀ k < n, p k < p (k + 1))
    (hq : ∀ k < n, q k < q (k + 1)) {A B : ℝ} (hA : A < p 0) (hB : p n < B) :
    ∃ ψ : ℝ → ℝ, ∃ s > 0, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧ (∀ t, ψ t ∈ Icc A B) ∧
      ∀ k ≤ n, ∀ᶠ t in 𝓝 (q k), ψ t = p k + s * (t - q k) := by
  have hqle : ∀ j, ∀ i ≤ j, j ≤ n → q i ≤ q j := fun j => by
    induction j with
    | zero => intro i hi _; rw [Nat.le_zero.1 hi]
    | succ j ih =>
      intro i hi hj
      rcases Nat.lt_or_eq_of_le hi with h | h
      · exact (ih i (by omega) (by omega)).trans (hq j (by omega)).le
      · rw [h]
  obtain ⟨L, hL⟩ : ∃ L, ∀ k ≤ n, |q k| + 1 ≤ L := by
    refine ⟨|q 0| + |q n| + 1, fun k hk => ?_⟩
    have h1 := hqle k 0 (Nat.zero_le k) hk
    have h2 := hqle n k hk le_rfl
    rcases abs_cases (q k) with ⟨e, -⟩ | ⟨e, -⟩ <;>
      linarith [abs_nonneg (q 0), abs_nonneg (q n), le_abs_self (q n), neg_abs_le (q 0)]
  obtain ⟨β, C, hβ, hβ', hC, hid⟩ := exists_bounded_rise L
  set D : ℝ := ∑ k ∈ Finset.range n, (q (k + 1) - q k) + |C| + |q 0| + 1
  have hgap : ∀ k ∈ Finset.range n, 0 < q (k + 1) - q k := fun k hk =>
    sub_pos.2 (hq k (Finset.mem_range.1 hk))
  have hD : 0 < D := by
    have := Finset.sum_nonneg fun k hk => (hgap k hk).le
    positivity
  obtain ⟨s, hs, hsA, hsB, hsp⟩ : ∃ s > 0, 2 * s * D ≤ p 0 - A ∧ 2 * s * D ≤ B - p n ∧
      ∀ k < n, s * (q (k + 1) - q k) < p (k + 1) - p k := by
    obtain ⟨c, hc, hcp⟩ : ∃ c > 0, ∀ k < n, c < p (k + 1) - p k := by
      rcases Nat.eq_zero_or_pos n with h | h
      · exact ⟨1, one_pos, fun k hk => by omega⟩
      · obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.range n)
          (fun k => p (k + 1) - p k) ⟨0, Finset.mem_range.2 h⟩
        have := hp m (Finset.mem_range.1 hm)
        exact ⟨(p (m + 1) - p m) / 2, by linarith,
          fun k hk => by linarith [hmin k (Finset.mem_range.2 hk)]⟩
    refine ⟨min c (min (p 0 - A) (B - p n)) / (2 * D),
      div_pos (lt_min hc (lt_min (by linarith) (by linarith))) (by positivity), ?_, ?_, ?_⟩
    · rw [show ∀ x, 2 * (x / (2 * D)) * D = x from fun x => by field_simp]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [show ∀ x, 2 * (x / (2 * D)) * D = x from fun x => by field_simp]
      exact (min_le_right _ _).trans (min_le_right _ _)
    · intro k hk
      have h1 : q (k + 1) - q k ≤ D := by
        have := Finset.single_le_sum (fun k hk => (hgap k hk).le) (Finset.mem_range.2 hk)
        linarith [abs_nonneg C, abs_nonneg (q 0)]
      have h2 : 0 ≤ min c (min (p 0 - A) (B - p n)) :=
        (lt_min hc (lt_min (by linarith) (by linarith))).le
      calc _ ≤ min c (min (p 0 - A) (B - p n)) / (2 * D) * D :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = min c (min (p 0 - A) (B - p n)) / 2 := by field_simp
        _ < p (k + 1) - p k := by linarith [min_le_left c (min (p 0 - A) (B - p n)), hcp k hk]
  set Δ : ℕ → ℝ := fun k => p (k + 1) - p k - s * (q (k + 1) - q k)
  set χ : ℕ → ℝ → ℝ := fun k t => Real.smoothTransition (3 * (t - q k) / (q (k + 1) - q k) - 1)
  set ψ : ℝ → ℝ := fun t => p 0 + s * (β t - q 0) + ∑ k ∈ Finset.range n, Δ k * χ k t
  have hΔ : ∀ k ∈ Finset.range n, 0 ≤ Δ k := fun k hk => by
    simp only [Δ]; linarith [hsp k (Finset.mem_range.1 hk)]
  have hχs : ∀ k, ContDiff ℝ ∞ (χ k) := fun k => Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _).sub contDiff_const)
  have hχm : ∀ k ∈ Finset.range n, Monotone (χ k) := fun k hk => fun a b hab => by
    refine Real.smoothTransition.monotone ?_
    have := hgap k hk
    gcongr
  refine ⟨ψ, s, hs, (contDiff_const.add (contDiff_const.mul (hβ.sub contDiff_const))).add
    (ContDiff.sum fun k _ => contDiff_const.mul (hχs k)), fun t => ?_, fun t => ?_, ?_⟩
  · have hd : HasDerivAt ψ (s * deriv β t + ∑ k ∈ Finset.range n, Δ k * deriv (χ k) t) t :=
      ((((hβ.differentiable (by simp) t).hasDerivAt.sub_const (q 0)).const_mul s).const_add
        (p 0)).add (HasDerivAt.fun_sum fun k _ =>
          ((hχs k).differentiable (by simp) t).hasDerivAt.const_mul (Δ k))
    rw [hd.deriv]
    exact add_pos_of_pos_of_nonneg (mul_pos hs (hβ' t))
      (Finset.sum_nonneg fun k hk => mul_nonneg (hΔ k hk) (hχm k hk).deriv_nonneg)
  · have h0 : 0 ≤ ∑ k ∈ Finset.range n, Δ k * χ k t :=
      Finset.sum_nonneg fun k hk => mul_nonneg (hΔ k hk) (Real.smoothTransition.nonneg _)
    have h1 : ∑ k ∈ Finset.range n, Δ k * χ k t ≤ p n - p 0 := by
      calc ∑ k ∈ Finset.range n, Δ k * χ k t
          ≤ ∑ k ∈ Finset.range n, (p (k + 1) - p k) := Finset.sum_le_sum fun k hk => by
            refine (mul_le_of_le_one_right (hΔ k hk) (Real.smoothTransition.le_one _)).trans ?_
            have := mul_nonneg hs.le (hgap k hk).le
            simp only [Δ]; linarith
        _ = p n - p 0 := Finset.sum_range_sub p n
    have h2 : |s * (β t - q 0)| ≤ s * (2 * D) := by
      rw [abs_mul, abs_of_pos hs]
      refine mul_le_mul_of_nonneg_left ?_ hs.le
      have := Finset.sum_nonneg fun k hk => (hgap k hk).le
      linarith [abs_sub (β t) (q 0), hC t, le_abs_self C, abs_nonneg C, abs_nonneg (q 0)]
    rw [abs_le] at h2
    constructor <;> simp only [ψ] <;> nlinarith
  · intro k hk
    have hev : ∀ᶠ t in 𝓝 (q k), |t| ≤ L ∧
        ∀ j ∈ Finset.range n, χ j t = if j < k then 1 else 0 := by
      refine Filter.Eventually.and ((continuous_abs.continuousAt.eventually
        (gt_mem_nhds (by linarith [hL k hk] : |q k| < L))).mono fun t ht => le_of_lt ht) ?_
      rw [Finset.eventually_all]
      intro j hj
      have hg := hgap j hj
      have hjn := Finset.mem_range.1 hj
      split_ifs with h
      · have hle := hqle k (j + 1) (by omega) hk
        filter_upwards [Ioi_mem_nhds (show q k - (q (j + 1) - q j) / 3 < q k by linarith)] with t ht
        refine Real.smoothTransition.one_of_one_le ?_
        rw [le_sub_iff_add_le, le_div_iff₀ hg]
        simp only [mem_Ioi] at ht
        linarith
      · have hle := hqle j k (by omega) (by omega)
        filter_upwards [Iio_mem_nhds (show q k < q k + (q (j + 1) - q j) / 3 by linarith)] with t ht
        refine Real.smoothTransition.zero_of_nonpos ?_
        rw [sub_nonpos, div_le_one hg]
        simp only [mem_Iio] at ht
        linarith
    filter_upwards [hev] with t ⟨htL, ht⟩
    simp only [ψ, hid t htL]
    rw [Finset.sum_congr rfl fun j hj => by rw [ht j hj, mul_ite, mul_one, mul_zero],
      ← Finset.sum_filter, show (Finset.range n).filter (· < k) = Finset.range k by
        ext j; simp; omega]
    rw [Finset.sum_congr rfl fun j _ =>
      (by simp only [Δ]; ring : Δ j = (p (j + 1) - s * q (j + 1)) - (p j - s * q j)),
      Finset.sum_range_sub fun j => p j - s * q j]
    ring

end Sutured.GoodSurface
