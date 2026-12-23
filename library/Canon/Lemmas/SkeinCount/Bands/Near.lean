/-
Lemmas only: the framed boundary of the curves near a transverse one.
-/
import Canon.Lemmas.SkeinCount.Bands.Boundary
import Canon.Lemmas.SkeinCount.Bands.Germs
import Canon.Lemmas.SkeinCount.Bands.Reparam
import Canon.Lemmas.SkeinCount.Bands.Velocity

/-!
# The framed boundary of nearby curves

* `SkeinsOnBranes.NodalMap.eventually_exists_lift`: the lifts of the nearby images of a loop.
* `SkeinsOnBranes.NodalMap.eventually_exists_band`: maps near a curve in the first derivatives along
  its boundary, with boundary on the nearby Lagrangians, have bands along the boundary framed by
  the vector field with the class of those of the curve.
* `SkeinsOnBranes.HasCurveTopology.eventually_hasLink`: near an embedded curve with a framed
  boundary the framed boundaries have one class.
-/

open Set Filter Topology Skein Metric
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}

/-- The vector field of the branes has a smooth periodic lift to the cover. -/
theorem BraneFamily.exists_vectorField_lift
    (B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) :
    ∃ V : ℝ × (ℝ × ℂ) → ℝ × ℂ, ContDiff ℝ ∞ V ∧
      (∀ s x, ∀ z ∈ SolidTorus.deck, V (s, x + z) = V (s, x)) ∧
      ∀ s x, tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover ⟨x, V (s, x)⟩ =
        ⟨SolidTorus.cover x, B.vectorField s (SolidTorus.cover x)⟩ := by
  obtain ⟨V, hV, hVξ⟩ := SolidTorus.exists_lift_field (W := ℝ × (ℝ × ℂ)) contDiff_snd
    (fun q => (show EuclideanSpace ℝ (Fin 1) × ℂ from
      B.vectorField q.1 (SolidTorus.cover q.2)))
    (B.contMDiff_vectorField.comp
      (contDiff_fst.contMDiff.prodMk (SolidTorus.contMDiff_cover.comp contDiff_snd.contMDiff)))
  refine ⟨V, hV, fun s x z hz => ?_, fun s x => Bundle.TotalSpace.ext rfl (heq_of_eq (hVξ (s, x)))⟩
  refine (SolidTorus.bijective_mfderiv_cover x).1 ?_
  have hd := SolidTorus.mfderiv_cover_eq_of_sub_mem (p := x + z) (q := x) (by simpa using hz)
  have hm : SolidTorus.cover (x + z) = SolidTorus.cover x :=
    (SolidTorus.isLatticeCover_cover.2.2.2 _ _).2 (by simpa using hz)
  exact ((congrArg (fun D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ => D (V (s, x + z)))
    hd).symm.trans (hVξ (s, x + z))).trans
      ((congrArg (fun m => (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s m)) hm).trans
        (hVξ (s, x)).symm)

/-- The velocity of a lifted path on a Lagrangian is carried to that of the path in `X`. -/
theorem BraneFamily.tangentMap_cover_deriv {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y]
    (B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) {s θ : ℝ} {a : ℝ → ℝ × ℂ}
    (ha : DifferentiableAt ℝ a θ) {γ : ℝ → Y}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ θ) {h : Y → X}
    (hh : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) h (γ θ))
    (he : ∀ x, B.map s (SolidTorus.cover (a x)) = h (γ x)) :
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s)
        (tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover ⟨a θ, deriv a θ⟩) =
      tangentMap (𝓡∂ 2) 𝓘(ℝ, E) h (tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 2) γ ⟨θ, (1 : ℝ)⟩) := by
  have h1 := ((B.isLagrangian s).1.contMDiff.mdifferentiableAt (by simp)
    (x := SolidTorus.cover (a θ))).hasMFDerivAt.comp θ
      ((SolidTorus.contMDiff_cover.mdifferentiableAt (by simp) (x := a θ)).hasMFDerivAt.comp θ
        ha.hasDerivAt.hasFDerivAt.hasMFDerivAt)
  have h2 := hh.hasMFDerivAt.comp θ hγ.hasMFDerivAt
  have e : (B.map s ∘ SolidTorus.cover ∘ a) = h ∘ γ := funext he
  rw [e] at h1
  refine Bundle.TotalSpace.ext (he θ) (heq_of_eq ?_)
  refine Eq.trans ?_ (DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ))
  let D : (ℝ × ℂ) →L[ℝ] E := (show EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] E from
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s) (SolidTorus.cover (a θ))).comp
      (show (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ from
        mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover (a θ))
  exact congrArg D (by simp : deriv a θ = ContinuousLinearMap.toSpanSingleton ℝ (deriv a θ) (1 : ℝ))

/-- A thin straight band has its field times the width as derivative across the core. -/
theorem mfderiv_thinBand_fieldLift_snd {n : ℕ} {a v : Fin n → ℝ → ℝ × ℂ} {k : Fin n}
    (ha : ContDiff ℝ ∞ (a k)) (hv : ContDiff ℝ ∞ (v k)) (w θ : ℝ) :
    (show EuclideanSpace ℝ (Fin 1) × ℂ from mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ))
      (thinBand w (fun k p => SolidTorus.cover (SolidTorus.fieldLift (a k) (v k) p)) k)
        (θ, 0) (0, 1)) =
      w • (tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover ⟨a k θ, v k θ⟩).2 := by
  have hw : ContDiff ℝ ∞ fun x => w • v k x := hv.const_smul w
  have e : thinBand w (fun k p => SolidTorus.cover (SolidTorus.fieldLift (a k) (v k) p)) k =
      fun p => SolidTorus.cover (SolidTorus.fieldLift (a k) (fun x => w • v k x) p) := by
    funext p
    simp [thinBand, widthAffine, SolidTorus.fieldLift, smul_smul, mul_comm w]
  rw [e, SolidTorus.mfderiv_cover_comp
    ((SolidTorus.contDiff_fieldLift ha hw).differentiable (by simp) _),
    SolidTorus.fderiv_fieldLift ha hw, SolidTorus.fieldLift_core]
  let D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
    mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover (a k θ)
  exact (congrArg D (by simp : (0 : ℝ) • deriv (a k) θ + (1 : ℝ) • w • v k θ = w • v k θ)).trans
    (map_smul D _ _)

/-- **Lifts of nearby images of a loop.**  Let the loop `γ` be carried by `u` to the lift `a₀` of
a path on `L_{s₀}`, and `V` be continuous and invariant under the deck translations.  A map near
`u` in the first derivatives along `γ`, carrying it to a nearby Lagrangian, carries it to a lift
`a` with `a`, its derivative and the values of `V` on it near those of `a₀`. -/
theorem NodalMap.eventually_exists_lift [T2Space X] (u : NodalMap E X) {s₀ : ℝ} {γ : ℝ → u.carrier}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (hper : ∀ θ, γ (θ + 1) = γ θ) {R : Set u.carrier}
    (hR : ∀ θ, γ θ ∈ R) {a₀ : ℝ → ℝ × ℂ} (ha₀ : ContDiff ℝ ∞ a₀)
    (hcore : ∀ θ, B.map s₀ (SolidTorus.cover (a₀ θ)) = u.toFun (γ θ))
    {W : Type*} [NormedAddCommGroup W] {V : ℝ × (ℝ × ℂ) → W} (hV : Continuous V)
    (hVper : ∀ s x, ∀ z ∈ SolidTorus.deck, V (s, x + z) = V (s, x)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℝ × (u.carrier → X) in 𝓝 s₀ ×ˢ c1Filter (𝓡∂ 2) 𝓘(ℝ, E) u.toFun R,
      (∀ θ, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ p.2 (γ θ)) →
      (∀ θ, p.2 (γ θ) ∈ range (B.map p.1)) →
      ∃ a : ℝ → ℝ × ℂ, ContDiff ℝ ∞ a ∧
        (∀ θ, B.map p.1 (SolidTorus.cover (a θ)) = p.2 (γ θ)) ∧
        (∀ θ, a (θ + 1) - a θ ∈ SolidTorus.deck) ∧
        ∀ θ ∈ Icc (0 : ℝ) 1, ‖a θ - a₀ θ‖ < ε ∧ ‖deriv a θ - deriv a₀ θ‖ < ε ∧
          ‖V (p.1, a θ) - V (s₀, a₀ θ)‖ < ε := by
  have hπ := SolidTorus.isLatticeCover_cover
  set ε' := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have hv₀ : Continuous fun θ => V (s₀, a₀ θ) :=
    hV.comp (continuous_const.prodMk ha₀.continuous)
  -- the lifts of nearby vectors
  have hnear : ∀ θ₀ : ℝ, ∀ᶠ q : (ℝ × (u.carrier → X)) × ℝ in
      (𝓝 s₀ ×ˢ c1Filter (𝓡∂ 2) 𝓘(ℝ, E) u.toFun R) ×ˢ 𝓝 θ₀,
      ∀ x d : ℝ × ℂ, tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map q.1.1)
          (tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover ⟨x, d⟩) =
          tangentMap (𝓡∂ 2) 𝓘(ℝ, E) q.1.2 (tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 2) γ ⟨q.2, (1 : ℝ)⟩) →
        ∃ z ∈ SolidTorus.deck, ‖x + z - a₀ q.2‖ < ε' ∧ ‖d - deriv a₀ q.2‖ < ε' ∧
          ‖V (q.1.1, x) - V (s₀, a₀ q.2)‖ < ε' := fun θ₀ => by
    have he := B.tangentMap_cover_deriv (s := s₀) (θ := θ₀) (ha₀.differentiable (by simp) θ₀)
      (hγ.mdifferentiableAt (by simp)) (u.contMDiff_toFun.mdifferentiableAt (by simp)) hcore
    obtain ⟨δ, hδ, hδV⟩ := Metric.continuousAt_iff.1
      (hV.continuousAt (x := (s₀, a₀ θ₀))) (ε' / 2) (half_pos hε'0)
    have h1 : Tendsto (fun q : (ℝ × (u.carrier → X)) × ℝ => (q.1.1,
        tangentMap (𝓡∂ 2) 𝓘(ℝ, E) q.1.2 (tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 2) γ ⟨q.2, (1 : ℝ)⟩)))
        ((𝓝 s₀ ×ˢ c1Filter (𝓡∂ 2) 𝓘(ℝ, E) u.toFun R) ×ˢ 𝓝 θ₀)
        (𝓝 (s₀, tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s₀)
          (tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover
            ⟨a₀ θ₀, deriv a₀ θ₀⟩))) := by
      rw [he]
      exact (tendsto_fst.comp tendsto_fst).prodMk_nhds
        ((tendsto_tangentMap_velocity (u.contMDiff_toFun.of_le (by simp))
          (hγ.of_le (by simp)) hR θ₀).comp ((tendsto_snd.comp tendsto_fst).prodMk tendsto_snd))
    have h2 := h1.eventually
      (B.eventually_forall_cover s₀ (a₀ θ₀) (deriv a₀ θ₀)
        (δ := min δ (ε' / 2)) (lt_min hδ (half_pos hε'0)))
    have h3 : ∀ᶠ θ in 𝓝 θ₀, ‖a₀ θ - a₀ θ₀‖ < ε' / 2 ∧
        ‖deriv a₀ θ - deriv a₀ θ₀‖ < ε' / 2 ∧ ‖V (s₀, a₀ θ) - V (s₀, a₀ θ₀)‖ < ε' / 2 := by
      simp only [← dist_eq_norm]
      exact (ha₀.continuous.continuousAt.eventually (ball_mem_nhds _ (half_pos hε'0))).and
        (((ha₀.continuous_deriv (by simp)).continuousAt.eventually
          (ball_mem_nhds _ (half_pos hε'0))).and
          (hv₀.continuousAt.eventually (ball_mem_nhds _ (half_pos hε'0))))
    filter_upwards [h2, h3.prod_inr _] with q hq hθ x d hxd
    obtain ⟨z, hz, hs, hx, hd⟩ := hq x d hxd
    refine ⟨z, hz, ?_, ?_, ?_⟩
    · have := norm_sub_le_norm_sub_add_norm_sub (x + z) (a₀ θ₀) (a₀ q.2)
      rw [norm_sub_rev (a₀ θ₀)] at this
      linarith [hx.trans_le (min_le_right _ _), hθ.1]
    · have := norm_sub_le_norm_sub_add_norm_sub d (deriv a₀ θ₀) (deriv a₀ q.2)
      rw [norm_sub_rev (deriv a₀ θ₀)] at this
      linarith [hd.trans_le (min_le_right _ _), hθ.2.1]
    · have hVd : ‖V (q.1.1, x + z) - V (s₀, a₀ θ₀)‖ < ε' / 2 := by
        rw [← dist_eq_norm]
        refine hδV ?_
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
        exact max_lt (hs.trans_le (min_le_left _ _)) (hx.trans_le (min_le_left _ _))
      rw [hVper _ _ _ hz] at hVd
      have := norm_sub_le_norm_sub_add_norm_sub (V (q.1.1, x)) (V (s₀, a₀ θ₀)) (V (s₀, a₀ q.2))
      rw [norm_sub_rev (V (s₀, a₀ θ₀))] at this
      linarith [hθ.2.2]
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1
    (isCompact_Icc.mem_prod_nhdsSet_of_forall (K := Icc (0 : ℝ) 1) (s := {q | _}) fun θ _ =>
    hnear θ)
  filter_upwards [hP] with p hp hsm hmaps
  -- the image upstairs
  choose c hc using hmaps
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (p.2 ∘ γ) := fun θ => (hsm θ).comp θ (hγ θ)
  have he : B.map p.1 ∘ c = p.2 ∘ γ := funext hc
  have hcs : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ c := by
    refine Manifold.contMDiff_of_comp_immersion (B.isLagrangian p.1).1.contMDiff
      (B.isLagrangian p.1).1.injective_mfderiv ?_ (he ▸ hs)
    exact (B.isLagrangian p.1).1.isEmbedding.continuous_iff.2 (he ▸ hs.continuous)
  obtain ⟨g', hg', hgc⟩ := SolidTorus.exists_lift (hcs.comp contDiff_fst.contMDiff)
  let a' : ℝ → ℝ × ℂ := fun θ => g' (θ, 0)
  have ha' : ContDiff ℝ ∞ a' := hg'.comp (contDiff_id.prodMk contDiff_const)
  have hac' : ∀ θ, SolidTorus.cover (a' θ) = c θ := fun θ => hgc (θ, 0)
  have hd' : ∀ θ ∈ Icc (0 : ℝ) 1, ∃ z ∈ SolidTorus.deck,
      ‖a' θ + z - a₀ θ‖ < ε' ∧ ‖deriv a' θ - deriv a₀ θ‖ < ε' ∧
        ‖V (p.1, a' θ) - V (s₀, a₀ θ)‖ < ε' := fun θ hθ =>
    hPQ hp (mem_of_mem_nhds (nhds_le_nhdsSet hθ hQ) : Q θ) (a' θ) (deriv a' θ)
      (B.tangentMap_cover_deriv (ha'.differentiable (by simp) θ) (hγ.mdifferentiableAt (by simp))
        ((hsm θ).mdifferentiableAt (by simp))
        fun x => (congrArg (B.map p.1) (hac' x)).trans (hc x))
  choose! z hz hzd using hd'
  -- one translation
  have hzc : ∀ θ ∈ Icc (0 : ℝ) 1, z θ = z 0 := fun θ hθ => by
    refine isPreconnected_Icc.induction₂ (fun x y => z x = z y) (fun x hx => ?_)
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hθ (left_mem_Icc.2 zero_le_one)
    have hcont : ContinuousAt (fun y => (a' y - a₀ y) - (a' x - a₀ x)) x :=
      ((ha'.continuous.sub ha₀.continuous).sub continuous_const).continuousAt
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (hcont.preimage_mem_nhds (by simpa using ball_mem_nhds (0 : ℝ × ℂ) one_pos)),
      self_mem_nhdsWithin] with y hy hyI
    rw [mem_preimage, mem_ball_zero_iff] at hy
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (sub_mem (hz y hyI) (hz x hx))
    have hlt : ‖z y - z x‖ < 2 * Real.pi := by
      have e : z y - z x = ((a' y + z y - a₀ y) - (a' x + z x - a₀ x)) -
          ((a' y - a₀ y) - (a' x - a₀ x)) := by abel
      rw [e]
      have := norm_sub_le ((a' y + z y - a₀ y) - (a' x + z x - a₀ x))
        ((a' y - a₀ y) - (a' x - a₀ x))
      have := norm_sub_le (a' y + z y - a₀ y) (a' x + z x - a₀ x)
      have := (hzd y hyI).1
      have := (hzd x hx).1
      have : ε' ≤ 1 := min_le_right _ _
      linarith [Real.pi_gt_three]
    rw [← hm] at hlt
    rw [SolidTorus.eq_zero_of_norm_zsmul_deck_lt hlt, zero_smul] at hm
    exact (sub_eq_zero.1 hm.symm).symm
  have h0 := hz 0 (left_mem_Icc.2 zero_le_one)
  have hac : ∀ θ, SolidTorus.cover (a' θ + z 0) = c θ := fun θ => by
    rw [← hac' θ]
    exact (hπ.2.2.2 _ _).2 (by simpa using h0)
  refine ⟨fun θ => a' θ + z 0, ha'.add contDiff_const, fun θ => by rw [hac, hc],
    fun θ => (hπ.2.2.2 _ _).1 ?_, fun θ hθ => ?_⟩
  · rw [hac, hac]
    exact B.injective_map p.1 (by rw [hc, hc, hper])
  · obtain ⟨q1, q2, q3⟩ := hzd θ hθ
    refine ⟨?_, ?_, ?_⟩
    · simp only [← hzc θ hθ]
      exact q1.trans_le (min_le_left _ _)
    · rw [show deriv (fun θ => a' θ + z 0) θ = deriv a' θ from deriv_add_const _]
      exact q2.trans_le (min_le_left _ _)
    · rw [hVper _ _ _ h0]
      exact q3.trans_le (min_le_left _ _)

/-- **Bands along nearby boundaries.**  Let a curve have bands framing its boundary, along the
loops `γ`.  A map near it in the first derivatives along the boundary, with boundary on a nearby
Lagrangian, has bands along its images of the loops, framed by the vector field, of the same
class. -/
theorem NodalMap.eventually_exists_band [T2Space X] (u : NodalMap E X) {s₀ : ℝ} {n : ℕ}
    {b₀ : Fin n → ℝ × ℝ → Circle × ℂ} (hb₀ : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) b₀)
    {γ : Fin n → ℝ → u.carrier}
    (hγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ k) ∧ ∀ θ, γ k (θ + 1) = γ k θ ∧
      γ k θ ∈ (𝓡∂ 2).boundary u.carrier ∧
      0 < BorderedRiemannSurface.boundarySpeed (γ k) univ θ)
    (hγu : ∀ p ∈ (𝓡∂ 2).boundary u.carrier,
      ∃! kθ : Fin n × ℝ, kθ.2 ∈ Ico 0 1 ∧ γ kθ.1 kθ.2 = p)
    (hcore : ∀ k θ, B.map s₀ (b₀ k (θ, 0)) = u.toFun (γ k θ) ∧ ∃ r q : ℝ, 0 < r ∧
      (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b₀ k) (θ, 0) (0, 1)) =
        r • (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s₀ (b₀ k (θ, 0))) +
          q • (show EuclideanSpace ℝ (Fin 1) × ℂ from
            mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b₀ k) (θ, 0) (1, 0)))
    {R : Set u.carrier} (hR : (𝓡∂ 2).boundary u.carrier ⊆ R) :
    ∀ᶠ p : ℝ × (u.carrier → X) in 𝓝 s₀ ×ˢ c1Filter (𝓡∂ 2) 𝓘(ℝ, E) u.toFun R,
      (∀ q ∈ (𝓡∂ 2).boundary u.carrier, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ p.2 q) →
      MapsTo p.2 ((𝓡∂ 2).boundary u.carrier) (range (B.map p.1)) →
      ∃ (b : Fin n → ℝ × ℝ → Circle × ℂ) (hb : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) b),
        OrientedLinkClass.mk b hb = OrientedLinkClass.mk b₀ hb₀ ∧
        ∀ k θ, B.map p.1 (b k (θ, 0)) = p.2 (γ k θ) ∧ ∃ r q : ℝ, 0 < r ∧
          (show EuclideanSpace ℝ (Fin 1) × ℂ from
              mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b k) (θ, 0) (0, 1)) =
            r • (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField p.1 (b k (θ, 0))) +
              q • (show EuclideanSpace ℝ (Fin 1) × ℂ from
                mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b k) (θ, 0) (1, 0)) := by
  classical
  have hπ := SolidTorus.isLatticeCover_cover
  obtain ⟨V, hV, hVper, hVξ⟩ := B.exists_vectorField_lift
  -- the bands of the curve upstairs
  choose g hg hgb using fun k => SolidTorus.exists_lift (hb₀.1 k)
  let a₀ : Fin n → ℝ → ℝ × ℂ := fun k θ => g k (θ, 0)
  have ha₀ : ∀ k, ContDiff ℝ ∞ (a₀ k) := fun k =>
    (hg k).comp (contDiff_id.prodMk contDiff_const)
  have hac₀ : ∀ k θ, SolidTorus.cover (a₀ k θ) = b₀ k (θ, 0) := fun k θ => hgb k (θ, 0)
  let v₀ : Fin n → ℝ → ℝ × ℂ := fun k θ => V (s₀, a₀ k θ)
  have hv₀ : ∀ k, ContDiff ℝ ∞ (v₀ k) := fun k => hV.comp (contDiff_const.prodMk (ha₀ k))
  have hshift₀ : ∀ k θ, a₀ k (θ + 1) - a₀ k θ ∈ SolidTorus.deck := fun k θ =>
    (hπ.2.2.2 _ _).1 (by rw [hac₀, hac₀, hb₀.2.1])
  have hv₀p : ∀ k θ, v₀ k (θ + 1) = v₀ k θ := fun k θ => by
    simp only [v₀]
    rw [← hVper s₀ (a₀ k θ) _ (hshift₀ k θ), add_sub_cancel]
  have hgerm : IsBandGermMod SolidTorus.deck fun k => SolidTorus.fieldLift (a₀ k) (v₀ k) :=
    SolidTorus.isBandGermMod_fieldLift_of_bands hb₀ ha₀ hv₀ hv₀p hac₀ fun k θ => by
      obtain ⟨-, r, q, hr, he⟩ := hcore k θ
      refine ⟨r, q, hr, he.trans (congrArg (r • · + _) ?_)⟩
      exact ((congrArg (fun y : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) =>
        (y.2 : EuclideanSpace ℝ (Fin 1) × ℂ)) (hVξ s₀ (a₀ k θ))).trans
        (congrArg (fun m => (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s₀ m))
          (hac₀ k θ))).symm
  obtain ⟨ε, hε, hclass⟩ := SolidTorus.exists_pos_forall_fieldLift_near ha₀ hv₀ hv₀p hgerm
  have hlift := fun k => u.eventually_exists_lift (R := R) (hγ k).1
    (fun θ => ((hγ k).2 θ).1) (fun θ => hR ((hγ k).2 θ).2.1) (ha₀ k)
    (fun θ => (congrArg (B.map s₀) (hac₀ k θ)).trans (hcore k θ).1) hV.continuous hVper hε
  filter_upwards [eventually_all.2 hlift] with p hp hsm hmaps
  choose a ha hac hap hclose using fun k =>
    hp k (fun θ => hsm _ ((hγ k).2 θ).2.1) fun θ => hmaps ((hγ k).2 θ).2.1
  let c : Fin n → ℝ → Circle × ℂ := fun k θ => SolidTorus.cover (a k θ)
  let v : Fin n → ℝ → ℝ × ℂ := fun k θ => V (p.1, a k θ)
  have hvp : ∀ k θ, v k (θ + 1) = v k θ := fun k θ => by
    simp only [v]
    rw [← hVper p.1 (a k θ) _ (hap k θ), add_sub_cancel]
  obtain ⟨w, hw, h₀, h₁, hEq⟩ := hclass a v ha
    (fun k => hV.comp (contDiff_const.prodMk (ha k))) hap hvp hclose
  -- both straight bands frame boundaries
  have hband : ∀ (s : ℝ) (a v : Fin n → ℝ → ℝ × ℂ) (c : Fin n → ℝ → Circle × ℂ),
      (∀ k, ContDiff ℝ ∞ (a k)) → (∀ k, ContDiff ℝ ∞ (v k)) →
      (∀ k θ, SolidTorus.cover (a k θ) = c k θ) → (∀ k θ, v k θ = V (s, a k θ)) → ∀ k θ,
      thinBand w (fun k p => SolidTorus.cover (SolidTorus.fieldLift (a k) (v k) p)) k (θ, 0) =
        c k θ ∧
      (show EuclideanSpace ℝ (Fin 1) × ℂ from mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ))
        (thinBand w (fun k p => SolidTorus.cover (SolidTorus.fieldLift (a k) (v k) p)) k)
          (θ, 0) (0, 1)) =
        w • (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s (c k θ)) := by
    intro s a v c ha hv hac hva k θ
    refine ⟨by rw [thinBand_apply, mul_zero, SolidTorus.fieldLift_core, hac], ?_⟩
    refine (mfderiv_thinBand_fieldLift_snd (ha k) (hv k) w θ).trans (congrArg (w • ·) ?_)
    rw [hva k θ]
    exact (congrArg (fun y : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) =>
      (y.2 : EuclideanSpace ℝ (Fin 1) × ℂ)) (hVξ s (a k θ))).trans
      (congrArg (fun m => (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s m)) (hac k θ))
  refine ⟨_, h₁, hEq.symm.trans ?_, fun k θ => ?_⟩
  · refine NodalMap.IsBoundaryBand.mk_eq (B := B) (u := u) (s := s₀) ⟨h₀, γ, hγ, hγu, fun k θ => ?_⟩
      ⟨hb₀, γ, hγ, hγu, hcore⟩
    obtain ⟨e, e'⟩ := hband s₀ a₀ v₀ (fun k θ => b₀ k (θ, 0)) ha₀ hv₀ hac₀ (fun _ _ => rfl) k θ
    refine ⟨by rw [e, (hcore k θ).1], w, 0, hw, ?_⟩
    refine e'.trans ((congrArg (fun m => w • (show EuclideanSpace ℝ (Fin 1) × ℂ from
      B.vectorField s₀ m)) e.symm).trans ?_)
    exact ((congrArg (_ + ·) (zero_smul ℝ _)).trans (add_zero _)).symm
  · obtain ⟨e, e'⟩ := hband p.1 a v c ha (fun k => hV.comp (contDiff_const.prodMk (ha k)))
      (fun _ _ => rfl)
      (fun _ _ => rfl) k θ
    refine ⟨by rw [e, hac], w, 0, hw, ?_⟩
    refine e'.trans ((congrArg (fun m => w • (show EuclideanSpace ℝ (Fin 1) × ℂ from
      B.vectorField p.1 m)) e.symm).trans ?_)
    exact ((congrArg (_ + ·) (zero_smul ℝ _)).trans (add_zero _)).symm

/-- **The class of the boundary is locally constant.**  Near an embedded curve whose boundary,
framed by the vector field, has the class `L₀`, all framed boundaries have this class. -/
theorem HasCurveTopology.eventually_hasLink [T2Space X] {Ω : Type*} [TopologicalSpace Ω]
    {curve : Ω → NodalMap E X} (h : HasCurveTopology curve) {s₀ : ℝ} {c₀ : Ω}
    (hn : (curve c₀).nodes = ∅) {L₀ : OrientedLinkClass ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
    (hL₀ : (curve c₀).HasLink B s₀ L₀) :
    ∀ᶠ p in 𝓝 (s₀, c₀), ∀ L, (curve p.2).HasLink B p.1 L → L = L₀ := by
  set u := curve c₀
  obtain ⟨n, b₀, hb₀, ⟨-, γ, hγ, hγu, hcore⟩, rfl⟩ := hL₀
  set R := u.toFun ⁻¹' (∅ : Set X)ᶜ
  obtain ⟨ps, hps, pf, hpf, hP⟩ := eventually_prod_iff.1
    (u.eventually_exists_band (B := B) hb₀ hγ hγu hcore (R := R) fun _ _ => notMem_empty _)
  have hrep := h.eventually_exists_reparam c₀ isOpen_empty
    (fun p q hpq => absurd hpq (hn ▸ Finset.notMem_empty _)) hpf
  rw [nhds_prod_eq]
  filter_upwards [hps.prod_mk hrep] with x hx L hL
  set c := curve x.2
  obtain ⟨hxs, -, W, ψ, -, hsub, hψ, hinj, hp, hpx, hrest⟩ := hx
  have hW : W = univ := univ_subset_iff.1 fun p _ => hsub (notMem_empty _)
  subst hW
  have hψs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ := contMDiffOn_univ.1 hψ
  obtain ⟨m, b', hb', ⟨-, γ', hγ', hγu', hcore'⟩, rfl⟩ := hL
  have hsurj : Function.Surjective ψ := fun y => by
    by_contra hy
    exact hrest ⟨y, fun ⟨p, _, hpy⟩ => hy ⟨p, hpy⟩, rfl⟩
  have hmaps : MapsTo (c.toFun ∘ ψ) ((𝓡∂ 2).boundary u.carrier) (range (B.map x.1)) :=
    fun p hpb => by
      obtain ⟨⟨k, θ⟩, ⟨-, hkθ⟩, -⟩ := hγu' _ ((hp p trivial).2.1 hpb)
      exact ⟨b' k (θ, 0), (hcore' k θ).1.trans (congrArg c.toFun hkθ)⟩
  obtain ⟨b, hb, hEq, hbcore⟩ := hP hxs hpx
    (fun q _ => (c.contMDiff_toFun.comp hψs) q) hmaps
  rw [← hEq]
  obtain ⟨hloop, hloopu⟩ := IsBoundaryLoops.comp (v := c) ⟨hγ, hγu⟩ isOpen_univ (subset_univ _) hψ
    hinj hp fun y _ => (hsurj y).imp fun q hq => ⟨trivial, hq⟩
  exact NodalMap.IsBoundaryBand.mk_eq (B := B) (u := c) (s := x.1) ⟨hb', γ', hγ', hγu', hcore'⟩
    ⟨hb, fun k => ψ ∘ γ k, hloop, hloopu, hbcore⟩

end SkeinsOnBranes

end
