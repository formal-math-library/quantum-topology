/-
Lemmas only: a boundary which is other circles and the small circle of an elliptic smoothing.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Skein.CoverFrame
import Canon.Lemmas.Skein.OrientedBandIsotopy
import Canon.Lemmas.Skein.TrivialUnionThin
import Canon.Lemmas.SkeinCount.Adapted.Family
import Canon.Lemmas.SkeinCount.Bands.Boundary
import Canon.Lemmas.SkeinCount.Walls.EllipticBoundary
import Canon.Lemmas.SkeinCount.Walls.EllipticCircle

/-!
# The boundary of an elliptic smoothing

Let a part of an embedded curve be, in an adapted chart, the smoothing of an elliptic crossing,
and let bands framed by the vector field run along the boundary outside the chart.  The framed
boundary is these bands with a split trivial circle, so in the skein it is the value of the unknot
times their class (`SkeinsOnBranes.NodalMap.IsModelParam.single_sub_mem_span_circle`).
-/

open Set Filter Topology Skein Manifold
open scoped Manifold ContDiff Real

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

namespace BraneFamily.IsAdaptedChart

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {B : BraneFamily σ IM M} {s : ℝ} {U : Set X} {Φ : X → Fin 3 → ℂ}
  (h : B.IsAdaptedChart s U Φ)
include h

/-- The differential of the coordinates of the Lagrangian. -/
theorem mfderiv_lagrangianCoord_apply {m : M} (hm : B.map s m ∈ U) (v : F) :
    (show Fin 3 → ℝ from mfderiv IM 𝓘(ℝ, Fin 3 → ℝ) (B.lagrangianCoord s Φ) m v) =
      realCoord (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s m)
        (mfderiv IM 𝓘(ℝ, E) (B.map s) m v)) := by
  have h1 := realCoord.hasMFDerivAt.comp m ((h.isPointChart.mdifferentiableAt hm).hasMFDerivAt.comp m
    ((B.contMDiff_map_time s).mdifferentiableAt (by simp) (x := m)).hasMFDerivAt)
  rw [show B.lagrangianCoord s Φ = realCoord ∘ Φ ∘ B.map s from rfl, h1.mfderiv]
  rfl

/-- In the coordinates of the Lagrangian the vector field is along the third axis. -/
theorem exists_mfderiv_lagrangianCoord_vectorField {m : M} (hm : B.map s m ∈ U) :
    ∃ ρ : ℝ, ρ ≠ 0 ∧ (show Fin 3 → ℝ from mfderiv IM 𝓘(ℝ, Fin 3 → ℝ) (B.lagrangianCoord s Φ) m
      (B.vectorField s m)) = Pi.single 2 ρ := by
  obtain ⟨ρ, hρ, hξ⟩ := h.2.2.2.2.2.1 m hm
  refine ⟨ρ, hρ, (h.mfderiv_lagrangianCoord_apply hm _).trans ?_⟩
  have hc : (show Fin 3 → ℂ from mfderiv IM 𝓘(ℝ, Fin 3 → ℂ) (fun m' => Φ (B.map s m')) m
      (B.vectorField s m)) = (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s m)
        (mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m))) := by
    rw [show (fun m' => Φ (B.map s m')) = Φ ∘ B.map s from rfl,
      mfderiv_comp m (h.isPointChart.mdifferentiableAt hm)
        ((B.contMDiff_map_time s).mdifferentiableAt (by simp))]
    rfl
  rw [← hc, hξ]
  funext i
  fin_cases i <;> simp [realCoord]

/-- The inverse of the coordinates of the Lagrangian keeps the orientation. -/
theorem preserves_lagrangianCoordInv [Nonempty M] [BoundarylessManifold IM M] :
    (Orientation.ofModel 𝓘(ℝ, Fin 3 → ℝ) (realFrame 3).orientation).Preserves B.orientation
      (B.lagrangianCoordInv s U Φ) := fun v => by
  obtain ⟨hv, hvv⟩ := h.lagrangianCoordInv_spec v
  refine Orientation.PreservesAt.of_comp_left (h.preservesAt_map hv) ?_
    ((h.contMDiffAt_lagrangianCoord hv).mdifferentiableAt (by simp))
    (h.contMDiff_lagrangianCoordInv.mdifferentiableAt (by simp))
  rw [show (fun m' i => (Φ (B.map s m') i).re) ∘ B.lagrangianCoordInv s U Φ = id from
    funext fun w => (h.lagrangianCoordInv_spec w).2]
  refine Orientation.preservesAt_ofModel_of_det_pos _ ?_
  simp [fderiv_id, ContinuousLinearMap.det]

end BraneFamily.IsAdaptedChart

/-- Two vectors which are positive multiples of one field up to a direction are joined by a
segment off that direction, when this direction and the first of them are independent. -/
theorem segment_ne_smul_of_field {V : Type*} [AddCommGroup V] [Module ℝ V]
    {D : ℝ × ℝ →ₗ[ℝ] V} (hD : Function.Injective D) {ξ e' : V} {r r' a a' t : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (he : D (0, 1) = r • ξ + a • D (1, 0)) (he' : e' = r' • ξ + a' • D (1, 0))
    (ht : t ∈ Icc (0 : ℝ) 1) (q : ℝ) :
    (1 - t) • D (0, 1) + t • e' ≠ q • D (1, 0) := fun h => by
  have e : e' = (r' / r) • D (0, 1) + (a' - r' / r * a) • D (1, 0) := by
    rw [he', he, smul_add, smul_smul (r' / r) r, div_mul_cancel₀ _ hr.ne']
    module
  have h0 : D (t * (a' - r' / r * a) - q, (1 - t) + t * (r' / r)) = 0 := by
    rw [show ((t * (a' - r' / r * a) - q, (1 - t) + t * (r' / r)) : ℝ × ℝ) =
      (t * (a' - r' / r * a) - q) • ((1 : ℝ), (0 : ℝ)) +
        ((1 - t) + t * (r' / r)) • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add, map_smul, map_smul]
    rw [e] at h
    linear_combination (norm := module) h
  have hpos : 0 < (1 - t) + t * (r' / r) := by
    have := div_pos hr' hr
    rcases ht.2.eq_or_lt with h1 | h1
    · rw [h1]; linarith
    · nlinarith [ht.1]
  exact hpos.ne' (congrArg Prod.snd ((injective_iff_map_eq_zero D).1 hD _ h0))

/-- A point of a circle in the plane, by an angle measured clockwise. -/
theorem exists_clockwise {r : ℝ} {w : ℂ} (hr : 0 < r) (hw : ‖w‖ = r) :
    ∃ s : ℝ, w = ⟨r * Real.cos (2 * π * s), -(r * Real.sin (2 * π * s))⟩ := by
  refine ⟨-(Complex.arg w) / (2 * π), ?_⟩
  have hπ : 2 * π * (-(Complex.arg w) / (2 * π)) = -(Complex.arg w) := by field_simp
  rw [hπ, Real.cos_neg, Real.sin_neg]
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hw ▸ hr.ne')
  apply Complex.ext
  · rw [Complex.cos_arg hw0, hw]; field_simp
  · rw [Complex.sin_arg, hw]; field_simp

variable {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}

/-- **The framed boundary of an elliptic smoothing.**  Let the part of an embedded curve in an
adapted chart be the smoothing of an elliptic crossing.  If bands framed by the vector field run
along all the boundary outside the chart, with the surface on the left, the class of the framed
boundary is the value of the unknot times that of the bands, modulo the relations. -/
theorem NodalMap.IsModelParam.single_sub_mem_span_circle [T2Space X] {u : NodalMap E X} {s : ℝ}
    {U : Set X} {Φ : X → Fin 3 → ℂ} {r : ℝ} {ψ : Unit → ℂ → u.carrier}
    (h : u.IsModelParam U Φ (ellipticDomain r) (fun _ => ellipticSmoothing r) ψ) (hr : 0 < r)
    (hch : B.IsAdaptedChart s U Φ) (hu : u.IsEmbedded)
    {m : ℕ} {β : Fin m → ℝ × ℝ → Circle × ℂ} (hβ : u.IsBoundaryBand B s β)
    {n : ℕ} {b : Fin n → ℝ × ℝ → Circle × ℂ}
    (hb : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) b) {γ : Fin n → ℝ → u.carrier}
    (hγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ k) ∧ ∀ θ,
      γ k θ ∈ (𝓡∂ 2).boundary u.carrier ∧
      0 < BorderedRiemannSurface.boundarySpeed (γ k) univ θ ∧ u.toFun (γ k θ) ∉ U)
    (hcover : ∀ y ∈ (𝓡∂ 2).boundary u.carrier, u.toFun y ∉ U → ∃ k θ, γ k θ = y)
    (hcore : ∀ k θ, B.map s (b k (θ, 0)) = u.toFun (γ k θ) ∧ ∃ r q : ℝ, 0 < r ∧
      (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b k) (θ, 0) (0, 1)) =
        r • (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s (b k (θ, 0))) +
          q • (show EuclideanSpace ℝ (Fin 1) × ℂ from
            mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b k) (θ, 0) (1, 0))) :
    Finsupp.single (OrientedLinkClass.mk β hβ.1) 1 - unknotValue (Circle × ℂ) •
        Finsupp.single (OrientedLinkClass.mk b hb) (1 : Scalars (Circle × ℂ)) ∈
      Submodule.span (Scalars (Circle × ℂ)) (Homfly.framedRelators B.orientation
        (framingVar (Circle × ℂ)) (genusVar (Circle × ℂ)) (unknotValue (Circle × ℂ))) := by
  obtain ⟨hβf, δ, hδ, hδu, hδcore⟩ := hβ
  set η := B.lagrangianCoordInv s U Φ with hη
  set φ : EuclideanSpace ℝ (Fin 3) → Circle × ℂ := η ∘ ballCoords (4 * r / 3) with hφ
  have hηU : ∀ v, B.map s (η v) ∈ U := fun v => (hch.lagrangianCoordInv_spec v).1
  have hηy : ∀ v, B.lagrangianCoord s Φ (η v) = v := fun v => (hch.lagrangianCoordInv_spec v).2
  have hball : IsOrientedBall B.orientation φ :=
    isOrientedBall_comp_ballCoords (by positivity) hch.contMDiff_lagrangianCoordInv
      hch.preserves_lagrangianCoordInv
      (Function.LeftInverse.injective (g := B.lagrangianCoord s Φ) hηy)
  -- the bands outside are thin enough to miss the ball
  have hmiss : ∀ k θ, b k (θ, 0) ∉ φ '' standardBall := by
    rintro k θ ⟨p, -, hp⟩
    refine ((hγ k).2 θ).2.2 ?_
    rw [← (hcore k θ).1, ← hp]
    exact hηU _
  obtain ⟨w, hw, hw1, hwK⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧
      ∀ j x t, |t| ≤ w → b j (x, t) ∉ φ '' standardBall := by
    choose wj hwj using fun j => exists_pos_forall_notMem_of_core (hb.1 j).continuous (hb.2.1 j)
      (isCompact_standardBall.image hball.1.continuous).isClosed (hmiss j)
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨1, one_pos, le_rfl, fun j => isEmptyElim j⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min wj
      exact ⟨min 1 (wj j₀), lt_min one_pos (hwj j₀).1, min_le_left _ _, fun j x t ht =>
        (hwj j).2 x t (ht.trans ((min_le_right _ _).trans (hj₀ j)))⟩
  have hthin := hb.thinBand hw hw1
  have hdisj : Disjoint (φ '' standardBall) (bandSet (thinBand w b)) := by
    rw [Set.disjoint_right]
    rintro x ⟨j, θ, t, ht, rfl⟩
    rw [thinBand_apply]
    refine hwK j θ (w * t) ?_
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le ht
  set b' := Fin.append (thinBand w b) (Homfly.circleBand φ) with hb'
  have hfam : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) b' :=
    isBandFamily_append_circleBand hthin hball hdisj
  -- the circle in the coordinates
  set T : ℝ → Fin 3 → ℝ := fun x =>
    ![2 * r * Real.cos (2 * π * x), -(2 * r * Real.sin (2 * π * x)), 0] with hT
  set W : ℝ → ℂ := fun x => ⟨r * Real.cos (2 * π * x), -(r * Real.sin (2 * π * x))⟩ with hW
  have hWn : ∀ x, ‖W x‖ = r := fun x => by
    rw [← pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    show r * Real.cos (2 * π * x) * (r * Real.cos (2 * π * x)) +
      -(r * Real.sin (2 * π * x)) * -(r * Real.sin (2 * π * x)) = r ^ 2
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (2 * π * x)
  have hD : ∀ _ : Unit, IsModelDomain (ellipticDomain r) (ellipticSmoothing r) := fun _ =>
    isModelDomain_ellipticSmoothing hr
  have hWD : ∀ x, W x ∈ ellipticDomain r := fun x => (hWn x).ge
  have hWb : ∀ x, ψ () (W x) ∈ (𝓡∂ 2).boundary u.carrier := fun x =>
    (h.mem_boundary_iff hD hch.1 hch.2.2.1.continuousOn (hWD x)).2 (by
      rw [interior_ellipticDomain hr.ne']; exact fun hx => lt_irrefl r (hWn x ▸ hx))
  have hcirc : ∀ x, B.map s (η (T x)) = u.toFun (ψ () (W x)) := fun x => by
    refine hch.2.1.injOn (hηU _) (h.toFun_mem (hWD x)) ?_
    rw [hch.chart_map_eq (hηU _), hηy, h.eq_model () _ (hWD x),
      ellipticSmoothing_of_norm_eq hr (hWn x)]
    funext i
    fin_cases i <;> simp [realIncl, hT, hW] <;> ring
  have hbR : ∀ x, b' (Fin.natAdd n 0) (x, 0) = η (T x) := fun x => by
    rw [hb', Fin.append_right]
    exact circleBand_ballCoords_core r x
  have hbL : ∀ k, b' (Fin.castAdd 1 k) = thinBand w b k := fun k => Fin.append_left _ _ k
  have hbL0 : ∀ k x, b' (Fin.castAdd 1 k) (x, 0) = b k (x, 0) := fun k x => by
    rw [hbL, thinBand_apply, mul_zero]
  have hδinj : ∀ {y y' : u.carrier}, u.toFun y = u.toFun y' → y = y' := fun h' => hu.2.1 h'
  have hclass : OrientedLinkClass.mk β hβf = OrientedLinkClass.mk b' hfam := by
    have hvelβ : ∀ i θ, (show E from mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s) (β i (θ, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (β i) (θ, 0) (1, 0))) =
        BorderedRiemannSurface.boundarySpeed (δ i) univ θ • u.partialDeriv (δ i θ) 1 := fun i θ =>
      u.mfderiv_map_core B (hβf.1 i) (hδ i).1 (fun x => ((hδ i).2 x).2.1)
        (fun x => (hδcore i x).1) θ
    -- derivatives of the circle band in the coordinates
    set G : ℝ × ℝ → Fin 3 → ℝ := fun p => ballCoords (4 * r / 3) (flatRing (2 * π * p.1, p.2))
      with hG
    have hGs : ContDiff ℝ ∞ G := by
      refine (ballCoords (4 * r / 3)).contDiff.comp (contDiff_euclidean.2 fun i => ?_)
      fin_cases i <;> simp [flatRing] <;> fun_prop
    have hG1 : ∀ x, fderiv ℝ G (x, 0) (1, 0) =
        (2 * π) • ![-(2 * r * Real.sin (2 * π * x)), -(2 * r * Real.cos (2 * π * x)), 0] :=
      fun x => (hasDerivAt_fst_of_contDiff hGs x 0).unique <| by
        rw [show (fun u => G (u, 0)) = T from funext fun u => by
          simp only [hG, hT]
          rw [ballCoords_flatRing]
          simp]
        exact hasDerivAt_ballCircle r x
    have hG2 : ∀ x, fderiv ℝ G (x, 0) (0, 1) =
        (1 / 3 : ℝ) • ![2 * r * Real.cos (2 * π * x), -(2 * r * Real.sin (2 * π * x)), 0] :=
      fun x => (hasDerivAt_snd_of_contDiff hGs x 0).unique (hasDerivAt_ballRing r (2 * π * x) 0)
    have hDband : ∀ x v, (show Fin 3 → ℝ from mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 3 → ℝ)
        (B.lagrangianCoord s Φ) (η (T x))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b' (Fin.natAdd n 0)) (x, 0) v)) =
        fderiv ℝ G (x, 0) v := fun x v => by
      have hcomp : B.lagrangianCoord s Φ ∘ b' (Fin.natAdd n 0) = G := funext fun p => by
        rw [Function.comp_apply, hb', Fin.append_right]
        exact hηy _
      have hd := (hch.contMDiffAt_lagrangianCoord (hηU (T x))).mdifferentiableAt (by simp)
      rw [← hbR x] at hd
      have := mfderiv_comp (x, (0 : ℝ)) hd ((hfam.1 _).mdifferentiableAt (by simp))
      rw [hcomp, mfderiv_eq_fderiv] at this
      rw [this]
      exact congrArg (fun y => (show EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] (Fin 3 → ℝ) from
        mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 3 → ℝ) (B.lagrangianCoord s Φ) y)
        (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b' (Fin.natAdd n 0)) (x, 0) v))
        (hbR x).symm
    -- velocity and field of the boundary band at a point of the circle, in the coordinates
    have hDβ : ∀ i θ x, β i (θ, 0) = η (T x) →
        ∃ k ρ r' q : ℝ, 0 < k ∧ ρ ≠ 0 ∧ 0 < r' ∧
        (show Fin 3 → ℝ from mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 3 → ℝ)
          (B.lagrangianCoord s Φ) (η (T x))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (β i) (θ, 0) (1, 0))) =
          k • ![-(2 * r * Real.sin (2 * π * x)), -(2 * r * Real.cos (2 * π * x)), 0] ∧
        (show Fin 3 → ℝ from mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 3 → ℝ)
          (B.lagrangianCoord s Φ) (η (T x))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (β i) (θ, 0) (0, 1))) =
          Pi.single 2 (r' * ρ) +
            q • ![-(2 * r * Real.sin (2 * π * x)), -(2 * r * Real.cos (2 * π * x)), 0] := by
      intro i θ x hx
      have hy : δ i θ = ψ () (W x) := hδinj (by rw [← (hδcore i θ).1, hx, hcirc])
      obtain ⟨l, hl, hdir⟩ := h.exists_pos_smul_partialDeriv hr hch.1 hch.2.2.1 (hWn x)
      set c := BorderedRiemannSurface.boundarySpeed (δ i) univ θ
      have hc : 0 < c := ((hδ i).2 θ).2.2
      set V : Fin 3 → ℝ :=
        ![-(2 * r * Real.sin (2 * π * x)), -(2 * r * Real.cos (2 * π * x)), 0]
      let DY : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] (Fin 3 → ℝ) :=
        mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 3 → ℝ) (B.lagrangianCoord s Φ) (η (T x))
      set vel : EuclideanSpace ℝ (Fin 1) × ℂ :=
        mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (β i) (θ, 0) (1, 0)
      have hreal : realCoord ![((2 * (W x).im : ℝ) : ℂ), ((-(2 * (W x).re) : ℝ) : ℂ), 0] = V := by
        funext a
        fin_cases a <;>
          simp [realCoord, V, hW, -Complex.ofReal_mul, -Complex.ofReal_neg] <;> ring
      have hvel : DY vel = (c * l) • V := by
        refine (hch.mfderiv_lagrangianCoord_apply (hηU _) vel).trans ?_
        have e := hvelβ i θ
        rw [hy] at e
        let DΦ : E →L[ℝ] (Fin 3 → ℂ) :=
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (u.toFun (ψ () (W x)))
        have e' : (show E from mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s) (η (T x)) vel) =
            c • u.partialDeriv (ψ () (W x)) 1 :=
          (congrArg (fun m => (show E from mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s) m vel))
            hx).symm.trans e
        refine (congrArg realCoord ((congrArg (fun y => (show E →L[ℝ] (Fin 3 → ℂ) from
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ y)
            (show E from mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s) (η (T x)) vel))
          (hcirc x)).trans ((congrArg DΦ e').trans ((map_smul DΦ c _).trans
            (congrArg (c • ·) hdir))))).trans ?_
        rw [map_smul, map_smul, hreal, smul_smul]
      obtain ⟨-, r', a, hr', hfield⟩ := hδcore i θ
      obtain ⟨ρ, hρ, hξ⟩ := hch.exists_mfderiv_lagrangianCoord_vectorField (hηU (T x))
      refine ⟨c * l, ρ, r', a * (c * l), mul_pos hc hl, hρ, hr', hvel, ?_⟩
      have hfield' : (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (β i) (θ, 0) (0, 1)) =
          r' • (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s (η (T x))) + a • vel :=
        hfield.trans (congrArg (fun m => r' • (show EuclideanSpace ℝ (Fin 1) × ℂ from
          B.vectorField s m) + a • vel) hx)
      refine (congrArg DY hfield').trans ?_
      rw [map_add, map_smul, map_smul, hvel]
      refine congrArg₂ (· + ·) ((congrArg (r' • ·) hξ).trans ?_) (smul_smul a (c * l) V)
      funext a
      fin_cases a <;> simp
    refine SolidTorus.mk_eq_mk_of_cores hβf hfam (fun i θ => ?_) (fun j => ?_)
      (fun i θ j θ' heq => ?_) fun i θ j θ' heq t ht q => ?_
    · by_cases hyU : u.toFun (δ i θ) ∈ U
      · obtain ⟨⟨⟩, z, hz, hzy⟩ := mem_iUnion.1 (h.iUnion_image.symm ▸
          (show δ i θ ∈ u.toFun ⁻¹' U from hyU))
        have hzb := (h.mem_boundary_iff hD hch.1 hch.2.2.1.continuousOn hz).1
          (hzy ▸ ((hδ i).2 θ).2.1)
        rw [interior_ellipticDomain hr.ne'] at hzb
        obtain ⟨x, rfl⟩ := exists_clockwise hr (le_antisymm (not_lt.1 hzb) hz)
        refine ⟨Fin.natAdd n 0, x, B.injective_map s ?_⟩
        rw [(hδcore i θ).1, hbR, hcirc, ← hzy]
      · obtain ⟨k, θ', hk⟩ := hcover _ ((hδ i).2 θ).2.1 hyU
        refine ⟨Fin.castAdd 1 k, θ', B.injective_map s ?_⟩
        rw [(hδcore i θ).1, hbL0, (hcore k θ').1, hk]
    · have key : ∀ x y, y ∈ (𝓡∂ 2).boundary u.carrier → B.map s (b' j (x, 0)) = u.toFun y →
          ∃ i θ θ', β i (θ, 0) = b' j (θ', 0) := fun x y hy hxy => by
        obtain ⟨⟨i, θ⟩, ⟨-, hiθ⟩, -⟩ := hδu y hy
        exact ⟨i, θ, x, B.injective_map s ((hδcore i θ).1.trans
          ((congrArg u.toFun hiθ).trans hxy.symm))⟩
      induction j using Fin.addCases with
      | left k => exact key 0 _ ((hγ k).2 0).1 (by rw [hbL0, (hcore k 0).1])
      | right k =>
        rw [Fin.fin_one_eq_zero k] at *
        exact key 0 _ (hWb 0) (by rw [hbR, hcirc])
    · induction j using Fin.addCases with
      | left k =>
        rw [hbL0] at heq
        have hy : δ i θ = γ k θ' := hδinj (by rw [← (hδcore i θ).1, heq, (hcore k θ').1])
        have e := hvelβ i θ
        have e' := u.mfderiv_map_core B (hthin.1 k) (hγ k).1 (fun x => ((hγ k).2 x).1)
          (fun x => by rw [thinBand_apply, mul_zero]; exact (hcore k x).1) θ'
        rw [hy] at e
        set c := BorderedRiemannSurface.boundarySpeed (δ i) univ θ
        set c' := BorderedRiemannSurface.boundarySpeed (γ k) univ θ'
        have hc : 0 < c := ((hδ i).2 θ).2.2
        have hc' : 0 < c' := ((hγ k).2 θ').2.1
        refine ⟨c / c', div_pos hc hc', (B.isLagrangian s).1.injective_mfderiv (β i (θ, 0)) ?_⟩
        let D : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] E :=
          mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s) (β i (θ, 0))
        refine e.trans (Eq.trans ?_ (map_smul D (c / c') _).symm)
        rw [show c • u.partialDeriv (γ k θ') 1 = (c / c') • (c' • u.partialDeriv (γ k θ') 1) by
          rw [smul_smul, div_mul_cancel₀ _ hc'.ne'], ← e', hbL]
        refine congrArg (fun y => (c / c') •
          (show EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] E from
            mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s) y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (thinBand w b k) (θ', 0) (1, 0))) ?_
        rw [thinBand_apply, mul_zero, heq]
      | right k =>
        rw [Fin.fin_one_eq_zero k] at *
        rw [hbR] at heq
        obtain ⟨l, ρ, r', q', hl, -, -, hvel, -⟩ := hDβ i θ θ' heq
        refine ⟨l / (2 * π), by positivity,
          (hch.bijective_mfderiv_lagrangianCoord (hηU (T θ'))).1 ?_⟩
        let DY : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] (Fin 3 → ℝ) :=
          mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 3 → ℝ) (B.lagrangianCoord s Φ) (η (T θ'))
        refine hvel.trans (Eq.trans ?_ (map_smul DY (l / (2 * π)) _).symm)
        refine Eq.trans ?_ (congrArg ((l / (2 * π)) • ·) (hDband θ' (1, 0))).symm
        rw [hG1, smul_smul, div_mul_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0)]
    · induction j using Fin.addCases with
      | left k =>
        rw [hbL0] at heq
        rw [hbL]
        have hy : δ i θ = γ k θ' := hδinj (by rw [← (hδcore i θ).1, heq, (hcore k θ').1])
        obtain ⟨-, r₁, a₁, hr₁, e₁⟩ := hδcore i θ
        obtain ⟨-, r₂, a₂, hr₂, e₂⟩ := hcore k θ'
        let D : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (β i) (θ, 0)
        let D' : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b k) (θ', 0)
        set ξ : EuclideanSpace ℝ (Fin 1) × ℂ := B.vectorField s (β i (θ, 0)) with hξ
        obtain ⟨l, hl⟩ : ∃ l : ℝ, D' (1, 0) = l • D (1, 0) := by
          set c := BorderedRiemannSurface.boundarySpeed (δ i) univ θ
          set c' := BorderedRiemannSurface.boundarySpeed (γ k) univ θ'
          have hc : 0 < c := ((hδ i).2 θ).2.2
          have e := hvelβ i θ
          have e' := u.mfderiv_map_core B (hb.1 k) (hγ k).1 (fun x => ((hγ k).2 x).1)
            (fun x => (hcore k x).1) θ'
          rw [hy] at e
          refine ⟨c' / c, (B.isLagrangian s).1.injective_mfderiv (b k (θ', 0)) ?_⟩
          let D₀ : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] E :=
            mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s) (b k (θ', 0))
          refine e'.trans (Eq.trans ?_ (map_smul D₀ (c' / c) _).symm)
          rw [show c' • u.partialDeriv (γ k θ') 1 = (c' / c) • (c • u.partialDeriv (γ k θ') 1) by
            rw [smul_smul, div_mul_cancel₀ _ hc.ne'], ← e]
          exact congrArg (fun y => (c' / c) • (show EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] E from
            mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s) y) (D (1, 0))) heq
        have hξ' : (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s (b k (θ', 0))) = ξ :=
          congrArg (fun y => (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s y)) heq.symm
        refine segment_ne_smul_of_field (D := D.toLinearMap)
          (hβf.2.2.1 i θ 0 (by simp)) (ξ := ξ) (r := r₁) (r' := w * r₂) (a := a₁)
          (a' := w * (a₂ * l)) hr₁ (mul_pos hw hr₂) e₁ ?_ ht q
        have hs : (show EuclideanSpace ℝ (Fin 1) × ℂ from
            mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (thinBand w b k) (θ', 0) (0, 1)) =
            w • D' (0, 1) := by
          have hd : HasFDerivAt (fun p : ℝ × ℝ => ((p.1, w * p.2) : ℝ × ℝ))
              ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ))
              (θ', 0) := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul w)
          have hc := ((hb.1 k).mdifferentiableAt (by simp) (x := (θ', w * 0))).hasMFDerivAt.comp
            (θ', (0 : ℝ)) hd.hasMFDerivAt
          have he : thinBand w b k = b k ∘ fun p : ℝ × ℝ => (p.1, w * p.2) :=
            funext fun p => thinBand_apply w b k p.1 p.2
          rw [he, hc.mfderiv]
          show (show (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ from
            mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b k) (θ', w * 0)) (0, w * 1) = _
          rw [mul_zero, mul_one, ← map_smul]
          exact congrArg D' (by simp : ((0 : ℝ), w) = w • ((0 : ℝ), (1 : ℝ)))
        refine hs.trans ?_
        rw [show D' (0, 1) = r₂ • ξ + a₂ • (l • D (1, 0)) by rw [← hl, ← hξ']; exact e₂,
          smul_add, smul_smul, smul_smul, smul_smul]
        exact congrArg (fun a : ℝ => (w * r₂) • ξ + a • D (1, 0)) (mul_assoc w a₂ l)
      | right k =>
        rw [Fin.fin_one_eq_zero k] at *
        rw [hbR] at heq
        obtain ⟨l, ρ, r', q', -, hρ, hr', hvel, hfield⟩ := hDβ i θ θ' heq
        intro hq
        let DY : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] (Fin 3 → ℝ) :=
          mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 3 → ℝ) (B.lagrangianCoord s Φ) (η (T θ'))
        have h0 := congrArg DY hq
        rw [map_add, map_smul, map_smul, map_smul, show DY _ = _ from hfield,
          show DY _ = _ from hvel, show DY _ = _ from hDband θ' (0, 1), hG2] at h0
        set a : Fin 3 → ℝ :=
          ![2 * r * Real.cos (2 * π * θ'), -(2 * r * Real.sin (2 * π * θ')), 0]
        have ha : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
          by_contra hc
          simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, not_or, not_not, neg_eq_zero,
            mul_eq_zero, hr.ne', OfNat.ofNat_ne_zero, false_or] at hc
          have := Real.sin_sq_add_cos_sq (2 * π * θ')
          rw [hc.1, hc.2] at this
          norm_num at this
        have hV : ![-(2 * r * Real.sin (2 * π * θ')), -(2 * r * Real.cos (2 * π * θ')), 0] =
            ![a 1, -a 0, 0] := by simp [a]
        rw [hV] at h0
        exact one_ne_zero (eq_zero_of_circle_combination (a := a) (ρ := r' * ρ) (u := t)
          (x := -(q * l)) (y := 1) (q := q') (k := 1 / 3) ha rfl (mul_ne_zero hr'.ne' hρ)
          (by norm_num) (by linear_combination (norm := module) h0))
  have hmk : OrientedLinkClass.mk b hb = OrientedLinkClass.mk (thinBand w b) hthin :=
    Quotient.sound (OrientedFramedLink.isotopic_thinBand hb hw hw1)
  rw [hclass, hmk]
  exact Submodule.subset_span (Or.inr ⟨n, _, φ, hthin, hfam, hball, hdisj, rfl⟩)

end SkeinsOnBranes

end
