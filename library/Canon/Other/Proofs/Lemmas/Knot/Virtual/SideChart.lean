import Canon.Other.Proofs.Lemmas.Knot.Virtual.ShadowSides
import Canon.Other.Proofs.Lemmas.Knot.Virtual.SurfaceFamilies

/-!
# Charts beside a stretch of a projection

At a parameter of a regular projection that is no double point there are positive coordinates in
which the projection is the line `x = 0`, run through with unit speed upwards or downwards, so
that the half `x > 0` is in the region on the chosen side.

## Main definitions

* `Canon.SurfaceLink.IsSideChart`: such coordinates on a square.

## Main results

* `Canon.SurfaceLink.IsGeneric.exists_isSideChart`;
* `Canon.SurfaceLink.IsSideChart.mem_sideRegion`.
-/

noncomputable section

open Set Filter Function Module Metric
open scoped Manifold ContDiff Topology

namespace Canon

open SmoothDisc (cross isPositiveFrame_euclideanOrientation)

/-- Where the images of the standard vectors form a positive frame, two images form one when the
determinant is positive. -/
theorem isPositiveFrame_map_iff
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    {A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h : IsPositiveFrame o (planeFrame (A (1, 0)) (A (0, 1)))) (u w : ℝ × ℝ) :
    IsPositiveFrame o (planeFrame (A u) (A w)) ↔ 0 < u.1 * w.2 - u.2 * w.1 := by
  obtain ⟨c, -, hiff⟩ := exists_isPositiveFrame_planeFrame_iff o
  rw [hiff] at h ⊢
  have hlin : ∀ z : ℝ × ℝ, A z = z.1 • A (1, 0) + z.2 • A (0, 1) := fun z => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [show c * cross (A u) (A w) =
      (u.1 * w.2 - u.2 * w.1) * (c * cross (A (1, 0)) (A (0, 1))) by
    rw [hlin u, hlin w]
    simp [cross]
    ring]
  exact mul_pos_iff_of_pos_right h

namespace SurfaceLink

variable {S : ClosedOrientedManifold 2} (L : SurfaceLink S)

theorem sideSign_mul_self (b : Bool) : sideSign b * sideSign b = 1 := by
  cases b <;> simp [sideSign]

theorem abs_sideSign (b : Bool) : |sideSign b| = 1 := by
  cases b <;> simp [sideSign]

/-- A parameter that shares its point of the surface with another one is a double point. -/
lemma isDoublePoint_of_shadow_eq {p q : Fin L.numComponents × ℝ}
    (h : L.shadow q.1 q.2 = L.shadow p.1 p.2) (hne : ¬ SameParam q p) : L.IsDoublePoint p :=
  ⟨(q.1, Int.fract q.2), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
    fun he => hne ((L.sameParam_fract q).symm.trans he),
    (L.shadow_eq_of_sameParam (L.sameParam_fract q)).trans h⟩

/-- Positive coordinates on the square of radius `r` about the point at the parameter `t`, with
the projection on the line `x = 0` alone, run through downwards for `left` and upwards otherwise,
so that `x > 0` is on the left for `left` and else on the right. -/
structure IsSideChart (i : Fin L.numComponents) (t : ℝ) (left : Bool) (r : ℝ)
    (ψ : ℝ × ℝ → S.carrier) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ ψ (ball 0 r)
  injOn : InjOn ψ (ball 0 r)
  positive : ∀ z ∈ ball (0 : ℝ × ℝ) r, IsPositiveFrame (S.orientation.orient (ψ z))
    (planeFrame (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ z (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ z (0, 1)))
  axis : ∀ y : ℝ, |y| < r → L.shadow i (t + sideSign (!left) * y) = ψ (0, y)
  only : ∀ j u, ∀ z ∈ ball (0 : ℝ × ℝ) r, L.shadow j u = ψ z →
    z.1 = 0 ∧ SameParam (j, u) (i, t + sideSign (!left) * z.2)

variable {L}

/-- At a parameter of a regular projection that is no double point there is a chart beside the
stretch, for either side. -/
theorem IsGeneric.exists_isSideChart (hL : L.IsGeneric) {i : Fin L.numComponents} {t : ℝ}
    (ht : ¬ L.IsDoublePoint (i, t)) (left : Bool) :
    ∃ r ψ, 0 < r ∧ L.IsSideChart i t left r ψ := by
  obtain ⟨m, hm⟩ := exists_isPositiveFrame_second (S.orientation.orient (L.shadow i t))
    (hL.immersed i t)
  obtain ⟨V, d, hV, hV0, hd, hd0, hdm⟩ := exists_curve_velocity (L.shadow i t) m
  obtain ⟨A⟩ := L.nonempty_axisChart (i, t) hV hV0 hd hd0 (by rw [hdm]; exact hm)
  set σ := sideSign (!left) with hσdef
  have hσσ : σ * σ = 1 := sideSign_mul_self _
  let P : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (σ • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (planePoint 1 0) +
      (-σ • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (planePoint 0 1)
  have hP : ∀ z : ℝ × ℝ, P z = planePoint (σ * z.2) (-σ * z.1) := fun z =>
    plane_ext (by simp [P, planePoint]) (by simp [P, planePoint])
  have hσ0 : σ ≠ 0 := fun h => one_ne_zero (hσσ.symm.trans (by rw [h, mul_zero]))
  have hPinj : Injective P := fun z w h => by
    rw [hP, hP] at h
    exact Prod.ext
      (mul_left_cancel₀ (neg_ne_zero.2 hσ0)
        (congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h))
      (mul_left_cancel₀ hσ0 (congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h))
  have hnear := eventually_exists_near (g := L.shadow) (A := univ) (S := {(i, t)})
    (fun j => (L.contMDiff_shadow j).continuous) (fun j u => by simpa using L.shadow_add_int j u 1)
    isClosed_univ (fun _ _ _ => mem_univ _) (y₀ := A.toFun 0)
    (fun p _ hp => ⟨(i, t), rfl, by_contra fun h => ht (L.isDoublePoint_of_shadow_eq (p := (i, t))
      (q := p) (hp.trans A.toFun_zero) fun h' => h h'.symm)⟩) A.radius_pos
  have hev : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), P z ∈ ball 0 A.radius ∧
      ∀ p ∈ (univ : Set (Fin L.numComponents × ℝ)), L.shadow p.1 p.2 = A.toFun (P z) →
        ∃ τ ∈ ({(i, t)} : Set (Fin L.numComponents × ℝ)),
          τ.1 = p.1 ∧ ∃ k : ℤ, |p.2 + k - τ.2| < A.radius := by
    have hPt : Tendsto P (𝓝 0) (𝓝 0) := by simpa using P.continuous.tendsto 0
    exact (hPt.eventually (ball_mem_nhds 0 A.radius_pos)).and (hPt.eventually
      (((A.isLocalDiffeomorphAt 0 (mem_ball_self A.radius_pos)).contMDiffAt.continuousAt.tendsto
        ).eventually hnear))
  obtain ⟨r₁, hr₁, hgood⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨min r₁ A.radius, A.toFun ∘ P, lt_min hr₁ A.radius_pos, ?_⟩
  have hsub : ∀ z ∈ ball (0 : ℝ × ℝ) (min r₁ A.radius), z ∈ ball (0 : ℝ × ℝ) r₁ :=
    fun z hz => ball_subset_ball (min_le_left _ _) hz
  have hd' : ∀ z ∈ ball (0 : ℝ × ℝ) (min r₁ A.radius),
      MDifferentiableAt (𝓡 2) (𝓡 2) A.toFun (P z) := fun z hz =>
    (A.isLocalDiffeomorphAt _ (hgood z (hsub z hz)).1).mdifferentiableAt (by simp)
  refine ⟨fun z hz => (((A.isLocalDiffeomorphAt _ (hgood z (hsub z hz)).1).contMDiffAt).comp z
      (P.contDiff (n := ∞)).contMDiff.contMDiffAt).contMDiffWithinAt,
    fun z hz w hw h => hPinj (A.injOn (hgood z (hsub z hz)).1 (hgood w (hsub w hw)).1 h),
    fun z hz => ?_, fun y hy => ?_, fun j u z hz he => ?_⟩
  · have hder : ∀ w, (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (A.toFun ∘ P) z w :
        EuclideanSpace ℝ (Fin 2)) = differential (𝓡 2) (𝓡 2) A.toFun (P z) (P w) := fun w => by
      rw [mfderiv_comp z (hd' z hz)
        ((P.contDiff (n := ∞)).contMDiff.contMDiffAt.mdifferentiableAt (by simp))]
      show mfderiv (𝓡 2) (𝓡 2) A.toFun (P z) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) P z w) = _
      rw [mfderiv_eq_fderiv, P.fderiv]
      rfl
    exact (congrArg₂ (fun a b => IsPositiveFrame (S.orientation.orient (A.toFun (P z)))
      (planeFrame a b)) (hder (1, 0)) (hder (0, 1))).mpr
      ((A.isPositiveFrame_iff (hgood z (hsub z hz)).1 _ _).2
        (by simp [hP, cross, planePoint, hσσ]))
  · have hy' : |σ * y| < A.radius := by
      rw [abs_mul, abs_sideSign, one_mul]
      exact hy.trans_le (min_le_right _ _)
    rw [comp_apply, hP, ← A.horizontal _ hy']
    simp
  · obtain ⟨-, rfl, hj, k, hk⟩ := (hgood z (hsub z hz)).2 (j, u) (mem_univ _) he
    dsimp only at hj hk
    subst hj
    have hA : A.toFun (planePoint (u + k - t) 0) = A.toFun (P z) := by
      rw [A.horizontal _ hk, add_sub_cancel, L.shadow_add_int]
      exact he
    have hPz := A.injOn (by simpa [(norm_planePoint_axis (u + k - t)).1] using hk)
      (hgood z (hsub z hz)).1 hA
    rw [hP] at hPz
    have h₁ : u + k - t = σ * z.2 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hPz
    have h₂ : 0 = -σ * z.1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hPz
    exact ⟨(mul_eq_zero.1 h₂.symm).resolve_left (neg_ne_zero.2 hσ0), rfl, k,
      by show t + σ * z.2 = u + k; linarith⟩

/-- The half `x > 0` of a side chart is in the region on its side. -/
theorem IsSideChart.mem_sideRegion {i : Fin L.numComponents} {t : ℝ} {left : Bool} {r : ℝ}
    {ψ : ℝ × ℝ → S.carrier} (hψ : L.IsSideChart i t left r ψ) {z : ℝ × ℝ}
    (hz : z ∈ ball (0 : ℝ × ℝ) r) (hz₁ : 0 < z.1) : ψ z ∈ L.sideRegion i t left := by
  have hr : 0 < r := pos_of_mem_ball hz
  set C : Set (ℝ × ℝ) := ball 0 r ∩ {w | 0 < w.1}
  have hmiss : MapsTo ψ C L.shadowImageᶜ := fun w hw hs => by
    obtain ⟨j, u, hju⟩ := mem_iUnion.1 hs
    exact hw.2.ne' (hψ.only j u w hw.1 hju).1
  have hC : Convex ℝ C :=
    (convex_ball 0 r).inter (convex_halfSpace_gt (ContinuousLinearMap.fst ℝ ℝ ℝ).isLinear 0)
  have hsub : ψ '' C ⊆ connectedComponentIn L.shadowImageᶜ (ψ z) :=
    (hC.isPreconnected.image _ (hψ.contMDiffOn.continuousOn.mono inter_subset_left)
      ).subset_connectedComponentIn ⟨z, ⟨hz, hz₁⟩, rfl⟩ hmiss.image_subset
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ 0 :=
    (hψ.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).mdifferentiableAt
      (by simp)
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ 0
  have hvel : ∀ {γ : ℝ → S.carrier} {l : ℝ → ℝ × ℝ} {e : ℝ × ℝ} {a : ℝ},
      HasDerivAt l e a → l a = 0 → ψ ∘ l =ᶠ[𝓝 a] γ →
      (curveVelocity (𝓡 2) γ a : EuclideanSpace ℝ (Fin 2)) = D e := by
    intro γ l e a hl hl0 he
    rw [← curveVelocity_congr_of_eventuallyEq he, curveVelocity,
      mfderiv_comp a (hl0 ▸ hd) hl.differentiableAt.mdifferentiableAt, hl0]
    show D (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) l a (1 : ℝ)) = D e
    rw [mfderiv_eq_fderiv]
    exact congrArg D ((fderiv_apply_one_eq_deriv (𝕜 := ℝ)).trans hl.deriv)
  have hl₁ : HasDerivAt (fun h : ℝ => (h, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)
  have hv : L.shadowVelocity i t = D (0, sideSign (!left)) := by
    refine hvel (γ := L.shadow i) (l := fun u : ℝ => (0, sideSign (!left) * (u - t))) (a := t)
      ((hasDerivAt_const t 0).prodMk ?_) (by simp) ?_
    · simpa using ((hasDerivAt_id t).sub_const t).const_mul (sideSign (!left))
    · filter_upwards [ball_mem_nhds t hr] with u hu
      have h := hψ.axis (sideSign (!left) * (u - t)) (by
        rw [abs_mul, abs_sideSign, one_mul]
        simpa [Real.dist_eq] using hu)
      rw [← mul_assoc, sideSign_mul_self, one_mul, add_sub_cancel] at h
      exact h.symm
  refine ⟨hmiss ⟨hz, hz₁⟩, fun h => ψ (h, 0),
    ⟨MDifferentiableAt.comp (f := fun h : ℝ => ((h, 0) : ℝ × ℝ)) (0 : ℝ) hd
      hl₁.differentiableAt.mdifferentiableAt,
      by simpa using (hψ.axis 0 (by simpa using hr)).symm, ?_⟩, ?_⟩
  · have hpos := hψ.positive 0 (mem_ball_self hr)
    rw [hv, hvel (γ := fun h : ℝ => ψ (h, 0)) hl₁ rfl EventuallyEq.rfl]
    have h0 : L.shadow i t = ψ 0 := by simpa [Prod.zero_eq_mk] using hψ.axis 0 (by simpa using hr)
    rw [h0]
    cases left
    · rw [if_neg (by simp), isPositiveFrame_map_iff hpos]
      simp [sideSign]
    · rw [if_pos rfl, isPositiveFrame_map_iff hpos]
      simp [sideSign]
  · filter_upwards [Ioo_mem_nhdsGT hr] with h hh
    refine hsub ⟨(h, 0), ⟨?_, hh.1⟩, rfl⟩
    simpa [Prod.norm_def, abs_of_pos hh.1, hr] using hh.2

end SurfaceLink

end Canon
