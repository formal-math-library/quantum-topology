import Canon.Lemmas.Links3.Proofs.Virtual.FingerMove
import Canon.Lemmas.Links3.Virtual.PlaneStrip
import Canon.Lemmas.Links3.Virtual.SecondMove

/-!
# Every second Reidemeister move is a finger move

The finger move is an official second Reidemeister move (`addsBigon_official`).  Conversely, two
disjoint arcs of a diagram in a disc are joined by a strip in the disc.  A finger along this strip
gives the diagram of every second move between the two arcs, up to a homeomorphism of the surface
that fixes the points outside of the disc.

## Main results

* `Published3.Links.FingerMoves.exists_fingerStrip`: two disjoint arcs in a disc are joined by a
  strip.
* `Published3.Links.FingerMoves.isSecondMove_link`: a finger along a strip in a disc is a second
  move in this disc.
* `Published3.Links.FingerMoves.exists_fingerStrip_of_addsBigon`: every second move is a finger
  move.
-/

noncomputable section

open Set Filter Metric Module Function
open Canon (fingerBox SameParam IsPositiveFrame planeFrame)
open Canon.SurfaceLink.FingerStrip
open Diagram.PlaneDiagram (OnArc InArc)
open scoped Manifold ContDiff Topology

namespace Published3.Links.FingerMoves

section Disc

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A smooth disc in an oriented surface has a parametrisation that preserves the orientation when
the open unit disc is stretched to the plane. -/
theorem exists_stretched_disc (hE : finrank ℝ E = 2) {D : Set M}
    (hD : Virtual.IsSmoothDisc I D) (o : Manifold.Orientation I M) :
    ∃ d : EuclideanSpace ℝ (Fin 2) → M, IsLocalDiffeomorph (𝓡 2) I ∞ d ∧ Injective d ∧
      d '' closedBall 0 1 = D ∧
      IsLocalDiffeomorph (𝓡 2) I ∞ (fun z => d (OpenPartialHomeomorph.univUnitBall z)) ∧
      (Manifold.Orientation.euclidean 2).Preserves o
        fun z => d (OpenPartialHomeomorph.univUnitBall z) := by
  obtain ⟨d, hd, hi, -, hdD⟩ := FurtherNotions.StableSurfaceLink.exists_disc_preserves hE hD o
  let U : PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞ :=
    { toPartialEquiv := OpenPartialHomeomorph.univUnitBall.toPartialEquiv
      open_source := isOpen_univ
      open_target := isOpen_ball
      contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
      contMDiffOn_invFun := OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn }
  have hU : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ U := fun z => ⟨U, mem_univ z, fun _ _ => rfl⟩
  have hdU : IsLocalDiffeomorph (𝓡 2) I ∞ (d ∘ U) := fun z => (hU z).comp _ _ (hd _)
  obtain ⟨o', ho', -⟩ := Manifold.Orientation.existsUnique_preserves o
    (hdU.contMDiff.of_le (by simp)) fun z =>
      ((hdU z).mfderivToContinuousLinearEquiv (by simp)).bijective
  rcases Manifold.Orientation.eq_or_eq_neg o' (Manifold.Orientation.euclidean 2) with rfl | rfl
  · exact ⟨d, hd, hi, hdD, hdU, ho'⟩
  · -- precompose with a reflection
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
    let r := (Submodule.span ℝ {v})ᗮ.reflection
    have hr : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ r :=
      r.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
    have hrU : (fun z => (d ∘ r) (OpenPartialHomeomorph.univUnitBall z)) = (d ∘ U) ∘ r := by
      funext z
      refine congrArg d ?_
      change r ((√(1 + ‖z‖ ^ 2))⁻¹ • z) = (√(1 + ‖r z‖ ^ 2))⁻¹ • r z
      rw [r.norm_map, map_smul]
    refine ⟨d ∘ r, fun z => (hr z).comp _ _ (hd _), hi.comp r.injective, ?_, ?_, ?_⟩
    · rw [image_comp, r.image_closedBall, map_zero, hdD]
    · rw [hrU]
      exact fun z => (hr z).comp _ _ (hdU _)
    · rw [hrU]
      exact fun z => (ho' _).comp (Manifold.Orientation.euclidean_reverses_reflection v hv z)
        (hdU.contMDiff.mdifferentiable (by simp) _) (hr.contMDiff.mdifferentiable (by simp) _)

/-- Two disjoint compact subsets of a smooth disc that meet its inside: the inside has an oriented
chart onto the plane in which the two sets have a pair of closest points. -/
theorem exists_chart_closest [T2Space M] (hE : finrank ℝ E = 2) {D : Set M}
    (hD : Virtual.IsSmoothDisc I D) (o : Manifold.Orientation I M) {A B : Set M} (hA : IsCompact A)
    (hB : IsCompact B)
    (hAB : Disjoint A B) (hAD : A ⊆ D) (hBD : B ⊆ D) (hA0 : (A ∩ interior D).Nonempty)
    (hB0 : (B ∩ interior D).Nonempty) :
    ∃ (e : EuclideanSpace ℝ (Fin 2) → M) (Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) I ℂ M ∞),
      IsLocalDiffeomorph (𝓡 2) I ∞ e ∧ (Manifold.Orientation.euclidean 2).Preserves o e ∧
      (∀ z, Φ z = e (Complex.orthonormalBasisOneI.repr z)) ∧ Φ.source = univ ∧
      Φ.target = interior D ∧ ∃ x y, Φ x ∈ A ∧ Φ y ∈ B ∧
        ∀ x' y', Φ x' ∈ A → Φ y' ∈ B → ‖y - x‖ ≤ ‖y' - x'‖ := by
  obtain ⟨d, hd, hi, rfl, hdU, ho⟩ := exists_stretched_disc hE hD o
  obtain ⟨Φ₀, h₀, h₀d, h₀D⟩ := exists_complex_chart hd hi
  obtain ⟨Φ, h₁, h₁d, -⟩ := exists_complex_chart hdU
    (hi.comp (injOn_univ.1 OpenPartialHomeomorph.univUnitBall.injOn))
  have hj (z : ℂ) : Φ z = Φ₀ (OpenPartialHomeomorph.univUnitBall z) := by
    rw [h₁d, h₀d]
    refine congrArg d ?_
    change (√(1 + ‖Complex.orthonormalBasisOneI.repr z‖ ^ 2))⁻¹ •
        Complex.orthonormalBasisOneI.repr z =
      Complex.orthonormalBasisOneI.repr ((√(1 + ‖z‖ ^ 2))⁻¹ • z)
    rw [LinearIsometryEquiv.norm_map, map_smul]
  have hΦ₀ : Continuous Φ₀ := continuousOn_univ.1 (h₀ ▸ Φ₀.contMDiffOn_toFun.continuousOn)
  have hinj : Injective Φ₀ := injOn_univ.1 (h₀ ▸ Φ₀.injOn)
  have hint : interior (d '' closedBall 0 1) = Φ₀ '' ball 0 1 := by
    have := interior_image_chart Φ₀.toOpenPartialHomeomorph h₀ (closedBall 0 1)
    rw [interior_closedBall _ one_ne_zero] at this
    rw [← h₀D]
    exact this
  have htgt : Φ.target = interior (d '' closedBall 0 1) := by
    have : (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) '' univ = ball 0 1 :=
      OpenPartialHomeomorph.univUnitBall.image_source_eq_target
    rw [← Φ.image_source_eq_target, h₁, hint, ← this, image_image]
    exact image_congr fun z _ => hj z
  have comp {K : Set M} (hK : IsCompact K) (hKD : K ⊆ d '' closedBall 0 1) :
      IsCompact (Φ₀ ⁻¹' K) := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (hK.isClosed.preimage hΦ₀)
      fun z hz => ?_
    obtain ⟨w, hw, e⟩ := h₀D.symm.subset (hKD hz)
    exact hinj e ▸ hw
  have near {K : Set M} (hK : (K ∩ interior (d '' closedBall 0 1)).Nonempty) :
      ∃ z : ℂ, OpenPartialHomeomorph.univUnitBall z ∈ Φ₀ ⁻¹' K := by
    obtain ⟨x, hx, hx'⟩ := hK
    rw [← htgt, ← Φ.image_source_eq_target] at hx'
    obtain ⟨z, -, rfl⟩ := hx'
    exact ⟨z, by rwa [mem_preimage, ← hj]⟩
  obtain ⟨x₁, hx₁⟩ := near hA0
  obtain ⟨y₁, hy₁⟩ := near hB0
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_closest_points (comp hA hAD) (comp hB hBD)
    (hAB.preimage Φ₀) hx₁ hy₁
  refine ⟨_, Φ, hdU, ho, h₁d, h₁, htgt, x, y, hj x ▸ hx, hj y ▸ hy, fun x' y' hx' hy' =>
    hxy x' y' ?_ ?_⟩
  · rwa [mem_preimage, ← hj]
  · rwa [mem_preimage, ← hj]

end Disc

section Strip

variable {S : Canon.ClosedOrientedManifold 2}

/-- Whether two vectors form a positive frame of the plane is decided by their cross product. -/
theorem isPositiveFrame_euclidean_iff (v w : EuclideanSpace ℝ (Fin 2)) :
    IsPositiveFrame (Canon.euclideanOrientation 2) (planeFrame v w) ↔
      0 < v 0 * w 1 - v 1 * w 0 := by
  obtain ⟨c, hc, hiff⟩ := Canon.exists_isPositiveFrame_planeFrame_iff (Canon.euclideanOrientation 2)
  set b := ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
  have h1 : planeFrame (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) = b := by
    funext k
    obtain ⟨j, rfl⟩ : ∃ j, Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm j = k :=
      ⟨Fin.cast finrank_euclideanSpace_fin k, rfl⟩
    fin_cases j <;> simp [planeFrame, b]
  have h2 := (hiff _ _).1 (h1 ▸ Canon.isPositiveFrame_orientation_self b)
  have h3 : 0 < c := by simpa [Canon.SmoothDisc.cross] using h2
  rw [hiff, mul_pos_iff_of_pos_left h3, Canon.SmoothDisc.cross]

/-- The frames that an orientation preserving map of the plane carries to positive frames. -/
theorem isPositiveFrame_of_preserves {e : EuclideanSpace ℝ (Fin 2) → S.carrier}
    (he : (Manifold.Orientation.euclidean 2).Preserves
      (Manifold.Orientation.ofOther S.orientation) e)
    (z v w : EuclideanSpace ℝ (Fin 2)) : IsPositiveFrame (S.orientation.orient (e z))
      (planeFrame (mfderiv (𝓡 2) (𝓡 2) e z v) (mfderiv (𝓡 2) (𝓡 2) e z w)) ↔
        0 < v 0 * w 1 - v 1 * w 0 := by
  obtain ⟨h, hiff⟩ := (Manifold.Orientation.preservesAt_iff_other _ _ e z).1 (he z)
  have h1 : (Manifold.Orientation.euclidean 2).toFun z = Canon.euclideanOrientation 2 :=
    congrArg (fun o => Canon.ManifoldOrientation.orient o z)
      (Manifold.Orientation.toOther_euclidean 2)
  rw [← isPositiveFrame_euclidean_iff, ← h1]
  refine Iff.trans (iff_of_eq ?_) (hiff _).symm
  refine congrArg (IsPositiveFrame (S.orientation.orient (e z))) (funext fun k => ?_)
  obtain ⟨j, rfl⟩ : ∃ j, Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm j = k :=
    ⟨Fin.cast finrank_euclideanSpace_fin k, rfl⟩
  fin_cases j <;> rfl

/-- **A strip between two disjoint arcs in a disc.**  It meets the arcs in two of its lines only. -/
theorem exists_strip {D : Set S.carrier} (hD : Virtual.IsSmoothDisc (𝓡 2) D) {γ δ : ℝ → S.carrier}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) (hδ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ δ)
    (hγ' : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ) ≠ 0)
    (hδ' : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) δ t (1 : ℝ) ≠ 0) {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hγi : InjOn γ (Icc a b)) (hδi : InjOn δ (Icc c d)) (hγD : γ '' Icc a b ⊆ D)
    (hδD : δ '' Icc c d ⊆ D) (hγI : ∀ t ∈ Icc a b, γ t ∈ interior D ↔ t ∈ Ioo a b)
    (hδI : ∀ t ∈ Icc c d, δ t ∈ interior D ↔ t ∈ Ioo c d)
    (hdisj : Disjoint (γ '' Icc a b) (δ '' Icc c d)) :
    ∃ (f : ℝ × ℝ → S.carrier) (u v σ τ r : ℝ), 0 < r ∧ σ ≠ 0 ∧ τ ≠ 0 ∧
      InjOn f (Ioo (-r) (1 + r) ×ˢ Ioo (-r) r) ∧
      (∀ y ∈ Ioo (-r) r, (u + σ * y ∈ Ioo a b ∧ v + τ * y ∈ Ioo c d) ∧
        f (0, y) = γ (u + σ * y) ∧ f (1, y) = δ (v + τ * y)) ∧
      ∀ z ∈ Ioo (-r) (1 + r) ×ˢ Ioo (-r) r, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f z ∧
        f z ∈ interior D ∧ IsPositiveFrame (S.orientation.orient (f z))
          (planeFrame (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f z (1, 0))
            (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f z (0, 1))) ∧
        (∀ t ∈ Icc a b, γ t = f z → z.1 = 0 ∧ t = u + σ * z.2) ∧
        ∀ t ∈ Icc c d, δ t = f z → z.1 = 1 ∧ t = v + τ * z.2 := by
  obtain ⟨m, hm⟩ := exists_between hab
  obtain ⟨n, hn⟩ := exists_between hcd
  obtain ⟨e, Φ, he, ho, hΦe, hΦ, hΦD, x, y, ⟨u, hu, eu⟩, ⟨v, hv, ev⟩, hmin⟩ := exists_chart_closest
    finrank_euclideanSpace_fin hD (Manifold.Orientation.ofOther S.orientation)
    (isCompact_Icc.image hγ.continuous) (isCompact_Icc.image hδ.continuous) hdisj hγD hδD
    ⟨γ m, mem_image_of_mem γ (Ioo_subset_Icc_self hm), (hγI m (Ioo_subset_Icc_self hm)).2 hm⟩
    ⟨δ n, mem_image_of_mem δ (Ioo_subset_Icc_self hn), (hδI n (Ioo_subset_Icc_self hn)).2 hn⟩
  have hinv (z : ℂ) : Φ.symm (Φ z) = z := Φ.left_inv (hΦ ▸ mem_univ z)
  have hmem (z : ℂ) : Φ z ∈ interior D := hΦD ▸ Φ.map_source (hΦ ▸ mem_univ z)
  have hright {p : S.carrier} (hp : p ∈ interior D) : Φ (Φ.symm p) = p := Φ.right_inv (hΦD ▸ hp)
  have hu' : u ∈ Ioo a b := (hγI u hu).1 (eu ▸ hmem x)
  have hv' : v ∈ Ioo c d := (hδI v hv).1 (ev ▸ hmem y)
  -- the curves in the chart
  set α : ℝ → ℂ := fun t => Φ.symm (γ t) with hα
  set β : ℝ → ℂ := fun t => Φ.symm (δ t) with hβ
  have hαu : α u = x := by rw [hα]; simp only [eu, hinv]
  have hβv : β v = y := by rw [hβ]; simp only [ev, hinv]
  have hΦα : ∀ t ∈ Ioo a b, Φ (α t) = γ t := fun t ht =>
    hright ((hγI t (Ioo_subset_Icc_self ht)).2 ht)
  have hΦβ : ∀ t ∈ Ioo c d, Φ (β t) = δ t := fun t ht =>
    hright ((hδI t (Ioo_subset_Icc_self ht)).2 ht)
  have smooth {η : ℝ → S.carrier} (hη : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ η) {t : ℝ}
      (ht : η t ∈ interior D) : ContDiffAt ℝ ∞ (fun t => Φ.symm (η t)) t :=
    ((Φ.contMDiffOn_invFun.contMDiffAt
      (Φ.open_target.mem_nhds (hΦD ▸ ht))).comp t (hη t)).contDiffAt
  have sα : ∀ᶠ t in 𝓝 u, ContDiffAt ℝ ∞ α t := by
    filter_upwards [Ioo_mem_nhds hu'.1 hu'.2] with t ht
    exact smooth hγ ((hγI t (Ioo_subset_Icc_self ht)).2 ht)
  have sβ : ∀ᶠ t in 𝓝 v, ContDiffAt ℝ ∞ β t := by
    filter_upwards [Ioo_mem_nhds hv'.1 hv'.2] with t ht
    exact smooth hδ ((hδI t (Ioo_subset_Icc_self ht)).2 ht)
  have vel {η : ℝ → S.carrier} (hη : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ η) {t : ℝ} (ht : η t ∈ interior D)
      (h0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) η t (1 : ℝ) ≠ 0) : deriv (fun t => Φ.symm (η t)) t ≠ 0 := by
    obtain ⟨A, hA, hA'⟩ := exists_hasStrictDerivAt_chart Φ (hΦD ▸ ht)
    rw [(hA' η t hη rfl).hasDerivAt.deriv]
    exact fun h => h0 (hA (h.trans (map_zero A).symm))
  have hxy : y - x ≠ 0 := fun h =>
    disjoint_left.1 hdisj ⟨u, hu, eu⟩ ⟨v, hv, by rw [ev, sub_eq_zero.1 h]⟩
  obtain ⟨σ, hσ, hσα⟩ := exists_smul_eq_I_mul (α := α) (u := u) (y := y) (w := y - x)
    (sα.self_of_nhds.differentiableAt (by simp)).hasDerivAt (vel hγ (eu ▸ hmem x) (hγ' u))
    (Or.inl (by rw [hαu, add_sub_cancel])) (by
      filter_upwards [Ioo_mem_nhds hu'.1 hu'.2] with t ht
      rw [hαu]
      exact hmin _ _ (hΦα t ht ▸ mem_image_of_mem γ (Ioo_subset_Icc_self ht)) ⟨v, hv, ev⟩) hxy
  obtain ⟨τ, hτ, hτβ⟩ := exists_smul_eq_I_mul (α := β) (u := v) (y := x) (w := y - x)
    (sβ.self_of_nhds.differentiableAt (by simp)).hasDerivAt (vel hδ (ev ▸ hmem y) (hδ' v))
    (Or.inr (by rw [hβv, sub_sub_cancel])) (by
      filter_upwards [Ioo_mem_nhds hv'.1 hv'.2] with t ht
      rw [hβv, norm_sub_rev, norm_sub_rev x]
      exact hmin _ _ ⟨u, hu, eu⟩ (hΦβ t ht ▸ mem_image_of_mem δ (Ioo_subset_Icc_self ht))) hxy
  obtain ⟨W, hW, hWi, hWs⟩ := exists_injOn_segmentStrip sα sβ (by rw [hαu, hβv, add_sub_cancel]) hxy
    hσα hτβ
  -- the strip on the surface
  have hΦi : Injective Φ := fun z w h => by rw [← hinv z, h, hinv]
  have hΦc : Continuous Φ := continuousOn_univ.1 (hΦ ▸ Φ.contMDiffOn_toFun.continuousOn)
  set f : ℝ × ℝ → S.carrier := fun z => Φ (segmentStrip α β u v σ τ z) with hf
  have hfi : InjOn f W := fun z hz w hw h => hWi hz hw (hΦi h)
  have hfc : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}, ContinuousAt f z := fun z hz =>
    hΦc.continuousAt.comp (hWs z (subset_of_mem_nhdsSet hW hz)).1.continuousAt
  have hline (s : ℝ) : f (s, 0) = Φ (x + s • (y - x)) := by simp [hf, segmentStrip, hαu, hβv]
  have f0 (s : ℝ) (hs : u + σ * s ∈ Ioo a b) : f (0, s) = γ (u + σ * s) := by
    rw [← hΦα _ hs]
    simp [hf, segmentStrip]
  have f1 (s : ℝ) (hs : v + τ * s ∈ Ioo c d) : f (1, s) = δ (v + τ * s) := by
    rw [← hΦβ _ hs]
    simp [hf, segmentStrip]
  have t0 : ∀ᶠ s in 𝓝 (0 : ℝ), u + σ * s ∈ Ioo a b ∧ v + τ * s ∈ Ioo c d := by
    have h1 : Tendsto (fun s : ℝ => u + σ * s) (𝓝 0) (𝓝 u) := by
      have : Continuous fun s : ℝ => u + σ * s := by fun_prop
      simpa using this.tendsto 0
    have h2 : Tendsto (fun s : ℝ => v + τ * s) (𝓝 0) (𝓝 v) := by
      have : Continuous fun s : ℝ => v + τ * s := by fun_prop
      simpa using this.tendsto 0
    exact (h1.eventually_mem (Ioo_mem_nhds hu'.1 hu'.2)).and
      (h2.eventually_mem (Ioo_mem_nhds hv'.1 hv'.2))
  have hA := eventually_eq_of_curve hW hfi hfc (x₀ := 0) (σ := σ) (u := u)
    (hγ.continuous.continuousOn (s := Icc a b)) ⟨left_mem_Icc.2 zero_le_one, rfl⟩ hσ
    (t0.mono fun s hs => f0 s hs.1) (by
      rintro t ht ⟨⟨s, _⟩, ⟨hs, rfl⟩, e⟩
      rw [hline] at e
      have h1 := hmin (x + s • (y - x)) y (e ▸ mem_image_of_mem γ ht) ⟨v, hv, ev⟩
      have h2 : y - (x + s • (y - x)) = (1 - s) • (y - x) := by module
      rw [h2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs.2)] at h1
      have h3 := norm_pos_iff.2 hxy
      obtain rfl : s = 0 := le_antisymm (by nlinarith) hs.1
      rw [zero_smul, add_zero, ← eu] at e
      exact (hγi hu ht e).symm)
  have hB := eventually_eq_of_curve hW hfi hfc (x₀ := 1) (σ := τ) (u := v)
    (hδ.continuous.continuousOn (s := Icc c d)) ⟨right_mem_Icc.2 zero_le_one, rfl⟩ hτ
    (t0.mono fun s hs => f1 s hs.2) (by
      rintro t ht ⟨⟨s, _⟩, ⟨hs, rfl⟩, e⟩
      rw [hline] at e
      have h1 := hmin x (x + s • (y - x)) ⟨u, hu, eu⟩ (e ▸ mem_image_of_mem δ ht)
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at h1
      have h3 := norm_pos_iff.2 hxy
      obtain rfl : s = 1 := le_antisymm hs.2 (by nlinarith)
      rw [one_smul, add_sub_cancel, ← ev] at e
      exact (hδi hv ht e).symm)
  -- a box around the segment
  have hI : ∀ᶠ z : ℝ × ℝ in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}), u + σ * z.2 ∈ Ioo a b ∧
      v + τ * z.2 ∈ Ioo c d := by
    rw [eventually_nhdsSet_iff_forall]
    rintro ⟨s, _⟩ ⟨-, rfl⟩
    exact (continuous_snd.tendsto (s, (0 : ℝ))).eventually t0
  obtain ⟨O, hO, hKO, hOs⟩ := mem_nhdsSet_iff_exists.1 (((hA.and hB).and hI).and hW)
  obtain ⟨r, hr, hrO⟩ :=
    (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open hO hKO
  have hbox : Ioo (-r) (1 + r) ×ˢ Ioo (-r) r ⊆ O := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    refine hrO (mem_thickening_iff.2 ⟨(max 0 (min s 1), 0), ⟨⟨le_max_left _ _, ?_⟩, rfl⟩, ?_⟩)
    · exact max_le zero_le_one (min_le_right _ _)
    · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_lt, abs_lt]
      refine ⟨⟨?_, ?_⟩, ht⟩ <;> rw [max_def, min_def] <;> split_ifs <;> linarith [hs.1, hs.2]
  refine ⟨f, u, v, σ, τ, r, hr, hσ, hτ, hfi.mono fun z hz => (hOs (hbox hz)).2, fun s hs => ?_,
    fun z hz => ?_⟩
  · have h1 := (hOs (hbox (show ((0 : ℝ), s) ∈ _ from ⟨⟨by linarith, by linarith⟩, hs⟩))).1.2
    exact ⟨h1, f0 s h1.1, f1 s h1.2⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hOs (hbox hz)
    obtain ⟨h5, h6⟩ := hWs z h4
    refine ⟨?_, hmem _, ?_, h1, h2⟩
    · exact (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds (hΦ ▸ mem_univ _))).comp z
        h5.contMDiffAt
    · let R := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
      have h7 : HasFDerivAt (fun z => R (segmentStrip α β u v σ τ z))
          ((R : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp (fderiv ℝ (segmentStrip α β u v σ τ) z)) z :=
        R.hasFDerivAt.comp z (h5.differentiableAt (by simp)).hasFDerivAt
      have h8 : f = e ∘ fun z => R (segmentStrip α β u v σ τ z) := funext fun z => hΦe _
      have h9 := mfderiv_comp z ((he (R (segmentStrip α β u v σ τ z))).mdifferentiableAt (by simp))
        h7.differentiableAt.mdifferentiableAt
      rw [mfderiv_eq_fderiv, h7.fderiv, ← h8] at h9
      have h10 := (isPositiveFrame_of_preserves ho (R (segmentStrip α β u v σ τ z))
        (R (fderiv ℝ (segmentStrip α β u v σ τ) z (1, 0)))
        (R (fderiv ℝ (segmentStrip α β u v σ τ) z (0, 1)))).2 (by simpa [R] using h6)
      rw [h9, congrFun h8 z]
      exact h10

variable {L : Canon.SurfaceLink S} (h : ∀ x, ∃ i t, L.shadow i t ∈ connectedComponent x)

/-- Two disjoint arcs of a diagram in a disc are joined by a strip for a finger move in the disc. -/
theorem exists_fingerStrip {D : Set S.carrier} (hD : Virtual.IsSmoothDisc (𝓡 2) D)
    {i j : Fin L.numComponents} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hP : SurfaceLink.MeetsInTwoArcs (Links.SurfaceLink.official L h) D i j a b c d)
    (h0 : SurfaceLink.arcCrossings (Links.SurfaceLink.official L h) i j a b c d = ∅)
    (hv : ∀ k t, (Links.SurfaceLink.official L h).tangent k t ≠ 0) :
    ∃ F : L.FingerStrip, F.compA = i ∧ F.compB = j ∧ (∀ z ∈ fingerBox, F.toFun z ∈ interior D) ∧
      ∀ y : ℝ, |y| < 1 → 2 * Real.pi * (F.paramA + F.rateA * y) ∈ Ioo a b ∧
        2 * Real.pi * (F.paramB + F.rateB * y) ∈ Ioo c d := by
  have hsm (k : Fin L.numComponents) :
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t => L.shadow k ((2 * Real.pi)⁻¹ * t) :=
    contMDiff_fst.comp ((L.isFamily.smooth k).comp (contDiff_const.mul contDiff_id).contMDiff)
  have hP' := meetsInTwoArcs_symm hP
  have h0' : SurfaceLink.arcCrossings (Links.SurfaceLink.official L h) j i c d a b = ∅ :=
    (inter_comm _ _).trans h0
  have inside {k l : Fin L.numComponents} {x y x' y' : ℝ}
      (hP : SurfaceLink.MeetsInTwoArcs (Links.SurfaceLink.official L h) D k l x y x' y')
      (h0 : SurfaceLink.arcCrossings (Links.SurfaceLink.official L h) k l x y x' y' = ∅) (t : ℝ)
      (ht : t ∈ Icc x y) : L.shadow k ((2 * Real.pi)⁻¹ * t) ∈ interior D ↔ t ∈ Ioo x y := by
    refine ⟨fun h1 => ?_, fun h1 => (hP.2.1 k t).2 (Or.inl ⟨rfl, 0, by simpa using h1⟩)⟩
    by_contra h2
    exact end_notMem_interior hP h0 ht h2 h1
  have sub {k l : Fin L.numComponents} {x y x' y' : ℝ}
      (hP : SurfaceLink.MeetsInTwoArcs (Links.SurfaceLink.official L h) D k l x y x' y') :
      (fun t => L.shadow k ((2 * Real.pi)⁻¹ * t)) '' Icc x y ⊆ D := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hP.1 k t).2 (Or.inl ⟨rfl, 0, by simpa using ht⟩)
  obtain ⟨f, u, v, σ, τ, r, hr, hσ, hτ, hfi, hfl, hf⟩ := exists_strip hD (hsm i) (hsm j) (hv i)
    (hv j) hab hcd hP.2.2.1 hP.2.2.2 (sub hP) (sub hP') (inside hP h0) (inside hP' h0')
    (disjoint_iff_inter_eq_empty.2 h0)
  obtain ⟨g, g', hg, hg', g0, g1, hgr⟩ := exists_squeeze hr
  have hgi : Injective g :=
    (strictMono_of_hasDerivAt_pos (fun x => (hg' x).1) fun x => (hg' x).2).injective
  have h2π : 0 < 2 * Real.pi := by positivity
  -- the strip is made narrow, so that the arcs do not run through it too fast
  obtain ⟨ε, hε, hεr, hεσ, hετ⟩ : ∃ ε > 0, ε ≤ r ∧ |σ| * ε ≤ 1 ∧ |τ| * ε ≤ 1 := by
    have hσ' := abs_pos.2 hσ
    have hτ' := abs_pos.2 hτ
    refine ⟨min r (min |σ|⁻¹ |τ|⁻¹), lt_min hr (lt_min (inv_pos.2 hσ') (inv_pos.2 hτ')),
      min_le_left _ _, ?_, ?_⟩
    · rw [← le_inv_mul_iff₀ hσ', mul_one]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [← le_inv_mul_iff₀ hτ', mul_one]
      exact (min_le_right _ _).trans (min_le_right _ _)
  have rate {x : ℝ} (hx : |x| * ε ≤ 1) : |(2 * Real.pi)⁻¹ * (x * ε)| ≤ 1 / 4 := by
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 h2π), abs_of_pos hε, ← div_eq_inv_mul,
      div_le_iff₀ h2π]
    linarith [Real.two_le_pi]
  have box {z : ℝ × ℝ} (hz : z ∈ fingerBox) :
      (g z.1, ε * z.2) ∈ Ioo (-r) (1 + r) ×ˢ Ioo (-r) r := by
    refine ⟨hgr _, abs_lt.1 ?_⟩
    rw [abs_mul, abs_of_pos hε]
    have := abs_lt.2 hz.2
    nlinarith [abs_nonneg z.2]
  have box' {y : ℝ} (hy : |y| < 1) : ε * y ∈ Ioo (-r) r :=
    (box (z := (0, y)) ⟨by norm_num, abs_lt.1 hy⟩).2
  have param (x s y : ℝ) : (2 * Real.pi)⁻¹ * x + (2 * Real.pi)⁻¹ * (s * ε) * y =
      (2 * Real.pi)⁻¹ * (x + s * (ε * y)) := by ring
  have same {k l : Fin L.numComponents} {t x y : ℝ} (ht : InArc l x y k (2 * Real.pi * t)) :
      ∃ t' ∈ Icc x y, L.shadow l ((2 * Real.pi)⁻¹ * t') = L.shadow k t ∧
        SameParam (k, t) (l, (2 * Real.pi)⁻¹ * t') := by
    obtain ⟨rfl, m, hm⟩ := ht
    have e : (2 * Real.pi)⁻¹ * (2 * Real.pi * t + m * (2 * Real.pi)) = t + m := by
      field_simp
    exact ⟨_, Ioo_subset_Icc_self hm, by rw [e, L.shadow_add_int], rfl, m, e⟩
  refine ⟨{
    compA := i
    compB := j
    paramA := (2 * Real.pi)⁻¹ * u
    paramB := (2 * Real.pi)⁻¹ * v
    rateA := (2 * Real.pi)⁻¹ * (σ * ε)
    rateB := (2 * Real.pi)⁻¹ * (τ * ε)
    toFun := fun z => f (g z.1, ε * z.2)
    rateA_ne := mul_ne_zero (inv_pos.2 h2π).ne' (mul_ne_zero hσ hε.ne')
    rateB_ne := mul_ne_zero (inv_pos.2 h2π).ne' (mul_ne_zero hτ hε.ne')
    rateA_le := rate hεσ
    rateB_le := rate hετ
    contMDiffOn := fun z hz => ?_
    injOn := fun z hz w hw e => ?_
    positive := fun z hz => ?_
    left := fun y hy => ?_
    right := fun y hy => ?_
    only := fun k t z hz e => ?_ }, rfl, rfl, fun z hz => (hf _ (box hz)).2.1, fun y hy => ?_⟩
  · have hm : ContDiff ℝ ∞ fun z : ℝ × ℝ => (g z.1, ε * z.2) :=
      (hg.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
    exact ((hf _ (box hz)).1.comp z hm.contMDiff.contMDiffAt).contMDiffWithinAt
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hfi (box hz) (box hw) e)
    exact Prod.ext (hgi h1) (mul_left_cancel₀ hε.ne' h2)
  · have hm : HasFDerivAt (fun z : ℝ × ℝ => (g z.1, ε * z.2))
        ((g' z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
      ((hg' z.1).1.comp_hasFDerivAt z hasFDerivAt_fst).prodMk (hasFDerivAt_snd.const_mul ε)
    have h1 := mfderiv_comp z ((hf _ (box hz)).1.mdifferentiableAt (by simp))
      hm.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hm.fderiv] at h1
    have h2 := (Canon.isPositiveFrame_planeFrame_smul_iff _ (hg' z.1).2 hε).2 (hf _ (box hz)).2.2.1
    have lin (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (x y : ℝ) :
        A (x • 1, y • 0) = x • A (1, 0) ∧ A (x • 0, y • 1) = y • A (0, 1) := by
      simp only [← map_smul, Prod.smul_mk, smul_zero, and_self]
    have e1 := (DFunLike.congr_fun h1 ((1, 0) : ℝ × ℝ)).trans (lin _ _ _).1
    have e2 := (DFunLike.congr_fun h1 ((0, 1) : ℝ × ℝ)).trans (lin _ _ _).2
    exact (congrArg₂ (fun v w => IsPositiveFrame (S.orientation.orient (f (g z.1, ε * z.2)))
      (planeFrame v w)) e1 e2).mpr h2
  · rw [param, (hfl _ (box' hy)).2.1.symm, g0]
  · rw [param, (hfl _ (box' hy)).2.2.symm, g1]
  · obtain ⟨-, h1, -, h2, h3⟩ := hf _ (box hz)
    rw [← e] at h1 h2 h3
    rcases (hP.2.1 k (2 * Real.pi * t)).1 (mem_of_eq_of_mem (congrArg (L.shadow k)
      (inv_mul_cancel_left₀ h2π.ne' t)) h1) with h4 | h4
    · obtain ⟨t', ht', e', h5⟩ := same h4
      obtain ⟨h6, rfl⟩ := h2 t' ht' e'
      exact Or.inl ⟨hgi (h6.trans g0.symm), by rwa [param]⟩
    · obtain ⟨t', ht', e', h5⟩ := same h4
      obtain ⟨h6, rfl⟩ := h3 t' ht' e'
      exact Or.inr ⟨hgi (h6.trans g1.symm), by rwa [param]⟩
  · rw [param, param, mul_inv_cancel_left₀ h2π.ne', mul_inv_cancel_left₀ h2π.ne']
    exact (hfl _ (box' hy)).1

end Strip

section Finger

variable {S : Canon.ClosedOrientedManifold 2} {L : Canon.SurfaceLink S} (F : L.FingerStrip)
  {D : Set S.carrier} {a b c d : ℝ}

/-- The finger move moves no point into a set that contains the strip, or out of it. -/
theorem shadow_link_mem_iff (above : Bool) {A : Set S.carrier} (hA : ∀ z ∈ fingerBox, F.toFun z ∈ A)
    (k : Fin L.numComponents) (t : ℝ) : (F.link above).shadow k t ∈ A ↔ L.shadow k t ∈ A := by
  rcases F.shadow_moveCurve above k 1 t with ⟨y, hy, h, -, e⟩ | ⟨y, hy, h, -, e⟩ | ⟨_, _, e⟩
  · refine iff_of_true (mem_of_eq_of_mem e (hA _ (mem_box
      (reach_mem 1 y) hy))) ?_
    rw [L.shadow_eq_of_sameParam h]
    exact mem_of_eq_of_mem (F.left y hy) (hA _ (mem_box
      ⟨le_rfl, zero_le_two⟩ hy))
  · rw [L.shadow_eq_of_sameParam h]
    exact iff_of_eq (congrArg (· ∈ A) (e.trans (F.right y hy).symm))
  · exact iff_of_eq (congrArg (·.1 ∈ A) e)

/-- The finger move along a strip in a disc, between the two arcs of the diagram in the disc, is a
second Reidemeister move in the disc. -/
theorem isSecondMove_link (h : ∀ x, ∃ i t, L.shadow i t ∈ connectedComponent x) (hL : L.IsGeneric)
    (hP : SurfaceLink.MeetsInTwoArcs (Links.SurfaceLink.official L h) D F.compA F.compB a b c d)
    (h0 : SurfaceLink.arcCrossings (Links.SurfaceLink.official L h) F.compA F.compB a b c d = ∅)
    (hF : ∀ z ∈ fingerBox, F.toFun z ∈ interior D)
    (hy : ∀ y : ℝ, |y| < 1 → 2 * Real.pi * (F.paramA + F.rateA * y) ∈ Ioo a b ∧
      2 * Real.pi * (F.paramB + F.rateB * y) ∈ Ioo c d) :
    IsSecondMove (Links.SurfaceLink.official L h) D F.compA F.compB a b c d
      (Links.SurfaceLink.closedLink (F.link true).isFamily) := by
  have h' := exists_mem_connectedComponent F true h
  have h2π : 0 < 2 * Real.pi := by positivity
  -- the finger does not run over the parameters of the other arc
  have cross {x y : ℝ} {k l : Fin L.numComponents} (e : SameParam (k, (2 * Real.pi)⁻¹ * x) (l, y)) :
      (Links.SurfaceLink.official L h).proj k x =
        (Links.SurfaceLink.official L h).proj l (2 * Real.pi * y) :=
    (L.shadow_eq_of_sameParam e).trans (congrArg (L.shadow l) (inv_mul_cancel_left₀ h2π.ne' y).symm)
  have hA : ∀ u ∈ Icc a b, ∀ y : ℝ, |y| < 1 →
      ¬SameParam (F.compA, (2 * Real.pi)⁻¹ * u) (F.placeB y) := fun u hu y hy' e =>
    h0.subset ⟨⟨u, hu, cross e⟩, _, Ioo_subset_Icc_self (hy y hy').2, rfl⟩
  have hB : ∀ v ∈ Icc c d, ∀ y : ℝ, |y| < 1 →
      ¬SameParam (F.compB, (2 * Real.pi)⁻¹ * v) (F.placeA y) := fun v hv y hy' e =>
    h0.subset ⟨⟨_, Ioo_subset_Icc_self (hy y hy').1, rfl⟩, v, hv, cross e⟩
  have meet {k l : Fin L.numComponents} {u v : ℝ}
      (e : (F.link true).shadow k ((2 * Real.pi)⁻¹ * u) =
        (F.link true).shadow l ((2 * Real.pi)⁻¹ * v)) :
      (Links.SurfaceLink.official L h).proj k u = (Links.SurfaceLink.official L h).proj l v ∨
        ∃ y, |y| < 1 ∧ reach 1 y = 1 ∧
          (SameParam (k, (2 * Real.pi)⁻¹ * u) (F.placeA y) ∧
              SameParam (l, (2 * Real.pi)⁻¹ * v) (F.placeB y) ∨
            SameParam (k, (2 * Real.pi)⁻¹ * u) (F.placeB y) ∧
              SameParam (l, (2 * Real.pi)⁻¹ * v) (F.placeA y)) := by
    rcases F.meeting_cases true e with h1 | h1 | ⟨-, -, -, -, h1⟩
    exacts [Or.inl (L.shadow_eq_of_sameParam h1), Or.inr h1, Or.inl h1]
  have injA : InjOn (fun u => (F.link true).shadow F.compA ((2 * Real.pi)⁻¹ * u)) (Icc a b) := by
    intro u hu v hv e
    rcases meet e with h1 | ⟨y, hy', -, ⟨-, h1⟩ | ⟨h1, -⟩⟩
    exacts [hP.2.2.1 hu hv h1, absurd h1 (hA v hv y hy'), absurd h1 (hA u hu y hy')]
  have injB : InjOn (fun u => (F.link true).shadow F.compB ((2 * Real.pi)⁻¹ * u)) (Icc c d) := by
    intro u hu v hv e
    rcases meet e with h1 | ⟨y, hy', -, ⟨h1, -⟩ | ⟨-, h1⟩⟩
    exacts [hP.2.2.2 hu hv h1, absurd h1 (hB u hu y hy'), absurd h1 (hB v hv y hy')]
  have hc : SurfaceLink.arcCrossings (Links.SurfaceLink.official (F.link true) h') F.compA F.compB
      a b c d = {x | ∃ y, reach 1 y = 1 ∧ F.toFun (1, y) = x} := by
    ext x
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, v, hv, e⟩
      rcases meet e.symm with h1 | ⟨y, hy', hr, ⟨h1, h2⟩ | ⟨h1, -⟩⟩
      · exact (h0.subset ⟨mem_image_of_mem _ hu, v, hv, h1.symm⟩).elim
      · refine ⟨y, hr, ?_⟩
        rw [← proj_compB F true 1 hy', inv_mul_cancel_left₀ h2π.ne']
        exact ((F.link true).shadow_eq_of_sameParam h2).symm.trans e
      · exact absurd h1 (hA u hu y hy')
    · rintro ⟨y, hr, rfl⟩
      have hy' : |y| < 1 := by
        by_contra! h1
        simp [reach_eq_zero 1 (by linarith : 1 / 2 ≤ |y|)] at hr
      exact ⟨⟨_, Ioo_subset_Icc_self (hy y hy').1, (proj_compA F true 1 hy').trans (by rw [hr])⟩,
        _, Ioo_subset_Icc_self (hy y hy').2, proj_compB F true 1 hy'⟩
  refine ⟨(Links.SurfaceLink.official (F.link true) h').mem_interior,
    (Links.SurfaceLink.official (F.link true) h').meets,
    (Links.SurfaceLink.isModelledBy_official h').isRegular_iff.2 (F.isGeneric_link true hL),
    ⟨fun k u => ?_, fun k u => ?_, injA, injB⟩, fun k u hu => ?_,
    (congrArg ncard hc).trans (ncard_edges F), fun s hs hx => ?_⟩
  · exact (shadow_link_mem_iff F true (fun z hz => interior_subset (hF z hz)) k _).trans (hP.1 k u)
  · exact (shadow_link_mem_iff F true hF k _).trans (hP.2.1 k u)
  · obtain ⟨h1, h2⟩ := outside F true (k := k) (t := (2 * Real.pi)⁻¹ * u) fun h1 => hu <| by
      obtain ⟨z, hz, e⟩ := interior_subset h1
      change size z ≤ 25 / 9 at hz
      exact mem_of_eq_of_mem e.symm (hF z (mem_fingerBox (hz.trans_lt (by norm_num))))
    exact ⟨h1, (isOver_official_iff h' k u).trans (h2.trans (isOver_official_iff h k u).symm)⟩
  · obtain ⟨y, hr, e⟩ := hc.subset hx
    obtain ⟨k, rfl⟩ := reach_one_eq_one_iff.1 hr
    have hk := abs_edge_lt_one k
    obtain rfl := injA hs (Ioo_subset_Icc_self (hy _ hk).1)
      (e.symm.trans ((proj_compA F true 1 hk).trans (by rw [hr])).symm)
    obtain ⟨h1, h2, -⟩ := F.link_newPlace true k
    refine (isOver_official_iff h' _ _).2 ⟨(F.newPlace true (k, false)).1,
      (F.newPlace true (k, false)).2, ?_⟩
    rw [inv_mul_cancel_left₀ h2π.ne']
    exact ⟨(h1 false).trans (h1 true).symm, h2⟩

/-- **Every second Reidemeister move is a finger move.**  Let a diagram arise from that of the link
`L` by a second move.  Then a finger of one strand of `L`, pushed over another strand along some
strip, gives a link whose diagram is carried to the given one by a homeomorphism of the surface,
which fixes the points outside of a disc.  The homeomorphism carries the directed curves to the
directed curves, up to changes of parameter, and the upper branches to the upper branches. -/
theorem exists_fingerStrip_of_addsBigon (h : ∀ x, ∃ i t, L.shadow i t ∈ connectedComponent x)
    {K : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S.carrier × unitInterval) L.numComponents} {h₁ h₂}
    (hK : SurfaceLink.AddsBigon (Links.SurfaceLink.official L h)
      ((Links.SurfaceLink.official L h).withLink K h₁ h₂)) :
    ∃ (F : L.FingerStrip) (D : Set S.carrier) (φ : S.carrier ≃ₜ S.carrier)
      (r : Fin L.numComponents → ℝ ≃o ℝ), Virtual.IsSmoothDisc (𝓡 2) D ∧
      (∀ x ∉ interior D, φ x = x) ∧ (∀ k u, r k (u + 2 * Real.pi) = r k u + 2 * Real.pi) ∧
      ∀ k u, (K k (r k u)).1 = φ ((F.link true).shadow k ((2 * Real.pi)⁻¹ * u)) ∧
        (SurfaceLink.IsOver ((Links.SurfaceLink.official L h).withLink K h₁ h₂) k (r k u) ↔
          SurfaceLink.IsOver (Links.SurfaceLink.official (F.link true)
            (exists_mem_connectedComponent F true h)) k u) := by
  obtain ⟨K', h₁', h₂', D, i, j, a, b, c, d, e, hrP, hrQ, hD, hP, hQ, hout, h0, hcard, hover⟩ := hK
  obtain rfl : K = K' := by injection e
  obtain ⟨hab, hcd⟩ := lt_of_ncard_crossings hcard
  obtain ⟨F, rfl, rfl, hF, hy⟩ := exists_fingerStrip h hD hab hcd hP h0 hrP.1
  obtain ⟨φ, r, hφ, hr, hφr⟩ := exists_homeomorph_of_isSecondMove hD hP h0
    (isSecondMove_link F h ((Links.SurfaceLink.isModelledBy_official h).isRegular_iff.1 hrP) hP h0
      hF hy) ⟨h₁, h₂, hrQ, hQ, hout, hcard, hover⟩
  exact ⟨F, D, φ, r, hD, hφ, hr, hφr⟩

end Finger

end Published3.Links.FingerMoves
