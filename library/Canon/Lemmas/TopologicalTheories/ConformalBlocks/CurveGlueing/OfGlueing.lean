/-
The collapse of a glueing cuts the glued surface along the seam.
-/
import Canon.Lemmas.Bordism.GlueingComparison
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Data
import Canon.Lemmas.LinearAlgebra.RayMapRigidity

/-!
# Glueings as cuts

Glueing data give a shell about the seam and two discs at the glued points, in which the collapse
is the logarithm of the radius.  The shell and the discs can be taken in given neighbourhoods of
the seam and of the two points, and the discs so turned that they carry the first direction of
the plane to the rays of the two points.

## Main results

* `FarTopology.ConformalBlocks.CurveGlueing.exists_isCutAlong_of_glueing`: the shell and discs.
-/

open Set Function Filter Topology Metric Manifold
open BordismB (MarkedSurface)
open BordismB.MarkedSurface (polar planeRay)
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.CurveGlueing

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- Equal unit vectors give equal points of every radius. -/
theorem polar_eq_of_polar_one_eq {θ θ' : ℝ} (h : polar 1 θ = polar 1 θ') (r : ℝ) :
    polar r θ = polar r θ' := by
  rw [BordismB.MarkedSurface.polar_eq_smul r θ, h, ← BordismB.MarkedSurface.polar_eq_smul]

/-- Rotations and reflections of the plane with a positive factor, in polar coordinates. -/
theorem exists_planeMap {κ : ℝ} (hκ : 0 < κ) (θ₀ : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ T : E₂ ≃L[ℝ] E₂, (∀ r θ, T (polar r θ) = polar (κ * r) (s * θ + θ₀)) ∧
      ∀ x, ‖T x‖ = κ * ‖x‖ := by
  have hdet : κ * Real.cos θ₀ * (s * κ * Real.cos θ₀) -
      -(s * κ * Real.sin θ₀) * (κ * Real.sin θ₀) ≠ 0 := by
    have h : κ * Real.cos θ₀ * (s * κ * Real.cos θ₀) -
        -(s * κ * Real.sin θ₀) * (κ * Real.sin θ₀) = s * κ ^ 2 := by
      linear_combination s * κ ^ 2 * Real.sin_sq_add_cos_sq θ₀
    rw [h]
    rcases hs with rfl | rfl <;> positivity
  let T := (LinearEquiv.ofPlaneMatrix _ _ _ _ hdet).toContinuousLinearEquiv
  have hT : ∀ r θ, T (polar r θ) = polar (κ * r) (s * θ + θ₀) := fun r θ => by
    show LinearEquiv.ofPlaneMatrix _ _ _ _ hdet (polar r θ) = _
    rw [LinearEquiv.ofPlaneMatrix_apply]
    rcases hs with rfl | rfl <;> ext i <;> fin_cases i <;>
      simp [polar, Real.cos_add, Real.sin_add] <;> ring
  refine ⟨T, hT, fun x => ?_⟩
  obtain ⟨θ, hθ⟩ := exists_polar_eq x
  rw [hθ, hT, norm_polar (mul_nonneg hκ.le (norm_nonneg x)), norm_polar (norm_nonneg x)]

/-- Such a map turns the rays accordingly. -/
theorem rayMap_planeMap {κ : ℝ} (hκ : 0 < κ) {θ₀ s : ℝ} {T : E₂ ≃L[ℝ] E₂}
    (hT : ∀ r θ, T (polar r θ) = polar (κ * r) (s * θ + θ₀)) (θ : ℝ) :
    Module.Ray.map T.toLinearEquiv (planeRay θ) = planeRay (s * θ + θ₀) := by
  rw [planeRay, Module.Ray.map_apply]
  refine (ray_eq_iff _ _).2 ?_
  show SameRay ℝ (T (polar 1 θ)) _
  rw [hT, mul_one, BordismB.MarkedSurface.polar_eq_smul κ]
  exact SameRay.sameRay_pos_smul_left _ hκ

/-- The composite of linear isomorphisms on rays. -/
theorem rayMap_trans {U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (A : U ≃ₗ[ℝ] V) (B : V ≃ₗ[ℝ] W) (r : Module.RaySpace U) :
    Module.Ray.map (A.trans B) r = Module.Ray.map B (Module.Ray.map A r) := by
  induction r using Module.Ray.ind with
  | h v hv => rfl

/-- A smooth map of the plane with bijective differential at the origin gives smooth coordinates
on a small ball. -/
theorem exists_ball_isLocalDiffeomorphAt {M : Type*} [TopologicalSpace M]
    [ChartedSpace E₂ M] [IsManifold (𝓡 2) ∞ M] {P : E₂ → M} (hP : ContMDiff (𝓡 2) (𝓡 2) ∞ P)
    (hbij : Bijective (mfderiv (𝓡 2) (𝓡 2) P 0)) {U : Set M} (hU : IsOpen U) (h0 : P 0 ∈ U) :
    ∃ δ > 0, InjOn P (ball 0 δ) ∧ MapsTo P (ball 0 δ) U ∧
      ∀ x ∈ ball (0 : E₂) δ, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ P x := by
  obtain ⟨Φ, h0Φ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓡 2) (J := 𝓡 2)
    (by simp : (∞ : WithTop ℕ∞) ≠ 0) BoundarylessManifold.isInteriorPoint
    (.of_forall fun y => hP.contMDiffAt) hbij
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (Φ.open_source.mem_nhds h0Φ) (hP.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds h0)))
  exact ⟨δ, hδ, fun x hx y hy h => Φ.toPartialEquiv.injOn (hball hx).1 (hball hy).1
      ((hΦ (hball hx).1).symm.trans (h.trans (hΦ (hball hy).1))),
    fun x hx => (hball hx).2, fun x hx => ⟨Φ, (hball hx).1, hΦ⟩⟩

variable {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- **Glueing data cut the glued surface along the seam**, with a shell and discs as small as
wanted, turned to the rays of the two points. -/
theorem exists_isCutAlong_of_glueing (G : S.Glueing p q g S') {U : Set S'.surface.carrier}
    (hU : IsOpen U) (hUs : range G.seam ⊆ U) {V : Set S.surface.carrier} (hV : IsOpen V)
    (hpV : (p : S.surface.carrier) ∈ V) (hqV : (q : S.surface.carrier) ∈ V) {R : ℝ} (hR : 1 < R) :
    ∃ (φ : E₂ → S'.surface.carrier) (i : Bool → E₂ → S.surface.carrier) (ε : ℝ),
      IsCutAlong S'.surface.orientation φ S.surface.orientation i R ε G.collapse ∧
      IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R} ∧
      InjOn φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R} ∧ MapsTo φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R} U ∧
      φ '' sphere 0 1 = range G.seam ∧ (∀ k, MapsTo (i k) (ball 0 R) V) ∧
      i true 0 = p ∧ i false 0 = q ∧
      (∃ D : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (p : S.surface.carrier),
        (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) (i true) 0 v) ∧
          Module.Ray.map D (planeRay 0) = S.ray p) ∧
      ∃ D : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (q : S.surface.carrier),
        (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) (i false) 0 v) ∧
          Module.Ray.map D (planeRay 0) = S.ray q := by
  classical
  obtain ⟨P, Q, A, B, Ψ, εΨ, hεΨ, hP, hP0, hA, hQ, hQ0, hB, hg, hΨ, hΨ0, hPlaw, hQlaw⟩ :=
    G.exists_polar
  obtain ⟨hpq, E, hgE, hEo, hgpq⟩ := G.isGlueingMap
  have hne : (p : S.surface.carrier) ≠ q := fun h => hpq (Subtype.ext h)
  obtain ⟨Up, Uq, hUp, hUq, hpU, hqU, hdisj⟩ := t2_separation hne
  obtain ⟨δP, hδP, hPinj, hPmaps, hPl⟩ := exists_ball_isLocalDiffeomorphAt hP
    (by rw [show ⇑(mfderiv (𝓡 2) (𝓡 2) P 0) = ⇑A from funext fun v => (hA v).symm]
        exact A.bijective) (hUp.inter hV) (hP0 ▸ ⟨hpU, hpV⟩)
  obtain ⟨δQ, hδQ, hQinj, hQmaps, hQl⟩ := exists_ball_isLocalDiffeomorphAt hQ
    (by rw [show ⇑(mfderiv (𝓡 2) (𝓡 2) Q 0) = ⇑B from funext fun v => (hB v).symm]
        exact B.bijective) (hUq.inter hV) (hQ0 ▸ ⟨hqU, hqV⟩)
  -- the strip about the seam
  have hstrip : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ θ ∈ Icc (-Real.pi) Real.pi,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ (r, θ) ∧ Ψ (r, θ) ∈ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => ?_
    obtain ⟨Φ, hθΦ, hΦ⟩ := hΨ θ
    filter_upwards [Φ.open_source.mem_nhds hθΦ, (hΨ θ).contMDiffAt.continuousAt.preimage_mem_nhds
      (hU.mem_nhds (hUs ⟨_, (hΨ0 θ).symm⟩))] with z hz hzU
    exact ⟨⟨Φ, hz, hΦ⟩, hzU⟩
  obtain ⟨δ₁, hδ₁, hstrip⟩ := Metric.eventually_nhds_iff.1 hstrip
  set δ := min (min δ₁ εΨ) (min δP δQ)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hεΨ) (lt_min hδP hδQ)
  have hmP : ∀ {r θ : ℝ}, 0 ≤ r → r < δ → polar r θ ∈ ball (0 : E₂) δP := fun hr hrδ => by
    rw [mem_ball_zero_iff, norm_polar hr]
    exact hrδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hmQ : ∀ {r θ : ℝ}, 0 ≤ r → r < δ → polar r θ ∈ ball (0 : E₂) δQ := fun hr hrδ => by
    rw [mem_ball_zero_iff, norm_polar hr]
    exact hrδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hδε : δ ≤ εΨ := (min_le_left _ _).trans (min_le_right _ _)
  have hpolar_inj : ∀ {r r' θ θ' : ℝ}, 0 < r → 0 ≤ r' → polar r θ = polar r' θ' →
      r = r' ∧ polar 1 θ = polar 1 θ' := fun {r r' θ θ'} hr hr' h => by
    have he : r = r' := by rw [← norm_polar hr.le θ, h, norm_polar hr']
    subst he
    rw [BordismB.MarkedSurface.polar_eq_smul r θ, BordismB.MarkedSurface.polar_eq_smul r θ'] at h
    exact ⟨rfl, smul_right_injective E₂ hr.ne' h⟩
  -- the collapse of the strip
  have hpos : ∀ {r θ : ℝ}, 0 < r → r < δ → Ψ (r, θ) ∉ range G.seam ∧
      G.collapse (Ψ (r, θ)) ∈ P '' ball 0 δP := fun {r θ} hr hrδ => by
    have he := hPlaw r θ hr (hrδ.trans_le hδε)
    refine ⟨fun hy => ?_, _, hmP hr.le hrδ, he.symm⟩
    rw [G.mem_range_seam_iff, he, ← hP0] at hy
    have := congrArg norm (hPinj (hmP hr.le hrδ) (mem_ball_self hδP) hy)
    rw [norm_polar hr.le, norm_zero] at this
    exact hr.ne' this
  have hneg : ∀ {r θ : ℝ}, r < 0 → -δ < r → Ψ (r, θ) ∉ range G.seam ∧
      G.collapse (Ψ (r, θ)) ∈ Q '' ball 0 δQ := fun {r θ} hr hrδ => by
    have he := hQlaw r θ (by linarith) hr
    refine ⟨fun hy => ?_, _, hmQ (by linarith) (by linarith), he.symm⟩
    rw [G.mem_range_seam_iff, he] at hy
    exact disjoint_left.1 hdisj hpU (hy ▸ (hQmaps (hmQ (by linarith) (by linarith))).1)
  have hPQ : ∀ {x : S.surface.carrier}, x ∈ P '' ball 0 δP → x ∈ Q '' ball 0 δQ → False := by
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hbx⟩
    exact disjoint_left.1 hdisj (hPmaps ha).1 (hbx ▸ (hQmaps hb).1)
  have hΨinj : ∀ {r r' θ θ' : ℝ}, |r| < δ → |r'| < δ → Ψ (r, θ) = Ψ (r', θ') →
      r = r' ∧ polar 1 θ = polar 1 θ' := by
    intro r r' θ θ' hr hr' h
    obtain ⟨hr1, hr2⟩ := abs_lt.1 hr
    obtain ⟨hr1', hr2'⟩ := abs_lt.1 hr'
    rcases lt_trichotomy r 0 with hr0 | rfl | hr0 <;>
      rcases lt_trichotomy r' 0 with hr0' | rfl | hr0'
    · have he := congrArg G.collapse h
      rw [hQlaw r θ (by linarith) hr0, hQlaw r' θ' (by linarith) hr0'] at he
      obtain ⟨e1, e2⟩ := hpolar_inj (by linarith) (by linarith)
        (hQinj (hmQ (by linarith) (by linarith)) (hmQ (by linarith) (by linarith)) he)
      refine ⟨by linarith, ?_⟩
      obtain ⟨F, hF⟩ := exists_flip
      have := congrArg F e2
      rwa [hF, hF, neg_neg, neg_neg] at this
    · exact absurd ⟨_, (h.trans (hΨ0 θ')).symm⟩ (hneg hr0 hr1).1
    · exact (hPQ (hpos hr0' hr2').2 (h ▸ (hneg hr0 hr1).2)).elim
    · exact absurd ⟨_, ((hΨ0 θ).symm.trans h)⟩ (hneg hr0' hr1').1
    · refine ⟨rfl, ?_⟩
      rw [hΨ0, hΨ0] at h
      exact polar_eq_of_planeRay_eq ((Module.Ray.map A).injective (G.injective_seam h)) 1
    · exact absurd ⟨_, ((hΨ0 θ).symm.trans h)⟩ (hpos hr0' hr2').1
    · exact (hPQ (hpos hr0 hr2).2 (h ▸ (hneg hr0' hr1').2)).elim
    · exact absurd ⟨_, (h.trans (hΨ0 θ')).symm⟩ (hpos hr0 hr2).1
    · have he := congrArg G.collapse h
      rw [hPlaw r θ hr0 (by linarith), hPlaw r' θ' hr0' (by linarith)] at he
      exact hpolar_inj hr0 hr0'.le (hPinj (hmP hr0.le hr2) (hmP hr0'.le hr2') he)
  have hper : ∀ {r θ θ' : ℝ}, |r| < δ → polar 1 θ = polar 1 θ' → Ψ (r, θ) = Ψ (r, θ') := by
    intro r θ θ' hr h
    obtain ⟨hr1, hr2⟩ := abs_lt.1 hr
    rcases lt_trichotomy r 0 with hr0 | rfl | hr0
    · refine G.bijOn_collapse.injOn (hneg hr0 hr1).1 (hneg hr0 hr1).1 ?_
      obtain ⟨F, hF⟩ := exists_flip
      have e := congrArg F (polar_eq_of_polar_one_eq h (-r))
      rw [hF, hF] at e
      rw [hQlaw r θ (by linarith) hr0, hQlaw r θ' (by linarith) hr0, e]
    · rw [hΨ0, hΨ0, BordismB.SphereTorus.planeRay_eq_of_polar_eq h]
    · refine G.bijOn_collapse.injOn (hpos hr0 hr2).1 (hpos hr0 hr2).1 ?_
      rw [hPlaw r θ hr0 (by linarith), hPlaw r θ' hr0 (by linarith), polar_eq_of_polar_one_eq h r]
  -- the scale and the turn
  obtain ⟨θ₀, hθ₀⟩ := BordismB.MarkedSurface.exists_planeRay_eq
    (Module.Ray.map A.symm (S.ray p))
  have hrp : Module.Ray.map A (planeRay θ₀) = S.ray p := by
    rw [hθ₀, ← Module.Ray.map_symm]
    exact (Module.Ray.map A).apply_symm_apply _
  have hlogR : 0 < Real.log R := Real.log_pos hR
  set κ := δ / (R + Real.log R) with hκdef
  have hκ : 0 < κ := div_pos hδ (by linarith)
  have hκR : κ * R < δ := by
    rw [hκdef, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  have hκlog : κ * Real.log R < δ := by
    rw [hκdef, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  obtain ⟨T₁, hT₁, hT₁n⟩ := exists_planeMap hκ θ₀ (Or.inl rfl)
  obtain ⟨T₂, hT₂, hT₂n⟩ := exists_planeMap hκ (-θ₀) (Or.inr rfl)
  let i : Bool → E₂ → S.surface.carrier := fun k x => if k then P (T₁ x) else Q (T₂ x)
  have hiP : ∀ {x : E₂}, x ∈ ball (0 : E₂) R → T₁ x ∈ ball (0 : E₂) δP := fun {x} hx => by
    rw [mem_ball_zero_iff, hT₁n]
    exact ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hx).le hκ.le).trans_lt hκR).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
  have hiQ : ∀ {x : E₂}, x ∈ ball (0 : E₂) R → T₂ x ∈ ball (0 : E₂) δQ := fun {x} hx => by
    rw [mem_ball_zero_iff, hT₂n]
    exact ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hx).le hκ.le).trans_lt hκR).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
  let φ : E₂ → S'.surface.carrier := fun x =>
    Ψ (κ * Real.log ‖x‖, (exists_polar_eq x).choose + θ₀)
  have hκlogx : ∀ {t : ℝ}, |t| < Real.log R → |κ * t| < δ := fun {t} ht => by
    rw [abs_mul, abs_of_pos hκ]
    exact (mul_le_mul_of_nonneg_left ht.le hκ.le).trans_lt hκlog
  have hshift : ∀ {θ θ' : ℝ}, polar 1 θ = polar 1 θ' →
      polar 1 (θ + θ₀) = polar 1 (θ' + θ₀) := fun {θ θ'} h => by
    obtain ⟨n, hn⟩ := (BordismB.MarkedSurface.planeRay_eq_iff θ θ').1
      (BordismB.SphereTorus.planeRay_eq_of_polar_eq h)
    exact polar_eq_of_planeRay_eq
      ((BordismB.MarkedSurface.planeRay_eq_iff _ _).2 ⟨n, by linarith⟩) 1
  have hφp : ∀ {r θ : ℝ}, |r| < Real.log R → φ (polar (Real.exp r) θ) = Ψ (κ * r, θ + θ₀) := by
    intro r θ hr
    have hspec := (exists_polar_eq (polar (Real.exp r) θ)).choose_spec.trans
      (congrArg (fun t => polar t _) (norm_polar (Real.exp_pos r).le θ))
    show Ψ (κ * Real.log ‖polar (Real.exp r) θ‖, _) = _
    rw [show κ * Real.log ‖polar (Real.exp r) θ‖ = κ * r by
      rw [norm_polar (Real.exp_pos r).le, Real.log_exp]]
    exact hper (hκlogx hr) (hshift
      (hpolar_inj (Real.exp_pos r) (Real.exp_pos r).le hspec.symm).2)
  have hshell : ∀ {x : E₂}, R⁻¹ < ‖x‖ ∧ ‖x‖ < R → ∃ r θ : ℝ,
      x = polar (Real.exp r) θ ∧ |r| < Real.log R ∧ θ + θ₀ ∈ Icc (-Real.pi) Real.pi := by
    intro x hx
    have hx0 : 0 < ‖x‖ := (inv_pos.2 (zero_lt_one.trans hR)).trans hx.1
    obtain ⟨θ, hθ⟩ := exists_polar_eq x
    set α := Complex.arg ⟨polar 1 (θ + θ₀) 0, polar 1 (θ + θ₀) 1⟩
    have hα : polar 1 (θ + θ₀) = polar 1 α := by
      have h := BordismB.SphereTorus.eq_norm_smul_polar_arg (polar 1 (θ + θ₀))
      have hn : ‖(⟨polar 1 (θ + θ₀) 0, polar 1 (θ + θ₀) 1⟩ : ℂ)‖ = 1 := by
        have := congrArg norm h
        rw [norm_polar zero_le_one, norm_smul, norm_polar zero_le_one, mul_one,
          Real.norm_of_nonneg (norm_nonneg _)] at this
        exact this.symm
      rw [hn, one_smul] at h
      exact h
    refine ⟨Real.log ‖x‖, α - θ₀, ?_, abs_lt.2 ⟨?_, Real.log_lt_log hx0 hx.2⟩, ?_⟩
    · rw [Real.exp_log hx0]
      conv_lhs => rw [hθ]
      refine polar_eq_of_polar_one_eq ?_ _
      obtain ⟨n, hn⟩ := (BordismB.MarkedSurface.planeRay_eq_iff _ _).1
        (BordismB.SphereTorus.planeRay_eq_of_polar_eq hα)
      exact polar_eq_of_planeRay_eq
        ((BordismB.MarkedSurface.planeRay_eq_iff _ _).2 ⟨n, by linarith⟩) 1
    · rw [← Real.log_inv]
      exact Real.log_lt_log (inv_pos.2 (zero_lt_one.trans hR)) hx.1
    · rw [sub_add_cancel]
      exact ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  let aff : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
    { toFun := fun z => (κ * z.1, z.2 + θ₀)
      invFun := fun z => (κ⁻¹ * z.1, z.2 - θ₀)
      left_inv := fun z => by simp [inv_mul_cancel_left₀ hκ.ne']
      right_inv := fun z => by simp [mul_inv_cancel_left₀ hκ.ne']
      contMDiff_toFun := ((contDiff_const.mul contDiff_fst).prodMk
        (contDiff_snd.add contDiff_const)).contMDiff
      contMDiff_invFun := ((contDiff_const.mul contDiff_fst).prodMk
        (contDiff_snd.sub contDiff_const)).contMDiff }
  have hφl : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R} := by
    rintro ⟨x, hx⟩
    obtain ⟨r, θ, rfl, hr, hθ⟩ := hshell hx
    have hΨl := (hstrip (y := κ * r) (by
      rw [Real.dist_eq, sub_zero]
      exact (hκlogx hr).trans_le ((min_le_left _ _).trans (min_le_left _ _))) _ hθ).1
    show IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ φ (polar (Real.exp r) θ)
    refine Manifold.isLocalDiffeomorphAt_of_comp_right (w := (r, θ))
      (j := fun x : ℝ × ℝ => polar (Real.exp x.1) x.2) (isLocalDiffeomorph_polar_exp _) ?_
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((aff.isLocalDiffeomorph (r, θ)).comp (𝓡 2) S'.surface.carrier hΨl) ?_
    filter_upwards [((continuous_abs.comp continuous_fst).isOpen_preimage _ isOpen_Iio).mem_nhds
      (show (r, θ) ∈ (fun z : ℝ × ℝ => |z.1|) ⁻¹' Iio (Real.log R) from hr)] with z hz
    exact (hφp hz).symm
  have hφinj : InjOn φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R} := by
    intro x hx y hy h
    obtain ⟨r, θ, rfl, hr, -⟩ := hshell hx
    obtain ⟨r', θ', rfl, hr', -⟩ := hshell hy
    rw [hφp hr, hφp hr'] at h
    obtain ⟨e1, e2⟩ := hΨinj (hκlogx hr) (hκlogx hr') h
    rw [mul_left_cancel₀ hκ.ne' e1]
    refine polar_eq_of_polar_one_eq ?_ _
    obtain ⟨n, hn⟩ := (BordismB.MarkedSurface.planeRay_eq_iff _ _).1
      (BordismB.SphereTorus.planeRay_eq_of_polar_eq e2)
    exact polar_eq_of_planeRay_eq
      ((BordismB.MarkedSurface.planeRay_eq_iff _ _).2 ⟨n, by linarith⟩) 1
  have hφU : MapsTo φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R} U := fun x hx => by
    obtain ⟨r, θ, rfl, hr, hθ⟩ := hshell hx
    rw [hφp hr]
    exact (hstrip (y := κ * r) (by
      rw [Real.dist_eq, sub_zero]
      exact (hκlogx hr).trans_le ((min_le_left _ _).trans (min_le_left _ _))) _ hθ).2
  have h00 : |(0 : ℝ)| < Real.log R := by rwa [abs_zero]
  have hsphere : φ '' sphere 0 1 = range G.seam := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨θ, hθ⟩ := exists_polar_eq x
      rw [mem_sphere_zero_iff_norm.1 hx, ← Real.exp_zero] at hθ
      rw [hθ, hφp h00, mul_zero, hΨ0]
      exact mem_range_self _
    · rintro ⟨u, rfl⟩
      obtain ⟨θ, hθ⟩ := BordismB.MarkedSurface.exists_planeRay_eq (Module.Ray.map A.symm u)
      refine ⟨polar (Real.exp 0) (θ - θ₀), mem_sphere_zero_iff_norm.2 (by
        rw [Real.exp_zero]; exact norm_polar zero_le_one _), ?_⟩
      rw [hφp h00, mul_zero, hΨ0, sub_add_cancel, hθ, ← Module.Ray.map_symm,
        Equiv.apply_symm_apply]
  -- the differentials of the discs
  have hder : ∀ {f : E₂ → S.surface.carrier}, ContMDiff (𝓡 2) (𝓡 2) ∞ f →
      ∀ (T : E₂ ≃L[ℝ] E₂) (v : E₂),
        mfderiv (𝓡 2) (𝓡 2) (fun x => f (T x)) 0 v = mfderiv (𝓡 2) (𝓡 2) f 0 (T v) :=
    fun {f} hf T v => by
      rw [show (fun x => f (T x)) = f ∘ T from rfl, mfderiv_comp (I' := 𝓡 2) (0 : E₂)
        (by rw [map_zero]; exact hf.contMDiffAt.mdifferentiableAt (by simp))
        T.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, T.fderiv, map_zero]
      rfl
  let D₁ : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (p : S.surface.carrier) := T₁.toLinearEquiv.trans A
  let D₂ : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (q : S.surface.carrier) := T₂.toLinearEquiv.trans B
  have hi0 : i true 0 = p ∧ i false 0 = q := by simp [i, hP0, hQ0]
  have hD₁ : ∀ v, D₁ v = mfderiv (𝓡 2) (𝓡 2) (i true) 0 v := fun v => by
    rw [show i true = fun x => P (T₁ x) from funext fun _ => rfl, hder hP]
    exact hA _
  have hD₂ : ∀ v, D₂ v = mfderiv (𝓡 2) (𝓡 2) (i false) 0 v := fun v => by
    rw [show i false = fun x => Q (T₂ x) from funext fun _ => rfl, hder hQ]
    exact hB _
  have hray₁ : ∀ θ, Module.Ray.map D₁ (planeRay θ) = Module.Ray.map A (planeRay (θ + θ₀)) := by
    intro θ
    rw [rayMap_trans, rayMap_planeMap hκ hT₁, one_mul]
  have hray₂ : ∀ θ, Module.Ray.map D₂ (planeRay θ) = g (Module.Ray.map D₁ (planeRay θ)) := by
    intro θ
    rw [hray₁, hg, rayMap_trans, rayMap_planeMap hκ hT₂,
      show (-1 : ℝ) * θ + -θ₀ = -(θ + θ₀) by ring]
  have hrq : Module.Ray.map D₂ (planeRay 0) = S.ray q := by
    rw [hray₂, hray₁, zero_add, hrp, hgpq]
  have hil : ∀ k, ∀ x ∈ ball (0 : E₂) R, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (i k) x := by
    intro k x hx
    cases k
    · exact (T₂.toDiffeomorph.isLocalDiffeomorph x).comp (𝓡 2) S.surface.carrier
        (hQl _ (hiQ hx))
    · exact (T₁.toDiffeomorph.isLocalDiffeomorph x).comp (𝓡 2) S.surface.carrier
        (hPl _ (hiP hx))
  have hR0 : (0 : E₂) ∈ ball (0 : E₂) R := mem_ball_self (zero_lt_one.trans hR)
  refine ⟨φ, i, Real.log R, ⟨zero_lt_one.trans hR, hlogR, hil, ?_, ?_, fun y hy => ?_, ?_,
    fun y hy => ?_, fun y hy => ?_,
    fun r θ hr hr' => ?_, fun r θ hr' hr => ?_⟩, hφl, hφinj, hφU, hsphere, ?_, hi0.1, hi0.2,
    ⟨D₁, hD₁, by rw [hray₁, zero_add, hrp]⟩, D₂, hD₂, hrq⟩
  · rintro ⟨k, x⟩ ⟨-, hx⟩ ⟨l, y⟩ ⟨-, hy⟩ h
    cases k <;> cases l
    · exact Prod.ext rfl (T₂.injective (hQinj (hiQ hx) (hiQ hy) h))
    · exact (hPQ ⟨_, hiP hy, h.symm⟩ ⟨_, hiQ hx, rfl⟩).elim
    · exact (hPQ ⟨_, hiP hx, h⟩ ⟨_, hiQ hy, rfl⟩).elim
    · exact Prod.ext rfl (T₁.injective (hPinj (hiP hx) (hiP hy) h))
  · -- the signs
    obtain ⟨w, hw⟩ : ∃ w : _root_.Orientation ℝ E₂ (Fin (Module.finrank ℝ E₂)),
        ∀ x ∈ ball (0 : E₂) R,
          (Orientation.ofModel (𝓡 2) w).PreservesAt S.surface.orientation (i true) x := by
      rcases Orientation.forall_preservesAt_or_forall_neg
        (Orientation.ofModel (𝓡 2) (Module.finBasis ℝ E₂).orientation) S.surface.orientation
        (by simp : (1 : WithTop ℕ∞) ≤ ∞) (convex_ball (0 : E₂) R).isPreconnected (hil true)
        with h | h
      · exact ⟨_, h⟩
      · exact ⟨-(Module.finBasis ℝ E₂).orientation, fun x hx => by
          rw [← Orientation.neg_ofModel]
          exact Orientation.preservesAt_neg_left_iff.2 (h x hx)⟩
    refine ⟨w, fun x hx => ⟨hw x hx, ?_⟩⟩
    refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
      (by simp : (1 : WithTop ℕ∞) ≤ ∞) (convex_ball (0 : E₂) R).isPreconnected (hil false) hR0
      ?_ hx
    have hEray : ∀ r, Module.Ray.map E r = Module.Ray.map (D₁.symm.trans D₂) r := fun r => by
      obtain ⟨θ, hθ⟩ := BordismB.MarkedSurface.exists_planeRay_eq (Module.Ray.map D₁.symm r)
      rw [rayMap_trans, ← hθ, hray₂, hθ, ← Module.Ray.map_symm, Equiv.apply_symm_apply, hgE]
    obtain ⟨D, hD, hDo⟩ := hw 0 hR0
    have hDD : D = D₁ := LinearEquiv.ext fun v => (hD v).trans (hD₁ v).symm
    subst hDD
    refine ⟨D₂, hD₂, ?_⟩
    have h := Orientation.PreservesAt.reindex_map_trans D₁ (D₁.symm.trans D₂) rfl rfl rfl
      ((Orientation.ofModel (𝓡 2) w).toFun (0 : E₂))
    rw [show D₁.trans (D₁.symm.trans D₂) = D₂ from LinearEquiv.ext fun v => by simp] at h
    refine h.trans ((congrArg (fun t => _root_.Orientation.reindex ℝ _ _
      (_root_.Orientation.map _ (D₁.symm.trans D₂) t)) hDo).trans
        ((Orientation.reindex_finCongr_self _ _).trans ?_))
    have key : ∀ x y, x = (p : S.surface.carrier) → y = (q : S.surface.carrier) →
        _root_.Orientation.map _ (D₁.symm.trans D₂) (S.surface.orientation.toFun x) =
          (-S.surface.orientation).toFun y := by
      rintro _ _ rfl rfl
      exact (LinearEquiv.orientationMap_eq_of_rayMap_eq hEray _).symm.trans hEo
    exact key _ _ hi0.1 hi0.2
  · rw [hsphere] at hy
    rw [(G.mem_range_seam_iff y).1 hy, hi0.1]
  · rw [hsphere, hi0.1, hi0.2]
    exact G.bijOn_collapse
  · rw [hsphere] at hy
    obtain ⟨L, hL, -⟩ := G.preservesAt_collapse y hy
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓡 2) (J := 𝓡 2)
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (G.isClosed_range_seam.isOpen_compl.mem_nhds hy) fun z hz =>
        G.contMDiffAt_collapse hz) ?_
    rw [show ⇑(mfderiv (𝓡 2) (𝓡 2) G.collapse y) = ⇑L from funext fun v => (hL v).symm]
    exact L.bijective
  · exact G.preservesAt_collapse y (hsphere ▸ hy)
  · rw [hφp (abs_lt.2 ⟨by linarith, hr'⟩)]
    rw [hPlaw _ _ (mul_pos hκ hr)
      (((mul_lt_mul_of_pos_left hr' hκ).trans hκlog).trans_le hδε)]
    show P _ = P (T₁ _)
    rw [hT₁, one_mul]
  · rw [hφp (abs_lt.2 ⟨hr', by linarith⟩)]
    have hlow : -δ < κ * r := by
      nlinarith [mul_lt_mul_of_pos_left hr' hκ]
    rw [hQlaw _ _ (by linarith) (mul_neg_of_pos_of_neg hκ hr)]
    show Q _ = Q (T₂ _)
    rw [hT₂]
    congr 2 <;> ring
  · intro k x hx
    cases k
    · exact (hQmaps (hiQ hx)).2
    · exact (hPmaps (hiP hx)).2

end FarTopology.ConformalBlocks.CurveGlueing

end
