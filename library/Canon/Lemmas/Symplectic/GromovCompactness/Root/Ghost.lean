/-
Curves without energy, and boundaries near a constant limit.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.Disc
import Canon.Lemmas.Symplectic.GromovCompactness.Root.Infinity
import Canon.Lemmas.Symplectic.GromovCompactness.Root.Reading
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Ghosts

On a convex open part of a side a curve carries no energy exactly when it is constant there.  When
discs, read on the half plane, converge to a constant near the edge and near infinity, their
boundary circles shrink to it.

## Main results

* `IsCurveSetting.apply_eq_of_energyOn_eq_zero`: without energy a curve is constant.
* `IsCurveSetting.energyOn_univ_eq_zero_iff`: the ghosts.
* `eventually_mapsTo_of_constant_limit`: a closed part of the side and infinity go near the
  constant.
* `IsRootLimit.eventually_mapsTo_boundary`: the same for a root without energy.
-/

open Set Filter Metric MeasureTheory JHolomorphic
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {L : Set X} {e : X → W}
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ} {S D A : Set (ℝ × ℝ)} {v : ℝ × ℝ → X} {p : X}

omit [TopologicalSpace X] in
/-- A map constant on an open part of a side carries no energy there. -/
theorem energyOn_eq_zero_of_eqOn_const (hS : IsClosed S) (hA : IsOpen A)
    (hp : ∀ x ∈ S ∩ A, v x = p) : energyOn Ω e S v A = 0 := by
  refine setLIntegral_eq_zero (hS.measurableSet.inter hA.measurableSet) fun x hx => ?_
  have hev : e ∘ v =ᶠ[𝓝[S] x] fun _ => e p :=
    eventually_nhdsWithin_iff.2 (eventually_of_mem (hA.mem_nhds hx.2) fun y hy hyS =>
      congrArg e (hp y ⟨hyS, hy⟩))
  have h0 : fderivWithin ℝ (e ∘ v) S x = 0 := by
    rw [hev.fderivWithin_eq_of_mem hx.1]
    simp
  simp [energyDensity, h0]

variable [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : Option ℕ}

/-- Without energy on an open part, the derivative vanishes there, up to the edge. -/
theorem IsCurveSetting.fderivWithin_eq_zero_of_energyOn_eq_zero (h : IsCurveSetting L e Ω J)
    (hS : IsSideSet S) (hv : IsHolomorphicOn L (J i) S D v) (hA : IsOpen A) (hAD : A ⊆ D)
    (h0 : energyOn Ω e S v A = 0) : ∀ x ∈ A ∩ S, fderivWithin ℝ (e ∘ v) S x = 0 := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hsub : A ∩ S ⊆ D ∩ S := inter_subset_inter_left S hAD
  have hcont := (hv.continuousOn_energyDensity h.target.contMDiff h.continuous_form
    hS.uniqueDiffOn).mono hsub
  have hin : A ∩ interior S ⊆ A ∩ S := inter_subset_inter_right A interior_subset
  have hopen : IsOpen (A ∩ interior S) := hA.inter isOpen_interior
  have hzero : EqOn (energyDensity Ω e S v) 0 (A ∩ interior S) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hopen (hcont.mono hin) continuousOn_const
    have hae := (lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp_aemeasurable
      ((hcont.mono hin).aemeasurable hopen.measurableSet))).1
      (show ∫⁻ x in A ∩ interior S, ENNReal.ofReal (energyDensity Ω e S v x) = 0 by
        rw [inter_comm, ← energyOn_eq_interior hS]
        exact h0)
    filter_upwards [hae, ae_restrict_mem hopen.measurableSet] with x hx hxA
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 hx)
      (h.energyDensity_nonneg hS hv (hsub (hin hxA)))
  intro x hx
  have hx0 : energyDensity Ω e S v x = 0 :=
    hzero.of_subset_closure hcont continuousOn_const hin (hS.inter_subset_closure hA) hx
  obtain ⟨c, hc, C, -, hbd⟩ := h.exists_density_bounds
  have hle := (hbd i S D v hS hv x (hsub hx)).1
  rw [hx0] at hle
  have hsq : ‖fderivWithin ℝ (e ∘ v) S x‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle hc) (sq_nonneg _)
  exact norm_eq_zero.1 (by simpa using hsq)

/-- **Without energy a curve is constant** on a convex open part of a side. -/
theorem IsCurveSetting.apply_eq_of_energyOn_eq_zero (h : IsCurveSetting L e Ω J)
    (hS : IsSideSet S) (hv : IsHolomorphicOn L (J i) S D v) (hA : IsOpen A) (hAc : Convex ℝ A)
    (hAD : A ⊆ D) (h0 : energyOn Ω e S v A = 0) {x y : ℝ × ℝ} (hx : x ∈ A ∩ S)
    (hy : y ∈ A ∩ S) : v x = v y := by
  have hd : DifferentiableOn ℝ (e ∘ v) (A ∩ S) :=
    ((hv.contDiffOn_embedding h.target.contMDiff).differentiableOn (by simp)).mono
      (inter_subset_inter_left S hAD)
  have hle : ‖(e ∘ v) y - (e ∘ v) x‖ ≤ 0 * ‖y - x‖ := by
    refine (hAc.inter hS.convex).norm_image_sub_le_of_norm_fderivWithin_le hd (fun z hz => ?_) hx hy
    rw [inter_comm A S, fderivWithin_inter (hA.mem_nhds hz.1),
      h.fderivWithin_eq_zero_of_energyOn_eq_zero hS hv hA hAD h0 z hz, norm_zero]
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact (h.target.isClosedEmbedding.injective hle).symm

/-- **Ghosts.**  A curve on a whole side has no energy exactly when it is constant. -/
theorem IsCurveSetting.energyOn_univ_eq_zero_iff (h : IsCurveSetting L e Ω J) (hS : IsSideSet S)
    (hv : IsHolomorphicOn L (J i) S univ v) :
    energyOn Ω e S v univ = 0 ↔ ∃ p, ∀ x ∈ S, v x = p := by
  refine ⟨fun h0 => ?_, fun ⟨p, hp⟩ => energyOn_eq_zero_of_eqOn_const hS.isClosed isOpen_univ
    fun x hx => hp x hx.1⟩
  obtain ⟨x₀, hx₀⟩ := hS.interior_nonempty
  exact ⟨v x₀, fun x hx => h.apply_eq_of_energyOn_eq_zero hS hv isOpen_univ convex_univ
    Subset.rfl h0 ⟨mem_univ _, hx⟩ ⟨mem_univ _, interior_subset hx₀⟩⟩

omit [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A reading about infinity of a map constant on a side takes that constant at `0` as well. -/
theorem apply_eq_of_planeInv_of_eqOn_const [T2Space X] (hS : IsCurveSide S)
    {v' : ℝ × ℝ → X} (hvv' : ∀ x, x ≠ 0 → v' x = v (planeInv x))
    (hc : ContinuousWithinAt v' S 0) (hp : ∀ x ∈ S, v x = p) : ∀ x ∈ S, v' x = p := by
  have hne : ∀ x ∈ S, x ≠ 0 → v' x = p := fun x hx hx0 => by
    rw [hvv' x hx0]
    exact hp _ ((planeInv_mem_iff hS x).2 hx)
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · have : (𝓝[S \ {0}] (0 : ℝ × ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by simpa using hS.zero_mem_closure_sdiff univ_mem)
    refine tendsto_nhds_unique (l := 𝓝[S \ {0}] (0 : ℝ × ℝ)) (hc.mono sdiff_subset).tendsto
      (Tendsto.congr' ?_ tendsto_const_nhds)
    exact eventually_of_mem self_mem_nhdsWithin fun y hy => (hne y hy.1 hy.2).symm
  · exact hne x hx hx0

omit [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- **Near a constant limit.**  Maps that converge near a closed part of a side and, read about
infinity, near `0`, to one constant, eventually carry that part and infinity near the constant. -/
theorem eventually_mapsTo_of_constant_limit (he : Topology.IsInducing e) (hS : IsCurveSide S)
    {K V V' : Set (ℝ × ℝ)} (hK : IsClosed K) (hKS : K ⊆ S) (hKV : K ⊆ V) (hV' : V' ∈ 𝓝 0)
    {v v' : ℕ → ℝ × ℝ → X} {w w' : ℝ × ℝ → X}
    (hvv' : ∀ n x, x ≠ 0 → v' n x = v n (planeInv x)) (hconv : TendstoSmoothlyOn e S V v w)
    (hconv' : TendstoSmoothlyOn e S V' v' w') (hw : ∀ x ∈ K, w x = p)
    (hw' : ContinuousWithinAt (e ∘ w') S 0) (hw'0 : w' 0 = p) {U : Set X} (hU : U ∈ 𝓝 p) :
    ∀ᶠ n in atTop, MapsTo (v n) K U ∧ v' n 0 ∈ U := by
  rw [he.nhds_eq_comap, mem_comap] at hU
  obtain ⟨U₀, hU₀, hU₀U⟩ := hU
  obtain ⟨η, hη, hηU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU₀
  have hmem : ∀ {x : X}, dist (e x) (e p) ≤ η → x ∈ U := fun hx =>
    hU₀U (hηU (mem_closedBall.2 hx))
  obtain ⟨R, hR⟩ := exists_eventually_dist_le_infinity hS hV' hvv' hconv' hw' hη
  have h0S : (0 : ℝ × ℝ) ∈ S := by rcases hS with rfl | rfl <;> simp [halfPlane]
  have hKR : IsCompact (K ∩ closedBall 0 R) := (isCompact_closedBall 0 R).inter_left hK
  have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKR).1
    ((hconv 0).mono fun x hx => ⟨hKV hx.1, hKS hx.1⟩)
  have hzero := (hconv' 0).tendsto_at ⟨mem_of_mem_nhds hV', h0S⟩
  filter_upwards [hR, Metric.tendstoUniformlyOn_iff.1 hunif η hη,
    Metric.tendsto_nhds.1 hzero η hη] with n hfar hnear h0
  refine ⟨fun x hx => hmem ?_, hmem ?_⟩
  · rcases le_total R ‖x‖ with hxR | hxR
    · exact hw'0 ▸ hfar x (hKS hx) hxR
    · have h1 := hnear x ⟨hx, mem_closedBall_zero_iff.2 hxR⟩
      simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,
        LinearIsometryEquiv.dist_map, hw x hx] at h1
      rw [dist_comm]
      exact h1.le
  · simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,
      LinearIsometryEquiv.dist_map, hw'0] at h0
    exact h0.le

variable {u : ℂ → X} {g : GL (Fin 2) ℂ}

omit [TopologicalSpace X] in
/-- The circle is the edge of the half plane with the point at infinity, under a transformation
that carries the half plane to the disc. -/
theorem MapsHalfSphere.mapsTo_sphere (hg : MapsHalfSphere g) {U : Set X}
    (hedge : ∀ x : ℝ × ℝ, x.1 = 0 → reparametrise u g (planePoint x) ∈ U)
    (hinf : reparametrise u g OnePoint.infty ∈ U) : MapsTo u (sphere 0 1) U := by
  intro w hw
  by_cases hne : g • (OnePoint.infty : OnePoint ℂ) = (w : OnePoint ℂ)
  · have h : reparametrise u g OnePoint.infty = u w := by
      rw [reparametrise, hne]
      rfl
    exact h ▸ hinf
  obtain ⟨hre, -, heq⟩ := hg.exists_preimage (sphere_subset_closedBall hw) hne
  have hedge' := hedge (Complex.equivRealProdCLM (mobiusMap g⁻¹ w)) (by
    refine le_antisymm (not_lt.1 fun hpos => ?_) (by simpa [Complex.equivRealProdCLM_apply] using hre)
    have hb := (hg.mem_ball_iff (hg.denom_ne_zero hre)).2
      (by simpa [Complex.equivRealProdCLM_apply] using hpos)
    rw [heq, mem_ball_zero_iff] at hb
    exact hb.ne (mem_sphere_zero_iff_norm.1 hw))
  simp only [planePoint, ContinuousLinearEquiv.symm_apply_apply] at hedge'
  exact heq ▸ hedge'

variable {J₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {ħ : ℝ}
  {F : ℕ → OnePoint ℂ → X} {E₀ : ℕ → ℝ} {w w' : ℝ × ℝ → X} {B : Finset (ℝ × ℝ)}
  {mass : ℝ × ℝ → ℝ}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- **A root that is constant, with no point of the edge among its points**: the discs, as maps
of the sphere, eventually carry the boundary of the half plane, infinity included, near it. -/
theorem IsRootLimit.eventually_mapsTo_boundary [T2Space X]
    (hR : IsRootLimit L e Ω J₀ ħ F E₀ w w' B mass) (he : Topology.IsInducing e)
    (hB : ∀ z ∈ B, 0 < z.1) (hw : ∀ x ∈ halfPlane, w x = p) {U : Set X} (hU : U ∈ 𝓝 p) :
    ∀ᶠ n in atTop,
      (∀ x : ℝ × ℝ, x.1 = 0 → F n (planePoint x) ∈ U) ∧ F n OnePoint.infty ∈ U := by
  have hKS : {x : ℝ × ℝ | x.1 = 0} ⊆ halfPlane := fun x hx =>
    ⟨mem_Ici.2 (show x.1 = 0 from hx).ge, mem_univ _⟩
  have h0S : (0 : ℝ × ℝ) ∈ halfPlane := hKS rfl
  have hc : ContinuousWithinAt w' halfPlane 0 := by
    simpa using hR.holomorphic_inv.contMDiffOn.continuousOn 0 ⟨mem_univ _, h0S⟩
  have hV' : (planeInv '' (B : Set (ℝ × ℝ)) \ {0})ᶜ ∈ 𝓝 (0 : ℝ × ℝ) :=
    (B.finite_toSet.image planeInv).sdiff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [eventually_mapsTo_of_constant_limit he (Or.inr rfl)
    (isClosed_eq continuous_fst continuous_const) hKS
    (fun x hx hxB => (hB x hxB).ne' hx) hV'
    (fun n x hx => by simpa using halfReading_mul_invGL_apply (F n) 1 hx) hR.tendsto
    hR.tendsto_inv (fun x hx => hw x (hKS hx))
    (he.continuous.continuousAt.comp_continuousWithinAt hc)
    (apply_eq_of_planeInv_of_eqOn_const (Or.inr rfl) hR.inv_eq hc hw 0 h0S) hU] with n hn
  exact ⟨fun x hx => by simpa [halfReading] using hn.1 hx,
    by simpa [halfReading, invGL_smul_planePoint_zero] using hn.2⟩

end Symplectic.GromovCompactness
