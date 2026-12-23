import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.PatternRegion
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.TorusClassBasis
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.ProductLineOrientation
import Canon.Other.Proofs.Lemmas.Manifold.SeifertFibred
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.BoundaryTrace
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.InjectiveSurface
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ProductNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Regular
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic
import Canon.Other.Proofs.Lemmas.Manifold.Surface.AnnulusRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Examples
import Canon.Other.Proofs.Lemmas.Topology.CircleInjective
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# An annulus across the region of a pattern tube

Suppose the outer torus carries the fundamental group of the region between a pattern tube and the
boundary of its solid torus. A regular level of a map to the circle which is the angle on the outer
torus, compressed as far as possible, then has as component through a meridian an annulus, whose
other end is a meridian of the tube.

## Main definitions

* `Canon.CompanionTorus.IsPatternTube.outer`: the outer torus in the region.

## Main results

* `Canon.CompanionTorus.IsPatternTube.exists_annulusBand`: the annulus, thickened.
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

namespace CompanionTorus

variable {f : Circle × ℂ → Circle × ℂ}

/-- The boundary of the solid torus, in the region. -/
def IsPatternTube.outer (hf : IsPatternTube f) : C(Torus, patternRegion f) :=
  ⟨fun x => ⟨(x.1, (x.2 : ℂ)), ⟨(Circle.norm_coe x.2).le, fun ⟨p, _, hp⟩ =>
    (hf.norm_lt p).ne (by rw [hp]; exact Circle.norm_coe x.2)⟩⟩, by fun_prop⟩

@[simp] theorem IsPatternTube.coe_outer (hf : IsPatternTube f) (x : Torus) :
    (hf.outer x : Circle × ℂ) = (x.1, (x.2 : ℂ)) :=
  rfl

/-- A smooth map to the circle that is the angle off the range of the tube, and on its boundary
depends only on the point of the core. -/
theorem IsPatternTube.exists_circleMap (hf : IsPatternTube f) :
    ∃ G : Circle × ℂ → Circle, ContMDiff tubeModel (𝓡 1) ∞ G ∧ (∀ p ∉ range f, G p = p.1) ∧
      ∀ φ w, ‖w‖ = 1 → G (f (φ, w)) = (f (φ, 0)).1 := by
  classical
  let τ : ℂ → ℝ := fun w => Real.smoothTransition (‖w‖ ^ 2 - 2)
  have hτ : ContDiff ℝ ∞ τ :=
    Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const)
  let F : Circle × ℂ → Circle := fun q => (f (q.1, τ q.2 • q.2)).1
  have hF : ContMDiff tubeModel (𝓡 1) ∞ F :=
    contMDiff_fst.comp (hf.contMDiff.comp (contMDiff_fst.prodMk
      ((hτ.smul contDiff_id).contMDiff.comp contMDiff_snd)))
  set K := f '' (univ ×ˢ closedBall 0 2)
  let G : Circle × ℂ → Circle := fun p => if p ∈ K then F (invFun f p) else p.1
  have hG : ∀ q, G (f q) = F q := fun q => by
    by_cases hq : f q ∈ K
    · simp only [G, if_pos hq, leftInverse_invFun hf.isOpenEmbedding.injective q]
    · have hw : (2 : ℝ) < ‖q.2‖ := not_le.1 fun h =>
        hq ⟨q, ⟨trivial, mem_closedBall_zero_iff.2 h⟩, rfl⟩
      have h1 : τ q.2 = 1 := Real.smoothTransition.one_of_one_le (by nlinarith)
      simp [G, hq, F, h1]
  refine ⟨G, fun p => ?_, fun p hp => if_neg fun ⟨q, _, hq⟩ => hp ⟨q, hq⟩, fun φ w hw => ?_⟩
  · by_cases hp : p ∈ range f
    · obtain ⟨q, rfl⟩ := hp
      refine (hf.isLocalDiffeomorph q).contMDiffAt_comp_iff_o.1 ?_
      rw [show G ∘ f = F from funext hG]
      exact hF q
    · refine contMDiffAt_fst.congr_of_eventuallyEq ?_
      filter_upwards [(hf.isClosed_image_closedBall 2).isOpen_compl.mem_nhds
        fun ⟨q, _, hq⟩ => hp ⟨q, hq⟩] with y hy
      exact if_neg hy
  · have h0 : τ w = 0 := Real.smoothTransition.zero_of_nonpos (by rw [hw]; norm_num)
    simp [hG, F, h0]

/-- The region of a pattern tube is orientable. -/
theorem IsPatternTube.isOrientableManifold_patternRegion (hf : IsPatternTube f) :
    IsOrientableManifold 3 (patternRegion f) := by
  obtain ⟨cs, hM, -, hbd⟩ := hf.exists_isManifold_patternRegion
  have hX : IsTopologicalManifoldWithBoundary 3 (patternRegion f) :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  let O : TopologicalSpace.Opens (patternRegion f) :=
    ⟨Subtype.val ⁻¹' interior (patternRegion f), isOpen_interior.preimage continuous_subtype_val⟩
  have hsub : manifoldInterior 3 (patternRegion f) ⊆ (O : Set (patternRegion f)) := fun x hx => by
    have h1 : x ∉ manifoldBoundary 3 (patternRegion f) := fun h1 => h1 hx
    rw [hbd, mem_ofPred_eq, not_or] at h1
    show (x : Circle × ℂ) ∈ interior (patternRegion f)
    rw [hf.interior_patternRegion]
    refine ⟨x.2.1.lt_of_ne h1.1, fun ⟨p, ⟨_, hp⟩, hpx⟩ => h1.2 ?_⟩
    exact ⟨p, ⟨trivial, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hp)
      (not_lt.1 fun hlt => x.2.2 ⟨p, ⟨trivial, mem_ball_zero_iff.2 hlt⟩, hpx⟩))⟩, hpx⟩
  have hO : Nonempty O := by
    have : Nonempty (patternRegion f) := ⟨hf.outer 1⟩
    obtain ⟨x, hx⟩ := hX.dense_manifoldInterior.nonempty
    exact ⟨⟨x, hsub hx⟩⟩
  let j : O → Circle × ℂ := fun x => (x : patternRegion f)
  have hj : IsOpenEmbedding j := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    convert isOpen_interior (s := patternRegion f) using 1
    exact Set.ext fun p => ⟨fun ⟨x, hx⟩ => hx ▸ x.2,
      fun hp => ⟨⟨⟨p, interior_subset hp⟩, hp⟩, rfl⟩⟩
  refine isOrientableManifold_of_partialHomeomorph hX isOrientableManifold_circle_prod_complex
    ((O.openPartialHomeomorphSubtypeCoe hO).symm.trans (hj.toOpenPartialHomeomorph j))
    fun x hx => ?_
  simpa using hsub hx

/-- **The annulus.** If the outer torus carries the fundamental group of the region, a thickened
annulus, injective on fundamental groups, joins a meridian of the outer torus to a meridian of the
tube. -/
theorem IsPatternTube.exists_annulusBand (hf : IsPatternTube f)
    (hπ : ∀ x, Bijective (FundamentalGroup.map hf.outer x)) :
    ∃ (b : C((Circle × I) × ℝ, patternRegion f)) (u v : Circle), IsOpenEmbedding b ∧
      (∀ z r t, ‖(b ((z, r), t) : Circle × ℂ).2‖ = 1 ↔ r = 0) ∧
      (∀ z r t, (b ((z, r), t) : Circle × ℂ) ∈ f '' (univ ×ˢ sphere 0 1) ↔ r = 1) ∧
      range (fun z => (b ((z, 0), 0) : Circle × ℂ)) = {p | p.1 = u ∧ ‖p.2‖ = 1} ∧
      range (fun z => (b ((z, 1), 0) : Circle × ℂ)) = f '' ({v} ×ˢ sphere 0 1) ∧
      ∀ a, Injective (FundamentalGroup.map
        (⟨fun a => b (a, 0), by fun_prop⟩ : C(Circle × I, patternRegion f)) a) := by
  obtain ⟨cs, hM, hval, hbd⟩ := hf.exists_isManifold_patternRegion
  have : CompactSpace (patternRegion f) := isCompact_iff_compactSpace.1 hf.isCompact_patternRegion
  rw [manifoldBoundary_eq_boundary] at hbd
  obtain ⟨G, hG, hGout, hGin⟩ := hf.exists_circleMap
  -- the level
  let H : patternRegion f → Circle := fun x => G x
  have hH : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ H := hG.comp hval
  let U : Set (patternRegion f) := {x | H x ≠ -1}
  have hU : IsOpen U := isOpen_ne_fun hH.continuous continuous_const
  let h : patternRegion f → ℝ := fun x => Complex.arg (H x : ℂ)
  have hh : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ h U := fun x hx => by
    have hs : (H x : ℂ) ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h2 => hx ?_, Circle.coe_ne_zero _⟩
      rw [← Circle.exp_arg (H x), h2]
      exact Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
    have harg : ContDiffAt ℝ ∞ Complex.arg (H x : ℂ) := by
      refine ContDiffAt.congr_of_eventuallyEq (f := fun z : ℂ => (Complex.log z).im) ?_
        (.of_forall fun z => (Complex.log_im z).symm)
      exact Complex.imCLM.contDiff.contDiffAt.comp _
        ((Complex.contDiffAt_log hs).restrict_scalars ℝ)
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    exact (harg.contMDiffAt.comp x
      ((contMDiff_coe_sphere (n := 1)).comp hH).contMDiffAt).contMDiffWithinAt
  have hπ1 : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  have hlev : ∀ c ∈ Icc (-1 : ℝ) 1, ∀ x, x ∈ U ∧ h x = c ↔ H x = Circle.exp c :=
    fun c hc x => by
    refine ⟨fun hx => hx.2 ▸ (Circle.exp_arg _).symm, fun hx => ⟨fun h' => ?_, ?_⟩⟩
    · rw [hx] at h'
      have h2 := congrArg (fun z : Circle => Complex.arg (z : ℂ)) h'
      simp only [Circle.arg_exp (show -Real.pi < c by linarith [hc.1]) (by linarith [hc.2]),
        Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one] at h2
      linarith [hc.2]
    · show Complex.arg (H x : ℂ) = c
      rw [hx, Circle.arg_exp (by linarith [hc.1]) (by linarith [hc.2])]
  have hK : IsCompact (U ∩ h ⁻¹' Icc (-1) 1) := by
    rw [show U ∩ h ⁻¹' Icc (-1) 1 = H ⁻¹' (Circle.exp '' Icc (-1) 1) from ext fun x =>
      ⟨fun hx => ⟨h x, hx.2, Circle.exp_arg _⟩, fun ⟨c, hc, hcx⟩ => by
        obtain ⟨hxU, hxc⟩ := (hlev c hc x).2 hcx.symm
        exact ⟨hxU, show h x ∈ Icc _ _ by rw [hxc]; exact hc⟩⟩]
    exact ((isCompact_Icc.image Circle.exp.continuous).isClosed.preimage hH.continuous).isCompact
  obtain ⟨c, hc, hS₀⟩ := exists_isSmoothTwoSidedSurface_level hU hh
    (show (-1 : ℝ) < 1 by norm_num) hK
  obtain ⟨S, hS, hSb, hSi⟩ := hS₀.exists_isPi1Injective
  rw [manifoldBoundary_eq_boundary] at hSb
  set u := Circle.exp c
  have hc' : c ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hc
  have htr : ∀ x ∈ (𝓡∂ 3).boundary (patternRegion f), x ∈ S ↔ G x = u := fun x hx => by
    refine Iff.trans ⟨fun h' => (hSb.subset ⟨h', hx⟩).1, fun h' => (hSb.symm.subset ⟨h', hx⟩).1⟩ ?_
    exact hlev c hc' x
  have hbd' : ∀ x : patternRegion f, x ∈ (𝓡∂ 3).boundary (patternRegion f) ↔
      ‖(x : Circle × ℂ).2‖ = 1 ∨ (x : Circle × ℂ) ∈ f '' (univ ×ˢ sphere 0 1) := fun x => by
    rw [hbd]; rfl
  have hnot : ∀ p : Circle × ℂ, ‖p.2‖ = 1 → p ∉ range f := fun p hp ⟨q, hq⟩ =>
    (hf.norm_lt q).ne (hq ▸ hp)
  have houtS : ∀ x : patternRegion f, ‖(x : Circle × ℂ).2‖ = 1 →
      (x ∈ S ↔ (x : Circle × ℂ).1 = u) := fun x hx => by
    rw [htr x ((hbd' x).2 (.inl hx)), hGout _ (hnot _ hx)]
  -- the component of the meridian
  let F : C(Torus, patternRegion f) :=
    hf.outer.comp (Homeomorph.mulLeft ((u, 1) : Torus) : C(Torus, Torus))
  have hF : ∀ x : Torus, (F x : Circle × ℂ) = (u * x.1, (x.2 : ℂ)) := fun x => by simp [F]
  have hFb : Bijective (FundamentalGroup.map F 1) := by
    have hb := (hπ ((u, 1) * 1 : Torus)).comp
      (fundamentalGroup_map_bijective_of_homeomorph (Homeomorph.mulLeft ((u, 1) : Torus)) 1)
    exact (funext fun q => (fundamentalGroup_map_comp_apply hf.outer
      (Homeomorph.mulLeft ((u, 1) : Torus) : C(Torus, Torus)) 1 q)) ▸ hb
  let M : Set (patternRegion f) := range fun z => F (1, z)
  have hMS : M ⊆ S := by
    rintro _ ⟨z, rfl⟩
    exact (houtS _ (by simp [hF, Circle.norm_coe])).2 (by simp [hF])
  have hMout : ∀ x ∈ S, ‖(x : Circle × ℂ).2‖ = 1 → x ∈ M := fun x hx h1 =>
    ⟨⟨(x : Circle × ℂ).2, mem_sphere_zero_iff_norm.2 h1⟩, Subtype.ext (by
      rw [hF]; exact Prod.ext (by simpa using ((houtS x h1).1 hx).symm) rfl)⟩
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  set x₀ := F 1
  have hx₀ : x₀ ∈ M := ⟨1, rfl⟩
  set C := connectedComponentIn S x₀
  have hMC : M ⊆ C := (isPreconnected_range
    (F.continuous.comp (Continuous.prodMk_right 1))).subset_connectedComponentIn hx₀ hMS
  have hC : IsSmoothTwoSidedSurface C := hS.component x₀
  have hCi : IsPi1Injective C := hSi.connectedComponentIn x₀
  have : ConnectedSpace C :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 (hMS hx₀))
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.1.isCompact
  obtain ⟨hcl, U', h', hU', hh', hC', hreg'⟩ := id hC
  obtain ⟨-, -, d, -, hd, -, -, -, -, hd0, hdb⟩ :=
    IsSmoothTwoSidedSurface.exists_productNeighbourhood hcl hU' hh' hC' hreg'
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) (patternRegion f)
  have hCm := hC.isTopologicalManifoldWithBoundary
  -- it is orientable, with abelian group, hence an annulus
  have hor := hf.isOrientableManifold_patternRegion
  have : Nonempty (C × ℝ) := ⟨(⟨x₀, hMC hx₀⟩, 0)⟩
  let ρ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hρ0 : ρ 0 = ⟨0, by norm_num⟩ :=
    Subtype.ext (by simp [ρ, orderIsoIooNegOneOne, Set.codRestrict])
  have hCor : IsOrientableManifold 2 C := isOrientableManifold_two_of_prod_real hCm
    (hor.of_isOpenEmbedding (hd.comp ((Homeomorph.refl C).prodCongr ρ).isOpenEmbedding))
  let γ : C(Circle, C) := ⟨fun z => ⟨F (1, z), hMC ⟨z, rfl⟩⟩, by fun_prop⟩
  let ι : C(C, patternRegion f) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcomm : ∀ a b : FundamentalGroup C (γ 1), a * b = b * a := fun a b => by
    refine hCi _ ?_
    obtain ⟨a', ha⟩ := hFb.2 (FundamentalGroup.map ι _ a)
    obtain ⟨b', hb⟩ := hFb.2 (FundamentalGroup.map ι _ b)
    rw [map_mul, map_mul]
    show FundamentalGroup.map ι _ a * FundamentalGroup.map ι _ b =
      FundamentalGroup.map ι _ b * FundamentalGroup.map ι _ a
    rw [← ha, ← hb, ← map_mul, mul_comm_torus, map_mul]
  have : Nontrivial (FundamentalGroup C (γ 1)) := by
    refine ⟨curveClass γ, 1, fun h1 => ?_⟩
    have h2 : FundamentalGroup.map F 1 (torusBaseClass 1 0) = 1 := by
      have h3 : FundamentalGroup.mapOfEq F (show F 1 = F 1 from rfl) (torusBaseClass 1 0) =
          curveClass (ι.comp γ) :=
        mapOfEq_torusBaseClass F (ι.comp γ) 1 0 (fun z => by simp [torusCurve, ι, γ]) rfl
      rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl] at h3
      exact h3.trans ((fundamentalGroup_map_comp_apply ι γ 1 _).trans
        ((congrArg (FundamentalGroup.map ι (γ 1)) h1).trans (map_one _)))
    have h3 := (hFb.1 (h2.trans (map_one _).symm)).trans torusBaseClass_zero.symm
    exact one_ne_zero (torusBaseClass_inj.1 h3).1
  have hCb : (manifoldBoundary 2 C).Nonempty := ⟨⟨x₀, hMC hx₀⟩, (hC.mem_boundary_iff _).2 (by
    rw [manifoldBoundary_eq_boundary]
    exact (hbd' _).2 (.inl (by simp [x₀, hF])))⟩
  obtain ⟨ψ₀⟩ := hCor.nonempty_homeomorph_annulus_of_commute hCb hcomm
  -- the meridian at the lower end
  have hψ₀ : ∀ a, (ψ₀ a : patternRegion f) ∈ (𝓡∂ 3).boundary (patternRegion f) ↔
      a.2 = 0 ∨ a.2 = 1 := fun a => by
    rw [← manifoldBoundary_eq_boundary, ← hC.mem_boundary_iff,
      ← image_manifoldBoundary ψ₀, ψ₀.injective.mem_set_image, Annulus.mem_boundary_iff,
      Icc.coe_eq_zero, Icc.coe_eq_one]
  obtain ⟨ψ, hψ, hψm⟩ : ∃ ψ : Circle × I ≃ₜ C,
      (∀ a, (ψ a : patternRegion f) ∈ (𝓡∂ 3).boundary (patternRegion f) ↔ a.2 = 0 ∨ a.2 = 1) ∧
      ∃ z, (ψ (z, 0) : patternRegion f) = x₀ := by
    obtain ⟨⟨z, r⟩, hz⟩ := ψ₀.surjective ⟨x₀, hMC hx₀⟩
    have hr := (hψ₀ (z, r)).1 (by rw [hz]; exact (hbd' _).2 (.inl (by simp [x₀, hF])))
    rcases hr with rfl | rfl
    · exact ⟨ψ₀, hψ₀, z, congrArg Subtype.val hz⟩
    · refine ⟨((Homeomorph.refl Circle).prodCongr unitInterval.symmHomeomorph).trans ψ₀,
        fun a => ?_, z, ?_⟩
      · rw [Homeomorph.trans_apply, hψ₀]
        simp [or_comm, unitInterval.symm_eq_zero, unitInterval.symm_eq_one]
      · simp [hz]
  obtain ⟨z₀, hz₀⟩ := hψm
  let b : C((Circle × I) × ℝ, patternRegion f) :=
    ⟨fun q => d (ψ q.1, ρ q.2), hd.continuous.comp (by fun_prop)⟩
  have hb : IsOpenEmbedding b :=
    hd.comp (ψ.prodCongr ρ).isOpenEmbedding
  have hb0 : ∀ a, b (a, 0) = ψ a := fun a => by
    show d (ψ a, ρ 0) = _
    rw [hρ0]
    exact hd0 _
  -- each end lies on one torus
  let P : Set (patternRegion f) := {x | ‖(x : Circle × ℂ).2‖ = 1}
  let Q : Set (patternRegion f) := {x | (x : Circle × ℂ) ∈ f '' (univ ×ˢ sphere 0 1)}
  have hP : IsClosed P := isClosed_eq (by fun_prop) continuous_const
  have hQ : IsClosed Q := ((isCompact_univ.prod (isCompact_sphere _ _)).image
    hf.isOpenEmbedding.continuous).isClosed.preimage continuous_subtype_val
  have hPQ : ∀ x ∈ P, x ∉ Q := fun x hx ⟨q, _, hq⟩ => hnot _ hx ⟨q, hq⟩
  have hbb : ∀ z r t, b ((z, r), t) ∈ P ∪ Q ↔ r = 0 ∨ r = 1 := fun z r t =>
    (hbd' _).symm.trans ((hdb _ _).trans (hψ (z, r)))
  have hend : ∀ r : I, r = 0 ∨ r = 1 → ∀ T, T = P ∨ T = Q → ∀ z' t', b ((z', r), t') ∈ T →
      ∀ z t, b ((z, r), t) ∈ T := by
    intro r hr T hT z' t' hmem z t
    have hconn : IsPreconnected (range fun p : Circle × ℝ => b ((p.1, r), p.2)) :=
      isPreconnected_range (by fun_prop)
    have hsub : range (fun p : Circle × ℝ => b ((p.1, r), p.2)) ⊆ P ∪ Q :=
      range_subset_iff.2 fun p => (hbb _ _ _).2 hr
    have hdis : range (fun p : Circle × ℝ => b ((p.1, r), p.2)) ∩ (P ∩ Q) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x hx => hPQ x hx.2.1 hx.2.2
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hconn P Q hP hQ hsub hdis with h | h <;>
      rcases hT with rfl | rfl
    · exact h ⟨(z, t), rfl⟩
    · exact absurd hmem (hPQ _ (h ⟨(z', t'), rfl⟩))
    · exact absurd (h ⟨(z', t'), rfl⟩) (hPQ _ hmem)
    · exact h ⟨(z, t), rfl⟩
  have h0 : ∀ z t, b ((z, 0), t) ∈ P :=
    hend 0 (.inl rfl) P (.inl rfl) z₀ 0 (by rw [hb0, hz₀]; simp [P, x₀, hF])
  have hCS : ∀ a, b (a, 0) ∈ S := fun a =>
    hb0 a ▸ connectedComponentIn_subset S x₀ (ψ a).2
  have hM0 : range (fun z => b ((z, 0), 0)) = M := by
    refine Subset.antisymm (range_subset_iff.2 fun z => hMout _ (hCS _) (h0 z 0)) fun x hx => ?_
    obtain ⟨⟨z, r⟩, hz⟩ := ψ.surjective ⟨x, hMC hx⟩
    have hx' : b ((z, r), 0) = x := (hb0 _).trans (congrArg Subtype.val hz)
    have hxP : x ∈ P := by
      obtain ⟨w, rfl⟩ := hx
      simp [P, hF, Circle.norm_coe]
    rcases (hbb z r 0).1 (.inl (hx'.symm ▸ hxP)) with rfl | rfl
    · exact ⟨z, hx'⟩
    · exfalso
      have h1 : range (fun w => b ((w, 1), 0)) ⊆ M := range_subset_iff.2 fun w =>
        hMout _ (hCS _) (hend 1 (.inr rfl) P (.inl rfl) z 0 (hx'.symm ▸ hxP) w 0)
      -- the lower end already fills the meridian
      let g : Circle → Circle := fun w => ⟨(b ((w, 0), 0) : Circle × ℂ).2,
        mem_sphere_zero_iff_norm.2 (h0 w 0)⟩
      have hgi : Injective g := fun w w' hw => by
        have hu : ∀ w, (b ((w, 0), 0) : Circle × ℂ).1 = u := fun w =>
          (houtS _ (h0 w 0)).1 (hCS _)
        have := hb.injective (Subtype.ext (Prod.ext ((hu w).trans (hu w').symm)
          (congrArg Subtype.val hw)))
        simpa using this
      obtain ⟨w, hw⟩ := surjective_of_injective_circle (h := g) (by fun_prop) hgi
        ⟨(x : Circle × ℂ).2, mem_sphere_zero_iff_norm.2 hxP⟩
      have h2 : b ((w, 0), 0) = b ((z, 1), 0) := hx'.symm ▸ Subtype.ext (Prod.ext
        (((houtS _ (h0 w 0)).1 (hCS _)).trans ((houtS x hxP).1 (hMS hx)).symm)
        (congrArg Subtype.val hw))
      simpa using congrArg (fun q => q.1.2) (hb.injective h2)
  have h1 : ∀ z t, b ((z, 1), t) ∈ Q := by
    refine hend 1 (.inr rfl) Q (.inr rfl) 1 0 (((hbb 1 1 0).2 (.inr rfl)).resolve_left fun hP1 =>
      ?_)
    obtain ⟨w, hw⟩ := hM0.symm.subset (hMout _ (hCS _) hP1)
    simpa using congrArg (fun q => q.1.2) (hb.injective hw)
  -- the upper end is a meridian of the tube
  let e := hf.isOpenEmbedding.isEmbedding.toHomeomorph
  let q : Circle → Circle × ℂ := fun z =>
    e.symm ⟨b ((z, 1), 0), image_subset_range _ _ (h1 z 0)⟩
  have hqc : Continuous q := e.symm.continuous.comp (by fun_prop)
  have hfq : ∀ z, f (q z) = b ((z, 1), 0) := fun z => congrArg Subtype.val (e.apply_symm_apply _)
  have hq1 : ∀ z, ‖(q z).2‖ = 1 := fun z => by
    obtain ⟨p, ⟨_, hp⟩, hpx⟩ := h1 z 0
    rw [hf.isOpenEmbedding.injective ((hfq z).trans hpx.symm)]
    exact mem_sphere_zero_iff_norm.1 hp
  let A : Set Circle := {φ | (f (φ, 0)).1 = u}
  have hqA : ∀ z, (q z).1 ∈ A := fun z => by
    show _ = _
    rw [← hGin _ _ (hq1 z)]
    have := (htr _ ((hbd' _).2 (.inr (h1 z 0)))).1 (hCS (z, 1))
    rwa [← hfq] at this
  have hA : interior A = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun φ hφ => ?_
    let O : Set (patternRegion f) := Subtype.val ⁻¹' (f '' (interior A ×ˢ univ))
    have hO : IsOpen O := (hf.isOpenEmbedding.isOpenMap _
      (isOpen_interior.prod isOpen_univ)).preimage continuous_subtype_val
    have hsub : O ∩ (𝓡∂ 3).boundary (patternRegion f) ⊆ S := fun x ⟨⟨p, hp, hpx⟩, hx⟩ => by
      refine (htr x hx).2 ?_
      obtain ⟨p', ⟨_, hp'⟩, hpx'⟩ := ((hbd' x).1 hx).resolve_left fun h => hnot _ h ⟨p, hpx⟩
      obtain rfl := hf.isOpenEmbedding.injective (hpx'.trans hpx.symm)
      rw [← hpx, hGin _ _ (mem_sphere_zero_iff_norm.1 hp')]
      exact (interior_subset hp.1 : p'.1 ∈ A)
    have hx : f (φ, 1) ∈ patternRegion f := ⟨(hf.norm_lt _).le, fun ⟨p, ⟨_, hp⟩, hpx⟩ => by
      obtain rfl := hf.isOpenEmbedding.injective hpx
      simp at hp⟩
    exact eq_empty_iff_forall_notMem.1 (hS.inter_boundary_eq_empty hO hsub) ⟨_, hx⟩
      ⟨⟨(φ, 1), ⟨hφ, trivial⟩, rfl⟩, (hbd' _).2 (.inr ⟨(φ, 1), ⟨trivial, by simp⟩, rfl⟩)⟩
  have hJ : (range fun z => (q z).1).Subsingleton := subsingleton_circle_of_interior_eq_empty
    (isPreconnected_range hqc.fst)
    (subset_empty_iff.1 (hA ▸ interior_mono (range_subset_iff.2 hqA)))
  set v := (q 1).1
  have hv : ∀ z, (q z).1 = v := fun z => hJ ⟨z, rfl⟩ ⟨1, rfl⟩
  have hqv : range q = {v} ×ˢ sphere (0 : ℂ) 1 := by
    refine Subset.antisymm (range_subset_iff.2 fun z =>
      ⟨hv z, mem_sphere_zero_iff_norm.2 (hq1 z)⟩) fun p ⟨hp1, hp2⟩ => ?_
    let g : Circle → Circle := fun z => ⟨(q z).2, mem_sphere_zero_iff_norm.2 (hq1 z)⟩
    have hgi : Injective g := fun z z' h => by
      have := hb.injective (Subtype.ext ((hfq z).symm.trans ((congrArg f (Prod.ext
        ((hv z).trans (hv z').symm) (congrArg Subtype.val h))).trans (hfq z'))))
      simpa using this
    obtain ⟨z, hz⟩ := surjective_of_injective_circle (h := g) (by fun_prop) hgi ⟨p.2, hp2⟩
    exact ⟨z, Prod.ext ((hv z).trans hp1.symm) (congrArg Subtype.val hz)⟩
  refine ⟨b, u, v, hb, fun z r t => ⟨fun h => ?_, fun h => h ▸ h0 z t⟩,
    fun z r t => ⟨fun h => ?_, fun h => h ▸ h1 z t⟩, ?_, ?_, fun a => ?_⟩
  · exact ((hbb z r t).1 (.inl h)).resolve_right fun hr => hPQ _ h (hr ▸ h1 z t)
  · exact ((hbb z r t).1 (.inr h)).resolve_left fun hr => hPQ _ (hr ▸ h0 z t) h
  · rw [show (fun z => (b ((z, 0), 0) : Circle × ℂ)) = Subtype.val ∘ fun z => b ((z, 0), 0)
      from rfl, range_comp, hM0, ← range_comp]
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      simp [hF, Circle.norm_coe]
    · rintro ⟨hp1, hp2⟩
      refine ⟨⟨p.2, mem_sphere_zero_iff_norm.2 hp2⟩, ?_⟩
      show (F (1, _) : Circle × ℂ) = p
      rw [hF]
      exact Prod.ext ((mul_one u).trans hp1.symm) rfl
  · rw [show (fun z => (b ((z, 1), 0) : Circle × ℂ)) = f ∘ q from funext fun z => (hfq z).symm,
      range_comp, hqv]
  · rw [show (⟨fun a => b (a, 0), by fun_prop⟩ : C(Circle × I, patternRegion f)) =
      ι.comp (ψ : C(Circle × I, C)) from ContinuousMap.ext hb0]
    intro p p' hpp
    rw [fundamentalGroup_map_comp_apply, fundamentalGroup_map_comp_apply] at hpp
    exact (fundamentalGroup_map_bijective_of_homeomorph ψ a).1 (hCi _ hpp)

end CompanionTorus

end Canon

end
