/-
Coupons at a framed point do not depend on the embedded plane around it.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.RibbonGraph.Surface.CouponFunctor
import Canon.Lemmas.RibbonGraph.Surface.IsotopicEmbeddings
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.CentreShrink
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.JetFigure
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Embedded planes with the same framed point at the centre

A functor into the skein category of the plane whose values are single points at the centre of
the unit square, framed by the first coordinate direction, has the same composite with the
functors induced by two embeddings of the plane that carry this framed point to one framed point:
the embeddings are isotopic through embeddings that all do so, after both are shrunk to a small
disc, as their differentials at the centre can be interpolated linearly.

## Main statements

* `RibbonGraphB.SkeinCat.comp_induced_eq_of_isotopy`: isotopies that hold the framed point.
* `RibbonGraphB.SkeinCat.comp_induced_eq_of_jet`: embeddings with the same framed point.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace Filter
open scoped ContDiff Topology Manifold NNReal

universe w v u v' u'

noncomputable section

namespace RibbonGraphB

/-- The centre of the unit square framed by the first coordinate direction. -/
abbrev centreFramed : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  ⟨(1 / 2, 1 / 2), (1, 0)⟩

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]

/-- Linear maps of the plane that fix the first coordinate direction, interpolated with the
identity, are bounded below uniformly. -/
theorem exists_bound_interpolate_linear {R : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hR : R (1, 0) = (1, 0))
    (hdet : 0 < R.det) :
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < ((1 - t) • ContinuousLinearMap.id ℝ (ℝ × ℝ) + t • R).det) ∧
      ∃ b > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : ℝ × ℝ, b * ‖v‖ ≤ ‖(1 - t) • v + t • R v‖ := by
  have hdet' : ∀ t ∈ Icc (0 : ℝ) 1,
      0 < ((1 - t) • ContinuousLinearMap.id ℝ (ℝ × ℝ) + t • R).det := by
    intro t ht
    rw [det_plane] at hdet ⊢
    simp only [hR, one_mul, sub_zero, mul_zero] at hdet
    simp [hR]
    rcases ht.1.eq_or_lt with rfl | h0
    · norm_num
    · nlinarith [mul_pos h0 hdet, ht.2]
  refine ⟨hdet', ?_⟩
  obtain ⟨q, hq, hmin⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_sphere (0 : ℝ × ℝ) 1)).exists_isMinOn
      ((nonempty_Icc.2 zero_le_one).prod (NormedSpace.sphere_nonempty.2 zero_le_one))
      (f := fun q : ℝ × ℝ × ℝ => ‖(1 - q.1) • q.2 + q.1 • R q.2‖)
      (by fun_prop : Continuous _).continuousOn
  obtain ⟨ht, hv⟩ := hq
  have hv' : q.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [mem_sphere_zero_iff_norm.1 hv])
  have hb : 0 < ‖(1 - q.1) • q.2 + q.1 • R q.2‖ := by
    refine norm_pos_iff.2 fun h => hv' (injective_of_det_pos (hdet' _ ht) ?_)
    rw [map_zero]
    exact h
  refine ⟨_, hb, fun t ht v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hne
  · simp
  have hn := norm_pos_iff.2 hne
  have h := hmin (show (t, ‖v‖⁻¹ • v) ∈ Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℝ × ℝ) 1 from
    ⟨ht, mem_sphere_zero_iff_norm.2
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])⟩)
  have h' : ‖(1 - q.1) • q.2 + q.1 • R q.2‖ ≤
      ‖(1 - t) • ‖v‖⁻¹ • v + t • R (‖v‖⁻¹ • v)‖ := h
  rw [map_smul, smul_comm (1 - t), smul_comm t, ← smul_add, norm_smul (‖v‖⁻¹), norm_inv,
    norm_norm, ← div_eq_inv_mul, le_div_iff₀ hn] at h'
  exact h'

/-- Two embeddings of the plane with the same framed point at the centre differ near it by a map
of the plane that fixes this framed point and can be interpolated with the identity. -/
theorem exists_transition {φ ψ : ℝ × ℝ → N} (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ φ)
    (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ ψ) (hψi : Function.Injective ψ)
    (hψd : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ψ p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (hφd : 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) φ (1 / 2, 1 / 2) : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (hpt : φ (1 / 2, 1 / 2) = ψ (1 / 2, 1 / 2))
    (hvec : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) φ (1 / 2, 1 / 2) : ℝ × ℝ →L[ℝ] ℝ × ℝ) (1, 0) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ψ (1 / 2, 1 / 2) : ℝ × ℝ →L[ℝ] ℝ × ℝ) (1, 0)) :
    ∃ (ε : ℝ) (ρ : ℝ × ℝ → ℝ × ℝ), 0 < ε ∧
      ContDiffOn ℝ ∞ ρ (Metric.ball (1 / 2, 1 / 2) ε) ∧
      (∀ p ∈ Metric.ball ((1 / 2, 1 / 2) : ℝ × ℝ) ε, ψ (ρ p) = φ p) ∧
      ρ (1 / 2, 1 / 2) = (1 / 2, 1 / 2) ∧ fderiv ℝ ρ (1 / 2, 1 / 2) (1, 0) = (1, 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        InjOn (fun p => (1 - t) • p + t • ρ p) (Metric.ball (1 / 2, 1 / 2) ε) ∧
        ∀ p ∈ Metric.ball ((1 / 2, 1 / 2) : ℝ × ℝ) ε,
          0 < ((1 - t) • ContinuousLinearMap.id ℝ (ℝ × ℝ) + t • fderiv ℝ ρ p).det := by
  set p₀ : ℝ × ℝ := (1 / 2, 1 / 2) with hp₀
  have hsurj : ∀ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, Function.Injective L → Function.Surjective L :=
    fun L h => LinearMap.injective_iff_surjective.1 (show Function.Injective L.toLinearMap from h)
  have hL : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ ψ p₀ :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hψ y)
      ⟨injective_of_det_pos (hψd p₀), hsurj _ (injective_of_det_pos (hψd p₀))⟩
  set W := φ ⁻¹' hL.localInverse.source with hW
  have hWo : IsOpen W := hL.localInverse.open_source.preimage hφ.continuous
  have hp₀W : p₀ ∈ W := by
    rw [hW, mem_preimage, hpt]
    exact hL.localInverse_mem_source
  set ρ : ℝ × ℝ → ℝ × ℝ := hL.localInverse ∘ φ with hρ
  have hρs : ContDiffOn ℝ ∞ ρ W :=
    contMDiffOn_iff_contDiffOn.1 (hL.contmdiffOn_localInverse.comp hφ.contMDiffOn subset_rfl)
  have hψρ : ∀ p ∈ W, ψ (ρ p) = φ p := fun p hp => hL.localInverse_right_inv hp
  have hρ₀ : ρ p₀ = p₀ := hψi ((hψρ _ hp₀W).trans hpt)
  have hρd : DifferentiableAt ℝ ρ p₀ :=
    (hρs.differentiableOn (by simp)).differentiableAt (hWo.mem_nhds hp₀W)
  have hcomp : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) φ p₀ : ℝ × ℝ →L[ℝ] ℝ × ℝ) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ψ p₀ : ℝ × ℝ →L[ℝ] ℝ × ℝ).comp (fderiv ℝ ρ p₀) := by
    have e : φ =ᶠ[𝓝 p₀] ψ ∘ ρ := eventually_of_mem (hWo.mem_nhds hp₀W) fun p hp => (hψρ p hp).symm
    have h1 := e.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ))
    have h2 := mfderiv_comp p₀ ((hψ _).mdifferentiableAt (by simp)) hρd.mdifferentiableAt
    rw [mfderiv_eq_fderiv] at h2
    have h3 : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ψ (ρ p₀) : ℝ × ℝ →L[ℝ] ℝ × ℝ) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ψ p₀ := by rw [hρ₀]
    exact (h1.trans h2).trans (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L.comp (fderiv ℝ ρ p₀)) h3)
  have hR : fderiv ℝ ρ p₀ (1, 0) = (1, 0) := by
    refine injective_of_det_pos (hψd p₀) ?_
    exact (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (1, 0)) hcomp).symm.trans hvec
  have hRdet : 0 < (fderiv ℝ ρ p₀).det := by
    have h : 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ψ p₀ : ℝ × ℝ →L[ℝ] ℝ × ℝ).det *
        (fderiv ℝ ρ p₀).det := hφd.trans_eq ((congrArg ContinuousLinearMap.det hcomp).trans
      (LinearMap.det_comp _ _))
    exact pos_of_mul_pos_right h (hψd p₀).le
  obtain ⟨hLt, b, hb, hbound⟩ := exists_bound_interpolate_linear hR hRdet
  -- a ball where the linear approximation is good and the determinants stay positive
  obtain ⟨s, hs, happrox⟩ := ((hρs.contDiffAt (hWo.mem_nhds hp₀W)).hasStrictFDerivAt
    (by simp)).approximates_deriv_on_nhds
      (c := (⟨b / 2, by positivity⟩ : ℝ≥0)) (Or.inr (by show (0 : ℝ) < b / 2; positivity))
  have hcont : ContinuousAt (fderiv ℝ ρ) p₀ :=
    ((hρs.continuousOn_fderiv_of_isOpen hWo (by simp)).continuousAt (hWo.mem_nhds hp₀W))
  have hdets : ∀ᶠ p in 𝓝 p₀, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < ((1 - t) • ContinuousLinearMap.id ℝ (ℝ × ℝ) + t • fderiv ℝ ρ p).det := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hc : ContinuousAt (fun z : (ℝ × ℝ) × ℝ =>
        ((1 - z.2) • ContinuousLinearMap.id ℝ (ℝ × ℝ) + z.2 • fderiv ℝ ρ z.1)) (p₀, t) := by
      have := hcont.comp (x := (p₀, t)) continuousAt_fst
      exact ((continuousAt_const.sub continuousAt_snd).smul continuousAt_const).add
        (continuousAt_snd.smul this)
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp hc).eventually
      (lt_mem_nhds (hLt t ht))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem hs (hWo.mem_nhds hp₀W)) hdets)
  refine ⟨ε, ρ, hε, hρs.mono fun p hp => (hball hp).1.2, fun p hp => hψρ p (hball hp).1.2, hρ₀,
    hR, fun t ht => ⟨fun p hp q hq hpq => ?_, fun p hp => (hball hp).2 t ht⟩⟩
  have happ := happrox p (hball hp).1.1 q (hball hq).1.1
  have h1 := hbound t ht (p - q)
  have h2 : (1 - t) • (p - q) + t • fderiv ℝ ρ p₀ (p - q) =
      -(t • (ρ p - ρ q - fderiv ℝ ρ p₀ (p - q))) := by
    have h0 : (1 - t) • p + t • ρ p - ((1 - t) • q + t • ρ q) = 0 := sub_eq_zero.2 hpq
    simp only [smul_sub] at h0 ⊢
    linear_combination (norm := module) h0
  rw [h2, norm_neg, norm_smul, Real.norm_of_nonneg ht.1] at h1
  have h3 : b * ‖p - q‖ ≤ b / 2 * ‖p - q‖ :=
    h1.trans ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans happ)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (p - q)]))

variable [IsOrientedAtlas N] [T2Space N] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {D : Type u'} [Category.{v'} D] {Φ : D ⥤ SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)}
  {W : Opens N}

namespace SkeinCat

omit [T2Space N] in
theorem induced_congr {f g : ℝ × ℝ → N} (h : f = g) (hf : ∀ p ∈ (⊤ : Opens (ℝ × ℝ)), f p ∈ W)
    (hfi : InjOn f (⊤ : Opens (ℝ × ℝ)))
    (hfd : ∀ p ∈ (⊤ : Opens (ℝ × ℝ)),
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (hg : ∀ p ∈ (⊤ : Opens (ℝ × ℝ)), g p ∈ W) (hgi : InjOn g (⊤ : Opens (ℝ × ℝ)))
    (hgd : ∀ p ∈ (⊤ : Opens (ℝ × ℝ)),
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    induced k θ (C := C) f hf hfi hfd = induced k θ g hg hgi hgd := by
  subst h
  rfl

/-- An isotopy that holds the framed centre gives equal composites. -/
theorem comp_induced_eq_of_isotopy
    (hΦ : ∀ d, ∃ (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C) (a : C × Bool),
      Φ.obj d = obj k θ X ∧ X.pts = {(centreFramed, a)})
    {f : ℝ → ℝ × ℝ → N} (hf : IsEmbeddingIsotopy f ⊤ W)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (f t))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p,
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f t) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (hpt : ∀ t ∈ Icc (0 : ℝ) 1, f t (1 / 2, 1 / 2) = f 0 (1 / 2, 1 / 2))
    (hvec : ∀ t ∈ Icc (0 : ℝ) 1,
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f t) (1 / 2, 1 / 2) : ℝ × ℝ →L[ℝ] ℝ × ℝ) (1, 0) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f 0) (1 / 2, 1 / 2) : ℝ × ℝ →L[ℝ] ℝ × ℝ) (1, 0)) :
    Φ ⋙ induced k θ (f 0) (hf.mapsTo 0 (left_mem_Icc.2 zero_le_one))
        (hi 0 (left_mem_Icc.2 zero_le_one)).injOn
        (fun p _ => hd 0 (left_mem_Icc.2 zero_le_one) p) =
      Φ ⋙ induced k θ (f 1) (hf.mapsTo 1 (right_mem_Icc.2 zero_le_one))
        (hi 1 (right_mem_Icc.2 zero_le_one)).injOn
        fun p _ => hd 1 (right_mem_Icc.2 zero_le_one) p := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set ι := inducedIsoOfIsotopy k θ hf (hi 0 h0) (hi 1 h1) (hd 0 h0) (hd 1 h1) with hι
  have hid : ∀ d, ∃ e, ι.hom.app (Φ.obj d) = eqToHom e := fun d => by
    obtain ⟨X, a, hX, hpts⟩ := hΦ d
    rw [hX]
    have htop : hf.image h1 X = hf.image h0 X := SurfaceBoundary.ext_pts (by
      rw [IsEmbeddingIsotopy.image, IsEmbeddingIsotopy.image]
      show _ '' X.pts = _ '' X.pts
      rw [hpts, image_singleton, image_singleton]
      refine congrArg (fun x => ({x} : Set _)) (Prod.ext ?_ rfl)
      exact TotalSpace.ext (hpt 1 h1) (heq_of_eq (hvec 1 h1)))
    have hdiag : Arrow.mk (trackIso k θ hf X).hom = Arrow.mk (𝟙 (obj k θ (hf.image h0 X))) :=
      Eq.trans (arrow_mk_homMk_eq_of_figure_eq k θ rfl htop
          (SurfaceDiagram.figure_mapLevel_verticals_congr hf hf (isLevelChange_const h0)
            isLevelChange_time hpts hpts (fun s => (hpt _ (traced.time_mem_Icc s)).symm)
            (fun s => (hvec _ (traced.time_mem_Icc s)).symm)))
        (congrArg Arrow.mk (homMk_mapLevel_const_verticals k θ hf h0 X))
    refine ⟨(induced_obj k θ (f 0) (hf.contMDiff_apply 0) (hi 0 h0) (hd 0 h0)
      (hf.mapsTo 0 h0) X).trans ((congrArg (obj k θ) htop.symm).trans
        (induced_obj k θ (f 1) (hf.contMDiff_apply 1) (hi 1 h1) (hd 1 h1)
          (hf.mapsTo 1 h1) X).symm), ?_⟩
    rw [hι, inducedIsoOfIsotopy_hom_app,
      eq_eqToHom_comp_of_arrow_mk_eq hdiag rfl (congrArg (obj k θ) htop)]
    simp only [eqToHom_trans, eqToHom_refl, Category.id_comp]
  refine CategoryTheory.Functor.ext (fun d => (hid d).choose) fun d d' g => ?_
  obtain ⟨e, he⟩ := hid d
  obtain ⟨e', he'⟩ := hid d'
  have hn := ι.hom.naturality (Φ.map g)
  rw [he, he'] at hn
  simp only [Functor.comp_map]
  rw [← Category.assoc, ← hn, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- **Jet independence.** Embeddings of the plane with the same framed centre give equal
composites. -/
theorem comp_induced_eq_of_jet
    (hΦ : ∀ d, ∃ (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C) (a : C × Bool),
      Φ.obj d = obj k θ X ∧ X.pts = {(centreFramed, a)})
    {φ ψ : ℝ × ℝ → N} (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ φ)
    (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ ψ) (hφi : Function.Injective φ)
    (hψi : Function.Injective ψ)
    (hφd : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) φ p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (hψd : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ψ p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (hφW : ∀ p, φ p ∈ W) (hψW : ∀ p, ψ p ∈ W) (hpt : φ (1 / 2, 1 / 2) = ψ (1 / 2, 1 / 2))
    (hvec : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) φ (1 / 2, 1 / 2) : ℝ × ℝ →L[ℝ] ℝ × ℝ) (1, 0) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ψ (1 / 2, 1 / 2) : ℝ × ℝ →L[ℝ] ℝ × ℝ) (1, 0)) :
    Φ ⋙ induced k θ φ (fun p _ => hφW p) hφi.injOn (fun p _ => hφd p) =
      Φ ⋙ induced k θ ψ (fun p _ => hψW p) hψi.injOn fun p _ => hψd p := by
  obtain ⟨ε, ρ, hε, hρs, hψρ, hρ₀, hρe, hρt⟩ :=
    exists_transition hφ hψ hψi hψd (hφd _) hpt hvec
  set c := ε⁻¹ with hc
  have hball : ∀ p, centreShrink c p ∈ Metric.ball ((1 / 2, 1 / 2) : ℝ × ℝ) ε := fun p =>
    Metric.mem_ball.2 (dist_centreShrink_lt hε le_rfl p)
  -- shrinking either embedding
  have shrink : ∀ (χ : ℝ × ℝ → N) (hχ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ χ)
      (hi : Function.Injective χ)
      (hd : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) χ p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
      (hW : ∀ p, χ p ∈ W) (hs : Function.Injective (χ ∘ centreShrink c))
      (hsd : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (χ ∘ centreShrink c) p :
        ℝ × ℝ →L[ℝ] ℝ × ℝ).det),
      Φ ⋙ induced k θ χ (fun p _ => hW p) hi.injOn (fun p _ => hd p) =
        Φ ⋙ induced k θ (χ ∘ centreShrink c) (fun p _ => hW _) hs.injOn fun p _ => hsd p := by
    intro χ hχ hi hd hW hs hsd
    have hdet : ∀ a p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (χ ∘ centreShrink a) p :
        ℝ × ℝ →L[ℝ] ℝ × ℝ).det := fun a p => by
      rw [det_mfderiv_comp (hχ.mdifferentiableAt (by simp))
        ((contMDiff_centreShrink a).mdifferentiableAt (by simp))]
      exact mul_pos (hd _) (det_mfderiv_centreShrink_pos a p)
    have hf : IsEmbeddingIsotopy (fun t => χ ∘ centreShrink (t * c)) ⊤ W :=
      { contMDiff := hχ.comp (contDiff_uncurry_centreShrink.contMDiff.comp
          (((contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))).mul
            contMDiff_const).prodMk_space contMDiff_snd))
        mapsTo := fun t _ p _ => hW _
        injOn := fun t _ => (hi.comp (injective_centreShrink _)).injOn
        det_pos := fun t _ p _ => hdet _ p }
    have hv : ∀ a, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (χ ∘ centreShrink a) (1 / 2, 1 / 2) :
        ℝ × ℝ →L[ℝ] ℝ × ℝ) (1, 0) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) χ (1 / 2, 1 / 2) : ℝ × ℝ →L[ℝ] ℝ × ℝ) (1, 0) :=
      fun a => by
      have h := mfderiv_comp (1 / 2, 1 / 2) (hχ.mdifferentiableAt (by simp))
        ((contMDiff_centreShrink a).mdifferentiableAt (by simp))
      have h' : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) χ (centreShrink a (1 / 2, 1 / 2)) :
          ℝ × ℝ →L[ℝ] ℝ × ℝ) = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) χ (1 / 2, 1 / 2) := by
        rw [centreShrink_centre]
      exact ((congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (1, 0)) h).trans
        (congrArg₂ (fun (L L' : ℝ × ℝ →L[ℝ] ℝ × ℝ) => L (L' (1, 0))) h'
          (mfderiv_centreShrink_centre a)))
    have key := comp_induced_eq_of_isotopy k θ hΦ hf
      (fun t _ => hi.comp (injective_centreShrink _)) (fun t _ => hdet _)
      (fun t _ => by simp only [Function.comp_apply, centreShrink_centre])
      (fun t _ => (hv _).trans (hv _).symm)
    rw [induced_congr k θ (f := χ ∘ centreShrink (0 * c)) (g := χ) (by simp) _ _ _
      (fun p _ => hW p) hi.injOn (fun p _ => hd p)] at key
    rw [key]
    exact congrArg (Φ ⋙ ·) (induced_congr k θ (by rw [one_mul]) _ _ _ _ _ _)
  have hsi : ∀ {χ : ℝ × ℝ → N}, Function.Injective χ → Function.Injective (χ ∘ centreShrink c) :=
    fun h => h.comp (injective_centreShrink c)
  have hsd : ∀ {χ : ℝ × ℝ → N}, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ χ →
      (∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) χ p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) →
      ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (χ ∘ centreShrink c) p :
        ℝ × ℝ →L[ℝ] ℝ × ℝ).det := fun hχ hd p => by
    rw [det_mfderiv_comp (hχ.mdifferentiableAt (by simp))
      ((contMDiff_centreShrink c).mdifferentiableAt (by simp))]
    exact mul_pos (hd _) (det_mfderiv_centreShrink_pos c p)
  rw [shrink φ hφ hφi hφd hφW (hsi hφi) (hsd hφ hφd),
    shrink ψ hψ hψi hψd hψW (hsi hψi) (hsd hψ hψd)]
  -- the interpolation of the two shrunk embeddings
  set h : ℝ → ℝ × ℝ → ℝ × ℝ :=
    fun t p => (1 - t) • centreShrink c p + t • ρ (centreShrink c p) with hh
  have hη : ContDiff ℝ ∞ (centreShrink c) :=
    contDiff_uncurry_centreShrink.comp (contDiff_const.prodMk contDiff_id)
  have hρη : ContDiff ℝ ∞ (ρ ∘ centreShrink c) := hρs.comp_contDiff hη hball
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : ℝ × (ℝ × ℝ) => h z.1 z.2) :=
    ((contDiff_const.sub contDiff_fst).smul (hη.comp contDiff_snd)
      |>.add (contDiff_fst.smul (hρη.comp contDiff_snd))).contMDiff.comp
        ((contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))).prodMk_space contMDiff_snd)
  have hder : ∀ t p, HasFDerivAt (h t)
      (((1 - t) • ContinuousLinearMap.id ℝ (ℝ × ℝ) + t • fderiv ℝ ρ (centreShrink c p)).comp
        (fderiv ℝ (centreShrink c) p)) p := fun t p => by
    have hr : HasFDerivAt (fun q => ρ (centreShrink c q))
        ((fderiv ℝ ρ (centreShrink c p)).comp (fderiv ℝ (centreShrink c) p)) p :=
      ((hρs.differentiableOn (by simp)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hball p))).hasFDerivAt.comp p
          ((hη.differentiable (by simp) p).hasFDerivAt)
    exact (((hη.differentiable (by simp) p).hasFDerivAt.const_smul (1 - t)).add
      (hr.const_smul t)).congr_fderiv (by ext <;> simp)
  have hinj : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (ψ ∘ h t) := fun t ht p q e =>
    injective_centreShrink c ((hρt t ht).1 (hball p) (hball q) (hψi e))
  have hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p,
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ψ ∘ h t) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det :=
    fun t ht p => by
    rw [det_mfderiv_comp (hψ.mdifferentiableAt (by simp))
      (hder t p).hasMFDerivAt.mdifferentiableAt]
    refine mul_pos (hψd _) ?_
    refine lt_of_lt_of_eq ?_ (congrArg ContinuousLinearMap.det
      (hder t p).hasMFDerivAt.mfderiv.symm)
    refine lt_of_lt_of_eq (mul_pos ((hρt t ht).2 _ (hball p)) ?_) (LinearMap.det_comp _ _).symm
    exact lt_of_lt_of_eq (det_mfderiv_centreShrink_pos c p)
      (congrArg ContinuousLinearMap.det mfderiv_eq_fderiv)
  have hf : IsEmbeddingIsotopy (fun t => ψ ∘ h t) ⊤ W :=
    { contMDiff := hψ.comp hsm
      mapsTo := fun t _ p _ => hψW _
      injOn := fun t ht => (hinj t ht).injOn
      det_pos := fun t ht p _ => hdet t ht p }
  have hv : ∀ t, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ψ ∘ h t) (1 / 2, 1 / 2) :
      ℝ × ℝ →L[ℝ] ℝ × ℝ) (1, 0) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ψ (1 / 2, 1 / 2) : ℝ × ℝ →L[ℝ] ℝ × ℝ) (1, 0) := fun t => by
    have h₁ := mfderiv_comp (1 / 2, 1 / 2) (hψ.mdifferentiableAt (by simp))
      (hder t (1 / 2, 1 / 2)).hasMFDerivAt.mdifferentiableAt
    have h₂ : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ψ (h t (1 / 2, 1 / 2)) :
        ℝ × ℝ →L[ℝ] ℝ × ℝ) = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ψ (1 / 2, 1 / 2) := by
      have e : h t (1 / 2, 1 / 2) = (1 / 2, 1 / 2) := by
        simp only [hh, centreShrink_centre, hρ₀]
        rw [← add_smul, sub_add_cancel, one_smul]
      rw [e]
    refine ((congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (1, 0)) h₁).trans
      (congrArg₂ (fun (L L' : ℝ × ℝ →L[ℝ] ℝ × ℝ) => L (L' (1, 0))) h₂
        (hder t (1 / 2, 1 / 2)).hasMFDerivAt.mfderiv)).trans (congrArg _ ?_)
    have hs : fderiv ℝ (centreShrink c) (1 / 2, 1 / 2) (1, 0) = (1, 0) :=
      congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (1, 0))
        (mfderiv_eq_fderiv.symm.trans (mfderiv_centreShrink_centre c))
    simp only [ContinuousLinearMap.comp_apply, hs, centreShrink_centre, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, hρe]
    rw [← add_smul, sub_add_cancel, one_smul]
  have key := comp_induced_eq_of_isotopy k θ hΦ hf hinj hdet
    (fun t _ => by
      simp only [Function.comp_apply, hh, centreShrink_centre, hρ₀]
      rw [← add_smul, sub_add_cancel, one_smul, ← add_smul, sub_add_cancel, one_smul])
    (fun t _ => (hv t).trans (hv 0).symm)
  rw [induced_congr k θ (f := ψ ∘ h 0) (g := ψ ∘ centreShrink c)
      (by funext p; simp [hh]) _ _ _ (fun p _ => hψW _) (hsi hψi).injOn
      (fun p _ => hsd hψ hψd p),
    induced_congr k θ (f := ψ ∘ h 1) (g := φ ∘ centreShrink c)
      (by funext p; simp [hh, hψρ _ (hball p)]) _ _ _ (fun p _ => hφW _) (hsi hφi).injOn
      (fun p _ => hsd hφ hφd p)] at key
  exact key.symm

end SkeinCat

end RibbonGraphB

end
