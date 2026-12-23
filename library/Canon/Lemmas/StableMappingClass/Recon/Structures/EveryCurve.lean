/-
Every smooth curve is the curve of a metric and fixed marks on a fixed surface.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.StableMappingClass.Moduli.Basic.Isomorphism
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Connected
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Genus
import Canon.Lemmas.StableMappingClass.Recon.Structures.ConformalMetric
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Lemmas.Surface.StandardHalfTurn
import Canon.Lemmas.Surface.StandardModel

/-!
# Every smooth curve is the curve of a metric

Fix an oriented closed surface of genus `g` and `n` distinct points on it.  By the classification
of surfaces and by moving points, every smooth curve of genus `g` with `n` marks is diffeomorphic
to it by a map preserving the orientation and the marks, so it is the curve of a metric with the
fixed marks.  As metrics form a convex set, the smooth curves form a path connected space.

## Main results

* `StableMappingClass.Recon.exists_diffeomorphism_curve`: the diffeomorphism.
* `StableMappingClass.Recon.exists_mk_structCurve_eq`: every smooth curve comes from a metric.
* `StableMappingClass.Recon.isPathConnected_compl_compactificationDivisor`: connectedness.
-/

open Complex Set Filter Topology Function Module Manifold
open StableMappingClass.Moduli (planeCoords contMDiffOn_planeCoords)
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X]
  (o : Manifold.Orientation (𝓡 2) X)

section RiemannSurface

variable [T2Space X] [PreconnectedSpace X] {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R]
  [RiemannSurface R]

/-- **An oriented closed surface is diffeomorphic to a Riemann surface of its type**, preserving
the orientation and carrying finitely many points to prescribed ones. -/
theorem exists_diffeomorphism_riemannSurface {G : ℕ} (hX : Surface.IsOfType X G 0 0)
    (hR : Surface.IsOfType R G 0 0) {ι : Type*} [Finite ι] {m₀ : ι → X} (hm₀ : Injective m₀)
    {q : ι → R} (hq : Injective q) :
    ∃ f : X ≃ₜ R, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ f.symm ∧
      (∀ x, 0 < (coordDeriv o (chartAt ℂ (f x) ∘ f) x).det) ∧ ∀ i, f (m₀ i) = q i := by
  have hmem : ∀ x : R, chartAt ℂ x x ∈ planeCoords.source := fun _ => mem_univ _
  let Y := Manifold.ModelChange planeCoords R hmem
  have : IsManifold (𝓡 2) ∞ Y := Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2)
    contMDiffOn_planeCoords.1 contMDiffOn_planeCoords.2 R hmem
  let Φ : R ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ Y := Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2)
    contMDiffOn_planeCoords.1 contMDiffOn_planeCoords.2 R hmem
  let L : ℂ ≃L[ℝ] Plane := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  set w₀ : _root_.Orientation ℝ Plane (Fin (finrank ℝ Plane)) :=
    (Manifold.Orientation.euclidean 2).toFun (0 : Plane)
  -- the charts of the curve orient the surface
  obtain ⟨oY, hoY⟩ := Manifold.Orientation.exists_of_sign (I := 𝓡 2) (M := Y) w₀ (fun _ => 1)
    fun x₀ => by
      filter_upwards [(chartAt Plane x₀).open_source.mem_nhds (mem_chart_source _ x₀)] with x hx
      let a : R := x
      let b : R := x₀
      have h := Moduli.det_tangentCoordChange_real_pos R (p := a) (q := b) (z := a)
        (mem_chart_source ℂ a) hx.1
      simp only [tangentCoordChange_def, one_mul, mfld_simps, fderivWithin_univ] at h ⊢
      change 0 < (fderiv ℝ (L ∘ (chartAt ℂ b ∘ (chartAt ℂ a).symm) ∘ L.symm)
        (L (chartAt ℂ a a))).det
      rw [L.comp_fderiv, L.symm.comp_right_fderiv, L.symm_apply_apply]
      exact h.trans_eq (LinearMap.det_conj
        ((fderiv ℝ (chartAt ℂ b ∘ (chartAt ℂ a).symm)
          (chartAt ℂ a a) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) L.toLinearEquiv).symm
  obtain ⟨e₀, he₀⟩ := Surface.exists_diffeomorph_of_isOfType o oY hX
    (hR.of_homeomorph Φ.toHomeomorph.symm)
  obtain ⟨φ, hφ, hφo, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq (I := 𝓡 2) (M := X)
    (by simp) (fun _ => BoundarylessManifold.isInteriorPoint) hm₀
    (y := fun i => e₀.symm (Φ (q i))) (e₀.symm.injective.comp (Φ.injective.comp hq))
  let e := φ.trans e₀
  have he : o.Preserves oY e := (hφo o).diffeomorph_trans he₀
  refine ⟨e.toHomeomorph.trans Φ.toHomeomorph.symm, Φ.symm.contMDiff.comp e.contMDiff,
    e.symm.contMDiff.comp Φ.contMDiff, fun x => ?_, fun i => ?_⟩
  · have hf : (chartAt ℂ ((e.toHomeomorph.trans Φ.toHomeomorph.symm) x) ∘
        (e.toHomeomorph.trans Φ.toHomeomorph.symm) : X → ℂ) =
          planeToComplex ∘ (extChartAt (𝓡 2) (e x) ∘ e) := funext fun y =>
      (planeToComplex.apply_symm_apply _).symm
    have hd : MDifferentiableAt (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) (e x) ∘ e) x :=
      (mdifferentiableAt_extChartAt (mem_chart_source Plane (e x))).comp x
        (e.mdifferentiable (by simp) x)
    have hD : (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (planeToComplex ∘ (extChartAt (𝓡 2) (e x) ∘ e)) x :
        Plane →L[ℝ] ℂ) = (planeToComplex : Plane →L[ℝ] ℂ).comp (planeDeriv e x) := by
      rw [mfderiv_comp x planeToComplex.differentiableAt.mdifferentiableAt hd, mfderiv_eq_fderiv,
        ContinuousLinearEquiv.fderiv, mfderiv_comp x
          (mdifferentiableAt_extChartAt (mem_chart_source Plane (e x)))
          (e.mdifferentiable (by simp) x), mfderiv_extChartAt_self]
      rfl
    rw [coordDeriv, hf, hD]
    have hs := (carriesOrientation_iff_sign_det w₀ _ _ _).1
      ((Manifold.Orientation.preserves_iff_carriesOrientation o oY e).1 he x)
    have hoe : (oY.toFun (e x) : _root_.Orientation ℝ Plane (Fin (finrank ℝ Plane))) = w₀ :=
      (hoY (e x)).trans (if_pos one_pos)
    have hmul : ∀ A B : ℂ →L[ℝ] ℂ, (A.comp B).det = A.det * B.det := fun A B =>
      LinearMap.det_comp (A : ℂ →ₗ[ℝ] ℂ) B
    set S := planeDeriv e x
    have hdetS : (((planeToComplex : Plane →L[ℝ] ℂ).comp S).comp
        (planeToComplex.symm : ℂ →L[ℝ] Plane)).det = S.det :=
      LinearMap.det_conj (S : Plane →ₗ[ℝ] Plane) planeToComplex.toLinearEquiv
    by_cases hsx : (o.toFun x : _root_.Orientation ℝ Plane (Fin (finrank ℝ Plane))) = w₀
    · rw [orientedModel, if_pos (show chartSign o x = 1 from Orientation.sign_of_eq hsx)]
      refine lt_of_lt_of_eq (sign_eq_one_iff.1 ?_) hdetS.symm
      change _ = _ * SignType.sign S.det at hs
      simp only [hoe, hsx, ↓reduceIte, one_mul] at hs
      exact hs.symm
    · have hneg : S.det < 0 := by
        refine sign_eq_neg_one_iff.1 ?_
        change _ = _ * SignType.sign S.det at hs
        simp only [hoe, ↓reduceIte] at hs
        split_ifs at hs with h'
        · exact absurd h' hsx
        · revert hs
          rcases SignType.sign S.det <;> decide
      rw [orientedModel, if_neg (show ¬ chartSign o x = 1 by
        intro h1
        unfold chartSign Manifold.Orientation.sign at h1
        split_ifs at h1 with h'
        · exact hsx h'
        · norm_num at h1)]
      change 0 < ((((planeToComplex : Plane →L[ℝ] ℂ).comp S).comp
        (planeToComplex.symm : ℂ →L[ℝ] Plane)).comp (conjCLE : ℂ →L[ℝ] ℂ)).det
      rw [hmul, hdetS, show (conjCLE : ℂ →L[ℝ] ℂ).det = -1 from det_conjAe]
      linarith
  · change Φ.symm (e₀ (φ (m₀ i))) = q i
    rw [hφ i, e₀.apply_symm_apply, Φ.symm_apply_apply]

end RiemannSurface

variable [T2Space X] [CompactSpace X] [ConnectedSpace X] {G n : ℕ}

/-- The genus of a curve without nodes is that of its carrier. -/
theorem isOfType_carrier_of_nodes_eq_zero (C : StableNodalCurve G n) (hC : C.nodes = 0) :
    Surface.IsOfType C.carrier G 0 0 := by
  have := C.compactSpace
  have := Moduli.connectedSpace_carrier_of_nodes_eq_zero C hC
  convert Moduli.isOfType_genus C.carrier using 1
  let : Unique (ConnectedComponents C.carrier) :=
    uniqueOfSubsingleton (ConnectedComponents.mk (Classical.arbitrary C.carrier))
  have h := C.genus_eq
  let e : {x // ConnectedComponents.mk x = (default : ConnectedComponents C.carrier)} ≃ₜ
      C.carrier :=
    (Homeomorph.setCongr (eq_univ_of_forall fun y =>
      Subsingleton.elim (ConnectedComponents.mk y) default)).trans (Homeomorph.Set.univ C.carrier)
  rw [finsum_unique, Nat.card_unique, hC, Moduli.genus_eq_of_homeomorph e] at h
  omega

omit [CompactSpace X] in
/-- **A smooth curve is diffeomorphic to the fixed surface** by a map preserving the orientation
and carrying the fixed marks to its marks. -/
theorem exists_diffeomorphism_curve (hX : Surface.IsOfType X G 0 0) {m₀ : Fin n → X}
    (hm₀ : Injective m₀) (C : StableNodalCurve G n) (hC : C.nodes = 0) :
    ∃ f : X ≃ₜ C.carrier, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ f.symm ∧
      (∀ x, 0 < (coordDeriv o (chartAt ℂ (f x) ∘ f) x).det) ∧ ∀ i, f (m₀ i) = C.mark i :=
  exists_diffeomorphism_riemannSurface o hX (isOfType_carrier_of_nodes_eq_zero C hC) hm₀
    C.injective_mark

/-- **Every smooth curve is the curve of a metric with the fixed marks.** -/
theorem exists_mk_structCurve_eq (hX : Surface.IsOfType X G 0 0) {m₀ : Fin n → X}
    (hm₀ : Injective m₀) (hst : 3 ≤ 2 * G + n) (C : StableNodalCurve G n) (hC : C.nodes = 0) :
    ∃ (g : MetricField X) (hg : IsMetric g), StableNodalCurve.Moduli.mk
        (structCurve o hg (Moduli.PolygonModel.genus_eq_of_isOfType hX) m₀ hm₀ hst) =
      StableNodalCurve.Moduli.mk C := by
  obtain ⟨f, hf, -, hdet, hmark⟩ := exists_diffeomorphism_curve o hX hm₀ C hC
  obtain ⟨g, hg, b, hb⟩ := exists_biholomorph_isothermalSurface o f hf hdet
  refine ⟨g, hg, Moduli.mk_eq_mk_iff.2 ⟨b, Moduli.isNodalIso_of_equiv (finCongr hC.symm)
    (fun k => Fin.elim0 k) fun i => ?_⟩⟩
  exact (hmark i).symm.trans (hb (m₀ i)).symm

omit [IsManifold (𝓡 2) ∞ X] [T2Space X] [CompactSpace X] in
/-- A surface has infinitely many points. -/
theorem infinite_surface : Infinite X := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have := (infinite_of_mem_nhds (extChartAt (𝓡 2) x x) (extChartAt_target_mem_nhds x)).image
    (extChartAt (𝓡 2) x).symm.injOn
  exact Set.infinite_univ_iff.1 (this.mono (subset_univ _))

omit o in
/-- A point of the moduli space off the divisor is the class of a curve without nodes, and
conversely. -/
theorem notMem_compactificationDivisor_iff {x : StableNodalCurve.Moduli G n} :
    x ∉ StableNodalCurve.compactificationDivisor G n ↔
      ∃ C : StableNodalCurve G n, C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x := by
  constructor
  · intro hx
    obtain ⟨C, rfl⟩ := Quot.exists_rep x
    exact ⟨C, Nat.eq_zero_of_not_pos fun h => hx ⟨C, rfl, h⟩, rfl⟩
  · rintro ⟨C, hC, rfl⟩ ⟨D, hD, hpos⟩
    obtain ⟨b, hb⟩ := Moduli.mk_eq_mk_iff.1 hD
    obtain ⟨σ, -⟩ := hb.exists_equiv
    exact (Fin.cast hC (σ ⟨0, hpos⟩)).elim0

include o in
/-- The smooth curves form a path connected set, given a surface of the genus. -/
theorem isPathConnected_compl_compactificationDivisor_of_isOfType
    (hX : Surface.IsOfType X G 0 0) (hst : 3 ≤ 2 * G + n) :
    IsPathConnected (StableNodalCurve.compactificationDivisor G n)ᶜ := by
  have := infinite_surface (X := X)
  let m₀ : Fin n → X := fun i => Infinite.natEmbedding X i
  have hm₀ : Injective m₀ := fun i j h => Fin.ext ((Infinite.natEmbedding X).injective h)
  have hgen := Moduli.PolygonModel.genus_eq_of_isOfType hX
  let cl : {g : MetricField X // IsMetric g} → StableNodalCurve.Moduli G n := fun g =>
    StableNodalCurve.Moduli.mk (structCurve o g.2 hgen m₀ hm₀ hst)
  have hcl : ∀ g, cl g ∈ (StableNodalCurve.compactificationDivisor G n)ᶜ := fun g =>
    notMem_compactificationDivisor_iff.2 ⟨_, rfl, rfl⟩
  obtain ⟨g₀, hg₀⟩ := exists_isMetricFamilyOn (X := X)
  refine ⟨cl ⟨g₀, hg₀ ℝ⟩, hcl _, fun {y} hy => ?_⟩
  obtain ⟨C, hC, rfl⟩ := notMem_compactificationDivisor_iff.1 hy
  obtain ⟨g₁, hg₁, hy⟩ := exists_mk_structCurve_eq o hX hm₀ hst C hC
  have h₁ : IsMetricFamilyOn (Icc (0 : ℝ) 1) fun _ => g₁ := hg₁.mono (subset_univ _)
  let γ : ℝ → MetricField X := fun p x => (1 - p) • g₀ x + p • g₁ x
  have h₀ : IsMetricFamilyOn (Icc (0 : ℝ) 1) fun _ => g₀ := (hg₀ ℝ).mono (subset_univ _)
  have hfam : IsMetricFamilyOn (Icc (0 : ℝ) 1) γ := h₀.convexCombination h₁ (t := fun p => p)
    contDiffOn_id (fun p hp => hp.1) (fun p hp => hp.2)
  have hmet : ∀ p : unitInterval, IsMetric (γ p) :=
    fun p => hfam.isMetric p.2
  have hc : Continuous fun p : unitInterval => cl ⟨γ p, hmet p⟩ :=
    continuous_mk_structCurve (P := unitInterval) (g := fun p => γ p)
      (m := fun _ : unitInterval => m₀) o (fun x₀ => hfam.continuousOn_subtype x₀) hmet hgen
      continuous_const (fun _ => hm₀) hst
  refine ⟨⟨⟨fun p => cl ⟨γ p, hmet p⟩, hc⟩, congrArg cl
      (Subtype.ext (a2 := ⟨g₀, hg₀ ℝ⟩) (funext fun x => ?_)),
    (congrArg cl (Subtype.ext (a2 := ⟨g₁, hg₁⟩) (funext fun x => ?_))).trans hy⟩, fun p => hcl _⟩
  · exact ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => by simp [γ]
  · exact ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => by simp [γ]

/-- **The smooth curves form a path connected space.** -/
theorem isPathConnected_compl_compactificationDivisor (hst : 3 ≤ 2 * G + n) :
    IsPathConnected (StableNodalCurve.compactificationDivisor G n)ᶜ := by
  have : CompactSpace (Surface.standard G) :=
    isCompact_iff_compactSpace.1 (Surface.StandardModel.isCompact_carrier G)
  have := Surface.Hyperelliptic.connectedSpace_standard G
  exact isPathConnected_compl_compactificationDivisor_of_isOfType (Surface.standardOrientation G)
    (Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)) hst

end StableMappingClass.Recon
