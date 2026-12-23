/-
Vector fields with the velocities of an embedded arc, and flows carrying a point along it.
-/
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Manifold.SlideAlongArc
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Fields and flows along embedded arcs

Let `γ` be a smooth curve in a manifold, possibly with boundary, whose restriction to a compact
interval is an injective immersion.  A smooth vector field supported in any given neighbourhood of
this arc has at every point of the arc its velocity.  If the arc consists of interior points, the
flow of such a field carries `γ 0` along the arc.

## Main results

* `TopologicalFour.exists_field_along_arc`: the field.
* `TopologicalFour.exists_flow_along_arc`: the flow.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace TopologicalFour

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {γ : ℝ → M} {a b : ℝ} {O : Set M}

omit [FiniteDimensional ℝ F] in
/-- Near one of its points, an embedded arc has a field with its velocities. -/
theorem exists_local_field_along_arc (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hd : ∀ t ∈ Icc a b, mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) ≠ 0) (hinj : InjOn γ (Icc a b))
    (hO : IsOpen O) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht₀O : γ t₀ ∈ O) :
    ∃ U ∈ 𝓝 (γ t₀), U ⊆ O ∧ ∃ X : (x : M) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) U ∧
      ∀ t ∈ Icc a b, γ t ∈ U → X (γ t) = mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) := by
  set x₀ := γ t₀
  set e := extChartAt I x₀
  have hJ : IsOpen (γ ⁻¹' (chartAt H x₀).source) :=
    (chartAt H x₀).open_source.preimage hγ.continuous
  set g : ℝ → F := e ∘ γ
  have hg : ContDiffOn ℝ ∞ g (γ ⁻¹' (chartAt H x₀).source) :=
    ((contMDiffOn_extChartAt (n := ∞)).comp hγ.contMDiffOn fun t ht => ht).contDiffOn
  have hgderiv : ∀ t, γ t ∈ (chartAt H x₀).source →
      deriv g t = (tangentCoordChange I (γ t) x₀ (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) : F) := by
    intro t ht
    rw [← SlideAlongArc.mfderiv_extChartAt_apply ht]
    have hc := mfderiv_comp t (g := e) (f := γ) (mdifferentiableAt_extChartAt ht)
      (hγ.mdifferentiableAt (by simp))
    rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
    exact DFunLike.congr_fun hc (1 : ℝ)
  have hsrc₀ : γ t₀ ∈ (chartAt H x₀).source := mem_chart_source H _
  have hg₀ : deriv g t₀ ≠ 0 := by
    rw [hgderiv t₀ hsrc₀]
    exact fun h0 => hd t₀ ht₀
      ((tangentCoordChange_self (I := I) (mem_extChartAt_source x₀)).symm.trans h0)
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hg₀
  set k : ℝ → ℝ := fun t => ℓ (g t)
  have hk : ContDiffOn ℝ ∞ k (γ ⁻¹' (chartAt H x₀).source) := ℓ.contDiff.comp_contDiffOn hg
  have hkd : ∀ t ∈ γ ⁻¹' (chartAt H x₀).source, HasDerivAt k (ℓ (deriv g t)) t := fun t ht =>
    ℓ.hasFDerivAt.comp_hasDerivAt t
      ((hg.differentiableOn (by simp) t ht).differentiableAt (hJ.mem_nhds ht)).hasDerivAt
  obtain ⟨P, hP, hPinj⟩ : ∃ P ∈ 𝓝 t₀, InjOn k P := by
    have hs : HasStrictFDerivAt k ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hℓ) :
        ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) t₀ := by
      refine ((hk.contDiffAt (hJ.mem_nhds hsrc₀)).hasStrictDerivAt (by simp)
        |>.congr_deriv (hkd t₀ hsrc₀).deriv).hasStrictFDerivAt.congr_fderiv ?_
      exact ContinuousLinearMap.ext_ring (by simp)
    exact ⟨_, hs.toOpenPartialHomeomorph k |>.open_source.mem_nhds
      hs.mem_toOpenPartialHomeomorph_source, (hs.toOpenPartialHomeomorph k).injOn⟩
  have hJ' : IsOpen (γ ⁻¹' (chartAt H x₀).source ∩ deriv k ⁻¹' {0}ᶜ) :=
    (hk.continuousOn_deriv_of_isOpen hJ (by simp)).isOpen_inter_preimage hJ
      isOpen_compl_singleton
  set G : Set ℝ := interior P ∩ (γ ⁻¹' (chartAt H x₀).source ∩ deriv k ⁻¹' {0}ᶜ)
  have hG : IsOpen G := isOpen_interior.inter hJ'
  have ht₀G : t₀ ∈ G := ⟨mem_interior_iff_mem_nhds.2 hP, hsrc₀, by
    show deriv k t₀ ∉ ({0} : Set ℝ)
    rw [(hkd t₀ hsrc₀).deriv]
    exact hℓ⟩
  have hGJ : G ⊆ γ ⁻¹' (chartAt H x₀).source := fun t ht => ht.2.1
  have hkinj : InjOn k G := hPinj.mono fun t ht => interior_subset ht.1
  obtain ⟨hkG, hσ⟩ := contDiffOn_invFunOn_of_bijective_fderiv hG (hk.mono hGJ) hkinj
    fun t ht => by
      have hne : deriv k t ≠ 0 := ht.2.2
      have hinj' : Injective (fderiv ℝ k t : ℝ →ₗ[ℝ] ℝ) := fun v w hvw => by
        have h1 : fderiv ℝ k t v = v * deriv k t := by
          rw [← smul_eq_mul, ← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
        have h2 : fderiv ℝ k t w = w * deriv k t := by
          rw [← smul_eq_mul, ← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
        exact mul_right_cancel₀ hne (h1.symm.trans ((show _ from hvw : fderiv ℝ k t v = _).trans h2))
      exact ⟨hinj', LinearMap.injective_iff_surjective.1 hinj'⟩
  have hbad : IsClosed (γ '' (Icc a b \ G)) :=
    ((isCompact_Icc.diff hG).image hγ.continuous).isClosed
  set U : Set M := (chartAt H x₀).source ∩ (fun x => ℓ (e x)) ⁻¹' (k '' G) ∩
    (O ∩ (γ '' (Icc a b \ G))ᶜ)
  have hcoord : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => ℓ (e x)) (chartAt H x₀).source :=
    ℓ.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt (n := ∞))
  have hU : IsOpen U := (hcoord.continuousOn.isOpen_inter_preimage (chartAt H x₀).open_source
    hkG).inter (hO.inter hbad.isOpen_compl)
  have hmem : γ t₀ ∈ U := ⟨⟨hsrc₀, mem_image_of_mem k ht₀G⟩, ht₀O, fun ⟨s, hs, he⟩ =>
    hs.2 (hinj hs.1 ht₀ he ▸ ht₀G)⟩
  set w : M → F := fun x => deriv g (invFunOn k G (ℓ (e x)))
  have hw : ContMDiffOn I 𝓘(ℝ, F) ∞ w U := by
    have h1 : ContDiffOn ℝ ∞ (deriv g) (γ ⁻¹' (chartAt H x₀).source) :=
      hg.deriv_of_isOpen hJ (by simp)
    exact (h1.comp hσ fun y hy => hGJ (invFunOn_mem hy)).contMDiffOn.comp
      (hcoord.mono fun x hx => hx.1.1) fun x hx => hx.1.2
  refine ⟨U, hU.mem_nhds hmem, fun x hx => hx.2.1,
    fun x => tangentCoordChange I x₀ x x (w x), ?_, fun t ht htU => ?_⟩
  · refine ((trivializationAt F (TangentSpace I) x₀).contMDiffOn_iff ?_).2
      ⟨contMDiffOn_id, hw.congr fun x hx => ?_⟩
    · intro x hx
      rw [Bundle.Trivialization.mem_source]
      exact hx.1.1
    · have h : x ∈ (extChartAt I x₀).source ∩ (extChartAt I x).source ∩
          (extChartAt I x₀).source := by
        simp only [extChartAt_source]
        exact ⟨⟨hx.1.1, mem_chart_source H _⟩, hx.1.1⟩
      exact (tangentCoordChange_comp (I := I) (v := w x) h).trans
        (tangentCoordChange_self (by rw [extChartAt_source]; exact hx.1.1))
  · have htG : t ∈ G := by
      by_contra h
      exact htU.2.2 ⟨t, ⟨ht, h⟩, rfl⟩
    have hσt : invFunOn k G (ℓ (e (γ t))) = t := hkinj.leftInvOn_invFunOn htG
    show tangentCoordChange I x₀ (γ t) (γ t) (w (γ t)) = _
    simp only [w]
    rw [hσt, hgderiv t htU.1.1]
    have h : γ t ∈ (extChartAt I (γ t)).source ∩ (extChartAt I x₀).source ∩
        (extChartAt I (γ t)).source := by
      simp only [extChartAt_source]
      exact ⟨⟨mem_chart_source H _, htU.1.1⟩, mem_chart_source H _⟩
    exact (tangentCoordChange_comp (I := I) h).trans
      (tangentCoordChange_self (mem_extChartAt_source _))

/-- **A field along an embedded arc**, supported in a given neighbourhood of the arc. -/
theorem exists_field_along_arc [SigmaCompactSpace M] (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hd : ∀ t ∈ Icc a b, mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) ≠ 0) (hinj : InjOn γ (Icc a b))
    (hO : IsOpen O) (hγO : MapsTo γ (Icc a b) O) :
    ∃ X : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) ∧
      (∀ x ∉ O, X x = 0) ∧ ∀ t ∈ Icc a b, X (γ t) = mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) := by
  let T : (x : M) → Set (TangentSpace I x) := fun x =>
    {v | (x ∉ O → v = 0) ∧ ∀ t ∈ Icc a b, γ t = x →
      (v : F) = (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : F)}
  have hT : ∀ x, Convex ℝ (T x) := by
    intro x v hv v' hv' α β _ _ hαβ
    refine ⟨fun hx => ?_, fun t ht htx => ?_⟩
    · rw [hv.1 hx, hv'.1 hx, smul_zero, smul_zero, add_zero]
    · show (α • (v : F) + β • (v' : F)) = _
      rw [hv.2 t ht htx, hv'.2 t ht htx]
      exact (add_smul α β (show F from mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))).symm.trans
        (by rw [hαβ, one_smul])
  have harc : IsClosed (γ '' Icc a b) := (isCompact_Icc.image hγ.continuous).isClosed
  have hloc : ∀ x : M, ∃ U ∈ 𝓝 x, ∃ X : (x : M) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) U ∧
      ∀ y ∈ U, X y ∈ T y := by
    intro x
    by_cases hx : x ∈ γ '' Icc a b
    · obtain ⟨t₀, ht₀, rfl⟩ := hx
      obtain ⟨U, hU, hUO, X, hX, hXv⟩ := exists_local_field_along_arc hγ hd hinj hO ht₀ (hγO ht₀)
      exact ⟨U, hU, X, hX, fun y hy => ⟨fun h => absurd (hUO hy) h, fun t ht hty => by
        subst hty
        exact hXv t ht hy⟩⟩
    · exact ⟨_, harc.isOpen_compl.mem_nhds hx, fun _ => 0,
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn,
        fun y hy => ⟨fun _ => rfl, fun t ht hty => (hy ⟨t, ht, hty⟩).elim⟩⟩
  obtain ⟨X, hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (TangentSpace I)
    (n := ⊤) T hT hloc
  exact ⟨fun x => X x, X.contMDiff, fun x hx => (hX x).1 hx, fun t ht => (hX _).2 t ht rfl⟩

/-- **A flow along an embedded arc** of interior points: it fixes the points outside a compact
set in the given neighbourhood and carries `γ 0` to `γ t` for the times of the arc. -/
theorem exists_flow_along_arc [SigmaCompactSpace M] (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hd : ∀ t ∈ Icc a b, mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) ≠ 0) (hinj : InjOn γ (Icc a b))
    (hint : ∀ t ∈ Icc a b, I.IsInteriorPoint (γ t)) (hO : IsOpen O)
    (hγO : MapsTo γ (Icc a b) O) (h0 : (0 : ℝ) ∈ Ioo a b) :
    ∃ Θ : ℝ → M → M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Θ p.1 p.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      (∀ t ∈ Ioo a b, Θ t (γ 0) = γ t) ∧
      ∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ t, ∀ x ∉ K, Θ t x = x := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between
    (isCompact_Icc.image (f := γ) hγ.continuous (s := Icc a b))
    (hO.inter (I.isOpen_interior (M := M) (n := ∞) (by simp)))
    (image_subset_iff.2 fun t ht => ⟨hγO ht, hint t ht⟩)
  obtain ⟨X, hX, hX0, hXv⟩ := exists_field_along_arc hγ hd hinj isOpen_interior
    fun t ht => hKL (mem_image_of_mem γ ht)
  obtain ⟨Θ, hΘ, hΘ0, -, hadd, hoff, -, horbit⟩ := exists_contMDiff_flow hX hL
    (fun x hx => (hLU hx).2) fun x hx => hX0 x fun h => hx (interior_subset h)
  refine ⟨Θ, hΘ, hΘ0, hadd, fun t ht => ?_, L, hL, fun x hx => (hLU hx).1, hoff⟩
  refine (horbit γ a b h0 (fun s hs => ?_) t ht).symm
  refine ((hγ.mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv ?_).hasMFDerivWithinAt
  refine ContinuousLinearMap.ext_ring ?_
  rw [hXv s (Ioo_subset_Icc_self hs)]
  exact (one_smul ℝ _).symm

end TopologicalFour
