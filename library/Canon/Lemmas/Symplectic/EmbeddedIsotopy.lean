/-
Exact Hamiltonian isotopies of an embedded symplectic manifold.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler
import Canon.Lemmas.ComplementaryLemmas.Cotangent.VectorField
import Canon.Lemmas.Manifold.DifferentialForm.AmbientExtension

/-!
# Exact Hamiltonian isotopies of an embedded symplectic manifold

A symplectic manifold that is embedded in a Hermitian vector space, so that its form is the
restriction of that of the space, has the same exact Hamiltonian isotopies as its image.

## Main results

* `EmbeddedKahler.mem_tangent_range_iff_mfderiv`: the tangent spaces of the image.
* `EmbeddedKahler.isExactHamiltonianIsotopy_range_iff`: the isotopies.
-/

open Filter Function Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedKahler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {I : ModelWithCorners ℝ E₀ H₀} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H₀ M] [IsManifold I ∞ M] {ι : M → E}

omit [IsManifold I ∞ M] in
/-- A smooth left inverse of an embedding near a point inverts its differential there. -/
theorem exists_leftInverse_mfderiv (hι : IsSmoothEmbedding I 𝓘(ℝ, E) ∞ ι) (x : M) :
    ∃ U ∈ 𝓝 (ι x), ∃ r : E → M, ContMDiffOn 𝓘(ℝ, E) I ∞ r U ∧ (∀ y, ι y ∈ U → r (ι y) = y) ∧
      ∀ a, mfderiv 𝓘(ℝ, E) I r (ι x) (mfderiv I 𝓘(ℝ, E) ι x a) = a := by
  obtain ⟨U, hU, r, hr, hre⟩ := hι.exists_localLeftInverse x
  refine ⟨U, hU, r, hr, hre, fun a => ?_⟩
  have h1 : MDifferentiableAt 𝓘(ℝ, E) I r (ι x) := (hr.contMDiffAt hU).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I 𝓘(ℝ, E) ι x := (hι.contMDiff x).mdifferentiableAt (by simp)
  have h3 : r ∘ ι =ᶠ[𝓝 x] id :=
    (hι.contMDiff.continuous.continuousAt.eventually_mem hU).mono fun y hy => hre y hy
  have h4 := mfderiv_comp x h1 h2
  rw [h3.mfderiv_eq] at h4
  exact (DFunLike.congr_fun h4 a).symm.trans (DFunLike.congr_fun (mfderiv_id (I := I) (x := x)) a)

omit [IsManifold I ∞ M] in
/-- The tangent spaces of the image of an embedding are the images of the differentials. -/
theorem mem_tangent_range_iff_mfderiv (hι : IsSmoothEmbedding I 𝓘(ℝ, E) ∞ ι) {x : M} {v : E} :
    v ∈ tangent (range ι) (ι x) ↔ ∃ a, mfderiv I 𝓘(ℝ, E) ι x a = v := by
  have hd : MDifferentiableAt I 𝓘(ℝ, E) ι x := (hι.contMDiff x).mdifferentiableAt (by simp)
  let D : E₀ →L[ℝ] E := mfderiv I 𝓘(ℝ, E) ι x
  constructor
  · obtain ⟨U, hU, r, hr, hre, -⟩ := exists_leftInverse_mfderiv hι x
    have h1 : MDifferentiableAt 𝓘(ℝ, E) I r (ι x) :=
      (hr.contMDiffAt hU).mdifferentiableAt (by simp)
    have hx : r (ι x) = x := hre x (mem_of_mem_nhds hU)
    have h2 : MDifferentiableAt I 𝓘(ℝ, E) ι (r (ι x)) := hx.symm ▸ hd
    have h3 : HasFDerivAt (ι ∘ r) (fderiv ℝ (ι ∘ r) (ι x)) (ι x) :=
      (mdifferentiableAt_iff_differentiableAt.1 (h2.comp (ι x) h1)).hasFDerivAt
    have h4 : ∀ w, fderiv ℝ (ι ∘ r) (ι x) w ∈ D.toLinearMap.range := fun w => by
      have h5 : ∀ y, y = x → ∀ a : TangentSpace I y,
          mfderiv I 𝓘(ℝ, E) ι y a ∈ D.toLinearMap.range := by
        rintro _ rfl a
        exact ⟨a, rfl⟩
      rw [← mfderiv_eq_fderiv, mfderiv_comp (ι x) h2 h1]
      exact h5 _ hx _
    intro hv
    have h6 : tangent (range ι) (ι x) ≤ D.toLinearMap.range := by
      refine Submodule.span_le.2 fun w hw => ?_
      have h7 : HasFDerivWithinAt (ι ∘ r) (ContinuousLinearMap.id ℝ E) (range ι) (ι x) :=
        (hasFDerivWithinAt_id (ι x) (range ι)).congr_of_eventuallyEq (by
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU] with y hy hyU
          obtain ⟨z, rfl⟩ := hy
          exact congrArg ι (hre z hyU)) (congrArg ι hx)
      have h8 := h4 w
      rwa [h3.hasFDerivWithinAt.unique_on h7 hw] at h8
    exact h6 hv
  · rintro ⟨a, rfl⟩
    have h1 : HasFDerivWithinAt (writtenInExtChartAt I 𝓘(ℝ, E) x ι) D (range I)
        (extChartAt I x x) := hd.hasMFDerivAt.2
    have h2 : D a ∈ tangentConeAt ℝ (writtenInExtChartAt I 𝓘(ℝ, E) x ι '' range I)
        (writtenInExtChartAt I 𝓘(ℝ, E) x ι (extChartAt I x x)) :=
      h1.mapsTo_tangent_cone (by rw [I.range_eq_univ, tangentConeAt_univ]; trivial)
    have h3 : writtenInExtChartAt I 𝓘(ℝ, E) x ι (extChartAt I x x) = ι x :=
      congrArg ι (extChartAt_to_inv x)
    rw [h3] at h2
    refine Submodule.subset_span (tangentConeAt_mono ?_ h2)
    rintro _ ⟨y, -, rfl⟩
    exact ⟨_, rfl⟩

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- The differential of a map on the image, in terms of the manifold. -/
theorem fderivWithin_range_mfderiv [I.Boundaryless] (hι : IsSmoothEmbedding I 𝓘(ℝ, E) ∞ ι)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : M}
    (hf : DifferentiableWithinAt ℝ f (range ι) (ι x)) (b : TangentSpace I x) :
    fderivWithin ℝ f (range ι) (ι x) (mfderiv I 𝓘(ℝ, E) ι x b) =
      mfderiv I 𝓘(ℝ, F) (f ∘ ι) x b := by
  have hd : MDifferentiableAt I 𝓘(ℝ, E) ι x := (hι.contMDiff x).mdifferentiableAt (by simp)
  have h0 : HasMFDerivWithinAt 𝓘(ℝ, E) 𝓘(ℝ, F) f (range ι) (ι x)
      (fderivWithin ℝ f (range ι) (ι x)) := hf.hasFDerivWithinAt.hasMFDerivWithinAt
  have h1 := h0.comp x hd.hasMFDerivAt.hasMFDerivWithinAt (s := univ) fun y _ => mem_range_self y
  exact (DFunLike.congr_fun (hasMFDerivWithinAt_univ.1 h1).mfderiv b).symm

/-- **Exact Hamiltonian isotopies of symplectic manifolds.**  Let the symplectic manifold `(M, σ)`
be embedded by `ι` in a Hermitian space whose form restricts to `σ`.  A family `φ` of maps of `M` is
an exact Hamiltonian isotopy of the image exactly when it consists of bijections, starts at the
identity and integrates the Hamiltonian vector field of the function. -/
theorem isExactHamiltonianIsotopy_range_iff (σ : SymplecticForm I M)
    (hι : IsSmoothEmbedding I 𝓘(ℝ, E) ∞ ι) (hY : IsSymplecticSubmanifold (range ι))
    (hσ : ∀ x v w, σ.toFun x ![v, w] =
      @symplecticForm E _ _ (mfderiv I 𝓘(ℝ, E) ι x v) (mfderiv I 𝓘(ℝ, E) ι x w))
    {H : ℝ → E → ℝ} {Φ : ℝ → E → E} {φ : ℝ → M → M}
    (hφ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, Φ s (ι x) = ι (φ s x)) :
    IsExactHamiltonianIsotopy (range ι) H Φ ↔
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => H p.1 (ι p.2)) ∧
        (∀ x, φ 0 x = x) ∧ (∀ s ∈ Icc (0 : ℝ) 1, Bijective (φ s)) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun r => φ r x) (Icc 0 1) s
          (ContinuousLinearMap.toSpanSingleton ℝ
            (σ.hamiltonianVectorField (fun y => H s (ι y)) (φ s x))) := by
  have hsm : ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ range ι) ↔
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => H p.1 (ι p.2)) := by
    constructor
    · intro h
      have hg : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞ fun p : ℝ × M => (p.1, ι p.2) :=
        contMDiff_fst.prodMk_space (hι.contMDiff.comp contMDiff_snd)
      exact contMDiffOn_univ.1 (h.contMDiffOn.comp hg.contMDiffOn fun p _ =>
        ⟨mem_univ _, mem_range_self p.2⟩)
    · rintro h ⟨s, _⟩ ⟨-, x, rfl⟩
      obtain ⟨U, hU, r, hr, hre⟩ := hι.exists_localLeftInverse x
      have hg : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) ∞ (fun q : ℝ × E => (q.1, r q.2))
          (s, ι x) :=
        contDiff_fst.contMDiff.contMDiffAt.prodMk
          (ContMDiffAt.comp (s, ι x) (hr.contMDiffAt hU) contDiff_snd.contMDiff.contMDiffAt)
      have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × E => H q.1 (ι (r q.2))) (s, ι x) :=
        contMDiffAt_iff_contDiffAt.1 (h.contMDiffAt.comp (s, ι x) hg)
      refine h1.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ ⟨mem_univ _, mem_range_self x⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (continuous_snd.continuousAt.preimage_mem_nhds hU)] with q hq hqU
      obtain ⟨-, y, hy⟩ := hq
      show H q.1 q.2 = H q.1 (ι (r q.2))
      rw [← hy, hre y (hy.symm ▸ hqU)]
  have hfd (x : M) : FiniteDimensional ℝ E₀ := by
    have := hY.finiteDimensional
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let D : E₀ →L[ℝ] E := mfderiv I 𝓘(ℝ, E) ι x
    obtain ⟨_, _, r, _, _, h⟩ := exists_leftInverse_mfderiv hι x
    refine FiniteDimensional.of_injective D.toLinearMap fun a b hab => ?_
    have h1 := congrArg (mfderiv 𝓘(ℝ, E) I r (ι x)) hab
    exact (h a).symm.trans (h1.trans (h b))
  have hfield {s : ℝ} (hH : ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ range ι)) (x : M)
      (b : TangentSpace I x) :
      fderivWithin ℝ (H s) (range ι) (ι x) (mfderiv I 𝓘(ℝ, E) ι x b) =
        mfderiv I 𝓘(ℝ, ℝ) (fun y => H s (ι y)) x b := by
    refine fderivWithin_range_mfderiv hι ?_ b
    have h1 : ContDiffOn ℝ ∞ (H s) (range ι) :=
      hH.comp (contDiff_prodMk_right s).contDiffOn fun y hy => ⟨mem_univ _, hy⟩
    exact (h1 _ (mem_range_self x)).differentiableWithinAt (by simp)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  constructor
  · intro h
    refine ⟨hsm.1 h.contDiffOn, fun x => hι.isEmbedding.injective ?_,
      fun s hs => ⟨fun x y hxy => ?_, fun y => ?_⟩, fun s hs x => ?_⟩
    · rw [← hφ 0 h0, h.map_zero _ (mem_range_self x)]
    · refine hι.isEmbedding.injective
        ((h.bijOn s hs).injOn (mem_range_self x) (mem_range_self y) ?_)
      rw [hφ s hs, hφ s hs, hxy]
    · obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (h.bijOn s hs).surjOn (mem_range_self y)
      exact ⟨x, hι.isEmbedding.injective (by rw [← hφ s hs, hx])⟩
    · obtain ⟨V, hV, hd, hw⟩ := h.exists_velocity _ (mem_range_self x) s hs
      have hz := hφ s hs x
      rw [hz] at hV hw
      obtain ⟨a, rfl⟩ := (mem_tangent_range_iff_mfderiv hι).1 hV
      have ha : σ.hamiltonianVectorField (fun y => H s (ι y)) (φ s x) = a :=
        ComplementaryLemmas.hamiltonianVectorField_eq σ fun b => by
          rw [hσ, hw _ ((mem_tangent_range_iff_mfderiv hι).2 ⟨b, rfl⟩), hfield h.contDiffOn]
      obtain ⟨U, hU, r, hr, hre, hrd⟩ := exists_leftInverse_mfderiv hι (φ s x)
      have h1 : HasMFDerivAt 𝓘(ℝ, E) I r (Φ s (ι x)) (mfderiv 𝓘(ℝ, E) I r (Φ s (ι x))) := by
        rw [hz]
        exact ((hr.contMDiffAt hU).mdifferentiableAt (by simp)).hasMFDerivAt
      have h2 := h1.comp_hasMFDerivWithinAt s hd.hasFDerivWithinAt.hasMFDerivWithinAt
      have h3 : (mfderiv 𝓘(ℝ, E) I r (Φ s (ι x)) : E →L[ℝ] E₀)
          (mfderiv I 𝓘(ℝ, E) ι (φ s x) a) = a := by
        rw [hz]
        exact hrd a
      have h4 : ∀ᶠ t in 𝓝[Icc 0 1] s, Φ t (ι x) ∈ U :=
        hd.continuousWithinAt.eventually_mem
          (by show U ∈ 𝓝 (Φ s (ι x)); rw [hz]; exact hU)
      rw [ha]
      refine (h2.congr_of_eventuallyEq ?_ ?_).congr_mfderiv ?_
      · filter_upwards [h4, self_mem_nhdsWithin] with t ht htI
        rw [hφ t htI] at ht
        exact (hφ t htI x ▸ hre _ ht).symm
      · show φ s x = r (Φ s (ι x))
        rw [hz, hre _ (mem_of_mem_nhds hU)]
      · refine ContinuousLinearMap.ext_ring ?_
        refine (congrArg (mfderiv 𝓘(ℝ, E) I r (Φ s (ι x)) : E →L[ℝ] E₀) (one_smul ℝ _)).trans
          (h3.trans (one_smul ℝ a).symm)
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨hY, hsm.2 h1, ?_, fun s hs => ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨x, rfl⟩
      rw [hφ 0 h0, h2]
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, (hφ s hs x).symm⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
      rw [hφ s hs, hφ s hs] at hxy
      rw [(h3 s hs).1 (hι.isEmbedding.injective hxy)]
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := (h3 s hs).2 y
      exact ⟨_, mem_range_self x, hφ s hs x⟩
    · rintro _ ⟨x, rfl⟩ s hs
      have := hfd x
      rw [hφ s hs]
      set a := σ.hamiltonianVectorField (fun y => H s (ι y)) (φ s x) with ha
      refine ⟨mfderiv I 𝓘(ℝ, E) ι (φ s x) a, (mem_tangent_range_iff_mfderiv hι).2 ⟨a, rfl⟩, ?_,
        fun w hw => ?_⟩
      · have h5 : HasMFDerivAt I 𝓘(ℝ, E) ι (φ s x) (mfderiv I 𝓘(ℝ, E) ι (φ s x)) :=
          ((hι.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt
        have h6 := h5.comp_hasMFDerivWithinAt s (h4 s hs x)
        have h7 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => Φ t (ι x)) (Icc 0 1) s
            (ContinuousLinearMap.toSpanSingleton ℝ (mfderiv I 𝓘(ℝ, E) ι (φ s x) a : E)) := by
          refine (h6.congr_of_eventuallyEq (eventually_of_mem self_mem_nhdsWithin fun t ht =>
            hφ t ht x) (hφ s hs x)).congr_mfderiv ?_
          refine ContinuousLinearMap.ext_ring ?_
          exact (congrArg (mfderiv I 𝓘(ℝ, E) ι (φ s x)) (one_smul ℝ a)).trans (one_smul ℝ _).symm
        exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h7
      · obtain ⟨b, rfl⟩ := (mem_tangent_range_iff_mfderiv hι).1 hw
        rw [← hσ, hfield (hsm.2 h1)]
        exact (ComplementaryLemmas.hamiltonianVectorField_eq_iff σ).1 ha.symm b

end EmbeddedKahler

end
