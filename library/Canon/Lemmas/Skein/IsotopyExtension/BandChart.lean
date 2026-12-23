/-
Charts of a three-manifold in which a band of a moving family of bands is a plane.
-/
import Canon.Lemmas.Skein.IsotopyExtension.Flatten
import Canon.Lemmas.Skein.IsotopyExtension.TwistedThin
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Flat charts of a band

Let `G u`, `u ∈ [0, 1]`, be a jointly smooth family of families of pairwise disjoint embedded
annuli and Möbius bands in a Hausdorff three-manifold `M` (`Skein.IsTwistedBandFamily`).

## Main results

* `Skein.exists_mem_Ico_forall_apply_eq`: every parameter `q` of the strip of the `i`-th band
  can be replaced by a parameter `q₁` whose first coordinate lies in `[0, 2π)`, with
  `G u i q = G u i q₁` at all times `u ∈ [0, 1]`.  The point is that a band is an annulus at
  all times or a Möbius band at all times, the interval of times being connected.
* `Skein.exists_bandChart`: around every point `G u₀ i₀ q₀` of a band of the time `u₀` there is
  an injective local diffeomorphism `χ : ℝ³ → M` in which this band is the plane `z = 0`,
  reparametrised by a map `κ` of the plane, and which meets the bands of the time `u₀` in this
  plane only, compatibly with the names of the points at all times.
-/

open scoped Manifold ContDiff Topology

open Set

namespace Skein

open BallStandard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-- In a continuous family of families of annuli and Möbius bands each band is an annulus at all
times or a Möbius band at all times. -/
theorem forall_apply_add_two_pi_eq_or {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsTwistedBandFamily I (G u)) (i : Fin n) :
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ s a, G u i (s + 2 * Real.pi, a) = G u i (s, a)) ∨
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ s a, G u i (s + 2 * Real.pi, a) = G u i (s, -a) := by
  have hc : ∀ q : ℝ × ℝ, Continuous fun u : ℝ => G u i q := fun q =>
    (hG i).continuous.comp (continuous_id.prodMk continuous_const)
  have hPc : IsClosed {u : ℝ | ∀ s a, G u i (s + 2 * Real.pi, a) = G u i (s, a)} := by
    have : {u : ℝ | ∀ s a, G u i (s + 2 * Real.pi, a) = G u i (s, a)} =
        ⋂ s : ℝ, ⋂ a : ℝ, {u | G u i (s + 2 * Real.pi, a) = G u i (s, a)} := by
      ext u
      simp
    rw [this]
    exact isClosed_iInter fun s => isClosed_iInter fun a => isClosed_eq (hc _) (hc _)
  have hQc : IsClosed {u : ℝ | ∀ s a, G u i (s + 2 * Real.pi, a) = G u i (s, -a)} := by
    have : {u : ℝ | ∀ s a, G u i (s + 2 * Real.pi, a) = G u i (s, -a)} =
        ⋂ s : ℝ, ⋂ a : ℝ, {u | G u i (s + 2 * Real.pi, a) = G u i (s, -a)} := by
      ext u
      simp
    rw [this]
    exact isClosed_iInter fun s => isClosed_iInter fun a => isClosed_eq (hc _) (hc _)
  have hcov : Icc (0 : ℝ) 1 ⊆ {u : ℝ | ∀ s a, G u i (s + 2 * Real.pi, a) = G u i (s, a)} ∪
      {u : ℝ | ∀ s a, G u i (s + 2 * Real.pi, a) = G u i (s, -a)} := fun u hu =>
    (hband u hu).2.1 i
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push Not at h1 h2
  obtain ⟨u₁, hu₁, s₁, a₁, hne₁⟩ := h1
  obtain ⟨u₂, hu₂, s₂, a₂, hne₂⟩ := h2
  have hu₁Q : u₁ ∈ {u : ℝ | ∀ s a, G u i (s + 2 * Real.pi, a) = G u i (s, -a)} :=
    (hcov hu₁).resolve_left fun h => hne₁ (h s₁ a₁)
  have hu₂P : u₂ ∈ {u : ℝ | ∀ s a, G u i (s + 2 * Real.pi, a) = G u i (s, a)} :=
    (hcov hu₂).resolve_right fun h => hne₂ (h s₂ a₂)
  obtain ⟨u, hu, huP, huQ⟩ := (isPreconnected_closed_iff.1 isPreconnected_Icc) _ _ hPc hQc hcov
    ⟨u₂, hu₂, hu₂P⟩ ⟨u₁, hu₁, hu₁Q⟩
  have e1 : G u i (0, 1) = G u i (0, -1) := by
    rw [← huP 0 1, huQ 0 1]
  have h3 := (hband u hu).2.2.2.1 (show (i, (0 : ℝ), (1 : ℝ)) ∈ _ from
    ⟨⟨le_rfl, Real.two_pi_pos⟩, by simp⟩) (show (i, (0 : ℝ), (-1 : ℝ)) ∈ _ from
    ⟨⟨le_rfl, Real.two_pi_pos⟩, by simp⟩) e1
  simp only [Prod.mk.injEq, true_and] at h3
  linarith

/-- Going `k` times around a band of a moving family of annuli and Möbius bands multiplies the
second variable by a sign, the same at all points and at all times. -/
theorem exists_sign_forall_family_apply_add_int_mul {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsTwistedBandFamily I (G u)) (i : Fin n) (k : ℤ) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ s a,
      G u i (s + k * (2 * Real.pi), a) = G u i (s, e * a) := by
  have hper : (∀ s a, (fun (q : ℝ × ℝ) (u : Icc (0 : ℝ) 1) => G u i q) (s + 2 * Real.pi, a) =
      (fun (q : ℝ × ℝ) (u : Icc (0 : ℝ) 1) => G u i q) (s, a)) ∨
      ∀ s a, (fun (q : ℝ × ℝ) (u : Icc (0 : ℝ) 1) => G u i q) (s + 2 * Real.pi, a) =
        (fun (q : ℝ × ℝ) (u : Icc (0 : ℝ) 1) => G u i q) (s, -a) := by
    rcases forall_apply_add_two_pi_eq_or hG hband i with h | h
    · exact Or.inl fun s a => funext fun u => h u u.2 s a
    · exact Or.inr fun s a => funext fun u => h u u.2 s a
  obtain ⟨e, he, h⟩ := exists_sign_forall_apply_add_int_mul
    (f := fun (q : ℝ × ℝ) (u : Icc (0 : ℝ) 1) => G u i q) (T := 2 * Real.pi) hper k
  exact ⟨e, he, fun u hu s a => congrFun (h s a) ⟨u, hu⟩⟩

/-- Normal form of a parameter of a strip, at all times at once: in a moving family of annuli
and Möbius bands every parameter `q` of the strip of the `i`-th band names, at all times, the
same point as a parameter of the same strip whose first coordinate lies in `[0, 2π)`. -/
theorem exists_mem_Ico_forall_apply_eq {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsTwistedBandFamily I (G u)) (i : Fin n) (q : ℝ × ℝ)
    (hq : |q.2| ≤ 1) :
    ∃ q₁ : ℝ × ℝ, q₁.1 ∈ Ico 0 (2 * Real.pi) ∧ |q₁.2| ≤ 1 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, G u i q = G u i q₁ := by
  have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨e, he, h⟩ :=
    exists_sign_forall_family_apply_add_int_mul hG hband i (toIcoDiv hT 0 q.1)
  have hs : q.1 = toIcoMod hT 0 q.1 + (toIcoDiv hT 0 q.1 : ℤ) * (2 * Real.pi) := by
    have := toIcoMod_add_toIcoDiv_zsmul hT 0 q.1
    rw [zsmul_eq_mul] at this
    exact this.symm
  refine ⟨(toIcoMod hT 0 q.1, e * q.2), ?_, ?_, fun u hu => ?_⟩
  · have := toIcoMod_mem_Ico hT 0 q.1
    rwa [zero_add] at this
  · rcases he with rfl | rfl <;> simpa using hq
  · have := h u hu (toIcoMod hT 0 q.1) q.2
    rw [← hs] at this
    exact this

omit [T2Space M] in
/-- A flat chart at a point of an immersed surface.  Let `b` be a smooth map of the plane into a
three-manifold whose differential at `q₀` is injective, with `b q₀` an interior point.  Then
there are a map `χ₀ : ℝ³ → M` and an open neighbourhood `S` of `0` on which `χ₀` is injective
and a local diffeomorphism, such that `χ₀` sends the points `(x, y, 0)` of `S` to
`b (q₀ + (x, y))`. -/
theorem exists_flatChart_at (hE : Module.finrank ℝ E = 3) {b : ℝ × ℝ → M}
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b) {q₀ : ℝ × ℝ} (hint : I.IsInteriorPoint (b q₀))
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I b q₀)) :
    ∃ (χ₀ : E3 → M) (S : Set E3), IsOpen S ∧ (0 : E3) ∈ S ∧ InjOn χ₀ S ∧
      (∀ y ∈ S, IsLocalDiffeomorphAt 𝓘(ℝ, E3) I ∞ χ₀ y) ∧
      ∀ y ∈ S, y 2 = 0 → χ₀ y = b (q₀ + planeProj y) := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  have hcomplete : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hsrc : b q₀ ∈ (extChartAt I (b q₀)).source := mem_extChartAt_source (b q₀)
  -- the surface read in the chart at `b q₀`
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ × ℝ → E, F = extChartAt I (b q₀) ∘ b := ⟨_, rfl⟩
  have hU₀ : IsOpen (b ⁻¹' (extChartAt I (b q₀)).source) :=
    isOpen_preimage_extChartAt_source hb.continuous _
  have hF : ContDiffOn ℝ ∞ F (b ⁻¹' (extChartAt I (b q₀)).source) := by
    rw [hFdef]
    exact contDiffOn_extChartAt_comp hb _
  have hFat : ContDiffAt ℝ ∞ F q₀ := hF.contDiffAt (hU₀.mem_nhds hsrc)
  have hA : Function.Injective (fderiv ℝ F q₀) := by
    rw [hFdef]
    exact (injective_mfderiv_iff_fderiv_extChartAt_comp hb _ hsrc).1 hinj
  -- a vector outside the tangent plane
  obtain ⟨ν, hν⟩ : ∃ ν : E, ν ∉ range (fderiv ℝ F q₀) := by
    by_contra hcon
    push Not at hcon
    have heq := (LinearEquiv.ofBijective (fderiv ℝ F q₀ : ℝ × ℝ →ₗ[ℝ] E) ⟨hA, hcon⟩).finrank_eq
    rw [hE, Module.finrank_prod, Module.finrank_self] at heq
    norm_num at heq
  -- the chart: the surface thickened in the direction `ν`
  obtain ⟨Θ, hΘdef⟩ : ∃ Θ : E3 → E, Θ = fun y => F (q₀ + planeProj y) + y 2 • ν := ⟨_, rfl⟩
  obtain ⟨S₀, hS₀def⟩ : ∃ S₀ : Set E3, S₀ = (fun y : E3 => q₀ + planeProj y) ⁻¹'
      (b ⁻¹' (extChartAt I (b q₀)).source) := ⟨_, rfl⟩
  have hS₀o : IsOpen S₀ := by
    rw [hS₀def]
    exact hU₀.preimage (continuous_const.add planeProj.continuous)
  have h0S₀ : (0 : E3) ∈ S₀ := by
    rw [hS₀def, mem_preimage, map_zero, add_zero]
    exact hsrc
  have hΘ : ContDiffOn ℝ ∞ Θ S₀ := by
    have h1 : ContDiffOn ℝ ∞ (fun y : E3 => F (q₀ + planeProj y)) S₀ :=
      hF.comp (contDiff_const.add planeProj.contDiff).contDiffOn
        (by rw [hS₀def]; exact fun y hy => hy)
    have h2 : ContDiff ℝ ∞ fun y : E3 => y 2 • ν :=
      ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff).smul contDiff_const
    rw [hΘdef]
    exact h1.add h2.contDiffOn
  obtain ⟨D, hDdef⟩ : ∃ D : E3 →L[ℝ] E, D = (fderiv ℝ F q₀).comp planeProj +
      (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).smulRight ν := ⟨_, rfl⟩
  have hΘd : HasFDerivAt Θ D 0 := by
    have h1 : HasFDerivAt (fun y : E3 => q₀ + planeProj y) (planeProj : E3 →L[ℝ] ℝ × ℝ) 0 :=
      planeProj.hasFDerivAt.const_add q₀
    have h2 : HasFDerivAt F (fderiv ℝ F q₀) (q₀ + planeProj (0 : E3)) := by
      rw [map_zero, add_zero]
      exact (hFat.differentiableAt (by simp)).hasFDerivAt
    have h3 := h2.comp (0 : E3) h1
    have h4 : HasFDerivAt (fun y : E3 => y 2 • ν)
        ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).smulRight ν) 0 :=
      (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.smul_const ν
    rw [hΘdef, hDdef]
    exact h3.add h4
  have hDapply : ∀ y : E3, D y = fderiv ℝ F q₀ (planeProj y) + y 2 • ν := fun y => by
    rw [hDdef]
    rfl
  have hDinj : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    rw [hDapply] at hy
    have hy2 : y 2 = 0 := by
      by_contra hne
      apply hν
      refine ⟨-(y 2)⁻¹ • planeProj y, ?_⟩
      have h1 : y 2 • ν = -fderiv ℝ F q₀ (planeProj y) := eq_neg_of_add_eq_zero_right hy
      rw [map_smul, neg_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [hy2, zero_smul, add_zero] at hy
    have hp : planeProj y = 0 := (injective_iff_map_eq_zero _).1 hA _ hy
    rw [← planeIncl_planeProj hy2, hp, map_zero]
  have hDbij : Function.Bijective D := by
    have hfr : Module.finrank ℝ E3 = Module.finrank ℝ E := by
      rw [hE]
      simp
    exact ⟨hDinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D : E3 →ₗ[ℝ] E)) hfr).1 hDinj⟩
  obtain ⟨χ₀, hχ₀def⟩ : ∃ χ₀ : E3 → M, χ₀ = fun y => (extChartAt I (b q₀)).symm (Θ y) :=
    ⟨_, rfl⟩
  have hΘ0 : Θ 0 = extChartAt I (b q₀) (b q₀) := by
    rw [hΘdef, hFdef]
    simp only [Function.comp_apply]
    rw [map_zero, add_zero, PiLp.zero_apply, zero_smul, add_zero]
  have hint' : Θ 0 ∈ interior (extChartAt I (b q₀)).target := by
    rw [hΘ0]
    exact ModelWithCorners.isInteriorPoint_iff.1 hint
  obtain ⟨S₁, hS₁def⟩ : ∃ S₁ : Set E3,
      S₁ = S₀ ∩ Θ ⁻¹' interior (extChartAt I (b q₀)).target := ⟨_, rfl⟩
  have hS₁o : IsOpen S₁ := by
    rw [hS₁def]
    exact hΘ.continuousOn.isOpen_inter_preimage hS₀o isOpen_interior
  have h0S₁ : (0 : E3) ∈ S₁ := by
    rw [hS₁def]
    exact ⟨h0S₀, hint'⟩
  have hχ₀sm : ∀ y ∈ S₁, ContMDiffAt 𝓘(ℝ, E3) I ∞ χ₀ y := by
    intro y hy
    rw [hS₁def] at hy
    have h1 : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I (b q₀)).symm (Θ y) :=
      (contMDiffOn_extChartAt_symm (b q₀)).contMDiffAt (mem_interior_iff_mem_nhds.1 hy.2)
    have h2 : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E) ∞ Θ y :=
      (hΘ.contDiffAt (hS₀o.mem_nhds hy.1)).contMDiffAt
    rw [hχ₀def]
    exact h1.comp y h2
  have hχ₀0 : χ₀ 0 = b q₀ := by
    rw [hχ₀def]
    simp only
    rw [hΘ0]
    exact (extChartAt I (b q₀)).left_inv hsrc
  have hcompEq : ∀ y ∈ S₁, extChartAt I (b q₀) (χ₀ y) = Θ y := by
    intro y hy
    rw [hS₁def] at hy
    rw [hχ₀def]
    exact (extChartAt I (b q₀)).right_inv (interior_subset hy.2)
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, E3) I χ₀ 0) := by
    have hχd : MDifferentiableAt 𝓘(ℝ, E3) I χ₀ 0 :=
      (hχ₀sm 0 h0S₁).mdifferentiableAt (by simp)
    have hsrc' : χ₀ 0 ∈ (extChartAt I (b q₀)).source := by
      rw [hχ₀0]
      exact hsrc
    have hφd : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I (b q₀)) (χ₀ 0) :=
      mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hsrc')
    have hcomp := mfderiv_comp (0 : E3) hφd hχd
    have heq : (extChartAt I (b q₀)) ∘ χ₀ =ᶠ[𝓝 0] Θ := by
      filter_upwards [hS₁o.mem_nhds h0S₁] with y hy using hcompEq y hy
    rw [heq.mfderiv_eq, mfderiv_eq_fderiv, hΘd.fderiv] at hcomp
    have hinv := isInvertible_mfderiv_extChartAt (I := I) hsrc'
    have key : ∀ v : E3, D v = mfderiv I 𝓘(ℝ, E) (extChartAt I (b q₀)) (χ₀ 0)
        (mfderiv 𝓘(ℝ, E3) I χ₀ 0 v) := fun v => DFunLike.congr_fun hcomp v
    constructor
    · intro v w hvw
      exact hDinj ((key v).trans ((congrArg
        (mfderiv I 𝓘(ℝ, E) (extChartAt I (b q₀)) (χ₀ 0)) hvw).trans (key w).symm))
    · intro w
      obtain ⟨v, hv⟩ := hDbij.2 (mfderiv I 𝓘(ℝ, E) (extChartAt I (b q₀)) (χ₀ 0) w)
      exact ⟨v, hinv.injective ((key v).symm.trans hv)⟩
  have hloc0 : IsLocalDiffeomorphAt 𝓘(ℝ, E3) I ∞ χ₀ 0 :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (by filter_upwards [hS₁o.mem_nhds h0S₁] with y hy using hχ₀sm y hy) hbij
  obtain ⟨Φ, h0Φ, hΦ⟩ := hloc0
  refine ⟨χ₀, Φ.source ∩ S₁, Φ.open_source.inter hS₁o, ⟨h0Φ, h0S₁⟩, ?_, ?_, ?_⟩
  · intro y hy y' hy' h
    exact Φ.injOn hy.1 hy'.1 (by rw [← hΦ hy.1, ← hΦ hy'.1, h])
  · intro y hy
    exact ⟨Φ, hy.1, hΦ⟩
  · intro y hy hy2
    have hyS₀ : y ∈ S₀ := by
      have := hy.2
      rw [hS₁def] at this
      exact this.1
    rw [hS₀def] at hyS₀
    rw [hχ₀def]
    simp only
    rw [hΘdef]
    simp only
    rw [hy2, zero_smul, add_zero, hFdef]
    exact (extChartAt I (b q₀)).left_inv hyS₀

/-- Separation of the sheets of a moving family of bands.  Around a point `G u₀ i₀ q₀` of a band
of the time `u₀` there is an open set `W` of the manifold such that every point of the bands of
the time `u₀` in `W` is named, at all times, by a parameter of the band `i₀` at distance less
than `r` from `q₀`. -/
theorem exists_isOpen_forall_exists_mem_ball {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsTwistedBandFamily I (G u)) {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (i₀ : Fin n) (q₀ : ℝ × ℝ) (hq₀ : q₀.1 ∈ Ico 0 (2 * Real.pi)) (hq₀' : |q₀.2| ≤ 1) {r : ℝ}
    (hr : 0 < r) :
    ∃ W : Set M, IsOpen W ∧ G u₀ i₀ q₀ ∈ W ∧ ∀ (i : Fin n) (q : ℝ × ℝ), |q.2| ≤ 1 →
      G u₀ i q ∈ W → ∃ q' ∈ Metric.ball q₀ r, ∀ u ∈ Icc (0 : ℝ) 1, G u i q = G u i₀ q' := by
  have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hb := hband u₀ hu₀
  -- going once around each band
  choose e he hper using fun i => exists_sign_forall_family_apply_add_int_mul hG hband i 1
  have hper' : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s a,
      G u i (s + 2 * Real.pi, a) = G u i (s, e i * a) := by
    intro i u hu s a
    have := hper i u hu s a
    rwa [Int.cast_one, one_mul] at this
  have habs : ∀ i a, |a| ≤ 1 → e i * a ∈ Icc (-1 : ℝ) 1 := by
    intro i a ha
    refine abs_le.1 ?_
    rcases he i with h | h <;> rw [h] <;> simpa using ha
  -- the closed fundamental domain, and the parameters near `q₀`
  obtain ⟨C, hCdef⟩ : ∃ C : Set (Fin n × ℝ × ℝ),
      C = univ ×ˢ (Icc 0 (2 * Real.pi) ×ˢ Icc (-1) 1) := ⟨_, rfl⟩
  have hCc : IsCompact C := by
    rw [hCdef]
    exact isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨N, hNdef⟩ : ∃ N : Set (Fin n × ℝ × ℝ), N = {x | x.1 = i₀ ∧ (x.2 ∈ Metric.ball q₀ r ∨
      (x.2.1 - 2 * Real.pi, e i₀ * x.2.2) ∈ Metric.ball q₀ r)} := ⟨_, rfl⟩
  have hNo : IsOpen N := by
    have h1 : IsOpen {x : Fin n × ℝ × ℝ | x.1 = i₀} :=
      (isOpen_discrete {i₀}).preimage continuous_fst
    have h2 : IsOpen {x : Fin n × ℝ × ℝ | x.2 ∈ Metric.ball q₀ r} :=
      Metric.isOpen_ball.preimage continuous_snd
    have h3 : IsOpen {x : Fin n × ℝ × ℝ |
        (x.2.1 - 2 * Real.pi, e i₀ * x.2.2) ∈ Metric.ball q₀ r} :=
      Metric.isOpen_ball.preimage (by fun_prop)
    rw [hNdef]
    exact h1.inter (h2.union h3)
  have hcont : Continuous fun x : Fin n × ℝ × ℝ => G u₀ x.1 x.2 :=
    continuous_prod_of_discrete_left.2 fun i => (hb.1 i).continuous
  have hKc : IsCompact ((fun x : Fin n × ℝ × ℝ => G u₀ x.1 x.2) '' (C \ N)) :=
    (hCc.diff hNo).image hcont
  have hq₀mem : (i₀, q₀) ∈ {x : Fin n × ℝ × ℝ |
      x.2.1 ∈ Ico 0 (2 * Real.pi) ∧ x.2.2 ∈ Icc (-1 : ℝ) 1} := ⟨hq₀, abs_le.1 hq₀'⟩
  refine ⟨((fun x : Fin n × ℝ × ℝ => G u₀ x.1 x.2) '' (C \ N))ᶜ, hKc.isClosed.isOpen_compl,
    ?_, ?_⟩
  · rintro ⟨⟨i, s, a⟩, ⟨hxC, hxN⟩, hx⟩
    rw [hCdef] at hxC
    obtain ⟨-, hs, ha⟩ := hxC
    replace hs : s ∈ Icc (0 : ℝ) (2 * Real.pi) := hs
    replace ha : a ∈ Icc (-1 : ℝ) 1 := ha
    apply hxN
    rw [hNdef]
    rcases hs.2.lt_or_eq with hlt | heq
    · have h1 := hb.2.2.2.1 (show (i, s, a) ∈ {x : Fin n × ℝ × ℝ |
        x.2.1 ∈ Ico 0 (2 * Real.pi) ∧ x.2.2 ∈ Icc (-1 : ℝ) 1} from ⟨⟨hs.1, hlt⟩, ha⟩) hq₀mem hx
      have h2 : i = i₀ := congrArg Prod.fst h1
      have h3 : (s, a) = q₀ := congrArg Prod.snd h1
      exact ⟨h2, Or.inl (by rw [h3]; exact Metric.mem_ball_self hr)⟩
    · have hx' : G u₀ i (0, e i * a) = G u₀ i₀ q₀ := by
        have h1 := hper' i u₀ hu₀ 0 a
        rw [zero_add] at h1
        rw [← h1, ← heq]
        exact hx
      have h1 := hb.2.2.2.1 (show (i, (0 : ℝ), e i * a) ∈ {x : Fin n × ℝ × ℝ |
        x.2.1 ∈ Ico 0 (2 * Real.pi) ∧ x.2.2 ∈ Icc (-1 : ℝ) 1} from
          ⟨⟨le_rfl, hT⟩, habs i a (abs_le.2 ha)⟩) hq₀mem hx'
      have h2 : i = i₀ := congrArg Prod.fst h1
      have h3 : ((0 : ℝ), e i * a) = q₀ := congrArg Prod.snd h1
      refine ⟨h2, Or.inr ?_⟩
      have h4 : (s - 2 * Real.pi, e i₀ * a) = q₀ := by
        rw [← h3, heq, sub_self, h2]
      rw [h4]
      exact Metric.mem_ball_self hr
  · intro i q hq hW
    obtain ⟨q₁, hq₁, hq₁', hall⟩ := exists_mem_Ico_forall_apply_eq hG hband i q hq
    have hmemC : (i, q₁) ∈ C := by
      rw [hCdef]
      exact ⟨mem_univ _, ⟨hq₁.1, hq₁.2.le⟩, abs_le.1 hq₁'⟩
    have hN : (i, q₁) ∈ N := by
      by_contra hN
      exact hW ⟨(i, q₁), ⟨hmemC, hN⟩, (hall u₀ hu₀).symm⟩
    rw [hNdef] at hN
    obtain ⟨hi, h⟩ := hN
    have hi' : i = i₀ := hi
    subst hi'
    rcases h with h | h
    · exact ⟨q₁, h, hall⟩
    · refine ⟨(q₁.1 - 2 * Real.pi, e i * q₁.2), h, fun u hu => ?_⟩
      rw [hall u hu]
      have h1 := hper' i u hu (q₁.1 - 2 * Real.pi) q₁.2
      rw [sub_add_cancel] at h1
      exact h1

/-- **Flat charts of a band, with separation.**  Let `G u`, `u ∈ [0, 1]`, be a smooth family of
families of annuli and Möbius bands in a Hausdorff three-manifold.  Around every point
`G u₀ i₀ q₀` of a band of the time `u₀` there are an injective local diffeomorphism
`χ : ℝ³ → M` and a smooth map `κ` of the plane with `χ 0 = G u₀ i₀ q₀`, such that `χ` sends the
point `(a, 0)` of the plane `z = 0` to the point `G u₀ i₀ (κ a)` of the band, and such that every
point `G u₀ i q` of the bands of the time `u₀` in the image of `χ` is of the form `χ (a, 0)`,
with `G u i q = G u i₀ (κ a)` at all times `u ∈ [0, 1]`. -/
theorem exists_bandChart (hE : Module.finrank ℝ E = 3) {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsTwistedBandFamily I (G u)) {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (i₀ : Fin n) (q₀ : ℝ × ℝ) (hq₀ : q₀.1 ∈ Ico 0 (2 * Real.pi)) (hq₀' : |q₀.2| ≤ 1) :
    ∃ (χ : E3 → M) (κ : ℝ × ℝ → ℝ × ℝ), Function.Injective χ ∧
      IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ χ ∧ ContDiff ℝ ∞ κ ∧ χ 0 = G u₀ i₀ q₀ ∧
      (∀ a : ℝ × ℝ, χ (planeIncl a) = G u₀ i₀ (κ a)) ∧
      ∀ (i : Fin n) (q : ℝ × ℝ), |q.2| ≤ 1 → G u₀ i q ∈ range χ →
        ∃ a : ℝ × ℝ, G u₀ i q = χ (planeIncl a) ∧
          ∀ u ∈ Icc (0 : ℝ) 1, G u i q = G u i₀ (κ a) := by
  have hb := hband u₀ hu₀
  have hq₀mem : q₀.2 ∈ Icc (-1 : ℝ) 1 := abs_le.1 hq₀'
  -- a flat chart near the point
  obtain ⟨χ₀, S, hSo, h0S, hχ₀inj, hχ₀loc, hχ₀plane⟩ :=
    exists_flatChart_at hE (hb.1 i₀) (q₀ := q₀) (hb.2.2.2.2 i₀ q₀.1 q₀.2 hq₀mem)
      (hb.2.2.1 i₀ q₀.1 q₀.2 hq₀mem)
  have hχ₀0 : χ₀ 0 = G u₀ i₀ q₀ := by
    have h1 := hχ₀plane 0 h0S (by simp)
    rwa [map_zero, add_zero] at h1
  -- the parameters near `q₀` lie in the chart
  obtain ⟨r, hr, hrS⟩ : ∃ r > 0, ∀ a : ℝ × ℝ, ‖a‖ < r → planeIncl a ∈ S := by
    have h1 : planeIncl ⁻¹' S ∈ 𝓝 (0 : ℝ × ℝ) :=
      planeIncl.continuous.continuousAt.preimage_mem_nhds
        (by rw [map_zero]; exact hSo.mem_nhds h0S)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 h1
    exact ⟨r, hr, fun a ha => hsub (mem_ball_zero_iff.2 ha)⟩
  -- the other sheets of the bands stay away from the point
  obtain ⟨W, hWo, hx₀W, hsep⟩ :=
    exists_isOpen_forall_exists_mem_ball hG hband hu₀ i₀ q₀ hq₀ hq₀' hr
  have hχ₀cont : ContinuousOn χ₀ S := fun y hy =>
    (hχ₀loc y hy).contMDiffAt.continuousAt.continuousWithinAt
  have hS'o : IsOpen (S ∩ χ₀ ⁻¹' W) := hχ₀cont.isOpen_inter_preimage hSo hWo
  have h0S' : (0 : E3) ∈ S ∩ χ₀ ⁻¹' W := ⟨h0S, by rw [mem_preimage, hχ₀0]; exact hx₀W⟩
  obtain ⟨ρ, hρ, hρS⟩ := Metric.isOpen_iff.1 hS'o 0 h0S'
  -- the compression of `ℝ³` into a small cube
  obtain ⟨c, hc, hcS⟩ : ∃ c : ℝ, 0 < c ∧ ∀ y : E3, c • ballCompress 1 y ∈ S ∩ χ₀ ⁻¹' W := by
    refine ⟨ρ / 8, by positivity, fun y => hρS ?_⟩
    have h1 : ‖ballCompress 1 y‖ < 8 := by
      have hk : ∀ k, ‖ballCompress 1 y k‖ ^ 2 < 16 := fun k => by
        have := abs_ballCompress_lt one_pos y k
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (ballCompress 1 y k)]
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_lt' (by norm_num)]
      linarith [hk 0, hk 1, hk 2]
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith
  obtain ⟨χ, hχdef⟩ : ∃ χ : E3 → M, χ = fun y => χ₀ (c • ballCompress 1 y) := ⟨_, rfl⟩
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ × ℝ → ℝ × ℝ,
      κ = fun a => q₀ + c • (compressLine 1 a.1, compressLine 1 a.2) := ⟨_, rfl⟩
  have hcl0 : compressLine 1 0 = 0 := compressLine_of_abs_le one_pos (by simp)
  have hclinj : Function.Injective (compressLine 1) :=
    (strictMono_of_deriv_pos fun t => deriv_compressLine_pos one_pos t).injective
  have hproj : ∀ y : E3, planeProj (c • ballCompress 1 y) =
      c • (compressLine 1 (y 0), compressLine 1 (y 1)) := fun y => by
    simp [planeProj_apply]
  have hplane : ∀ y : E3, y 2 = 0 → χ y = G u₀ i₀ (κ (planeProj y)) := by
    intro y hy
    have h2 : (c • ballCompress 1 y) 2 = 0 := by
      simp [hy, hcl0]
    rw [hχdef, hκdef]
    simp only
    rw [hχ₀plane _ (hcS y).1 h2, hproj]
    rfl
  refine ⟨χ, κ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y y' h
    rw [hχdef] at h
    exact injective_ballCompress one_pos
      (smul_right_injective E3 hc.ne' (hχ₀inj (hcS y).1 (hcS y').1 h))
  · intro y
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (ballCompress 1) y :=
      isLocalDiffeomorph_of_preserves (contDiff_ballCompress 1).contMDiff
        (preserves_ballCompress one_pos) y
    have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞
        (ContinuousLinearEquiv.smulLeft (M₁ := E3) (Units.mk0 c hc.ne')).toDiffeomorph
        (ballCompress 1 y) :=
      (ContinuousLinearEquiv.smulLeft (M₁ := E3) (Units.mk0 c hc.ne')).toDiffeomorph
        |>.isLocalDiffeomorph _
    have h3 := (h1.comp 𝓘(ℝ, E3) E3 h2).comp I M (hχ₀loc _ (hcS y).1)
    rw [hχdef]
    exact h3
  · have h1 : ContDiff ℝ ∞ fun a : ℝ × ℝ => (compressLine 1 a.1, compressLine 1 a.2) :=
      ((contDiff_compressLine 1).comp contDiff_fst).prodMk
        ((contDiff_compressLine 1).comp contDiff_snd)
    rw [hκdef]
    exact contDiff_const.add (h1.const_smul c)
  · have h1 : ballCompress 1 (0 : E3) = 0 := by
      ext k
      simp [hcl0]
    rw [hχdef]
    simp only
    rw [h1, smul_zero, hχ₀0]
  · intro a
    rw [hplane _ (planeIncl_apply_two a), planeProj_planeIncl]
  · intro i q hq hrange
    obtain ⟨y, hy⟩ := hrange
    have hy' : χ₀ (c • ballCompress 1 y) = G u₀ i q := by
      rw [← hy, hχdef]
    have hyW : G u₀ i q ∈ W := by
      rw [← hy']
      exact (hcS y).2
    obtain ⟨q', hq'ball, hq'⟩ := hsep i q hq hyW
    have hmem : planeIncl (q' - q₀) ∈ S :=
      hrS _ (by rwa [← dist_eq_norm, ← Metric.mem_ball])
    have h1 : χ₀ (planeIncl (q' - q₀)) = G u₀ i₀ q' := by
      rw [hχ₀plane _ hmem (planeIncl_apply_two _), planeProj_planeIncl, add_sub_cancel]
    have h3 : c • ballCompress 1 y = planeIncl (q' - q₀) :=
      hχ₀inj (hcS y).1 hmem ((hy'.trans (hq' u₀ hu₀)).trans h1.symm)
    have hy2 : y 2 = 0 := by
      have h4 := congrArg (fun z : E3 => z 2) h3
      simp only [PiLp.smul_apply, ballCompress_apply, planeIncl_apply_two, smul_eq_mul,
        mul_eq_zero] at h4
      rcases h4 with h4 | h4
      · exact absurd h4 hc.ne'
      · exact hclinj (h4.trans hcl0.symm)
    have h5 : κ (planeProj y) = q' := by
      have h6 := congrArg planeProj h3
      rw [planeProj_planeIncl, hproj] at h6
      rw [hκdef]
      simp only [planeProj_apply]
      rw [h6, add_sub_cancel]
    refine ⟨planeProj y, ?_, fun u hu => ?_⟩
    · rw [planeIncl_planeProj hy2, hy]
    · rw [hq' u hu, h5]

end Skein
