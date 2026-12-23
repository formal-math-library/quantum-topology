/-
Removing a core in the zero section whose shadow bounds a coordinate disc.
-/
import Canon.Lemmas.PlaneIsotopy.ChartShrink
import Canon.Lemmas.Skein.CoreTwist
import Canon.Lemmas.Skein.Fibred.Cores
import Canon.Lemmas.Skein.Fibred.DiscBall
import Canon.Lemmas.Skein.Fibred.Reparam
import Canon.Lemmas.Skein.TrivialUnionThin

/-!
# Removing a trivial component of a link in an `I`-bundle

Let `p : M → F` be a smooth `I`-bundle over a surface with zero section `s`, the total space `M`
being an oriented three-manifold, and let a system of cores lie in the zero section.  If the
shadow of one of the cores is the unit circle of a system of smooth local coordinates of `F`
whose image contains the closed unit disc, then every framed link on these cores lies, in the
Kauffman bracket skein module, in the span of the framed links on the other cores.

The coordinate disc is first shrunk by an isotopy of the surface, which moves all the cores
inside the zero section, until it lies over a small disc on which a fibre chart is available.
There the distinguished core is lifted, along the fibres, to a height above the zero section, so
that it becomes the core of the standard flat annulus of a coordinate ball missing the zero
section.  Since the framed links with given cores are unit multiples of each other, one may take
the framed link made of thin bands around the other cores and this annulus; the relation removing
a trivial component then applies.

The statements are made for a smooth map `p` with a smooth section `s`, both preserving interior
points (`Skein.Fibred.IsSectioned`): the projection and the zero section of a smooth `I`-bundle,
or the first projection of a thickened surface with its section at the height `0`.  The image of
`s` is called the zero section throughout.

## Main results

* `Skein.Fibred.IsCoreSystem.comp_injective`: a subsystem of a core system is a core system.
* `Skein.Fibred.coreSpan_le_of_chart_disc`: removing a core of the zero section whose shadow is
  the unit circle of a coordinate disc.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold I ∞ M] in
/-- A subsystem of a core system is a core system. -/
theorem IsCoreSystem.comp_injective {n m : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    {f : Fin m → Fin n} (hf : Function.Injective f) : IsCoreSystem I fun j => c (f j) :=
  ⟨fun j => hc.1 (f j), fun j => hc.2.1 (f j), fun j => hc.2.2.1 (f j),
    fun _ _ t t' h => ⟨hf (hc.2.2.2.1 _ _ t t' h).1, (hc.2.2.2.1 _ _ t t' h).2⟩,
    fun j => hc.2.2.2.2 (f j)⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Removing a component whose shadow bounds a disc.**  In an
`I`-bundle over a surface, let a core system lie in the zero section and let the shadow of one of
its curves be the unit circle of a system of smooth local coordinates of the surface whose image
contains the closed unit disc.  Then the framed links on these cores lie, in the Kauffman
bracket skein module, in the span of the framed links on the other cores. -/
theorem coreSpan_le_of_chart_disc [T2Space M] [T2Space F] (hE : Module.finrank ℝ E = 3)
    {p : M → F} {s : F → M} (hps : IsSectioned I (𝓡∂ 2) p s)
    (o : Manifold.Orientation I M) (hfib : IsFibred o p) (R : Type*) [CommRing R] (A : Rˣ)
    {n : ℕ}
    {c : Fin (n + 1) → ℝ → M} (hc : IsCoreSystem I c) (hcs : ∀ i t, c i t = s (p (c i t)))
    (i₀ : Fin (n + 1)) {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ e.symm e.target)
    (hball : Metric.closedBall 0 1 ⊆ e.target)
    (hC : (Set.range fun t => p (c i₀ t)) = e.symm '' Metric.sphere 0 1) :
    coreSpan o R A c ≤ coreSpan o R A fun j => c (i₀.succAbove j) := by
  classical
  have hp := isSmoothlyFibred_of_isSectioned hfib hps
  obtain ⟨ρ, φ, U, ℓ, hρ, hρ1, hφ, hmiss, hsubU, hℓ, hℓp, hℓim⟩ :=
    exists_isOrientedBall_over_disc hE hps o hfib he he'
      (hball (Metric.mem_closedBall_self zero_le_one))
  obtain ⟨Φ, hΦ1, hΦ0, hΦe⟩ := exists_isotopy_shrink he he' hball hρ hρ1
  -- the cores moved by the isotopy
  obtain ⟨hc1, hspan1⟩ := coreSpan_eq_of_isotopy hps o R A hc hcs Φ hΦ1 hΦ0
  set c1 : Fin (n + 1) → ℝ → M := fun i t => s (Φ (1, p (c i t))).2 with hc1_def
  have hcs1 : ∀ i t, c1 i t = s (p (c1 i t)) := fun i t => by
    simp only [hc1_def, hps.proj_section]
  obtain ⟨hreg1, hcr1⟩ := isRegularOver_of_zeroSection hps o hc1 hcs1
  have hcsub : IsCoreSystem I fun j => c (i₀.succAbove j) :=
    hc.comp_injective Fin.succAbove_right_injective
  obtain ⟨-, hspand⟩ := coreSpan_eq_of_isotopy hps o R A hcsub (fun j t => hcs _ t) Φ hΦ1 hΦ0
  -- the shadow of the distinguished curve is now the circle of radius `ρ`
  have hpc1 : ∀ i t, p (c1 i t) = (Φ (1, p (c i t))).2 := fun i t => hps.proj_section _
  have hsh : ∀ t, p (c1 i₀ t) ∈ e.symm '' Metric.sphere 0 ρ := by
    intro t
    have h1 : p (c i₀ t) ∈ e.symm '' Metric.sphere 0 1 := by
      rw [← hC]
      exact ⟨t, rfl⟩
    obtain ⟨v, hv, hvt⟩ := h1
    refine ⟨ρ • v, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm] at hv ⊢
      rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hρ.le]
    · rw [hpc1, ← hvt, hΦe v (Metric.sphere_subset_closedBall hv)]
  have hshsurj : ∀ y ∈ e.symm '' Metric.sphere 0 ρ, ∃ t, p (c1 i₀ t) = y := by
    rintro _ ⟨w, hw, rfl⟩
    have hv : ρ⁻¹ • w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_sphere_zero_iff_norm] at hw ⊢
      rw [norm_smul, hw, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_cancel₀ hρ.ne']
    have h1 : e.symm (ρ⁻¹ • w) ∈ Set.range fun t => p (c i₀ t) := by
      rw [hC]
      exact ⟨_, hv, rfl⟩
    obtain ⟨t, ht⟩ := h1
    have ht' : p (c i₀ t) = e.symm (ρ⁻¹ • w) := ht
    refine ⟨t, ?_⟩
    rw [hpc1, ht', hΦe _ (Metric.sphere_subset_closedBall hv), smul_smul,
      mul_inv_cancel₀ hρ.ne', one_smul]
  -- the distinguished curve is lifted off the zero section
  set c2 : Fin (n + 1) → ℝ → M :=
    fun i t => if i = i₀ then ℓ (p (c1 i₀ t)) else c1 i t with hc2_def
  have hc2i₀ : ∀ t, c2 i₀ t = ℓ (p (c1 i₀ t)) := fun t => by simp [hc2_def]
  have hc2ne : ∀ j t, c2 (i₀.succAbove j) t = c1 (i₀.succAbove j) t := fun j t => by
    simp [hc2_def, Fin.succAbove_ne]
  have hc2sm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c2 i) := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      have h1 : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => ℓ (p (c1 i t)) :=
        hℓ.comp_contMDiff (hps.contMDiff_proj.comp (hc1.1 i)) fun t => hsubU (hsh t)
      exact h1.congr fun t => hc2i₀ t
    · exact (hc1.1 i).congr fun t => by simp [hc2_def, hi]
  have hc2per : ∀ i t, c2 i (t + 1) = c2 i t := by
    intro i t
    by_cases hi : i = i₀
    · subst hi
      rw [hc2i₀, hc2i₀, hc1.2.1 i t]
    · simp only [hc2_def, if_neg hi]
      exact hc1.2.1 i t
  have hc2int : ∀ i t, I.IsInteriorPoint (c2 i t) := by
    intro i t
    by_cases hi : i = i₀
    · subst hi
      rw [hc2i₀]
      exact (hℓp _ (hsubU (hsh t))).2
    · simp only [hc2_def, if_neg hi]
      exact hc1.2.2.2.2 i t
  have hc2proj : ∀ i t, p (c2 i t) = p (c1 i t) := by
    intro i t
    by_cases hi : i = i₀
    · subst hi
      rw [hc2i₀]
      exact (hℓp _ (hsubU (hsh t))).1
    · simp only [hc2_def, if_neg hi]
  have hc2 : IsCoreSystem I c2 :=
    isCoreSystem_of_proj_eq hp.1 hreg1 hcr1 hc2sm hc2per hc2int hc2proj
  have hspan2 : coreSpan o R A c1 = coreSpan o R A c2 :=
    coreSpan_eq_of_proj_eq hp.1 R A hc1 hreg1 hcr1 hc2sm hc2per hc2int hc2proj
  have hrange : (Set.range (c2 i₀)) = Set.range fun t : ℝ => φ (tiltedBand 0 (t, 0)) := by
    rw [← hℓim]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, hsh t, (hc2i₀ t).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨t, rfl⟩ := hshsurj y hy
      exact ⟨t, hc2i₀ t⟩
  rw [hspan1, hspan2, hspand]
  -- a framed link on the lifted cores
  refine Submodule.span_le.2 ?_
  rintro x ⟨b, L, hb, hL, hbc, rfl⟩
  have hbo : IsBandFamily I fun j => b (i₀.succAbove j) :=
    hb.reindex Fin.succAbove_right_injective
  have hmiss' : ∀ j t, b (i₀.succAbove j) (t, 0) ∉ φ '' standardBall := fun j t => by
    rw [hbc, hc2ne]
    exact hmiss _
  obtain ⟨w, L₀, L', hw, hw1, hthin, hL₀, happ, hL', htriv⟩ :=
    exists_isTrivialUnion_thinBand hbo hφ hmiss'
  -- the cores of the new family of bands are the lifted cores, up to the parametrisation
  have hcf := isCoreSystem_of_isBandFamily happ
  have hU : (⋃ i, Set.range (c2 i)) = ⋃ i, Set.range fun t =>
      Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q))
        (thinBand w fun j => b (i₀.succAbove j)) i (t, 0) := by
    have hthin0 : ∀ j t, thinBand w (fun j => b (i₀.succAbove j)) j (t, 0) =
        c2 (i₀.succAbove j) t := fun j t => by
      rw [thinBand_apply, mul_zero, hbc]
    ext x
    simp only [Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨i, t, rfl⟩
      rcases Fin.eq_self_or_eq_succAbove i₀ i with rfl | ⟨j, rfl⟩
      · have h1 : c2 i t ∈ Set.range fun t : ℝ => φ (tiltedBand 0 (t, 0)) := by
          rw [← hrange]
          exact ⟨t, rfl⟩
        obtain ⟨t', ht'⟩ := h1
        exact ⟨Fin.castAdd n 0, t', by rw [Fin.append_left]; exact ht'⟩
      · exact ⟨Fin.natAdd 1 j, t, by rw [Fin.append_right]; exact hthin0 j t⟩
    · rintro ⟨i, t, rfl⟩
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        have h1 : φ (tiltedBand 0 (t, 0)) ∈ Set.range (c2 i₀) := by
          rw [hrange]
          exact ⟨t, rfl⟩
        obtain ⟨t', ht'⟩ := h1
        exact ⟨i₀, t', ht'⟩
      | right j =>
        rw [Fin.append_right]
        exact ⟨i₀.succAbove j, t, (hthin0 j t).symm⟩
  have h1 := coreSpan_eq_of_iUnion_range_eq o R A hc2 hcf hU
  have h2 := coreSpan_eq_span_singleton o hE R A happ (fun _ _ => rfl) hL'
  have hmem : SkeinModule.mk o R A L ∈ coreSpan o R A c2 :=
    Submodule.subset_span ⟨b, L, hb, hL, hbc, rfl⟩
  rw [h1, h2] at hmem
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
  rw [SetLike.mem_coe, ← ha, SkeinModule.mk_trivialUnion o R A htriv]
  refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_))
  refine Submodule.subset_span ⟨thinBand w fun j => b (i₀.succAbove j), L₀, hthin, hL₀,
    fun j t => ?_, rfl⟩
  rw [thinBand_apply, mul_zero, hbc, hc2ne]

end Skein.Fibred
