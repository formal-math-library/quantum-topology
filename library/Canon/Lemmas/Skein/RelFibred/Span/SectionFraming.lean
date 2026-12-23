/-
Collared framings in the section of a curve system of the surface.
-/
import Canon.Lemmas.Skein.RelFibred.ShadowMulticurve
import Canon.Lemmas.Skein.Relative.IsoNarrow
import Canon.Lemmas.Skein.Fibred.Cores
import Canon.Lemmas.Skein.Fibred.ZeroSection

/-!
# Collared framings in the section

Let `p : W → F` be a fibred map from an oriented three-manifold to a surface with boundary, with
a section `s`, and let the framed points `ξ` be in standard position at the charts `χ i`.  The
spanning part of the basis theorem for the relative skein module ends in the relative framed
links whose centre lines lie in the section: this file names them and collects the two
operations on good parametrisations which lead to them without moving a centre line of a
rectangle.

## Main definitions

* `Skein.RelFibred.IsSectionFraming o p s ξ χ C L`: the subset `L` is the relative framed link of
  a good parametrisation whose centre lines lie in the section with shadow `C`, no closed one
  with a shadow bounding a disc.

## Main results

* `Skein.RelFibred.IsRelBandGerm.zone_subset_image_arcSet`: the zone lies under the rectangles.
* `Skein.RelFibred.IsGenericParam.of_closed_section`: the closed bands of a good parametrisation
  without crossings may be replaced by closed bands with centre lines in the section, off the
  shadows of the rectangles.
* `Skein.RelFibred.IsGenericParam.narrow`: narrowed bands form a good parametrisation.
* `Skein.RelFibred.IsSectionFraming.isSmoothRelMulticurve_and_isRelFramingOf`: a collared framing
  in the section of `C` is a framing of `s '' C`, and `C` is a smooth relative multicurve.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ}
  {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {δ : ℝ}

/-! ### The zone lies under the collars -/

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] [T2Space W] [IsManifold I ∞ W] in
/-- The zone of the size of the collars of a relative band germ with ends in standard position
lies under the rectangles. -/
theorem IsRelBandGerm.zone_subset_image_arcSet (hba : IsRelBandGerm I s χ δ b a)
    (hps : ∀ y, p (s y) = y) (hst : IsStandardEnds s ξ χ) : zone χ δ ⊆ p '' arcSet a := by
  obtain ⟨hδ, hδ', hcol⟩ := hba.isCollared
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) δ := ⟨le_rfl, hδ.le⟩
  intro y hy
  obtain ⟨i, τ, hτ, t, ht, rfl⟩ := exists_of_mem_zone hy
  have ht' : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
  have hτ1 : τ ≤ 1 := by linarith [hτ.2]
  obtain ⟨j, hj⟩ := hba.surjective i
  obtain ⟨i₁, i₂, hii⟩ := hcol j
  -- two collar bands with the same corner belong to the same chart
  have hchart : ∀ i', collarBand s (χ i') (0, 0) = collarBand s (χ i) (0, 0) → i' = i := by
    intro i' hi'
    have h1 := congrArg p hi'
    rw [proj_collarBand hps, proj_collarBand hps] at h1
    exact hst.eq_of_mem_source (hst.symm_halfPoint_mem_source i' zero_le_one (by simp))
      (h1 ▸ hst.symm_halfPoint_mem_source i zero_le_one (by simp))
  rcases hj with hj | hj
  · have h1 := (hii 0 h00 0 h0).1
    rw [neg_zero] at h1
    obtain rfl := hchart i₁ (h1.symm.trans hj)
    refine ⟨a j (τ, -t), ⟨j, τ, -t, hτ.1, hτ1, by rwa [abs_neg], rfl⟩, ?_⟩
    rw [(hii τ hτ (-t) ⟨by linarith [ht'.2], by linarith [ht'.1]⟩).1, neg_neg,
      proj_collarBand hps]
  · have h1 := (hii 0 h00 0 h0).2
    rw [sub_zero] at h1
    obtain rfl := hchart i₂ (h1.symm.trans hj)
    refine ⟨a j (1 - τ, t), ⟨j, 1 - τ, t, by linarith, by linarith [hτ.1], ht, rfl⟩, ?_⟩
    rw [(hii τ hτ t ht').2, proj_collarBand hps]

/-! ### Closed bands in the section over the complement of the rectangles -/

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- **New closed bands in the section.**  Let `(b, a)` be a good parametrisation of a relative
framed link whose centre lines have shadows without crossings.  If `b'` are closed bands, with
the same rectangles `a`, whose centre lines lie in the section and not over the rectangles, then
`(b', a)` is a good parametrisation of the same size, without crossings. -/
theorem IsGenericParam.of_closed_section (h : IsGenericParam o p s ξ χ δ b a)
    (hcr : shadowCrossings p (relCoreSet b a) = ∅) (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) {n' : ℕ} {b' : Fin n' → ℝ × ℝ → W}
    (h' : IsRelLinkParam I univ ξ b' a) (hsec : ∀ i σ, b' i (σ, 0) = s (p (b' i (σ, 0))))
    (hover : ∀ i σ, p (b' i (σ, 0)) ∉ p '' arcSet a) :
    IsGenericParam o p s ξ χ δ b' a ∧ shadowCrossings p (relCoreSet b' a) = ∅ := by
  have hba := h.isRelBandGerm hst
  have hba' := h'.isRelBandGerm hst h.isCollared
  have hinj₀ : InjOn p (relCoreSet b a) := shadowCrossings_eq_empty_iff.1 hcr
  have harc : ∀ j σ, 0 ≤ σ → σ ≤ 1 → a j (σ, 0) ∈ arcSet a := fun j σ h0 h1 =>
    ⟨j, σ, 0, h0, h1, by simp, rfl⟩
  -- the projection is injective on the new centre lines
  have hinj : InjOn p (relCoreSet b' a) := by
    rintro x (⟨i, σ, rfl⟩ | ⟨j, σ, h0, h1, rfl⟩) x' (⟨i', σ', rfl⟩ | ⟨j', σ', h0', h1', rfl⟩)
      hxx
    · rw [hsec i σ, hsec i' σ', hxx]
    · exact absurd ⟨_, harc j' σ' h0' h1', hxx.symm⟩ (hover i σ)
    · exact absurd ⟨_, harc j σ h0 h1, hxx⟩ (hover i' σ')
    · exact hinj₀ (Or.inr ⟨j, σ, h0, h1, rfl⟩) (Or.inr ⟨j', σ', h0', h1', rfl⟩) hxx
  have hsame : ∀ {x y : Fin (n' + m)} {σ σ' : ℝ}, σ ∈ window (relPer n' m) x →
      σ' ∈ window (relPer n' m) y →
      p (relGerm b' a x (σ, 0)) = p (relGerm b' a y (σ', 0)) →
      SameParam (relPer n' m) x y σ σ' := fun hσ hσ' hxy =>
    hba'.sameParam_of_injOn hinj hσ hσ' hxy
  have hzone : zone χ δ ⊆ p '' arcSet a := hba.zone_subset_image_arcSet hps.proj_section hst
  have hc : IsCoreSystem I fun i σ => b' i (σ, 0) := isCoreSystem_of_isBandFamily h'.1
  have hregc := (isRegularOver_of_zeroSection hps o hc hsec).1.1
  refine ⟨⟨h', h.isCollared, fun x σ hσ hz => ?_, ⟨fun e ψ hψ x σ hσ _ hsrc => ?_,
    fun e ψ hψ x y σ hσ σ' hσ' _ _ hxy hne => absurd (hsame hσ hσ' hxy) hne,
    fun x y z σ hσ σ' hσ' σ'' hσ'' _ hxy _ => Or.inl (hsame hσ hσ' hxy)⟩, ?_⟩,
    shadowCrossings_eq_empty_iff.2 hinj⟩
  · -- clean
    induction x using Fin.addCases with
    | left i =>
      rw [relGerm_castAdd] at hz
      exact absurd (hzone hz) (hover i σ)
    | right j =>
      rw [relGerm_natAdd] at hz ⊢
      rw [window_eq_Icc (relPer_natAdd j)] at hσ
      have h1 := h.isClean (Fin.natAdd n j) σ (by rwa [window_eq_Icc (relPer_natAdd j)])
        (by rwa [relGerm_natAdd])
      rwa [relGerm_natAdd] at h1
  · -- regular
    induction x using Fin.addCases with
    | left i =>
      have hf : (fun t => e (p (relGerm b' a (Fin.castAdd m i) (t, 0)))) =
          fun t => e (p (b' i (t, 0))) := funext fun t => by rw [relGerm_castAdd]
      have hsrc' : p (b' i (σ, 0)) ∈ e.source := by simpa using hsrc
      rw [hf]
      exact hregc e ψ hψ i σ (mem_univ _) hsrc'
    | right j =>
      have hf : (fun t => e (p (relGerm b' a (Fin.natAdd n' j) (t, 0)))) =
          fun t => e (p (relGerm b a (Fin.natAdd n j) (t, 0))) := funext fun t => by
        rw [relGerm_natAdd, relGerm_natAdd]
      have hsrc' : p (a j (σ, 0)) ∈ e.source := by simpa using hsrc
      rw [window_eq_Icc (relPer_natAdd j)] at hσ
      rw [hf]
      exact h.isRegularOverOn.1 e ψ hψ (Fin.natAdd n j) σ
        (by rwa [window_eq_Icc (relPer_natAdd j)]) (mem_univ _) (by simpa using hsrc')
  · rw [shadowCrossings_eq_empty_iff.2 hinj]
    exact finite_empty

/-! ### Narrowed bands -/

omit [T2Space F] in
/-- **Narrowed bands.**  The bands of a good parametrisation of size `δ`, narrowed by a taper
which leaves the rectangles of full width up to the depth `δ / 2`, form a good parametrisation
of size `δ / 2` with the same centre lines. -/
theorem IsGenericParam.narrow (h : IsGenericParam o p s ξ χ δ b a)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ) {c : ℝ} {w : ℝ → ℝ}
    (hT : IsTaper c w) (hw : ∀ τ, τ ≤ δ / 2 ∨ 1 - δ / 2 ≤ τ → w τ = 1) :
    IsGenericParam o p s ξ χ (δ / 2) (thinBand c b) (narrowArc (fun _ => w) a) ∧
      relCoreSet (thinBand c b) (narrowArc (fun _ => w) a) = relCoreSet b a := by
  obtain ⟨hδ, hδ', hcol⟩ := h.isCollared
  have hcore : ∀ x, ∀ σ ∈ window (relPer n m) x,
      relGerm (thinBand c b) (narrowArc (fun _ => w) a) x (σ, 0) = relGerm b a x (σ, 0) := by
    intro x σ _
    induction x using Fin.addCases with
    | left i => rw [relGerm_castAdd, relGerm_castAdd, thinBand_apply, mul_zero]
    | right j => rw [relGerm_natAdd, relGerm_natAdd, narrowArc_apply, mul_zero]
  have hcol' : IsCollared s χ (δ / 2) (narrowArc (fun _ => w) a) := by
    refine ⟨half_pos hδ, by linarith, fun j => ?_⟩
    obtain ⟨i, i', hii⟩ := hcol j
    refine ⟨i, i', fun σ hσ t ht => ?_⟩
    rw [narrowArc_apply, narrowArc_apply, hw σ (Or.inl hσ.2),
      hw (1 - σ) (Or.inr (by linarith [hσ.2])), one_mul]
    exact hii σ ⟨hσ.1, by linarith [hσ.2]⟩ t ht
  exact ⟨h.of_core_eq hps hst (h.isRelLinkParam.narrow_of_isTaper hT) hcol' (by linarith) hcore,
    relCoreSet_eq_of_core_eq hcore⟩

/-! ### Framings in the section -/

/-- The subset `L` of `W` is a **collared framing in the section** of the curve system `C` of
the surface: `L` is the relative framed link of a good parametrisation whose centre lines lie in
the section, with shadow `C`, and no closed centre line has a shadow bounding a disc. -/
def IsSectionFraming (o : Manifold.Orientation I W) (p : W → F) (s : F → W) {k : ℕ}
    (ξ : Fin k → ℝ → W) (χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2))
    (C : Set F) (L : Set W) : Prop :=
  ∃ (δ : ℝ) (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
    IsGenericParam o p s ξ χ δ b a ∧ (∀ x ∈ relCoreSet b a, s (p x) = x) ∧
    (∀ i, ¬ Surface.BoundsSmoothDisk (range fun σ => p (b i (σ, 0)))) ∧
    C = p '' relCoreSet b a ∧ L = bandSet b ∪ arcSet a

/-- A collared framing in the section of `C` is a framing of the copy of `C` in the section,
and `C` is a smooth relative multicurve. -/
theorem IsSectionFraming.isSmoothRelMulticurve_and_isRelFramingOf {C : Set F} {L : Set W}
    (h : IsSectionFraming o p s ξ χ C L) (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ) :
    Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C ∧
      Directed.IsRelFramingOf I univ ξ L (s '' C) := by
  obtain ⟨δ, n, m, b, a, hg, hsec, hdisc, rfl, rfl⟩ := h
  have hinj : InjOn p (relCoreSet b a) := fun x hx x' hx' hxx => by
    rw [← hsec x hx, ← hsec x' hx', hxx]
  refine ⟨hg.isSmoothRelMulticurve_shadow hp hps hst (shadowCrossings_eq_empty_iff.2 hinj) hdisc,
    ⟨n, m, b, a, hg.isRelLinkParam, rfl⟩, n, m, b, a, hg.isRelLinkParam, rfl, ?_⟩
  rw [image_image]
  exact (image_congr hsec).trans (image_id _)

end Skein.RelFibred
