/-
Implanting a compactly supported isotopy of the plane into a surface along a chart.
-/
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Implanting an isotopy of the plane into a surface

An isotopy of the plane is given as a diffeomorphism `G` of `ℝ × ℝ²` which preserves the time
coordinate.  If it is the identity outside a compact set `K`, and `K` lies in the target of a
smooth plane chart `e` of a surface `F`, then conjugating by the chart and extending by the
identity gives an isotopy of `F`, supported in the source of the chart.

## Main results

* `PlaneIsotopy.exists_isotopy_of_chart`: the implanted isotopy.
-/

open Set Topology

open scoped Manifold ContDiff

namespace PlaneIsotopy

variable {F : Type*} [TopologicalSpace F]

/-- The map of `ℝ × F` obtained from a map `g` of `ℝ × ℝ²` by conjugating with the plane chart `e`
over its source and taking the identity elsewhere. -/
noncomputable def implant (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2)) (q : ℝ × F) : ℝ × F := by
  classical
  exact if q.2 ∈ e.source then (q.1, e.symm (g (q.1, e q.2)).2) else q

theorem implant_of_mem {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2)) {q : ℝ × F}
    (hq : q.2 ∈ e.source) : implant e g q = (q.1, e.symm (g (q.1, e q.2)).2) := by
  classical
  exact if_pos hq

theorem implant_of_notMem {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2)) {q : ℝ × F}
    (hq : q.2 ∉ e.source) : implant e g q = q := by
  classical
  exact if_neg hq

theorem implant_fst (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2)) (q : ℝ × F) :
    (implant e g q).1 = q.1 := by
  by_cases hq : q.2 ∈ e.source
  · rw [implant_of_mem g hq]
  · rw [implant_of_notMem g hq]

/-- A time-preserving injective map of `ℝ × ℝ²` which is the identity outside `K` maps each
time slice of `K` into `K`. -/
theorem snd_mem_of_mem {K : Set (EuclideanSpace ℝ (Fin 2))}
    {g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2)}
    (hg : Function.Injective g) (hg1 : ∀ q, (g q).1 = q.1) (hgK : ∀ t, ∀ x ∉ K, g (t, x) = (t, x))
    (t : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ K) : (g (t, x)).2 ∈ K := by
  by_contra hy
  have h1 : g (t, (g (t, x)).2) = (t, (g (t, x)).2) := hgK t _ hy
  have h2 : g (t, x) = (t, (g (t, x)).2) := Prod.ext (hg1 _) rfl
  have h3 : (t, (g (t, x)).2) = (t, x) := hg (h1.trans h2.symm)
  exact hy ((congrArg Prod.snd h3) ▸ hx)

theorem snd_mem_target {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hKe : K ⊆ e.target)
    {g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2)}
    (hg : Function.Injective g) (hg1 : ∀ q, (g q).1 = q.1) (hgK : ∀ t, ∀ x ∉ K, g (t, x) = (t, x))
    (t : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ e.target) : (g (t, x)).2 ∈ e.target := by
  by_cases hxK : x ∈ K
  · exact hKe (snd_mem_of_mem hg hg1 hgK t hxK)
  · rw [hgK t x hxK]
    exact hx

/-- Implanting along a chart two mutually inverse time-preserving maps of `ℝ × ℝ²` supported in
`K` gives mutually inverse maps. -/
theorem implant_implant {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hKe : K ⊆ e.target)
    {g g' : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2)}
    (hgg' : Function.LeftInverse g' g) (hg1 : ∀ q, (g q).1 = q.1)
    (hgK : ∀ t, ∀ x ∉ K, g (t, x) = (t, x)) (q : ℝ × F) :
    implant e g' (implant e g q) = q := by
  by_cases hq : q.2 ∈ e.source
  · have hy : (g (q.1, e q.2)).2 ∈ e.target :=
      snd_mem_target hKe hgg'.injective hg1 hgK q.1 (e.map_source hq)
    have hmem : (implant e g q).2 ∈ e.source := by
      rw [implant_of_mem g hq]
      exact e.map_target hy
    rw [implant_of_mem g' hmem, implant_of_mem g hq]
    have h2 : (q.1, (g (q.1, e q.2)).2) = g (q.1, e q.2) :=
      Prod.ext (hg1 (q.1, e q.2)).symm rfl
    change (q.1, e.symm (g' (q.1, e (e.symm (g (q.1, e q.2)).2))).2) = q
    rw [e.right_inv hy, h2, hgg', e.left_inv hq]
  · rw [implant_of_notMem g hq, implant_of_notMem g' hq]

variable [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- Implanting along a smooth chart a smooth time-preserving injective map of `ℝ × ℝ²` supported
in a compact subset of the chart's target gives a smooth map. -/
theorem contMDiff_implant {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ e.symm e.target)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hKe : K ⊆ e.target)
    {g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2)}
    (hgs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ g)
    (hg : Function.Injective g) (hg1 : ∀ q, (g q).1 = q.1)
    (hgK : ∀ t, ∀ x ∉ K, g (t, x) = (t, x)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞ (implant e g) := by
  have hKc : IsClosed (e.symm '' K) :=
    (hK.image_of_continuousOn (e.continuousOn_symm.mono hKe)).isClosed
  have hKs : e.symm '' K ⊆ e.source := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_target (hKe hx)
  intro q
  by_cases hq : q.2 ∈ e.source
  · -- on the chart domain the map is a composition
    have hopen : IsOpen ((univ : Set ℝ) ×ˢ e.source) := isOpen_univ.prod e.open_source
    have hmem : q ∈ (univ : Set ℝ) ×ˢ e.source := ⟨mem_univ _, hq⟩
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun p : ℝ × F => (p.1, e p.2)) ((univ : Set ℝ) ×ˢ e.source) :=
      contMDiffOn_fst.prodMk (he.comp contMDiffOn_snd fun p hp => hp.2)
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡 2) ∞
        (fun p : ℝ × F => (g (p.1, e p.2)).2) ((univ : Set ℝ) ×ˢ e.source) :=
      contMDiff_snd.comp_contMDiffOn (hgs.comp_contMDiffOn h1)
    have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
        (fun p : ℝ × F => e.symm (g (p.1, e p.2)).2) ((univ : Set ℝ) ×ˢ e.source) :=
      he'.comp h2 fun p hp => snd_mem_target hKe hg hg1 hgK p.1 (e.map_source hp.2)
    have h4 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞
        (fun p : ℝ × F => (p.1, e.symm (g (p.1, e p.2)).2)) ((univ : Set ℝ) ×ˢ e.source) :=
      contMDiffOn_fst.prodMk h3
    refine (h4.contMDiffAt (hopen.mem_nhds hmem)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with p hp
    exact implant_of_mem g hp.2
  · -- away from the support the map is the identity
    have hopen : IsOpen ((univ : Set ℝ) ×ˢ (e.symm '' K)ᶜ) := isOpen_univ.prod hKc.isOpen_compl
    have hmem : q ∈ (univ : Set ℝ) ×ˢ (e.symm '' K)ᶜ := ⟨mem_univ _, fun h => hq (hKs h)⟩
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with p hp
    by_cases hps : p.2 ∈ e.source
    · rw [implant_of_mem g hps]
      have hpK : e p.2 ∉ K := fun h => hp.2 ⟨e p.2, h, e.left_inv hps⟩
      rw [hgK p.1 _ hpK]
      exact Prod.ext rfl (e.left_inv hps)
    · rw [implant_of_notMem g hps]
      rfl

/-- **Implanting an isotopy.**  Let `e` be a smooth chart of the surface `F` with values in the
plane, and `G` an isotopy of the plane (a diffeomorphism of `ℝ × ℝ²` preserving the time
coordinate and starting at the identity) which is the identity outside a compact subset `K` of
the target of `e`.  Then there is an isotopy `Φ` of `F`, the identity outside the source of `e`,
which in the chart `e` is `G`. -/
theorem exists_isotopy_of_chart (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (he : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ e.symm e.target)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hKe : K ⊆ e.target)
    (G : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
      (ℝ × EuclideanSpace ℝ (Fin 2)))
    (hG1 : ∀ q, (G q).1 = q.1) (hG0 : ∀ x, G (0, x) = (0, x))
    (hGK : ∀ t, ∀ x ∉ K, G (t, x) = (t, x)) :
    ∃ Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F),
      (∀ q, (Φ q).1 = q.1) ∧ (∀ p, Φ (0, p) = (0, p)) ∧
      (∀ t, ∀ p ∉ e.source, Φ (t, p) = (t, p)) ∧
      ∀ t, ∀ p ∈ e.source, (Φ (t, p)).2 ∈ e.source ∧ e (Φ (t, p)).2 = (G (t, e p)).2 := by
  have hS1 : ∀ q, (G.symm q).1 = q.1 := fun q => by
    have := hG1 (G.symm q)
    rw [G.apply_symm_apply] at this
    exact this.symm
  have hSK : ∀ t, ∀ x ∉ K, G.symm (t, x) = (t, x) := fun t x hx => by
    have := G.symm_apply_apply (t, x)
    rwa [hGK t x hx] at this
  have hmemT : ∀ t, ∀ p ∈ e.source, (G (t, e p)).2 ∈ e.target := fun t p hp =>
    snd_mem_target hKe G.injective hG1 hGK t (e.map_source hp)
  let Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F) :=
    { toFun := implant e G
      invFun := implant e G.symm
      left_inv := implant_implant hKe G.symm_apply_apply hG1 hGK
      right_inv := implant_implant hKe G.apply_symm_apply hS1 hSK
      contMDiff_toFun := contMDiff_implant he he' hK hKe G.contMDiff G.injective hG1 hGK
      contMDiff_invFun :=
        contMDiff_implant he he' hK hKe G.symm.contMDiff G.symm.injective hS1 hSK }
  have hΦ : ∀ q, Φ q = implant e G q := fun q => rfl
  refine ⟨Φ, fun q => ?_, fun p => ?_, fun t p hp => ?_, fun t p hp => ?_⟩
  · rw [hΦ, implant_fst]
  · rw [hΦ]
    by_cases hp : p ∈ e.source
    · rw [implant_of_mem (q := (0, p)) G hp]
      change (0, e.symm (G (0, e p)).2) = (0, p)
      rw [hG0, e.left_inv hp]
    · exact implant_of_notMem (q := (0, p)) G hp
  · rw [hΦ]
    exact implant_of_notMem (q := (t, p)) G hp
  · rw [hΦ, implant_of_mem (q := (t, p)) G hp]
    exact ⟨e.map_target (hmemT t p hp), e.right_inv (hmemT t p hp)⟩

end PlaneIsotopy
