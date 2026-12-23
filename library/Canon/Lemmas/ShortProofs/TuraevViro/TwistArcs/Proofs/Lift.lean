/-
The arcs and isotopies of the braiding and the twist on surfaces with planar models.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.TwistArcs.DehnArcs
import Canon.Lemmas.ShortProofs.TuraevViro.TwistArcs.HalfTwistArcs
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PlanarModel

/-!
# Arcs on surfaces with planar models

An injective continuous map of a compact surface onto a region of the plane carries arcs of the
region back to arcs of the surface, inner at the inner points, and an isotopy of the region back
to an isotopy of the surface.  For the pair of pants and the annulus this gives arcs which fulfil
the hypotheses of `TuraevViro.Surfaces.exists_chordFree_through_arcs`.

## Main results

* `ShortProofs.TuraevViroExtended.exists_surfaceIsotopy`: the lifted isotopy.
* `ShortProofs.TuraevViroExtended.exists_braidArcs`: the arcs of the braiding on a surface.
* `ShortProofs.TuraevViroExtended.exists_twistArcs`: the arcs of the twist on a surface.
-/

open Function Set
open scoped Topology Manifold ContDiff unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- A continuous family of bijections of the image of a planar model is carried back to one of
the surface. -/
theorem exists_surfaceIsotopy {X : Type*} [TopologicalSpace X] [CompactSpace X] {ι : X → ℂ}
    (hι : Continuous ι) (hιi : Injective ι) {K : ℝ × ℂ → ℂ} (hK : Continuous K)
    (hbij : ∀ s, BijOn (fun z => K (s, z)) (range ι) (range ι)) :
    ∃ G : I → X → X, Continuous (fun q : I × X => G q.1 q.2) ∧ (∀ t, Bijective (G t)) ∧
      ∀ (t : I) x, ι (G t x) = K (t, ι x) := by
  let e : X ≃ₜ range ι := (hι.isClosedEmbedding hιi).isEmbedding.toHomeomorph
  have he : ∀ y, ι (e.symm y) = y := fun y => congrArg Subtype.val (e.apply_symm_apply y)
  let G : I → X → X := fun t x =>
    e.symm ⟨K (t, ι x), (hbij t).mapsTo (mem_range_self x)⟩
  have hG : ∀ (t : I) x, ι (G t x) = K (t, ι x) := fun t x => he _
  refine ⟨G, e.symm.continuous.comp (Continuous.subtype_mk ?_ _), fun t => ⟨fun x y h => ?_,
    fun y => ?_⟩, hG⟩
  · exact hK.comp ((continuous_subtype_val.comp continuous_fst).prodMk (hι.comp continuous_snd))
  · have := congrArg ι h
    rw [hG, hG] at this
    exact hιi ((hbij t).injOn (mem_range_self x) (mem_range_self y) this)
  · obtain ⟨z, ⟨x, rfl⟩, hz⟩ := (hbij t).surjOn (mem_range_self y)
    exact ⟨x, hιi ((hG t x).trans hz)⟩

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X] {ι : X → ℂ}

/-- Arcs of the image of a planar model come from the surface, inner where they are inner. -/
theorem exists_surfaceArcs (hι : Continuous ι) (hιi : Injective ι) {k : ℕ} (c : Fin k → ℝ → ℂ)
    (hc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, c i t ∈ range ι)
    (hint : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, c i t ∈ interior (range ι)) :
    ∃ γ : Fin k → ℝ → X, (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, c i t = ι (γ i t)) ∧
      ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (γ i t) := by
  have h : ∀ i (t : ℝ), ∃ x, t ∈ Icc (0 : ℝ) 1 → c i t = ι x := fun i t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨x, hx⟩ := hc i t ht
      exact ⟨x, fun _ => hx.symm⟩
    · obtain ⟨x, -⟩ := hc i 0 (left_mem_Icc.2 zero_le_one)
      exact ⟨x, fun h => absurd h ht⟩
  choose γ hγ using h
  refine ⟨γ, hγ, fun i t ht => ?_⟩
  rw [TuraevViro.Surfaces.isInteriorPoint_iff_mem_interior_range' hι hιi,
    ← hγ i t (Ioo_subset_Icc_self ht)]
  exact hint i t ht

/-- The arcs of the braiding stay in the pair of pants. -/
theorem braidArc_mem (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    braidArc k t ∈ pantsAt (1 / 4) := by
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · simp only [braidArc_start, pantsAt, mem_ofPred_eq]
    norm_num
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · rw [braidArc_end]
    rcases neg_one_pow_eq_or ℂ (k : ℕ) with e | e <;> rw [e] <;>
      simp only [pantsAt, mem_ofPred_eq] <;> norm_num
  exact interior_subset (braidArc_mem_interior k ⟨h0, h1⟩)

/-- **The arcs of the braiding on a surface with the standard pair of pants as planar model**,
in the form in which triangulations through arcs take them: their ends lie over `1`, `1 / 3` and
`-1 / 6`, and there their tangents are not vertical. -/
theorem exists_braidArcs (hι : Continuous ι) (hιi : Injective ι)
    (hrange : range ι = pantsAt (1 / 4)) :
    ∃ γ : Fin 3 → ℝ → X, (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, braidArc i t = ι (γ i t)) ∧
      (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (γ i t)) ∧
      (∀ i, ι (γ i 0) = 1 ∧ ι (γ i 1) = (-1) ^ (i : ℕ) * (1 / 4) + 1 / 12) ∧
      (∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ i s = γ j t → (i, s) ≠ (j, t) →
        (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) ∧ ∀ r : ℝ, 0 < r →
          (1 - 2 * s) • deriv (braidArc i) s ≠ r • ((1 - 2 * t) • deriv (braidArc j) t)) ∧
      ∀ i t, t = 0 ∨ t = 1 → ∀ v : ℂ, v.re = 0 → ∀ r : ℝ, deriv (braidArc i) t ≠ r • v := by
  obtain ⟨γ, hγ, hin⟩ := exists_surfaceArcs hι hιi braidArc
    (fun i t ht => hrange ▸ braidArc_mem i ht)
    (fun i t ht => hrange ▸ braidArc_mem_interior i ht)
  refine ⟨γ, hγ, hin, fun i => ⟨?_, ?_⟩, fun i j s hs t ht h => ?_, fun i t ht v hv r h => ?_⟩
  · rw [← hγ i 0 (left_mem_Icc.2 zero_le_one), braidArc_start]
  · rw [← hγ i 1 (right_mem_Icc.2 zero_le_one), braidArc_end]
  · exact braidArc_meet i j s hs t ht (by rw [hγ i s hs, hγ j t ht, h])
  · have := congrArg Complex.re h
    rw [Complex.smul_re, hv, smul_zero] at this
    rcases ht with rfl | rfl
    exacts [(braidArc_transversal i).1 this, (braidArc_transversal i).2 this]

/-- The annulus between two concentric circles contains the open one in its interior. -/
theorem mem_interior_twistAnnulus {z : ℂ} (h1 : 1 < ‖z‖) (h2 : ‖z‖ < 2) :
    z ∈ interior twistAnnulus :=
  interior_maximal (t := {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}) (fun w (h : w ∈ {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}) =>
      (⟨h.1.le, h.2.le⟩ : 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2))
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)) ⟨h1, h2⟩

/-- **The arcs of the twist on a surface with the annulus as planar model**, in the form in
which triangulations through arcs take them: their ends lie over `1` and `2`, and there their
tangents are not vertical. -/
theorem exists_twistArcs (hι : Continuous ι) (hιi : Injective ι)
    (hrange : range ι = twistAnnulus) :
    ∃ γ : Fin 2 → ℝ → X, (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, twistArc i t = ι (γ i t)) ∧
      (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (γ i t)) ∧
      (∀ i, ι (γ i 0) = 1 ∧ ι (γ i 1) = 2) ∧
      (∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ i s = γ j t → (i, s) ≠ (j, t) →
        (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) ∧ ∀ r : ℝ, 0 < r →
          (1 - 2 * s) • deriv (twistArc i) s ≠ r • ((1 - 2 * t) • deriv (twistArc j) t)) ∧
      ∀ i t, t = 0 ∨ t = 1 → ∀ v : ℂ, v.re = 0 → ∀ r : ℝ, deriv (twistArc i) t ≠ r • v := by
  obtain ⟨γ, hγ, hin⟩ := exists_surfaceArcs hι hιi twistArc
    (fun i t ht => by
      rw [hrange]
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · simp [twistArc_start, twistAnnulus]
      rcases eq_or_lt_of_le ht.2 with rfl | h1
      · simp [twistArc_end, twistAnnulus]
      exact ⟨(norm_twistArc_mem i ⟨h0, h1⟩).1.le, (norm_twistArc_mem i ⟨h0, h1⟩).2.le⟩)
    (fun i t ht => hrange ▸
      mem_interior_twistAnnulus (norm_twistArc_mem i ht).1 (norm_twistArc_mem i ht).2)
  refine ⟨γ, hγ, hin, fun i => ⟨?_, ?_⟩, fun i j s hs t ht h => ?_, fun i t ht v hv r h => ?_⟩
  · rw [← hγ i 0 (left_mem_Icc.2 zero_le_one), twistArc_start]
  · rw [← hγ i 1 (right_mem_Icc.2 zero_le_one), twistArc_end]
  · exact twistArc_meet i j s hs t ht (by rw [hγ i s hs, hγ j t ht, h])
  · have := congrArg Complex.re h
    rw [Complex.smul_re, hv, smul_zero] at this
    rcases ht with rfl | rfl
    exacts [(twistArc_transversal i).1 this, (twistArc_transversal i).2 this]

end ShortProofs.TuraevViroExtended
