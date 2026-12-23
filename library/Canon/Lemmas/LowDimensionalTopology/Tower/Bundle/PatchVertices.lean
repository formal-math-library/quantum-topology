/-
The vertices of a patched complex.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseSides
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.LabelList
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.Patchwork
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ProductMap

/-!
# The vertices of a patched complex

A complex on a large set of vertices is the same complex on the subset of those it uses.  In a
patched complex the corners of one triangle are neighbours in their list, and so are a corner and
the vertices of a triangle at it, up to one image.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.restrictWeights`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.bijOn_restrictWeights`, `exists_common_corners`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

section Restrict

variable {X : Type*} [Fintype X] [DecidableEq X] (U : Finset X)

/-- Weights read on a subset of the vertices. -/
def restrictWeights : (X → ℝ) →ₗ[ℝ] (U → ℝ) :=
  LinearMap.funLeft ℝ ℝ Subtype.val

variable {U}

/-- Weights inside the subset are known from those read on it. -/
theorem restrictWeights_spec {μ : Finset X} (hμ : μ ⊆ U) {z : X → ℝ} (hz : z ∈ weightsOn μ) :
    restrictWeights U z ∈ weightsOn (μ.subtype (· ∈ U)) ∧
      pushWeights Subtype.val (restrictWeights U z) = z := by
  have himg : (μ.subtype (· ∈ U)).image Subtype.val = μ := by
    ext x
    simpa using fun hx => hμ hx
  obtain ⟨y, hy, rfl⟩ : z ∈ pushWeights Subtype.val '' weightsOn (μ.subtype (· ∈ U)) := by
    rwa [image_pushWeights Subtype.val_injective.injOn, himg]
  have : restrictWeights U (pushWeights Subtype.val y) = y :=
    funext fun v => pushWeights_apply_of_injective Subtype.val_injective y v
  rw [this]
  exact ⟨hy, rfl⟩

/-- **The complex on the subset.** -/
theorem bijOn_restrictWeights {K : Finset (Finset X)} (hK : ∀ μ ∈ K, μ ⊆ U) :
    BijOn (restrictWeights U) (trianglesSpace (K : Set (Finset X)))
        (trianglesSpace ↑(K.image fun μ => μ.subtype (· ∈ U))) ∧
      InvOn (pushWeights Subtype.val) (restrictWeights U) (trianglesSpace (K : Set (Finset X)))
        (trianglesSpace ↑(K.image fun μ => μ.subtype (· ∈ U))) := by
  have hinv : InvOn (pushWeights Subtype.val) (restrictWeights U)
      (trianglesSpace (K : Set (Finset X)))
      (trianglesSpace ↑(K.image fun μ => μ.subtype (· ∈ U))) := by
    refine ⟨fun z hz => ?_, fun y _ => funext fun v =>
      pushWeights_apply_of_injective Subtype.val_injective y v⟩
    obtain ⟨μ, hμ, hzμ⟩ := mem_iUnion₂.1 hz
    exact (restrictWeights_spec (hK μ hμ) hzμ).2
  refine ⟨hinv.bijOn (fun z hz => ?_) (fun y hy => ?_), hinv⟩
  · obtain ⟨μ, hμ, hzμ⟩ := mem_iUnion₂.1 hz
    exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hμ))
      (restrictWeights_spec (hK μ hμ) hzμ).1
  · obtain ⟨ν, hν, hyν⟩ := mem_iUnion₂.1 hy
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 hν
    refine mem_biUnion (Finset.mem_coe.2 hμ) ?_
    have := pushWeights_mem Subtype.val hyν
    rwa [show (μ.subtype (· ∈ U)).image Subtype.val = μ by
      ext x; simpa using fun hx => hK μ hμ hx] at this

omit [DecidableEq X] in
/-- The image of a complex is the complex of the images. -/
theorem image_trianglesSpace {Y : Type*} [Fintype Y] [DecidableEq Y] {φ : X → Y}
    {E : Set (Finset X)} (hφ : ∀ e ∈ E, InjOn φ e) :
    pushWeights φ '' trianglesSpace E = trianglesSpace ((fun e => e.image φ) '' E) := by
  simp only [trianglesSpace, image_iUnion₂, biUnion_image]
  exact iUnion₂_congr fun e he => image_pushWeights (hφ e he)

/-- Weights on the right summand alone are read as weights on the vertices for them. -/
theorem restrictWeights_elim {A G : Type*} [DecidableEq A] [Fintype G] [DecidableEq G]
    {U : Finset (A ⊕ G)} {vtx : G → U} {z : G → ℝ}
    (hz : ∀ g, z g ≠ 0 → (vtx g).1 = Sum.inr g) :
    restrictWeights U (Sum.elim (0 : A → ℝ) z) = pushWeights vtx z := by
  funext w
  rw [restrictWeights, LinearMap.funLeft_apply, pushWeights_eval]
  rcases hw : w.1 with q | g
  · refine (Finset.sum_eq_zero fun g _ => ?_).symm
    by_cases h : z g = 0
    · simp [h]
    · exact if_neg fun e => by simpa [hw] using (hz g h).symm.trans (congrArg _ e)
  · rw [Sum.elim_inr, Finset.sum_eq_single g]
    · by_cases h : z g = 0
      · simp [h]
      · rw [if_pos (Subtype.ext ((hz g h).trans hw.symm))]
    · intro g' _ hg'
      by_cases h : z g' = 0
      · simp [h]
      · exact if_neg fun e => hg' (Sum.inr_injective
          ((hz g' h).symm.trans ((congrArg _ e).trans hw)))
    · simp

end Restrict

variable {W G N : Type*} [DecidableEq W] {π : W → G} {l : N → List W} {P : Set G} {M : List W}

/-- Two boundary vertices of a triangle are one or neighbours. -/
theorem eq_or_side_of_inr {σ : Finset (Option W ⊕ W)} (hσ : σ ∈ ringTriangles M) {a b : W}
    (ha : Sum.inr a ∈ σ) (hb : Sum.inr b ∈ σ) : a = b ∨ s(a, b) ∈ cyclicSides M := by
  obtain ⟨e, he, hends⟩ := exists_side_of_inr hσ
  rcases hends a ha with rfl | rfl <;> rcases hends b hb with rfl | rfl
  exacts [.inl rfl, .inr ⟨e, he, rfl⟩, .inr ⟨e, he, Sym2.eq_swap⟩, .inl rfl]

/-- A boundary vertex of a triangle is the corner of an inner vertex of it or next to it. -/
theorem eq_or_side_of_inl {σ : Finset (Option W ⊕ W)} (hσ : σ ∈ ringTriangles M) {a c : W}
    (hc : Sum.inl (some c) ∈ σ) (ha : Sum.inr a ∈ σ) : a = c ∨ s(a, c) ∈ cyclicSides M :=
  (ring_neighbour hσ hc ha).imp id fun h => ⟨_, h, Sym2.eq_swap⟩

/-- **Corners of triangles with a common vertex are at or next to corners with one image.** -/
theorem exists_common_corners {t t' : N} {σ σ' : Finset (Option W ⊕ W)}
    (hσ : σ ∈ ringTriangles (corners π l P t)) (hσ' : σ' ∈ ringTriangles (corners π l P t'))
    {v v' : Option W ⊕ W} (hv : v ∈ σ) (hv' : v' ∈ σ') (he : ringEmb π t v = ringEmb π t' v')
    {a a' : W} (ha : Sum.inr a ∈ σ) (ha' : Sum.inr a' ∈ σ') :
    ∃ c c', π c = π c' ∧ (a = c ∨ s(a, c) ∈ cyclicSides (corners π l P t)) ∧
      (a' = c' ∨ s(a', c') ∈ cyclicSides (corners π l P t')) := by
  rcases v with q | b <;> rcases v' with q' | b' <;> simp [ringEmb] at he
  · obtain ⟨rfl, rfl⟩ := he
    rcases q with _ | c
    · exact absurd ha (inr_notMem_of_centre hσ hv a)
    exact ⟨c, c, rfl, eq_or_side_of_inl hσ hv ha, eq_or_side_of_inl hσ' hv' ha'⟩
  · exact ⟨b, b', he, eq_or_side_of_inr hσ ha hv, eq_or_side_of_inr hσ' ha' hv'⟩

variable [DecidableEq G] [DecidableEq N] [Fintype N]

/-- Neighbouring corners are in one triangle. -/
theorem exists_patchTriangle_of_side {t : N} {a b : W}
    (h : s(a, b) ∈ cyclicSides (corners π l P t)) :
    ∃ μ ∈ patchTriangles π l P, Sum.inr (π a) ∈ μ ∧ Sum.inr (π b) ∈ μ := by
  obtain ⟨e, he, hab⟩ := h
  refine ⟨_, Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, Finset.mem_image_of_mem _
    (mem_ringTriangles.2 ⟨e, he, .inr (.inl rfl)⟩)⟩, ?_⟩
  rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ringEmb]

/-- A marked point on a side is a vertex. -/
theorem exists_patchTriangle_of_geoSide {s : Finset G} (hs : s ∈ geoSides π l) {g : G}
    (hg : g ∈ s) (hgP : g ∈ P) : ∃ μ ∈ patchTriangles π l P, Sum.inr g ∈ μ := by
  obtain ⟨t, a, b, hab, rfl⟩ := hs
  obtain ⟨c, hc, rfl⟩ : ∃ c ∈ l t, π c = g := by
    obtain ⟨e, he, hee⟩ := hab
    obtain ⟨h1, h2⟩ := mem_of_mem_closedSides he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases Sym2.eq_iff.1 hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hg with h | h
    exacts [⟨_, h1, h.symm⟩, ⟨_, h2, h.symm⟩, ⟨_, h2, h.symm⟩, ⟨_, h1, h.symm⟩]
  have hcc : c ∈ corners π l P t := by
    classical exact List.mem_filter.2 ⟨hc, decide_eq_true (.inl hgP)⟩
  obtain ⟨z, hz, hcz⟩ := exists_cyclicSide hcc
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hcz
  obtain ⟨μ, hμ, h1, -⟩ := exists_patchTriangle_of_side (π := π) hz
  exact ⟨μ, hμ, h1⟩

omit [DecidableEq W] [DecidableEq N] [Fintype N] in
/-- Near points keep their weights. -/
theorem IsPlacing.linearCombination_pos_of_near [DecidableEq W] [Fintype G]
    {pos : G → G → ℝ} {place : N → W → W → ℝ} (hp : IsPlacing π l P pos place) {z : G → ℝ}
    (hz : ∀ g, z g ≠ 0 → g ∈ nearSet π l P) : Fintype.linearCombination ℝ pos z = z := by
  rw [Fintype.linearCombination_apply]
  funext g
  rw [Finset.sum_apply, Finset.sum_eq_single g]
  · by_cases h : z g = 0
    · simp [h]
    · simp [hp.pos_near g (hz g h)]
  · intro g' _ hne
    by_cases h : z g' = 0
    · simp [h]
    · simp [hp.pos_near g' (hz g' h), Pi.single_eq_of_ne hne.symm]
  · simp

end LowDimensionalTopology.Tower.Bundle
