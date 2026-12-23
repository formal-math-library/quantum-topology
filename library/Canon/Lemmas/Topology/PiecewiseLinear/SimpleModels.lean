/-
Charts on squares, wings and the octahedron, for the tests of simple polyhedra.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.PolytopeZeroSet
import Canon.Topology.PiecewiseLinear.PointKind

/-!
# Charts of simple polyhedra

* `Geometry.SimplicialComplex.isPLEmbeddingOn_of_cells`: PL embeddings of a polyhedron, affine on
  the sign cells of given functionals.
* `SpineModel.disc_eq_Icc`, `SpineModel.halfDisc_eq_Icc`: two of the models as boxes.
* `Geometry.SimplicialComplex.IsPLPointOfKind.affine`: points of a square carried into a polyhedron
  by an affine map.
-/

noncomputable section

namespace SpineModel

open Set

theorem disc_eq_Icc : disc = Icc ![-1, -1, 0] ![1, 1, 0] := by
  ext x
  simp only [disc, mem_ofPred_eq, mem_Icc, Pi.le_def, Fin.forall_fin_succ, abs_le]
  simp
  grind

theorem halfDisc_eq_Icc : halfDisc = Icc ![0, -1, 0] ![1, 1, 0] := by
  ext x
  simp only [halfDisc, disc, mem_ofPred_eq, mem_Icc, Pi.le_def, Fin.forall_fin_succ, abs_le]
  simp
  grind

theorem zero_mem_halfDisc : (0 : Fin 3 → ℝ) ∈ halfDisc := by
  simp [halfDisc, disc]

theorem zero_mem_tripleLineEnd : (0 : Fin 3 → ℝ) ∈ tripleLineEnd :=
  ⟨⟨0, 0, 0, by simp, le_rfl, zero_le_one, by simp⟩, le_rfl⟩

/-- The three wings, by coordinates. -/
theorem mem_tripleLine_iff {x : Fin 3 → ℝ} :
    x ∈ tripleLine ↔ |x 0| ≤ 1 ∧ ((x 2 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ∨
      (x 1 = 0 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1) ∨ (x 1 = x 2 ∧ -1 ≤ x 1 ∧ x 1 ≤ 0)) := by
  constructor
  · rintro ⟨t, k, s, ht, hs0, hs1, rfl⟩
    fin_cases k <;> simp [wingEnd, ht, hs0, hs1]
  · rintro ⟨h0, ⟨h2, h⟩ | ⟨h1, h⟩ | ⟨h12, h⟩⟩
    · exact ⟨x 0, 0, x 1, h0, h.1, h.2, by ext i; fin_cases i <;> simp [wingEnd, h2]⟩
    · exact ⟨x 0, 1, x 2, h0, h.1, h.2, by ext i; fin_cases i <;> simp [wingEnd, h1]⟩
    · exact ⟨x 0, 2, -x 1, h0, by linarith, by linarith,
        by ext i; fin_cases i <;> simp [wingEnd, h12]⟩

end SpineModel

namespace Geometry.SimplicialComplex

open Set Topology SpineModel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A function that is affine on the sign cells of `L` is a PL embedding of a set triangulated
inside a complex respecting the signs, where it is injective. -/
theorem isPLEmbeddingOn_of_cells {X : Set E} (T : SimplicialComplex ℝ E) (hT : T.faces.Finite)
    (hX : T.space = X) {f : E → F} (hf : InjOn f X)
    (ha : ∀ σ ∈ T.faces, ∃ g : E →ᵃ[ℝ] F, EqOn f g (convexHull ℝ (σ : Set E))) :
    IsPLEmbeddingOn X f :=
  ⟨hf, T, hX, isPLMap_of_eqOn_cells T hT f ha⟩

/-- An affine map, injective on a compact polyhedron, is a PL embedding of it. -/
theorem isPLEmbeddingOn_affine {X : Set E} (hX : IsCompactPolyhedron X) (g : E →ᵃ[ℝ] F)
    (hg : InjOn g X) : IsPLEmbeddingOn X g := by
  obtain ⟨T, hT, hsp⟩ := hX
  exact isPLEmbeddingOn_of_cells T hT hsp hg fun _ _ => ⟨g, fun _ _ => rfl⟩

/-- An affine injection that carries a polyhedron `X` onto a neighbourhood in `Y` of the image of
one of its points carries the kind of this point. -/
theorem IsPLPointOfKind.affine {X : Set E} {Y : Set F} {m : Set (Fin 3 → ℝ)} {x : E}
    (h : IsPLPointOfKind X m x) (h0 : (0 : Fin 3 → ℝ) ∈ m) (A : E →ᵃ[ℝ] F) (hA : InjOn A X)
    (hAc : Continuous A) (hXY : A '' X ⊆ Y) (hX : IsCompact X)
    (hn : A '' X ∈ 𝓝[Y] A x) : IsPLPointOfKind Y m (A x) := by
  obtain ⟨f, ⟨hinj, T, hT, hfin, S, hS, hST, hpl⟩, h0', hsub, hnb⟩ := h
  refine ⟨fun y => A (f y), ⟨hA.comp hinj fun y hy => hsub (mem_image_of_mem f hy), T, hT, hfin, S,
    hS, hST, fun s hs => ?_⟩, by simp [h0'], ?_, ?_⟩
  · obtain ⟨g, hg⟩ := hpl s hs
    exact ⟨A.comp g, fun y hy => congrArg A (hg y hy)⟩
  · rw [← image_image]
    exact (image_mono hsub).trans hXY
  · rw [← image_image]
    -- `A` is a homeomorphism of the compact set `X` onto its image
    obtain ⟨U, hU, hUo, hxU⟩ : ∃ U, U ∩ X ⊆ f '' m ∧ IsOpen U ∧ x ∈ U := by
      obtain ⟨U, hUo, hxU, hU⟩ := mem_nhdsWithin.1 hnb
      exact ⟨U, hU, hUo, hxU⟩
    have hxX : x ∈ X := h0' ▸ hsub (mem_image_of_mem f h0)
    have hcl : IsClosed (A '' (X \ U)) := ((hX.diff hUo).image hAc).isClosed
    have hxn : A x ∉ A '' (X \ U) := by
      rintro ⟨z, hz, hzx⟩
      exact hz.2 (hA hz.1 hxX hzx ▸ hxU)
    filter_upwards [hn, mem_nhdsWithin_of_mem_nhds (hcl.isOpen_compl.mem_nhds hxn)] with
      y hy hy'
    obtain ⟨z, hz, rfl⟩ := hy
    have hzU : z ∈ U := by
      by_contra hne
      exact hy' ⟨z, ⟨hz, hne⟩, rfl⟩
    exact mem_image_of_mem A (hU ⟨hzU, hz⟩)

end Geometry.SimplicialComplex

namespace SpineModel

open Set Geometry.SimplicialComplex

/-- The triple line model and its half are compact polyhedra. -/
theorem isCompactPolyhedron_wings :
    IsCompactPolyhedron tripleLine ∧ IsCompactPolyhedron tripleLineEnd := by
  let g : (Fin 3 → ℝ) → ℝ := fun x =>
    max (min (x 1) (x 2)) 0 + |min (x 1) 0 - min (x 2) 0|
  have hg0 : ∀ x, |x 1| ≤ 1 → |x 2| ≤ 1 → (g x = 0 ↔ ((x 2 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ∨
      (x 1 = 0 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1) ∨ (x 1 = x 2 ∧ -1 ≤ x 1 ∧ x 1 ≤ 0))) := by
    intro x h1 h2
    rw [abs_le] at h1 h2
    simp only [g]
    rcases le_total (x 1) 0 with a | a <;> rcases le_total (x 2) 0 with b | b <;>
      rcases le_total (x 1) (x 2) with c | c <;> simp [a, b, c] <;> grind
  have piece : ∀ a b : Fin 3 → ℝ,
      IsCompactPolyhedron (Icc a b ∩ {x | g x = 0}) := by
    intro a b
    let l1 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
    let l2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 2
    obtain ⟨T, hT, hsp, hsign⟩ := exists_space_eq_Icc a b
      (finite_range ![l1.toAffineMap, l2.toAffineMap, (l1 - l2).toAffineMap])
    obtain ⟨Z, hZ, hZs, -⟩ := exists_space_eq_zeroSet T hT g fun σ hσ => by
      rcases hsign σ hσ l1.toAffineMap ⟨0, rfl⟩ with h1 | h1 <;>
        rcases hsign σ hσ l2.toAffineMap ⟨1, rfl⟩ with h2 | h2
      · rcases hsign σ hσ (l1 - l2).toAffineMap ⟨2, rfl⟩ with h3 | h3
        · refine ⟨l2.toAffineMap, fun x hx => ?_⟩
          have := h1 x hx; have := h2 x hx; have := h3 x hx
          simp [g, l1, l2] at *
          simp [*]
        · refine ⟨l1.toAffineMap, fun x hx => ?_⟩
          have := h1 x hx; have := h2 x hx; have := h3 x hx
          simp [g, l1, l2] at *
          simp [*]
      · refine ⟨(-l2).toAffineMap, fun x hx => ?_⟩
        have := h1 x hx; have := h2 x hx
        have h12 : x 2 ≤ x 1 := by simp [l1, l2] at *; linarith
        simp [g, l1, l2] at *
        simp [*]
      · refine ⟨(-l1).toAffineMap, fun x hx => ?_⟩
        have := h1 x hx; have := h2 x hx
        have h12 : x 1 ≤ x 2 := by simp [l1, l2] at *; linarith
        simp [g, l1, l2] at *
        simp [*]
      · rcases hsign σ hσ (l1 - l2).toAffineMap ⟨2, rfl⟩ with h3 | h3
        · refine ⟨(l1 - l2).toAffineMap, fun x hx => ?_⟩
          have := h1 x hx; have := h2 x hx; have := h3 x hx
          simp [g, l1, l2] at *
          simp [*, abs_of_nonneg]
        · refine ⟨(l2 - l1).toAffineMap, fun x hx => ?_⟩
          have := h1 x hx; have := h2 x hx; have := h3 x hx
          simp [g, l1, l2] at *
          simp [*, abs_of_nonpos]
    exact ⟨Z, hZ, hZs.trans (by rw [hsp])⟩
  have hI : ∀ x : Fin 3 → ℝ, x ∈ Icc (-1 : Fin 3 → ℝ) 1 ↔ |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1 := by
    intro x
    simp only [mem_Icc, Pi.le_def, Fin.forall_fin_succ, abs_le]
    simp
    grind
  have heq : tripleLine = Icc (-1) 1 ∩ {x | g x = 0} := by
    ext x
    rw [mem_tripleLine_iff, Set.mem_inter_iff, hI, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, h⟩
      have hb : |x 1| ≤ 1 ∧ |x 2| ≤ 1 := by simp only [abs_le]; grind
      exact ⟨⟨h0, hb⟩, (hg0 x hb.1 hb.2).2 h⟩
    · rintro ⟨⟨h0, h1, h2⟩, h⟩
      exact ⟨h0, (hg0 x h1 h2).1 h⟩
  have heq' : tripleLineEnd = Icc ![0, -1, -1] 1 ∩ {x | g x = 0} := by
    ext x
    have : x ∈ Icc (![0, -1, -1] : Fin 3 → ℝ) 1 ↔ x ∈ Icc (-1 : Fin 3 → ℝ) 1 ∧ 0 ≤ x 0 := by
      simp only [mem_Icc, Pi.le_def, Fin.forall_fin_succ]
      simp
      grind
    simp only [tripleLineEnd, mem_ofPred_eq, Set.mem_inter_iff, this, heq]
    tauto
  exact ⟨heq ▸ piece _ _, heq' ▸ piece _ _⟩

end SpineModel
