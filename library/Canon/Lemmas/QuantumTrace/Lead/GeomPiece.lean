/-
The pieces of a re-heighted normal system of curves in the faces of an ideal triangulation.
-/
import Canon.Lemmas.QuantumTrace.FaceTrace
import Canon.Lemmas.QuantumTrace.Lead.NormalParam
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Lemmas.Surface.TriangleDiffeomorph

/-!
# The pieces of a normal system in the faces

Let the curves `γ i` be a normal system of a smooth triangulated surface without boundary, with
the arcs `α f j` of the faces (`Skein.IsNormalParam`), and let `g` be a smooth function on the
surface which separates the points of the curves on every edge by more than `2`.  The system of
the vertical bands of half-width `1` over the curves, with the heights `g ∘ γ i`, is cut by the
edges into the vertical bands over the arcs of the faces, with the heights `g ∘ χ f ∘ α f j`.
This file shows that these pieces, with the state `+` at every end, are stated tangles of the
model triangle and form a lift of the system to the faces.

## Main results

* `Skein.mem_bandSet_verticalBand_comp`, `Skein.mem_arcBandSet_verticalBand_comp`: the points of
  vertical bands whose heights are read off a function of the surface.
* `Skein.IsNormalParam.isTangleParam_verticalBand`: the vertical bands over the arcs of a face
  parametrise a stated tangle of the model triangle.
* `Skein.IsNormalParam.exists_plusLift`: they form a lift, all of whose pieces are families of
  vertical arcs with all states `+`.
-/

open scoped Manifold ContDiff
open Set Surface

universe u v t

noncomputable section

namespace Skein

section Bands

variable {M : Type*} {g : M → ℝ} {p : M × ℝ}

/-- A point lies in the vertical bands of half-width `1` over the closed curves `γ i`, with the
heights read off a function `g` of the surface, exactly when its base point lies on one of the
curves and its height differs from the value of `g` there by at most `1`. -/
theorem mem_bandSet_verticalBand_comp {n : ℕ} {γ : Fin n → ℝ → M} :
    p ∈ bandSet (fun i => verticalBand (γ i) (g ∘ γ i) 1) ↔
      p.1 ∈ ⋃ i, range (γ i) ∧ |p.2 - g p.1| ≤ 1 := by
  obtain ⟨x, y⟩ := p
  simp only [bandSet, verticalBand, mem_ofPred_eq, Function.comp_apply, one_mul, Prod.mk.injEq,
    mem_iUnion, mem_range]
  constructor
  · rintro ⟨i, s, t, ht, rfl, rfl⟩
    exact ⟨⟨i, s, rfl⟩, by simpa using ht⟩
  · rintro ⟨⟨i, s, rfl⟩, hy⟩
    exact ⟨i, s, y - g (γ i s), hy, rfl, by ring⟩

/-- A point lies in the vertical bands of half-width `1` over the arcs `α j`, with the heights
read off a function `g` of the surface, exactly when its base point lies on one of the arcs and
its height differs from the value of `g` there by at most `1`. -/
theorem mem_arcBandSet_verticalBand_comp {m : ℕ} {α : Fin m → ℝ → M} :
    p ∈ arcBandSet (fun j => verticalBand (α j) (g ∘ α j) 1) ↔
      p.1 ∈ ⋃ j, α j '' Icc 0 1 ∧ |p.2 - g p.1| ≤ 1 := by
  obtain ⟨x, y⟩ := p
  simp only [arcBandSet, bandRect, verticalBand, mem_iUnion, mem_image, mem_prod, mem_Icc,
    Function.comp_apply, one_mul, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨j, t, s, ⟨ht, hs⟩, rfl, rfl⟩
    exact ⟨⟨j, t, ht, rfl⟩, by simpa [abs_le] using hs⟩
  · rintro ⟨⟨j, t, ht, rfl⟩, hy⟩
    exact ⟨j, t, y - g (α j t), ⟨ht, abs_le.1 hy⟩, rfl, by ring⟩

end Bands

namespace IsNormalParam

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {F : Type v} {E : Type t} {lam : IdealTriangulation S F E} {χ : F → ModelTriangle.{u} → S}
  {n : ℕ} {γ : Fin n → ℝ → S} {m : F → ℕ} {α : ∀ f, Fin (m f) → ℝ → ModelTriangle.{u}}
  {g : S → ℝ}

/-- The characteristic map of a face sends the points of the arcs of the face to points of the
curves. -/
theorem map_arc_mem (hN : IsNormalParam lam χ γ α) (f : F) (j : Fin (m f)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : χ f (α f j t) ∈ ⋃ i, range (γ i) := by
  have : α f j t ∈ χ f ⁻¹' (⋃ i, range (γ i)) := by
    rw [hN.preimage_eq f]
    exact mem_iUnion.2 ⟨j, t, ht, rfl⟩
  exact this

variable [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- The heights `g ∘ χ f ∘ α f j` of the arcs of a face are smooth up to the ends. -/
theorem contDiffOn_height (hN : IsNormalParam lam χ γ α) (h : lam.IsSmooth (𝓡∂ 2) o)
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g) (f : F) (j : Fin (m f)) :
    ContDiffOn ℝ ∞ (g ∘ χ f ∘ α f j) (Icc 0 1) :=
  contMDiffOn_iff_contDiffOn.1
    ((hg.comp (hχ.contMDiff ModelTriangle.isSmooth_triangulation h f)).comp_contMDiffOn
      (hN.arc_contMDiffOn f j))

/-- The vertical bands of half-width `1` over the arcs of a face of a normal system, with the
heights `g ∘ χ f ∘ α f j`, parametrise a stated tangle of the model triangle, when `g` separates
the points of the curves on every edge by more than `2`: two different ends on one side of the
triangle go to two different points of the curves on one edge. -/
theorem isTangleParam_verticalBand (hN : IsNormalParam lam χ γ α) (h : lam.IsSmooth (𝓡∂ 2) o)
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g)
    (hsep : ∀ e, ∀ p ∈ (⋃ i, range (γ i)) ∩ lam.edgeSet e,
      ∀ q ∈ (⋃ i, range (γ i)) ∩ lam.edgeSet e, p ≠ q → 2 < |g p - g q|) (f : F) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary ModelTriangle.{u}) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (α f j) (g ∘ χ f ∘ α f j) 1 := by
  have h01 : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl) <;> simp
  refine isTangleParam_verticalArcs (r := fun _ => 1) (isBandFamily_fin_zero _ _)
    (by rw [bandSet_fin_zero]; exact empty_disjoint _) (hN.arc_contMDiffOn f)
    (hN.arc_mfderivWithin_ne f) (hN.contDiffOn_height h hχ hg f) (fun _ => one_pos)
    (fun j j' t ht t' ht' e => Or.inl (hN.arc_eq_imp f j j' t ht t' ht' e))
    (hN.arc_mem_boundary_iff f)
    (fun j => ⟨(hN.arc_mem_boundary_iff f j 0 (by simp)).2 (Or.inl rfl),
      (hN.arc_mem_boundary_iff f j 1 (by simp)).2 (Or.inr rfl)⟩) ?_
  intro j j' t ht t' ht' hcomp
  have hb : α f j t ∈ (𝓡∂ 2).boundary ModelTriangle.{u} :=
    (hN.arc_mem_boundary_iff f j t (h01 t ht)).2 ht
  have hb' : α f j' t' ∈ (𝓡∂ 2).boundary ModelTriangle.{u} :=
    (hN.arc_mem_boundary_iff f j' t' (h01 t' ht')).2 ht'
  obtain ⟨k, x, hx, hxe⟩ :=
    (IdealTriangulation.mem_boundary_unit_iff ModelTriangle.triangulation.{u}).1 hb
  obtain ⟨k', x', hx', hxe'⟩ :=
    (IdealTriangulation.mem_boundary_unit_iff ModelTriangle.triangulation.{u}).1 hb'
  -- the two ends lie on one side of the triangle
  have hmem : α f j t ∈ ModelTriangle.triangulation.{u}.edgeSet
      (ModelTriangle.triangulation.{u}.side () k) :=
    hxe ▸ ModelTriangle.triangulation.{u}.faceMap_mem_edgeSet hx
  have hmem' : α f j' t' ∈ ModelTriangle.triangulation.{u}.edgeSet
      (ModelTriangle.triangulation.{u}.side () k) := by
    rw [← IdealTriangulation.connectedComponentIn_boundary_unit ModelTriangle.triangulation.{u} hx,
      hxe, hcomp, ← hxe',
      IdealTriangulation.connectedComponentIn_boundary_unit ModelTriangle.triangulation.{u} hx']
    exact ModelTriangle.triangulation.{u}.faceMap_mem_edgeSet hx'
  by_cases hpq : α f j t = α f j' t'
  · exact Or.inl (hN.arc_eq_imp f j j' t (h01 t ht) t' (h01 t' ht') hpq)
  · refine Or.inr ?_
    have hne : χ f (α f j t) ≠ χ f (α f j' t') := fun e =>
      hpq (hχ.injOn_edgeSet f k hmem hmem' e)
    have he : ∀ {d}, d ∈ ModelTriangle.triangulation.{u}.edgeSet
        (ModelTriangle.triangulation.{u}.side () k) → χ f d ∈ lam.edgeSet (lam.side f k) :=
      fun {d} hd => hχ.image_edgeSet f k ▸ mem_image_of_mem (χ f) hd
    have := hsep (lam.side f k) _ ⟨hN.map_arc_mem f j (h01 t ht), he hmem⟩ _
      ⟨hN.map_arc_mem f j' (h01 t' ht'), he hmem'⟩ hne
    simpa [one_add_one_eq_two] using this

/-- **The pieces of a re-heighted normal system.**  For a normal system of a smooth triangulated
surface without boundary and a smooth height function `g` which separates the points of the
curves on every edge by more than `2`, the vertical bands of half-width `1` over the arcs of the
faces, with the heights `g ∘ χ f ∘ α f j` and all states `+`, are stated tangles of the model
triangle, and they form a lift of every stated tangle of the surface whose bands are the
vertical bands over the curves with the heights `g ∘ γ i`. -/
theorem exists_plusLift [BoundarylessManifold (𝓡∂ 2) S] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ) (hN : IsNormalParam lam χ γ α)
    (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g)
    (hsep : ∀ e, ∀ p ∈ (⋃ i, range (γ i)) ∩ lam.edgeSet e,
      ∀ q ∈ (⋃ i, range (γ i)) ∩ lam.edgeSet e, p ≠ q → 2 < |g p - g q|)
    {K' : StatedSurfaceTangle (𝓡∂ 2) S}
    (hK' : K'.1.1 = bandSet fun i => verticalBand (γ i) (g ∘ γ i) 1) :
    ∃ K₀ : F → StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u},
      K₀ ∈ IsTriangularDecomposition.lifts χ K' ∧
      ∀ f, IsPlusArcFamily (K₀ f) (α f) (fun j => g ∘ χ f ∘ α f j) 1 := by
  have hpar := fun f => hN.isTangleParam_verticalBand h hχ hg hsep f
  -- the points of the piece of the face `f`
  have hset : ∀ f (p : ModelTriangle.{u} × ℝ),
      p ∈ (StatedTangle.ofParam (hpar f) fun _ _ => (1 : ℤˣ)).1.1 ↔
        (χ f p.1, p.2) ∈ K'.1.1 := by
    intro f p
    rw [hK', mem_bandSet_verticalBand_comp, ← mem_preimage (f := χ f), hN.preimage_eq f]
    change p ∈ bandSystemSet _ _ ↔ _
    rw [bandSystemSet, bandSet_fin_zero, empty_union]
    exact mem_arcBandSet_verticalBand_comp (g := g ∘ χ f)
  -- the ends of the piece of the face `f` are its points over the sides, all with the state `+`
  have hend : ∀ f (l : ℤˣ) (p : ModelTriangle.{u} × ℝ),
      p ∈ (StatedTangle.ofParam (hpar f) fun _ _ => (1 : ℤˣ)).1.2 l ↔
        l = 1 ∧ p ∈ (StatedTangle.ofParam (hpar f) fun _ _ => (1 : ℤˣ)).1.1 ∧
          p.1 ∈ (𝓡∂ 2).boundary ModelTriangle.{u} := by
    intro f l p
    constructor
    · rintro ⟨j, s, hs, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨rfl, Or.inr (mem_iUnion.2 ⟨j, (0, s), ⟨by simp, hs⟩, rfl⟩),
          (hN.arc_mem_boundary_iff f j 0 (by simp)).2 (Or.inl rfl)⟩
      · exact ⟨rfl, Or.inr (mem_iUnion.2 ⟨j, (1, s), ⟨by simp, hs⟩, rfl⟩),
          (hN.arc_mem_boundary_iff f j 1 (by simp)).2 (Or.inr rfl)⟩
    · rintro ⟨rfl, hp, hb⟩
      rcases hp with hp | hp
      · rw [bandSet_fin_zero] at hp
        exact hp.elim
      · obtain ⟨j, ⟨t, s⟩, hts, rfl⟩ := mem_iUnion.1 hp
        rcases (hN.arc_mem_boundary_iff f j t hts.1).1 hb with rfl | rfl
        · exact ⟨j, s, hts.2, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨j, s, hts.2, Or.inr ⟨rfl, rfl⟩⟩
  -- two points of the pieces which are glued in the surface are ends together
  have hglue : ∀ f f' (l : ℤˣ) (p q : ModelTriangle.{u} × ℝ), χ f p.1 = χ f' q.1 → p.2 = q.2 →
      p ∈ (StatedTangle.ofParam (hpar f) fun _ _ => (1 : ℤˣ)).1.2 l →
        q ∈ (StatedTangle.ofParam (hpar f') fun _ _ => (1 : ℤˣ)).1.2 l := by
    intro f f' l p q hpq hh hp
    obtain ⟨rfl, hp1, hb⟩ := (hend f l p).1 hp
    refine (hend f' 1 q).2 ⟨rfl, (hset f' q).2 ?_, ?_⟩
    · rw [← hpq, ← hh]
      exact (hset f p).1 hp1
    · rcases hχ.eq_or_mem_boundary hpq with ⟨-, e⟩ | ⟨-, hq⟩
      · exact e ▸ hb
      · exact hq
  refine ⟨fun f => StatedTangle.ofParam (hpar f) fun _ _ => 1, ⟨fun f => ?_, ?_, ?_⟩, fun f =>
    ⟨one_pos, hN.arc_contMDiffOn f, hN.arc_mfderivWithin_ne f, hN.contDiffOn_height h hχ hg f,
      hN.arc_eq_imp f, hpar f, rfl⟩⟩
  · ext p
    exact hset f p
  · intro f l p hp
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
    exact hp.elim
  · intro f f' l p q hpq hh
    exact ⟨hglue f f' l p q hpq hh, hglue f' f l q p hpq.symm hh.symm⟩

end IsNormalParam

end Skein
