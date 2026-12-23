/-
A closed orientable surface made of two kinds of annuli is a torus.
-/
import Canon.Manifold3.Fibration.Proofs.BoundarySurface
import Canon.Manifold3.GromovNorm.Proofs.Ends.TorusRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Examples
import Mathlib.Analysis.Convex.Contractible

/-!
# Tori made of annuli

If finitely many annuli of two kinds cover a closed connected orientable surface, those of one
kind being disjoint and two of different kinds meeting in their rims only, then each kind makes a
surface with Euler characteristic zero and the two are glued along circles.  So the surface has
Euler characteristic zero and is a torus.

## Main results

* `LowDimensionalTopology.Chambers.nonempty_homeomorph_torus_of_annuli`: the surface is a torus.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval
open Canon (manifoldBoundary manifoldInterior IsTopologicalManifoldWithBoundary HasEulerChar
  IsOrientableManifold)

namespace LowDimensionalTopology.Chambers

/-- The Euler characteristic of an annulus is zero. -/
theorem hasEulerChar_annulus : HasEulerChar (Circle × I) 0 :=
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  Canon.hasEulerChar_circle.of_homotopyEquiv
    ((((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr
      (ContractibleSpace.hequiv_unit I).some).trans
        (Homeomorph.prodPUnit Circle).toHomotopyEquiv).symm)

/-- **A surface of two kinds of annuli is a torus.** -/
theorem nonempty_homeomorph_torus_of_annuli {L : Type} [TopologicalSpace L] [CompactSpace L]
    [ConnectedSpace L] (hor : IsOrientableManifold 2 L) (hint : manifoldInterior 2 L = univ)
    {κ : Type*} [Finite κ] (kind : κ → Bool) (j : κ → C(Circle × I, L))
    (hj : ∀ k, Injective (j k)) (hcover : ∀ y, ∃ k p, j k p = y)
    (hdisj : ∀ k k', k ≠ k' → kind k = kind k' → Disjoint (range (j k)) (range (j k')))
    (hmeet : ∀ k k' p q, kind k ≠ kind k' → j k p = j k' q → p.2 = 0 ∨ p.2 = 1) :
    Nonempty (L ≃ₜ Circle × Circle) := by
  classical
  have := hor.1.t2Space
  have := hor.1.secondCountable
  have := Fintype.ofFinite κ
  let A : Bool → Set L := fun b => ⋃ k : {k // kind k = b}, range (j k)
  have hcl : ∀ k, IsClosed (range (j k)) := fun k => (isCompact_range (j k).continuous).isClosed
  have hA : ∀ b, IsClosed (A b) := fun b => isClosed_iUnion_of_finite fun k => hcl k.1
  have hcov : ∀ b, A b ∪ A (!b) = univ := fun b => eq_univ_of_forall fun y => by
    obtain ⟨k, p, rfl⟩ := hcover y
    by_cases hk : kind k = b
    · exact .inl (mem_iUnion.2 ⟨⟨k, hk⟩, p, rfl⟩)
    · exact .inr (mem_iUnion.2 ⟨⟨k, Bool.eq_not_iff.2 hk⟩, p, rfl⟩)
  -- each annulus is open in the union of its kind
  let f : ∀ k, Circle × I → A (kind k) := fun k p =>
    ⟨j k p, mem_iUnion.2 ⟨⟨k, rfl⟩, p, rfl⟩⟩
  have hf : ∀ k, IsOpenEmbedding (f k) := fun k => by
    have hemb : IsEmbedding (f k) :=
      (((j k).continuous.isClosedEmbedding (hj k)).isEmbedding).codRestrict _ _
    refine ⟨hemb, ?_⟩
    convert ((isClosed_iUnion_of_finite
      fun i : {i // kind i = kind k ∧ i ≠ k} => hcl i.1).preimage
        (continuous_subtype_val : Continuous (Subtype.val : A (kind k) → L))).isOpen_compl
      using 1
    ext ⟨y, hy⟩
    simp only [mem_range, mem_compl_iff, mem_preimage, mem_iUnion, f, Subtype.mk.injEq]
    refine ⟨fun ⟨p, hp⟩ ⟨i, q, hq⟩ => ?_, fun h => ?_⟩
    · exact disjoint_left.1 (hdisj i.1 k i.2.2 i.2.1) ⟨q, hq⟩ ⟨p, hp⟩
    · obtain ⟨⟨i, hi⟩, p, rfl⟩ := mem_iUnion.1 hy
      by_cases hik : i = k
      · exact ⟨p, hik ▸ rfl⟩
      · exact absurd ⟨⟨i, hi, hik⟩, p, rfl⟩ h
  have hman : ∀ b, IsTopologicalManifoldWithBoundary 2 (A b) := fun b =>
    ⟨inferInstance, inferInstance, fun y => by
      obtain ⟨⟨k, rfl⟩, p, hp⟩ := mem_iUnion.1 y.2
      obtain ⟨e, he⟩ := Canon.Annulus.manifold.exists_chart p
      have : Nonempty (Circle × I) := ⟨p⟩
      exact ⟨e.lift_openEmbedding (hf k), by
        rw [OpenPartialHomeomorph.lift_openEmbedding_source]
        exact ⟨p, he, Subtype.ext hp⟩⟩⟩
  have hbd : ∀ b, manifoldBoundary 2 (A b) = Subtype.val ⁻¹' A (!b) := fun b => by
    refine Subset.antisymm (fun y hy => by_contra fun hn => ?_) fun y hy => ?_
    · let U : Set (A b) := Subtype.val ⁻¹' (A (!b))ᶜ
      have hU : IsOpen U := (hA _).isOpen_compl.preimage continuous_subtype_val
      have hUL : IsOpenEmbedding fun u : U => ((u : A b) : L) := by
        refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
        convert (hA (!b)).isOpen_compl
        ext z
        refine ⟨?_, fun hz => ⟨⟨⟨z, ((hcov b).ge (mem_univ z)).resolve_right hz⟩, hz⟩, rfl⟩⟩
        rintro ⟨u, rfl⟩
        exact u.2
      have h1 := (Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 2)
        hU.isOpenEmbedding_subtypeVal ⟨y, hn⟩).1 hy
      exact notMem_empty _ ((Canon.manifoldBoundary_eq_empty_iff.2 hint).le
        ((Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 2) hUL ⟨y, hn⟩).2 h1))
    · obtain ⟨⟨k, rfl⟩, p, hp⟩ := mem_iUnion.1 y.2
      obtain ⟨⟨k', hk'⟩, q, hq⟩ := mem_iUnion.1 hy
      obtain rfl : f k p = y := Subtype.ext hp
      refine (Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding (hf k) p).2
        ((Canon.Annulus.mem_boundary_iff p).2 ?_)
      rcases hmeet k k' p q (fun e => by simp [hk'] at e) hq.symm with
        h | h <;> simp [h]
  have hχ : ∀ b, HasEulerChar (A b) 0 := fun b => by
    let U : {k // kind k = b} → Set (A b) := fun k => Subtype.val ⁻¹' range (j k.1)
    have hU : ∀ k, IsOpen (U k) := by
      rintro ⟨k, rfl⟩
      convert (hf k).isOpen_range
      ext ⟨y, hy⟩
      simp [U, f]
    have hd : Pairwise fun i i' => Disjoint (U i) (U i') := fun i i' hii' =>
      (hdisj i.1 i'.1 (fun e => hii' (Subtype.ext e)) (i.2.trans i'.2.symm)).preimage _
    have hUχ : ∀ k, HasEulerChar (U k) 0 := by
      rintro ⟨k, rfl⟩
      refine hasEulerChar_annulus.of_homeomorph
        ((hf k).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr ?_))
      ext ⟨y, hy⟩
      simp [U, f]
    have h := HasEulerChar.iUnion_finset U hU hd hUχ Finset.univ
    rw [mul_zero] at h
    refine h.of_homeomorph ((Homeomorph.setCongr ?_).trans (Homeomorph.Set.univ _))
    exact eq_univ_of_forall fun y => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 y.2
      exact mem_iUnion₂.2 ⟨k, Finset.mem_univ _, hk⟩
  -- the surface
  have h := HasEulerChar.union_sets (hA true) (hA false) isClosed_empty (disjoint_empty _)
    (hman true) (hman false) (hbd true).ge (by rw [union_empty]; exact (hbd true).le)
    (hbd false) (hχ true) (hχ false)
  have hL : HasEulerChar L 0 := by
    rw [zero_add] at h
    exact h.of_homeomorph ((Homeomorph.setCongr (hcov true)).trans (Homeomorph.Set.univ L))
  obtain ⟨g, b, hT, hgb, -, hb⟩ := hor.exists_type_eulerChar
  obtain rfl := hb.2 (Canon.manifoldBoundary_eq_empty_iff.2 hint)
  have hg := hgb.unique hL
  obtain rfl : g = 1 := by
    simp only [Canon.surfaceEulerChar] at hg
    omega
  exact Manifold3.GromovThurston.nonempty_homeomorph_of_isSurfaceOfType hT
    Manifold3.GromovThurston.isSurfaceOfType_torus

end LowDimensionalTopology.Chambers

end
