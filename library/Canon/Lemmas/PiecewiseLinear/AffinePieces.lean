/-
The affine pieces of a map on a convex set.
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Affine pieces

A continuous map on a convex set that takes at every point the value of one of finitely many affine
maps does so with its *affine pieces* alone: the affine maps with which it agrees on a nonempty open
part of the set. The pieces belong to the map, so they can be counted.

* `PiecewiseLinear.pieces h`: the affine pieces of the map `h`.
* `PiecewiseLinear.exists_mem_pieces`: a selection among finitely many affine maps is one among its
  pieces.
* `PiecewiseLinear.exists_of_mem_pieces`: the pieces are among any affine maps that suffice.
-/

open Function Set

namespace PiecewiseLinear

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {C : Set V} {h : C → W} {B : Set (V →ᵃ[ℝ] W)}

/-- The **affine pieces** of a map on the set `C`: the affine functions on `C` with which it agrees
on a nonempty open part of `C`. -/
def pieces (h : C → W) : Set (C → W) :=
  {a | (∃ α : V →ᵃ[ℝ] W, ∀ x, a x = α x) ∧ (interior {x | h x = a x}).Nonempty}

/-- Affine maps that agree on a nonempty open part of a convex set agree on the set. -/
theorem eq_of_interior_nonempty (hC : Convex ℝ C) {α β : V →ᵃ[ℝ] W}
    (h : (interior {x : C | α x = β x}).Nonempty) (x : C) : α x = β x := by
  obtain ⟨u, hu⟩ := h
  have hu' : α u = β u := interior_subset (s := {x : C | α x = β x}) hu
  obtain ⟨O, hO, huO⟩ := (mem_nhds_subtype C u _).1 (mem_interior_iff_mem_nhds.1 hu)
  have hγ : ContinuousAt (AffineMap.lineMap (k := ℝ) (u : V) (x : V)) 0 := by fun_prop
  rw [ContinuousAt, AffineMap.lineMap_apply_zero] at hγ
  obtain ⟨t, htO, ht⟩ := (((hγ.mono_left nhdsWithin_le_nhds).eventually hO).and
    (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  have h : α (AffineMap.lineMap (u : V) (x : V) t) = β (AffineMap.lineMap (u : V) (x : V) t) :=
    huO (a := ⟨_, hC.lineMap_mem u.2 x.2 ⟨ht.1.le, ht.2.le⟩⟩) htO
  rw [AffineMap.apply_lineMap, AffineMap.apply_lineMap, hu', AffineMap.lineMap_apply,
    AffineMap.lineMap_apply] at h
  simpa [ht.1.ne'] using h

variable [FiniteDimensional ℝ V] [CompactSpace C]

/-- A continuous selection among finitely many affine maps is one among its pieces. -/
theorem exists_mem_pieces (hh : Continuous h) (hB : B.Finite)
    (hs : ∀ x, ∃ b ∈ B, h x = b x) (x : C) : ∃ a ∈ pieces h, h x = a x := by
  have := hB.to_subtype
  have hc (b : B) : IsClosed {x : C | h x = b.1 x} :=
    isClosed_eq hh (b.1.continuous_of_finiteDimensional.comp continuous_subtype_val)
  have hd := dense_iUnion_interior_of_closed hc (eq_univ_of_forall fun x => by simpa using hs x)
  have hx := hd x
  rw [closure_iUnion_of_finite, mem_iUnion] at hx
  obtain ⟨b, hb⟩ := hx
  exact ⟨fun x => b.1 x, ⟨⟨b, fun _ => rfl⟩, closure_nonempty_iff.1 ⟨x, hb⟩⟩,
    closure_minimal interior_subset (hc b) hb⟩

/-- The pieces are among any finitely many affine maps that suffice. -/
theorem exists_of_mem_pieces (hC : Convex ℝ C) (hh : Continuous h) (hB : B.Finite)
    (hs : ∀ x, ∃ b ∈ B, h x = b x) {a : C → W} (ha : a ∈ pieces h) :
    ∃ b ∈ B, ∀ x, a x = b x := by
  obtain ⟨⟨α, hα⟩, hne⟩ := ha
  have := hB.to_subtype
  have hc (b : B) : IsClosed {x : C | h x = b.1 x} :=
    isClosed_eq hh (b.1.continuous_of_finiteDimensional.comp continuous_subtype_val)
  have hd := dense_iUnion_interior_of_closed hc (eq_univ_of_forall fun x => by simpa using hs x)
  obtain ⟨x, hx, hx'⟩ := hd.inter_open_nonempty _ isOpen_interior hne
  obtain ⟨b, hb⟩ := mem_iUnion.1 hx'
  refine ⟨b, b.2, fun y => (hα y).trans (eq_of_interior_nonempty hC ⟨x, ?_⟩ y)⟩
  refine interior_maximal (fun z hz => ?_) (isOpen_interior.inter isOpen_interior) ⟨hx, hb⟩
  have h₁ : h z = a z := interior_subset (s := {x | h x = a x}) hz.1
  have h₂ : h z = b.1 z := interior_subset (s := {x : C | h x = b.1 x}) hz.2
  exact (hα z).symm.trans (h₁.symm.trans h₂)

end PiecewiseLinear
