/-
Doubles of spaces without involutions have none.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.TorsionFree.Split

/-!
# Involutions of a double

Let two copies of a space cover a space and meet in a collared set only, with a map that folds
them back.  An involution in the fundamental group fixes a vertex of the tree of the collared set,
so it is carried by a loop in one copy; folded, this loop is an involution of the space.  So the
double has no involution when the space has none.

## Main results

* `NormalSurfaces.Haken.Hierarchy.eq_one_of_mul_self_of_fold`.
-/

open Set Topology
open Path.Homotopic.Quotient renaming mk → qmk

namespace NormalSurfaces.Haken.Hierarchy

/-- **A double of a space without involutions has none.** -/
theorem eq_one_of_mul_self_of_fold {M X : Type} [TopologicalSpace M] [TopologicalSpace X]
    [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (fold : C(M, X)) (i : Bool → C(X, M)) (hfold : ∀ b x, fold (i b x) = x)
    (hcov : ∀ y, y ∈ range (i false) ∨ y ∈ range (i true)) (hcl : ∀ b, IsClosed (range (i b)))
    (C : Canon.TwoSidedCut M) (hC : range (i false) ∩ range (i true) ⊆ C.surface)
    (hX : ∀ (x : X) (a : FundamentalGroup X x), a * a = 1 → a = 1)
    {x : M} {g : FundamentalGroup M x} (hg : g * g = 1) : g = 1 := by
  obtain ⟨v, hv⟩ := exists_fixed_vertex_of_involution (C.isTree_graph (x₀ := x) hloc)
    C.preservesAdj (C.noInversion hloc) hg
  obtain ⟨y, hy, q, rfl⟩ := v.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  obtain ⟨a, rfl⟩ := (Canon.Piece.smul_mk_eq_iff g hy γ).1 hv
  induction a using Path.Homotopic.Quotient.ind with | mk l =>
  let incl : C((C.surfaceᶜ : Set M), M) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the loop stays in one of the copies
  obtain ⟨b, hlb⟩ : ∃ b, range (l.map incl.continuous) ⊆ range (i b) := by
    have hsub : range (l.map incl.continuous) ⊆ (range (i false))ᶜ ∪ (range (i true))ᶜ := by
      rintro z ⟨t, rfl⟩
      rw [← compl_inter]
      exact fun h => (l t).2 (hC h)
    have hdis : Disjoint (range (i false))ᶜ (range (i true))ᶜ :=
      disjoint_left.2 fun z h h' => (hcov z).elim h h'
    have hconn := isPreconnected_range (l.map incl.continuous).continuous
    have hstart : y ∈ range (l.map incl.continuous) := ⟨0, (l.map incl.continuous).source⟩
    rcases hcov y with h | h
    · exact ⟨false, (hconn.subset_right_of_subset_union (hcl false).isOpen_compl
        (hcl true).isOpen_compl hdis hsub ⟨y, hstart, fun h' => hy (hC ⟨h, h'⟩)⟩).trans
          fun z hz => (hcov z).resolve_right hz⟩
    · exact ⟨true, (hconn.subset_left_of_subset_union (hcl false).isOpen_compl
        (hcl true).isOpen_compl hdis hsub ⟨y, hstart, fun h' => hy (hC ⟨h', h⟩)⟩).trans
          fun z hz => (hcov z).resolve_left hz⟩
  -- folded, it is an involution
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath γ
  let c : FundamentalGroup M y :=
    FundamentalGroup.map incl ⟨y, hy⟩ (FundamentalGroup.fromPath (qmk l))
  have hc : c * c = 1 := e.symm.injective (by rw [map_mul, map_one]; exact hg)
  have hfc : FundamentalGroup.map fold y c = 1 :=
    hX _ _ (by rw [← map_mul, hc, map_one])
  suffices c = 1 by
    show e.symm c = 1
    rw [this, map_one]
  have hid : ∀ z ∈ range (i b), i b (fold z) = z := by
    rintro _ ⟨w, rfl⟩
    rw [hfold]
  have hhom := (Path.Homotopic.Quotient.exact hfc).map (i b)
  have hy' : i b (fold y) = y := hid y (hlb ⟨0, (l.map incl.continuous).source⟩)
  have hpath : ((l.map incl.continuous).map fold.continuous).map (i b).continuous =
      (l.map incl.continuous).cast hy' hy' := by
    ext t
    exact hid _ (hlb ⟨t, rfl⟩)
  have hrefl : (Path.refl (fold y)).map (i b).continuous = (Path.refl y).cast hy' hy' := by
    ext t
    exact hy'
  obtain ⟨F⟩ : ((l.map incl.continuous).cast hy' hy').Homotopic ((Path.refl y).cast hy' hy') :=
    hpath ▸ hrefl ▸ hhom
  exact Path.Homotopic.Quotient.eq.2 ⟨F⟩

end NormalSurfaces.Haken.Hierarchy
