/-
The square of a diagonal exchange as a summand of the surface.
-/
import Canon.Lemmas.Skein.StatedSummand
import Canon.Lemmas.QuantumTrace.Components.Smooth
import Canon.Lemmas.Surface.IdealVertex

/-!
# The square of a diagonal exchange as a summand of the surface

An open and closed subset of an oriented manifold, with the restricted orientation, is a summand
of the manifold (`Skein.IsSummand`): the retraction sends the complement to a chosen point.

Let `lam` be a smooth ideal triangulation whose only two sides on one edge are the side `k₁` of
the face `f₁` and the side `k₂` of another face `f₂`.  The union of these two faces, the square
of the diagonal, is open and closed in the surface, and the restriction of `lam` to it is a
smooth ideal triangulation of the square with exactly these two faces.  So the statements on the
ideal square alone apply to the square inside any such surface.

## Main statements

* `Skein.IsSummand.of_isClopen`: an open and closed subset is a summand.
* `Surface.IdealTriangulation.isClopen_faceSet_union_faceSet`: the square is open and closed.
* `Surface.IdealTriangulation.IsSmooth.exists_isSummand_square`: the square, as a summand with
  its own smooth ideal triangulation.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {o : Manifold.Orientation I S}

open Classical in
/-- **An open and closed subset of an oriented manifold is a summand**, for the restricted
orientation: the inclusion has the smooth retraction which is the identity on the subset and
sends its complement to a chosen point `x₀` of the subset. -/
theorem IsSummand.of_isClopen {U : Opens S} (hU : IsClopen (U : Set S)) (x₀ : U) :
    IsSummand (o.restrictOpens U) o (Subtype.val : U → S)
      (fun s => if hs : s ∈ U then ⟨s, hs⟩ else x₀) where
  contMDiff := contMDiff_subtype_val
  contMDiff_retraction s := by
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    by_cases hs : s ∈ U
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [U.isOpen.mem_nhds hs] with y hy
      have hy' : y ∈ U := hy
      rw [Function.comp_apply, dif_pos hy']
      rfl
    · refine (contMDiffAt_const (c := (x₀ : S))).congr_of_eventuallyEq ?_
      filter_upwards [hU.compl.isOpen.mem_nhds hs] with y hy
      have hy' : y ∉ U := hy
      rw [Function.comp_apply, dif_neg hy']
  leftInverse x := dif_pos x.2
  isClopen_range := by
    rw [Subtype.range_coe]
    exact hU
  preserves := o.restrictOpens_preserves U
  boundary x hx := by
    change I.IsBoundaryPoint (x : S)
    rw [ModelWithCorners.isBoundaryPoint_iff]
    exact ModelWithCorners.isBoundaryPoint_iff.1 hx

end Skein

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- **The square of a diagonal is open and closed.**  If the only two sides of an ideal
triangulation on one edge are the side `k₁` of the face `f₁` and the side `k₂` of the face `f₂`,
the union of these two faces is open and closed in the surface. -/
theorem isClopen_faceSet_union_faceSet
    (hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 →
      p = q ∨ (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁))) :
    IsClopen (lam.faceSet f₁ ∪ lam.faceSet f₂) := by
  have hA : ∀ f ∈ ({f₁, f₂} : Set F), ∀ g, FaceLinked lam.side f g → g ∈ ({f₁, f₂} : Set F) := by
    rintro f hf g ⟨k, l, hkl⟩
    rcases hbase (f, k) (g, l) hkl with h | ⟨-, h⟩ | ⟨-, h⟩
    · obtain rfl : f = g := congrArg Prod.fst h
      exact hf
    · exact Or.inr (congrArg Prod.fst h)
    · exact Or.inl (congrArg Prod.fst h)
  have h := lam.isClopen_iUnion_faceSet hA
  rwa [biUnion_pair] at h

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **The square of a diagonal, as a summand with its own ideal triangulation.**  Let `lam` be a
smooth ideal triangulation whose only two sides on one edge are the side `k₁` of the face `f₁`
and the side `k₂` of another face `f₂`.  The union `U` of the two faces is an open and closed
subset, a summand of the surface for the restricted orientation, and `lam` has a restriction to
`U` which is a smooth ideal triangulation with exactly two faces `g₁`, `g₂`, the faces `f₁` and
`f₂` of `lam`, whose only two sides on one edge are the side `k₁` of `g₁` and the side `k₂` of
`g₂`. -/
theorem IsSmooth.exists_isSummand_square (h : lam.IsSmooth (𝓡∂ 2) o) (hf : f₁ ≠ f₂)
    (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
    (hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 →
      p = q ∨ (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁))) :
    ∃ (U : Opens S) (ret : S → U)
      (lamQ : IdealTriangulation U {f : F // lam.faceSet f ⊆ U} {e : E // lam.edgeSet e ⊆ U})
      (g₁ g₂ : {f : F // lam.faceSet f ⊆ U}),
      (U : Set S) = lam.faceSet f₁ ∪ lam.faceSet f₂ ∧ IsClopen (U : Set S) ∧
      Skein.IsSummand (o.restrictOpens U) o (Subtype.val : U → S) ret ∧
      lam.IsRestriction (U : Set S) lamQ Subtype.val Subtype.val ∧
      lamQ.IsSmooth (𝓡∂ 2) (o.restrictOpens U) ∧
      g₁.1 = f₁ ∧ g₂.1 = f₂ ∧ g₁ ≠ g₂ ∧ (∀ g, g = g₁ ∨ g = g₂) ∧
      lamQ.side g₁ k₁ = lamQ.side g₂ k₂ ∧
      ∀ p q : {f : F // lam.faceSet f ⊆ U} × Fin 3, lamQ.side p.1 p.2 = lamQ.side q.1 q.2 →
        p = q ∨ (p = (g₁, k₁) ∧ q = (g₂, k₂)) ∨ (p = (g₂, k₂) ∧ q = (g₁, k₁)) := by
  classical
  have hclopen := isClopen_faceSet_union_faceSet hbase
  let U : Opens S := ⟨lam.faceSet f₁ ∪ lam.faceSet f₂, hclopen.isOpen⟩
  have hU : IsClopen (U : Set S) := hclopen
  have hmem : (fun _ : Fin 3 => (1 / 3 : ℝ)) ∈ idealTriangle := by
    rw [mem_idealTriangle_iff]
    refine ⟨fun i => by norm_num, ?_, fun i => by norm_num⟩
    norm_num
  let c : idealTriangle := ⟨_, hmem⟩
  have hc : ∀ i, 0 < (c : Fin 3 → ℝ) i := fun i => by
    change (0 : ℝ) < 1 / 3
    norm_num
  let x₀ : U := ⟨lam.faceMap f₁ c, Or.inl ⟨c, rfl⟩⟩
  let g₁ : {f : F // lam.faceSet f ⊆ U} := ⟨f₁, subset_union_left⟩
  let g₂ : {f : F // lam.faceSet f ⊆ U} := ⟨f₂, subset_union_right⟩
  have hr := lam.isRestriction_restrictClopen hU
  refine ⟨U, _, lam.restrictClopen hU, g₁, g₂, rfl, hU, Skein.IsSummand.of_isClopen hU x₀, hr,
    h.of_isRestriction hr, rfl, rfl, fun h12 => hf (congrArg Subtype.val h12), fun g => ?_,
    Subtype.ext hd, fun p q hpq => ?_⟩
  · rcases g.2 ⟨c, rfl⟩ with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact Or.inl (Subtype.ext (lam.eq_of_faceMap_eq_of_pos hc hx.symm).1)
    · exact Or.inr (Subtype.ext (lam.eq_of_faceMap_eq_of_pos hc hx.symm).1)
  · have key : ∀ (x : {f : F // lam.faceSet f ⊆ U} × Fin 3)
        (y : {f : F // lam.faceSet f ⊆ U}) (k : Fin 3), (x.1.1, x.2) = (y.1, k) → x = (y, k) :=
      fun x y k hxy => Prod.ext (Subtype.ext (Prod.mk.inj hxy).1) (Prod.mk.inj hxy).2
    rcases hbase (p.1.1, p.2) (q.1.1, q.2) (congrArg Subtype.val hpq) with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (key p q.1 q.2 h1)
    · exact Or.inr (Or.inl ⟨key p g₁ k₁ h1, key q g₂ k₂ h2⟩)
    · exact Or.inr (Or.inr ⟨key p g₂ k₂ h1, key q g₁ k₁ h2⟩)

end IdealTriangulation

end Surface
