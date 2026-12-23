/-
Point pushes exist, are unique and multiply.
-/
import Canon.Surface.PointPush
import Canon.Lemmas.Surface.PointPush.Exists
import Canon.Lemmas.Surface.PointPush.Unique

/-!
# Existence and uniqueness of point pushes

Let `S` be a smooth manifold with an orientation `o` and a point `x₀`.  This file collects the
first properties of the relation `Surface.Mod.IsPointPush`.

## Main statements

* `Surface.Mod.isPointPush_one_one`, `Surface.Mod.IsPointPush.mul`,
  `Surface.Mod.IsPointPush.inv`: the constant isotopy pushes along the trivial class to the
  identity class, point pushes multiply, and the inverse of a point push along a class is a
  point push along the inverse class.
* `Surface.Mod.exists_isPointPush_of_isInteriorPoint`,
  `Surface.Mod.IsPointPush.unique_of_isInteriorPoint`,
  `Surface.Mod.existsUnique_isPointPush_of_isInteriorPoint`: on a finite-dimensional Hausdorff
  manifold, possibly with boundary, every class of the fundamental group at an interior point
  has exactly one point push.
* `Surface.Mod.isPointPush_iff_of_mem_boundary`: at a boundary point only the trivial class has
  a point push, the identity class.
* `Surface.Mod.exists_isPointPush`, `Surface.Mod.IsPointPush.unique`,
  `Surface.Mod.existsUnique_isPointPush`: the same on a manifold without boundary, where every
  point is an interior point.
-/

open scoped Manifold ContDiff

namespace Surface.Mod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (x₀ : S)

/-- The constant isotopy pushes along the trivial class to the identity class. -/
theorem isPointPush_one_one : IsPointPush o x₀ 1 1 :=
  ⟨fun _ => 1, fun _ => one_mem _, contMDiff_snd, rfl, one_mem _, Path.refl x₀, fun _ => rfl,
    rfl, rfl⟩

variable {o x₀} in
/-- Point pushes multiply: a push along `γ` followed by a push along `γ'` is a push along
`γ' * γ`, the class of the concatenated loop. -/
theorem IsPointPush.mul {γ γ' : FundamentalGroup S x₀} {φ φ' : Mod o {x₀}}
    (h : IsPointPush o x₀ γ φ) (h' : IsPointPush o x₀ γ' φ') :
    IsPointPush o x₀ (γ' * γ) (φ' * φ) := by
  obtain ⟨F, hF, hFs, hF0, h1, q, hq, rfl, rfl⟩ := h
  obtain ⟨L, hL, hLs, hL0, l1, q', hq', rfl, rfl⟩ := h'
  obtain ⟨K, r, hK, hKs, hK0, hK1, hr, hrh⟩ :=
    exists_isotopy_trans o hF hFs hF0 hL hLs hL0 hq hq'
  have k1 : K 1 ∈ diffeoGroup o {x₀} := by
    rw [hK1]
    exact mul_mem l1 h1
  refine ⟨K, hK, hKs, hK0, k1, r, hr, ?_, ?_⟩
  · have e : (⟨K 1, k1⟩ : diffeoGroup o {x₀}) = ⟨L 1, l1⟩ * ⟨F 1, h1⟩ := Subtype.ext hK1
    rw [e]
    rfl
  · rw [← FundamentalGroup.fromPath_mk_trans]
    exact FundamentalGroup.fromPath_mk_eq_iff.2 hrh

variable {o x₀} in
/-- The inverse of a point push along `γ` is a point push along `γ⁻¹`: running the isotopy
backwards, after the inverse of its end, drags the marked point through the reversed loop. -/
theorem IsPointPush.inv {γ : FundamentalGroup S x₀} {φ : Mod o {x₀}}
    (h : IsPointPush o x₀ γ φ) : IsPointPush o x₀ γ⁻¹ φ⁻¹ := by
  obtain ⟨F, hF, hFs, hF0, h1, q, hq, rfl, rfl⟩ := h
  have hx : (F 1)⁻¹ x₀ = x₀ := apply_eq_of_mem_diffeoGroup_singleton (inv_mem h1)
  have e1 : F (1 - 1) * (F 1)⁻¹ = (F 1)⁻¹ := by
    rw [sub_self, hF0, one_mul]
  have k1 : F (1 - 1) * (F 1)⁻¹ ∈ diffeoGroup o {x₀} := by
    rw [e1]
    exact inv_mem h1
  refine ⟨fun t => F (1 - t) * (F 1)⁻¹, fun t => mul_mem (hF _) (inv_mem (hF 1)), ?_, ?_, k1,
    q.symm, ?_, ?_, rfl⟩
  · have h1s : ContMDiff I I ∞ (F 1).symm := contMDiff_symm_of_mem_diffeoGroup (hF 1)
    have ht : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × S => 1 - p.1) :=
      ((contDiff_const.sub contDiff_id).contMDiff).comp contMDiff_fst
    exact hFs.comp (ht.prodMk (h1s.comp contMDiff_snd))
  · show F (1 - 0) * (F 1)⁻¹ = 1
    rw [sub_zero, mul_inv_cancel]
  · intro t
    show q (unitInterval.symm t) = F (1 - t) ((F 1)⁻¹ x₀)
    rw [hx, hq, unitInterval.coe_symm_eq]
  · have e : (⟨F (1 - 1) * (F 1)⁻¹, k1⟩ : diffeoGroup o {x₀}) = (⟨F 1, h1⟩)⁻¹ := Subtype.ext e1
    rw [e]
    rfl

section Interior

variable [FiniteDimensional ℝ E] [T2Space S]

variable {x₀} in
/-- Every class of the fundamental group at an interior point has a point push: the loop can be
moved off the boundary, and the marked point can then be dragged around it by an isotopy of
the manifold. -/
theorem exists_isPointPush_of_isInteriorPoint (hx₀ : I.IsInteriorPoint x₀)
    (γ : FundamentalGroup S x₀) : ∃ φ : Mod o {x₀}, IsPointPush o x₀ γ φ := by
  obtain ⟨q, rfl⟩ := FundamentalGroup.exists_fromPath_mk γ
  obtain ⟨q', hq'q, hq'⟩ := Manifold.exists_path_homotopic_isInteriorPoint hx₀ q
  obtain ⟨F, p, hF, hFs, hF0, hp, hpq⟩ := exists_isotopy_tracking o q' hq'
  have hx : F 1 x₀ = x₀ := by
    have h := hp 1
    rw [p.target] at h
    exact h.symm
  have h1 : F 1 ∈ diffeoGroup o {x₀} := mem_diffeoGroup_singleton_iff.2 ⟨hF 1, hx⟩
  exact ⟨QuotientGroup.mk ⟨F 1, h1⟩, F, hF, hFs, hF0, h1, p, hp, rfl,
    FundamentalGroup.fromPath_mk_eq_iff.2 (hpq.trans hq'q)⟩

variable {o x₀} in
/-- A class of the fundamental group at an interior point has only one point push: two isotopies
that drag the marked point around homotopic loops end in the same mapping class. -/
theorem IsPointPush.unique_of_isInteriorPoint (hx₀ : I.IsInteriorPoint x₀)
    {γ : FundamentalGroup S x₀} {φ φ' : Mod o {x₀}}
    (h : IsPointPush o x₀ γ φ) (h' : IsPointPush o x₀ γ φ') : φ = φ' := by
  obtain ⟨F, hF, hFs, hF0, h1, q, hq, rfl, rfl⟩ := h
  obtain ⟨F', hF', hFs', hF0', h1', q', hq', rfl, hγ⟩ := h'
  have hh : q.Homotopic q' := (FundamentalGroup.fromPath_mk_eq_iff.1 hγ).symm
  exact Mod.mk_eq_mk_iff.2
    (smoothIsotopicThrough_of_homotopic_tracks o x₀ hx₀ hF hFs hF0 hF' hFs' hF0' hq hq' hh)

variable {x₀} in
/-- On a finite-dimensional Hausdorff manifold, possibly with boundary, every class of the
fundamental group at an interior point has exactly one point push. -/
theorem existsUnique_isPointPush_of_isInteriorPoint (hx₀ : I.IsInteriorPoint x₀)
    (γ : FundamentalGroup S x₀) : ∃! φ : Mod o {x₀}, IsPointPush o x₀ γ φ := by
  obtain ⟨φ, hφ⟩ := exists_isPointPush_of_isInteriorPoint o hx₀ γ
  exact ⟨φ, hφ, fun ψ hψ => hψ.unique_of_isInteriorPoint hx₀ hφ⟩

end Interior

section Boundary

variable {o x₀} in
/-- A boundary point cannot be pushed: every stage of an isotopy fixes it.  So at a boundary
point only the trivial class has a point push, and that push is the identity class. -/
theorem isPointPush_iff_of_mem_boundary (hx₀ : x₀ ∈ I.boundary S) {γ : FundamentalGroup S x₀}
    {φ : Mod o {x₀}} : IsPointPush o x₀ γ φ ↔ γ = 1 ∧ φ = 1 := by
  constructor
  · rintro ⟨F, hF, hFs, hF0, h1, q, hq, rfl, rfl⟩
    have hfix : ∀ t, F t x₀ = x₀ := fun t => (hF t).1.2 x₀ hx₀
    refine ⟨?_, ?_⟩
    · rw [← FundamentalGroup.fromPath_mk_refl, FundamentalGroup.fromPath_mk_eq_iff]
      have e : q = Path.refl x₀ := by
        ext t
        rw [hq t, hfix]
        rfl
      rw [e]
    · change (QuotientGroup.mk ⟨F 1, h1⟩ : Mod o {x₀}) = QuotientGroup.mk 1
      exact Mod.mk_eq_mk_iff.2 (SmoothIsotopicThrough.symm
        ⟨F, fun t => mem_diffeoGroup_singleton_iff.2 ⟨hF t, hfix t⟩, hFs, hF0, rfl⟩)
  · rintro ⟨rfl, rfl⟩
    exact isPointPush_one_one o x₀

end Boundary

section Boundaryless

variable [FiniteDimensional ℝ E] [T2Space S] [BoundarylessManifold I S]

/-- Every class of the fundamental group has a point push: the marked point can be dragged
around any loop by an isotopy of the manifold. -/
theorem exists_isPointPush (γ : FundamentalGroup S x₀) :
    ∃ φ : Mod o {x₀}, IsPointPush o x₀ γ φ :=
  exists_isPointPush_of_isInteriorPoint o BoundarylessManifold.isInteriorPoint γ

variable {o x₀} in
/-- A class of the fundamental group has only one point push: two isotopies that drag the marked
point around homotopic loops end in the same mapping class. -/
theorem IsPointPush.unique {γ : FundamentalGroup S x₀} {φ φ' : Mod o {x₀}}
    (h : IsPointPush o x₀ γ φ) (h' : IsPointPush o x₀ γ φ') : φ = φ' :=
  h.unique_of_isInteriorPoint BoundarylessManifold.isInteriorPoint h'

/-- On a finite-dimensional Hausdorff manifold without boundary every class of the fundamental
group has exactly one point push. -/
theorem existsUnique_isPointPush (γ : FundamentalGroup S x₀) :
    ∃! φ : Mod o {x₀}, IsPointPush o x₀ γ φ :=
  existsUnique_isPointPush_of_isInteriorPoint o BoundarylessManifold.isInteriorPoint γ

end Boundaryless

end Surface.Mod
