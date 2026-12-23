/-
Half-space charts of a part of a space, with all their coordinates.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.TopManifold.HalfSpaceChart

/-!
# Half-space charts with given coordinates

A parametrisation of a part of a space `Z` by an open set of `ℝ³` gives a chart of a subset `A` of
`Z` in the half-space, when the first coordinate is nonnegative exactly at the points of `A`.  Such
charts show where the boundary of `A` is and which subsets of `A` are properly embedded surfaces.

## Main results

* `Published5.exists_halfSpace_chart`: the chart of the subset.
* `Published5.isProperSubmanifold_of_forall_chart`: a closed subset that is a coordinate plane of
  some chart at each of its points is a properly embedded surface.
-/

open Set Topology TopManifold

noncomputable section

namespace Published5

/-- Triples of real numbers as vectors of `ℝ³`. -/
def vector : ℝ × ℝ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun q := WithLp.toLp 2 ![q.1, q.2.1, q.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv q := rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  continuous_invFun := by fun_prop

/-- A parametrisation `e` of a part of the space `Z`, in which the subset `A` consists of the points
with nonnegative first coordinate, gives a chart of `A` with the same coordinates. -/
theorem exists_halfSpace_chart {Z : Type*} [TopologicalSpace Z] {A : Set Z}
    (e : OpenPartialHomeomorph (ℝ × ℝ × ℝ) Z) (he : ∀ q ∈ e.source, e q ∈ A ↔ 0 ≤ q.1) {a : A}
    (ha : (a : Z) ∈ e.target) :
    ∃ Φ : OpenPartialHomeomorph A (EuclideanHalfSpace 3), a ∈ Φ.source ∧
      ∀ y ∈ Φ.source, ∃ q ∈ e.source, e q = y ∧ (Φ y).1 = vector q := by
  classical
  have hval : ∀ b : A, (b : Z) ∈ e.target →
      (clampZeroth (vector (e.symm b))).1 = vector (e.symm b) := fun b hb => by
    have h0 : 0 ≤ (e.symm b).1 :=
      (he _ (e.map_target hb)).1 (by rw [e.right_inv hb]; exact b.2)
    show setZeroth (vector (e.symm b)) (max (vector (e.symm b) 0) 0) = vector (e.symm b)
    rw [max_eq_left (show 0 ≤ vector (e.symm b) 0 from h0), setZeroth_self]
  have hmem : ∀ v : EuclideanHalfSpace 3, vector.symm v.1 ∈ e.source → e (vector.symm v.1) ∈ A :=
    fun v hv => (he _ hv).2 v.2
  let f : EuclideanHalfSpace 3 → A := fun v =>
    if h : e (vector.symm v.1) ∈ A then ⟨_, h⟩ else a
  have hf : ∀ v : EuclideanHalfSpace 3, vector.symm v.1 ∈ e.source →
      (f v : Z) = e (vector.symm v.1) := fun v hv => by simp only [f, dif_pos (hmem v hv)]
  refine ⟨
    { toFun := fun b => clampZeroth (vector (e.symm b))
      invFun := f
      source := Subtype.val ⁻¹' e.target
      target := {v | vector.symm v.1 ∈ e.source}
      map_source' := fun b hb => by
        show vector.symm (clampZeroth (vector (e.symm b))).1 ∈ e.source
        rw [hval b hb, vector.symm_apply_apply]
        exact e.map_target hb
      map_target' := fun v hv => by
        show (f v : Z) ∈ e.target
        rw [hf v hv]
        exact e.map_source hv
      left_inv' := fun b hb => by
        have h : vector.symm (clampZeroth (vector (e.symm b))).1 ∈ e.source := by
          rw [hval b hb, vector.symm_apply_apply]
          exact e.map_target hb
        refine Subtype.ext ((hf _ h).trans ?_)
        rw [hval b hb, vector.symm_apply_apply, e.right_inv hb]
      right_inv' := fun v hv => by
        refine Subtype.ext ?_
        rw [hval (f v) (by rw [hf v hv]; exact e.map_source hv), hf v hv, e.left_inv hv,
          vector.apply_symm_apply]
      open_source := e.open_target.preimage continuous_subtype_val
      open_target := e.open_source.preimage (vector.symm.continuous.comp continuous_subtype_val)
      continuousOn_toFun := continuous_clampZeroth.comp_continuousOn (vector.continuous.comp_continuousOn
        (e.continuousOn_symm.comp continuous_subtype_val.continuousOn fun b hb => hb))
      continuousOn_invFun := by
        rw [IsInducing.subtypeVal.continuousOn_iff]
        exact (e.continuousOn.comp (vector.symm.continuous.comp continuous_subtype_val).continuousOn
          fun v hv => hv).congr fun v hv => hf v hv }, ha, fun y hy => ?_⟩
  exact ⟨e.symm y, e.map_target hy, e.right_inv hy, hval y hy⟩

/-- The open half-space as a part of `ℝ³`. -/
def openHalfSpace : OpenPartialHomeomorph (EuclideanHalfSpace 3) (EuclideanSpace ℝ (Fin 3)) where
  toFun y := y.1
  invFun := clampZeroth
  source := {y | 0 < y.1 0}
  target := {v | 0 < v 0}
  map_source' _ hy := hy
  map_target' v hv := by
    show 0 < (clampZeroth v).1 0
    rw [clampZeroth_apply_zero]
    exact lt_max_of_lt_left hv
  left_inv' y hy := by
    refine Subtype.ext ?_
    show setZeroth y.1 (max (y.1 0) 0) = y.1
    rw [max_eq_left y.2, setZeroth_self]
  right_inv' v hv := by
    show setZeroth v (max (v 0) 0) = v
    rw [max_eq_left (le_of_lt hv), setZeroth_self]
  open_source := isOpen_lt continuous_const (by fun_prop)
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := continuous_clampZeroth.continuousOn

/-- The exchange of the last two coordinates of the half-space. -/
def exchange : EuclideanHalfSpace 3 ≃ₜ EuclideanHalfSpace 3 where
  toFun y := ⟨vector (y.1 0, y.1 2, y.1 1), y.2⟩
  invFun y := ⟨vector (y.1 0, y.1 2, y.1 1), y.2⟩
  left_inv y := Subtype.ext (vector.apply_symm_apply y.1)
  right_inv y := Subtype.ext (vector.apply_symm_apply y.1)
  continuous_toFun := Continuous.subtype_mk (vector.continuous.comp (by fun_prop)) _
  continuous_invFun := Continuous.subtype_mk (vector.continuous.comp (by fun_prop)) _

theorem mem_coordPlane_iff {v : EuclideanSpace ℝ (Fin 3)} : v ∈ coordPlane 3 2 ↔ v 2 = 0 := by
  refine ⟨fun hv => hv 2 le_rfl, fun hv i hi => ?_⟩
  have h2 : i = 2 := by
    apply Fin.ext
    have := i.2
    show (i : ℕ) = 2
    omega
  rw [h2, hv]

/-- A closed subset that near each of its points is the plane where the last coordinate of some
half-space chart vanishes is a properly embedded surface. -/
theorem isProperSubmanifold_of_forall_chart {M : Type*} [TopologicalSpace M] {S : Set M}
    (hS : IsClosed S) (h : ∀ x ∈ S, HasFlatChartAt 3 2 S x ∨
      ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), x ∈ Φ.source ∧
        ∀ y ∈ Φ.source, y ∈ S ↔ (Φ y).1 2 = 0) :
    IsProperSubmanifold 3 2 S := by
  refine ⟨by norm_num, hS, fun x hx => ?_⟩
  rcases h x hx with h | ⟨Φ, hxΦ, hΦ⟩
  · exact Or.inl h
  by_cases h0 : (Φ x).1 0 = 0
  · refine Or.inr ⟨by norm_num, Φ, hxΦ, h0, ?_⟩
    ext v
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Φ.map_source hy.1, mem_coordPlane_iff.2 ((hΦ y hy.1).1 hy.2)⟩
    · rintro ⟨hv, hv2⟩
      refine ⟨Φ.symm v, ⟨Φ.map_target hv, (hΦ _ (Φ.map_target hv)).2 ?_⟩, Φ.right_inv hv⟩
      rw [Φ.right_inv hv]
      exact mem_coordPlane_iff.1 hv2
  · have hpos : 0 < (Φ x).1 0 := lt_of_le_of_ne (Φ x).2 (Ne.symm h0)
    refine Or.inl ⟨Φ.trans openHalfSpace, ⟨hxΦ, hpos⟩, ?_⟩
    ext v
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(Φ.trans openHalfSpace).map_source hy.1, mem_coordPlane_iff.2 ((hΦ y hy.1.1).1 hy.2)⟩
    · rintro ⟨hv, hv2⟩
      have hy := (Φ.trans openHalfSpace).map_target hv
      refine ⟨(Φ.trans openHalfSpace).symm v, ⟨hy, (hΦ _ hy.1).2 ?_⟩,
        (Φ.trans openHalfSpace).right_inv hv⟩
      have h1 := (Φ.trans openHalfSpace).right_inv hv
      have h2 : (Φ ((Φ.trans openHalfSpace).symm v)).1 = v := h1
      rw [h2]
      exact mem_coordPlane_iff.1 hv2

/-- Near each of its points, a properly embedded surface is the plane where the last coordinate of some
half-space chart vanishes. -/
theorem exists_chart_of_isProperSubmanifold {M : Type*} [TopologicalSpace M] {S : Set M}
    (hS : IsProperSubmanifold 3 2 S) {x : M} (hx : x ∈ S) :
    ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, y ∈ S ↔ (Φ y).1 2 = 0 := by
  rcases hS.2.2 x hx with ⟨Φ, hxΦ, hΦ⟩ | ⟨-, Φ, hxΦ, -, hΦ⟩
  · have h : ∀ y ∈ Φ.source, y ∈ S ↔ Φ y 2 = 0 := fun y hy => by
      rw [← mem_coordPlane_iff]
      refine ⟨fun hyS => (hΦ.le ⟨y, ⟨hy, hyS⟩, rfl⟩).2, fun hyS => ?_⟩
      obtain ⟨z, hz, hzy⟩ := hΦ.ge ⟨Φ.map_source hy, hyS⟩
      rw [← Φ.injOn hz.1 hy hzy]
      exact hz.2
    -- a translation moves the point into the open half-space
    let τ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
      Homeomorph.addRight (vector (1 - Φ x 0, 0, 0))
    refine ⟨(Φ.trans τ.toOpenPartialHomeomorph).trans openHalfSpace.symm, ⟨⟨hxΦ, mem_univ _⟩, ?_⟩,
      fun y hy => (h y hy.1.1).trans ?_⟩
    · show 0 < Φ x 0 + (1 - Φ x 0)
      linarith
    · have h1 : (openHalfSpace.symm (τ (Φ y))).1 = τ (Φ y) := openHalfSpace.right_inv hy.2
      show Φ y 2 = 0 ↔ (openHalfSpace.symm (τ (Φ y))).1 2 = 0
      rw [h1]
      show Φ y 2 = 0 ↔ Φ y 2 + 0 = 0
      rw [add_zero]
  · refine ⟨Φ, hxΦ, fun y hy => ?_⟩
    rw [← mem_coordPlane_iff]
    refine ⟨fun hyS => (hΦ.le ⟨y, ⟨hy, hyS⟩, rfl⟩).2, fun hyS => ?_⟩
    obtain ⟨z, hz, hzy⟩ := hΦ.ge ⟨Φ.map_source hy, hyS⟩
    rw [← Φ.injOn hz.1 hy hzy]
    exact hz.2

end Published5
