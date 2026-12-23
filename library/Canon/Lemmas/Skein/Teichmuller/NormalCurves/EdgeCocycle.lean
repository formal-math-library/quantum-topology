import Canon.Lemmas.Skein.Teichmuller.IdealCorners
import Canon.Lemmas.Skein.Teichmuller.NormalCurves.Holonomy
import Canon.Skein.Surface.Triangulation.Ideal
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The cocycle of the edges of an ideal triangulation

A surface with an ideal triangulation carries a cocycle with values in the free group on the edges:
it is trivial inside the triangles, and in the collar of an edge it is the generator of that edge on
one of the two sides and trivial on the other.

## Main definitions

* `NormalCurves.edgeCocycle`: the cocycle.
-/

noncomputable section

open Set Topology Filter CombinatorialTriangulation unitInterval

namespace NormalCurves

variable {Δ : CombinatorialTriangulation} {X : Type*} [TopologicalSpace X]

/-- A point of an ideal triangle is near the side `i` if the coordinate that vanishes on that side
is smaller than the others. -/
def IsNear (x : Δ.CutSurface) (i : Fin 3) : Prop :=
  x.2.1.1 (i + 2) < x.2.1.1 i ∧ x.2.1.1 (i + 2) < x.2.1.1 (i + 1)

/-- A point is near at most one side. -/
theorem IsNear.eq {x : Δ.CutSurface} {i j : Fin 3} (hi : IsNear x i) (hj : IsNear x j) : i = j := by
  unfold IsNear at hi hj
  fin_cases i <;> fin_cases j <;> first | rfl | (simp at hi hj; linarith)

/-- A point of a side is near it. -/
theorem isNear_of_eq_zero {x : Δ.CutSurface} {i : Fin 3} (h : x.2.1.1 (i + 2) = 0) :
    IsNear x i := by
  have hs : x.2.1.1 i + x.2.1.1 (i + 1) + x.2.1.1 (i + 2) = 1 := by
    refine Eq.trans ?_ x.2.1.2.2
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp <;> ring
  have hpos : ∀ j, x.2.1.1 j ≠ 0 → x.2.1.1 (i + 2) < x.2.1.1 j := fun j hj =>
    h ▸ lt_of_le_of_ne (x.2.1.2.1 j) hj.symm
  exact ⟨hpos _ fun h' => x.2.2 (i + 1) (by linarith), hpos _ fun h' => x.2.2 i (by linarith)⟩

/-- The points near a side form an open set. -/
theorem isOpen_isNear (i : Fin 3) : IsOpen {x : Δ.CutSurface | IsNear x i} := by
  have hc : ∀ j, Continuous fun x : Δ.CutSurface => x.2.1.1 j := fun j =>
    continuous_sigma fun _ => ((continuous_apply j).comp continuous_subtype_val).comp
      continuous_subtype_val
  exact (isOpen_lt (hc _) (hc _)).inter (isOpen_lt (hc _) (hc _))

/-- The points inside the triangles form an open set. -/
theorem isOpen_forall_ne : IsOpen {x : Δ.CutSurface | ∀ j, x.2.1.1 j ≠ 0} := by
  have hc : ∀ j, Continuous fun x : Δ.CutSurface => x.2.1.1 j := fun j =>
    continuous_sigma fun _ => ((continuous_apply j).comp continuous_subtype_val).comp
      continuous_subtype_val
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_ne_fun (hc j) continuous_const

variable (T : Δ.IdealRealization X)

/-- Open sets of points inside the triangles have open images. -/
theorem isOpen_image {O : Set Δ.CutSurface} (hO : IsOpen O) (h : ∀ x ∈ O, ∀ j, x.2.1.1 j ≠ 0) :
    IsOpen (T.toFun '' O) := by
  refine T.isQuotientMap.isOpen_preimage.1 ?_
  have e : T.toFun ⁻¹' (T.toFun '' O) = O := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro y ⟨x, hx, h'⟩
    exact T.eq_of_apply_eq_of_forall_ne (h x hx) h' ▸ hx
  rwa [e]

/-- The part of a triangle near one side, without the side. -/
def collar (p : Δ.Face × Fin 3) : Set Δ.CutSurface :=
  {x | x.1 = p.1 ∧ IsNear x p.2 ∧ ∀ j, x.2.1.1 j ≠ 0}

/-- The part of a triangle near a side is open. -/
theorem isOpen_collar (p : Δ.Face × Fin 3) : IsOpen (collar p) := by
  have h : IsOpen {x : Δ.CutSurface | x.1 = p.1} := by
    have : {x : Δ.CutSurface | x.1 = p.1} = range (Sigma.mk p.1) := by
      ext ⟨f, x⟩
      constructor
      · rintro rfl
        exact ⟨x, rfl⟩
      · rintro ⟨y, h⟩
        exact (congrArg Sigma.fst h).symm
    rw [this]
    exact isOpen_range_sigmaMk
  exact h.inter ((isOpen_isNear p.2).inter isOpen_forall_ne)

/-- Every edge is a side of a triangle. -/
theorem exists_side (e : Δ.Edge) : ∃ p : Δ.Face × Fin 3, Δ.side p.1 p.2 = e := by
  have h := Δ.card_side e
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have h' : 0 < Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} := by omega
  obtain ⟨⟨p, hp⟩⟩ := (Nat.card_pos_iff.1 h').1
  exact ⟨p, hp⟩

variable (Δ) in
/-- A chosen side of an edge. -/
def mark (e : Δ.Edge) : Δ.Face × Fin 3 :=
  (exists_side e).choose

/-- The chosen side of an edge is a side of it. -/
theorem side_mark (e : Δ.Edge) : Δ.side (mark Δ e).1 (mark Δ e).2 = e :=
  (exists_side e).choose_spec

open Classical in
/-- The generator of an edge on its chosen side, and one on the other. -/
def sideValue (p : Δ.Face × Fin 3) : FreeGroup Δ.Edge :=
  if mark Δ (Δ.side p.1 p.2) = p then .of (Δ.side p.1 p.2) else 1

open Classical in
/-- The function of the cocycle near the edges: the value of the side in its collar, and one on the
edges. -/
def edgeValue (z : X) : FreeGroup Δ.Edge :=
  if h : ∃ p, z ∈ T.toFun '' collar p then sideValue h.choose else 1

/-- In the collar of a side the function is the value of the side. -/
theorem edgeValue_of_mem_collar {x : Δ.CutSurface} {p : Δ.Face × Fin 3} (hx : x ∈ collar p) :
    edgeValue T (T.toFun x) = sideValue p := by
  have h : ∃ p, T.toFun x ∈ T.toFun '' collar p := ⟨p, x, hx, rfl⟩
  rw [edgeValue, dif_pos h]
  obtain ⟨y, hy, e⟩ := h.choose_spec
  obtain rfl := T.eq_of_apply_eq_of_forall_ne hy.2.2 e
  exact congrArg _ (Prod.ext (hy.1.symm.trans hx.1) (hy.2.1.eq hx.2.1))

/-- In the collar of a side the function is locally constant. -/
theorem eventually_edgeValue {x : Δ.CutSurface} {p : Δ.Face × Fin 3} (hx : x ∈ collar p) :
    ∀ᶠ z in 𝓝 (T.toFun x), edgeValue T z = sideValue p := by
  filter_upwards [(isOpen_image T (isOpen_collar p) fun y hy => hy.2.2).mem_nhds ⟨x, hx, rfl⟩]
  rintro _ ⟨y, hy, rfl⟩
  exact edgeValue_of_mem_collar T hy

/-- On the edges the function is one. -/
theorem edgeValue_of_eq_zero {x : Δ.CutSurface} {j : Fin 3} (hx : x.2.1.1 j = 0) :
    edgeValue T (T.toFun x) = 1 := by
  refine dif_neg ?_
  rintro ⟨p, y, hy, e⟩
  obtain rfl := T.eq_of_apply_eq_of_forall_ne hy.2.2 e
  exact hy.2.2 j hx

/-- **The cocycle of the edges of an ideal triangulation.** -/
def edgeCocycle : Cocycle X (FreeGroup Δ.Edge) where
  Index := Bool
  set b := if b then T.toFun '' {x | ∃ i, IsNear x i} else T.toFun '' {x | ∀ j, x.2.1.1 j ≠ 0}
  isOpen_set b := by
    cases b
    · exact isOpen_image T isOpen_forall_ne fun _ => id
    · refine T.isQuotientMap.isOpen_preimage.1 ?_
      have e : T.toFun ⁻¹' (T.toFun '' {x | ∃ i, IsNear x i}) = {x | ∃ i, IsNear x i} := by
        refine Subset.antisymm ?_ (subset_preimage_image _ _)
        rintro y ⟨x, hx, h'⟩
        by_cases hy : ∀ j, y.2.1.1 j ≠ 0
        · exact T.eq_of_apply_eq_of_forall_ne hy h'.symm ▸ hx
        · push Not at hy
          obtain ⟨j, hj⟩ := hy
          exact ⟨j + 1, isNear_of_eq_zero (by rwa [add_assoc, show (1 : Fin 3) + 2 = 0 from rfl,
            add_zero])⟩
      simp only [if_true]
      rw [e, Set.ofPred_exists]
      exact isOpen_iUnion isOpen_isNear
  exists_mem z := by
    obtain ⟨x, rfl⟩ := T.isQuotientMap.surjective z
    by_cases hx : ∀ j, x.2.1.1 j ≠ 0
    · exact ⟨false, x, hx, rfl⟩
    · push Not at hx
      obtain ⟨j, hj⟩ := hx
      exact ⟨true, x, ⟨j + 1, isNear_of_eq_zero (by
        rwa [add_assoc, show (1 : Fin 3) + 2 = 0 from rfl, add_zero])⟩, rfl⟩
  val b z := if b then edgeValue T z else 1
  eventually_eq i j z hz := by
    have key : ∀ {z}, z ∈ T.toFun '' {x | ∀ j, x.2.1.1 j ≠ 0} →
        z ∈ T.toFun '' {x | ∃ i, IsNear x i} → ∀ᶠ y in 𝓝 z, edgeValue T y = edgeValue T z := by
      rintro _ ⟨x, hx, rfl⟩ ⟨y, ⟨i, hy⟩, e⟩
      obtain rfl := T.eq_of_apply_eq_of_forall_ne hx e.symm
      have hc : x ∈ collar (x.1, i) := ⟨rfl, hy, hx⟩
      rw [edgeValue_of_mem_collar T hc]
      exact eventually_edgeValue T hc
    cases i <;> cases j
    · simp
    · filter_upwards [key hz.1 hz.2] with y hy
      simp [hy]
    · filter_upwards [key hz.2 hz.1] with y hy
      simp [hy]
    · simp

end NormalCurves
