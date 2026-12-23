/-
Faces of every codimension of the cubes of a cube complex.
-/
import Canon.Topology.CubeComplex
import Canon.Lemmas.Topology.CubeComplex.Edge
import Canon.Lemmas.Topology.CubeComplex.Combinatorial
import Canon.Lemmas.Topology.CubeComplex.StandardCube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Faces of every codimension

A subcube of `[0,1]ⁿ` of dimension `m` is given by an injection of the coordinates, a reflection
for each of them and values for the other coordinates. In a cube complex every point of a cube
lies in the interior of a subcube that is glued to the open cube of that point, in exactly one
way. In particular every side at every corner of a cube is the edge of exactly one end.
-/

noncomputable section

universe u

namespace CubeComplex

/-- Reflection of the interval when the Boolean is true, the identity otherwise. -/
def turn (b : Bool) (t : unitInterval) : unitInterval :=
  if b then unitInterval.symm t else t

/-- A reflection is an involution. -/
@[simp]
theorem turn_turn (b : Bool) (t : unitInterval) : turn b (turn b t) = t := by
  cases b <;> simp [turn]

/-- Two reflections in succession. -/
theorem turn_xor (a b : Bool) (t : unitInterval) : turn (xor a b) t = turn a (turn b t) := by
  cases a <;> cases b <;> simp [turn]

/-- The reflection of an end value. -/
@[simp]
theorem turn_endPoint (b v : Bool) : turn b (endPoint v) = endPoint (xor b v) := by
  cases b <;> cases v <;> simp [turn, endPoint]

/-- The real value of a reflection. -/
theorem coe_turn (b : Bool) (t : unitInterval) :
    (turn b t : ℝ) = if b then 1 - (t : ℝ) else t := by
  cases b <;> simp [turn, unitInterval.coe_symm_eq]

/-- Reflections preserve differences up to sign. -/
theorem abs_turn_sub (b : Bool) (s t : unitInterval) :
    |(turn b s : ℝ) - turn b t| = |(s : ℝ) - t| := by
  cases b
  · simp [turn]
  · simp only [turn, if_true, unitInterval.coe_symm_eq]
    rw [sub_sub_sub_cancel_left, abs_sub_comm]

/-- Reflections keep the open interval. -/
theorem turn_mem_Ioo (b : Bool) {t : unitInterval} (h : 0 < (t : ℝ) ∧ (t : ℝ) < 1) :
    0 < (turn b t : ℝ) ∧ (turn b t : ℝ) < 1 := by
  cases b
  · simpa [turn] using h
  · simp only [turn, if_true, unitInterval.coe_symm_eq]
    exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Reflections are continuous. -/
theorem continuous_turn (b : Bool) : Continuous (turn b) := by
  cases b
  · exact continuous_id
  · exact unitInterval.continuous_symm

/-- A subcube of dimension `m` of the cube `[0,1]ⁿ`, with coordinates. -/
@[ext]
structure Subcube (m n : ℕ) where
  /-- The coordinates of the cube that vary. -/
  free : Fin m ↪ Fin n
  /-- Whether a varying coordinate runs backwards. -/
  flip : Fin m → Bool
  /-- The values of the other coordinates. -/
  value : Fin n → Bool

namespace Subcube

variable {l m n : ℕ} (φ : Subcube m n)

instance : Finite (Subcube m n) :=
  Finite.of_injective (fun φ => (φ.free, φ.flip, φ.value)) fun φ ψ h => by
    simp only [Prod.mk.injEq] at h
    exact Subcube.ext h.1 h.2.1 h.2.2

/-- The inclusion of a subcube. -/
def apply (w : Cube m) : Cube n :=
  Function.extend φ.free (fun i => turn (φ.flip i) (w i)) fun j => endPoint (φ.value j)

/-- The corners of a subcube as corners of the cube. -/
def applyCorner (c : Fin m → Bool) : Fin n → Bool :=
  Function.extend φ.free (fun i => xor (φ.flip i) (c i)) φ.value

/-- The coordinates in a subcube of a point of the cube. -/
def pull (z : Cube n) : Cube m :=
  fun i => turn (φ.flip i) (z (φ.free i))

/-- A varying coordinate. -/
@[simp]
theorem apply_free (w : Cube m) (i : Fin m) : φ.apply w (φ.free i) = turn (φ.flip i) (w i) :=
  φ.free.injective.extend_apply _ _ i

/-- A fixed coordinate. -/
theorem apply_fixed (w : Cube m) {j : Fin n} (h : j ∉ Set.range φ.free) :
    φ.apply w j = endPoint (φ.value j) :=
  Function.extend_apply' _ _ _ h

/-- A varying coordinate of a corner. -/
@[simp]
theorem applyCorner_free (c : Fin m → Bool) (i : Fin m) :
    φ.applyCorner c (φ.free i) = xor (φ.flip i) (c i) :=
  φ.free.injective.extend_apply _ _ i

/-- A fixed coordinate of a corner. -/
theorem applyCorner_fixed (c : Fin m → Bool) {j : Fin n} (h : j ∉ Set.range φ.free) :
    φ.applyCorner c j = φ.value j :=
  Function.extend_apply' _ _ _ h

/-- The inclusion of a subcube is continuous. -/
theorem continuous_apply : Continuous φ.apply := by
  refine continuous_pi fun j => ?_
  by_cases h : j ∈ Set.range φ.free
  · obtain ⟨i, rfl⟩ := h
    simp only [apply_free]
    exact (continuous_turn _).comp (_root_.continuous_apply i)
  · simp only [φ.apply_fixed _ h]
    exact continuous_const

/-- Taking coordinates is continuous. -/
theorem continuous_pull : Continuous φ.pull :=
  continuous_pi fun i => (continuous_turn _).comp (_root_.continuous_apply (φ.free i))

/-- Corners go to corners. -/
theorem apply_corner (c : Fin m → Bool) : φ.apply (corner c) = corner (φ.applyCorner c) := by
  funext j
  by_cases h : j ∈ Set.range φ.free
  · obtain ⟨i, rfl⟩ := h
    simp [corner]
  · simp [corner, φ.apply_fixed _ h, φ.applyCorner_fixed _ h]

/-- The coordinates of a point of the subcube. -/
@[simp]
theorem pull_apply (w : Cube m) : φ.pull (φ.apply w) = w :=
  funext fun i => by simp [pull]

/-- The inclusion of a subcube is injective. -/
theorem apply_injective : Function.Injective φ.apply :=
  Function.LeftInverse.injective φ.pull_apply

/-- A point with the fixed values of the subcube is the point with its coordinates. -/
theorem apply_pull {z : Cube n}
    (h : ∀ j, j ∉ Set.range φ.free → z j = endPoint (φ.value j)) : φ.apply (φ.pull z) = z := by
  funext j
  by_cases hj : j ∈ Set.range φ.free
  · obtain ⟨i, rfl⟩ := hj
    simp [pull]
  · rw [φ.apply_fixed _ hj, h j hj]

/-- Changing one coordinate. -/
theorem apply_update (w : Cube m) (i : Fin m) (t : unitInterval) :
    φ.apply (Function.update w i t) =
      Function.update (φ.apply w) (φ.free i) (turn (φ.flip i) t) := by
  funext j
  by_cases hj : j ∈ Set.range φ.free
  · obtain ⟨k, rfl⟩ := hj
    rcases eq_or_ne k i with rfl | hk
    · simp
    · simp [Function.update_of_ne hk,
        Function.update_of_ne (φ.free.injective.ne hk)]
  · have : j ≠ φ.free i := fun h => hj ⟨i, h.symm⟩
    simp [φ.apply_fixed _ hj, Function.update_of_ne this]

/-- Changing one coordinate of a corner. -/
theorem applyCorner_update (c : Fin m → Bool) (i : Fin m) (v : Bool) :
    φ.applyCorner (Function.update c i v) =
      Function.update (φ.applyCorner c) (φ.free i) (xor (φ.flip i) v) := by
  refine funext fun j => ?_
  by_cases hj : j ∈ Set.range φ.free
  · obtain ⟨k, rfl⟩ := hj
    rcases eq_or_ne k i with rfl | hk
    · simp
    · simp [Function.update_of_ne hk,
        Function.update_of_ne (φ.free.injective.ne hk)]
  · have : j ≠ φ.free i := fun h => hj ⟨i, h.symm⟩
    simp [φ.applyCorner_fixed _ hj, Function.update_of_ne this]

/-- A subcube of a subcube. -/
def comp (ψ : Subcube l m) : Subcube l n where
  free := ψ.free.trans φ.free
  flip i := xor (φ.flip (ψ.free i)) (ψ.flip i)
  value := φ.applyCorner ψ.value

/-- The inclusion of a subcube of a subcube. -/
theorem comp_apply (ψ : Subcube l m) (w : Cube l) :
    (φ.comp ψ).apply w = φ.apply (ψ.apply w) := by
  funext j
  by_cases hj : j ∈ Set.range φ.free
  · obtain ⟨k, rfl⟩ := hj
    by_cases hk : k ∈ Set.range ψ.free
    · obtain ⟨i, rfl⟩ := hk
      rw [φ.apply_free, ψ.apply_free]
      refine ((φ.comp ψ).apply_free w i).trans ?_
      simp [comp, turn_xor]
    · rw [(φ.comp ψ).apply_fixed w, φ.apply_free, ψ.apply_fixed w hk]
      · simp [comp]
      · rintro ⟨i, hi⟩
        exact hk ⟨i, φ.free.injective hi⟩
  · rw [(φ.comp ψ).apply_fixed w, φ.apply_fixed _ hj]
    · simp [comp, φ.applyCorner_fixed _ hj]
    · rintro ⟨i, hi⟩
      exact hj ⟨ψ.free i, hi⟩

/-- Corners are determined by the inclusion. -/
theorem applyCorner_eq_of_apply_eq {ψ : Subcube m n} (h : φ.apply = ψ.apply) :
    φ.applyCorner = ψ.applyCorner := by
  refine funext fun c => funext fun j => StandardCube.endPoint_injective ?_
  exact congrFun (φ.apply_corner c ▸ ψ.apply_corner c ▸ congrFun h (corner c)) j

/-- The corners of a subcube of a subcube. -/
theorem comp_applyCorner (ψ : Subcube l m) (c : Fin l → Bool) :
    (φ.comp ψ).applyCorner c = φ.applyCorner (ψ.applyCorner c) := by
  refine funext fun j => StandardCube.endPoint_injective ?_
  have := congrFun (φ.comp_apply ψ (corner c)) j
  rwa [apply_corner, apply_corner, apply_corner] at this

/-- The whole cube. -/
def refl (n : ℕ) : Subcube n n :=
  ⟨Function.Embedding.refl _, fun _ => false, fun _ => false⟩

/-- The inclusion of the whole cube. -/
@[simp]
theorem refl_apply (w : Cube n) : (refl n).apply w = w :=
  funext fun j => by simpa [refl, turn] using (refl n).apply_free w j

/-- The corners of the whole cube. -/
@[simp]
theorem refl_applyCorner (c : Fin n → Bool) : (refl n).applyCorner c = c :=
  funext fun j => by simpa [refl] using (refl n).applyCorner_free c j

/-- The varying coordinates of a point of an open subcube are those that are not end values. -/
theorem mem_range_free_iff {w : Cube m} (hw : IsInterior w) (j : Fin n) :
    j ∈ Set.range φ.free ↔ 0 < (φ.apply w j : ℝ) ∧ (φ.apply w j : ℝ) < 1 := by
  refine ⟨fun ⟨i, hi⟩ => hi ▸ by simpa using turn_mem_Ioo (φ.flip i) (hw i), fun h => ?_⟩
  by_contra hj
  rw [φ.apply_fixed _ hj] at h
  cases hv : φ.value j <;> simp [hv, endPoint] at h

end Subcube

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X)

/-- The subcube `φ` of the cube `e` is glued to the cube `e'` with the same coordinates. -/
def IsFace {m n : ℕ} (e : K.cell n) (φ : Subcube m n) (e' : K.cell m) : Prop :=
  ∀ w, K.map e (φ.apply w) = K.map e' w

variable {K}

/-- Faces of faces are faces. -/
theorem IsFace.comp {l m n : ℕ} {e : K.cell n} {φ : Subcube m n} {e' : K.cell m}
    {ψ : Subcube l m} {e'' : K.cell l} (h : K.IsFace e φ e') (h' : K.IsFace e' ψ e'') :
    K.IsFace e (φ.comp ψ) e'' :=
  fun w => by rw [Subcube.comp_apply, h, h']

/-- A cube is its own face. -/
theorem isFace_refl {n : ℕ} (e : K.cell n) : K.IsFace e (Subcube.refl n) e :=
  fun w => by rw [Subcube.refl_apply]

variable (K)

/-- The face of codimension one on which coordinate `i` has the value named by `b`, as a
subcube. -/
def facet {k : ℕ} (i : Fin (k + 1)) (b : Bool) : Subcube k (k + 1) :=
  ⟨i.succAboveEmb, fun _ => false, fun _ => b⟩

/-- The inclusion of a facet. -/
theorem facet_apply {k : ℕ} (i : Fin (k + 1)) (b : Bool) (w : Cube k) :
    (facet i b).apply w = faceInclusion i b w := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l, rfl⟩
  · rw [Subcube.apply_fixed]
    · simp [facet, faceInclusion, Fin.insertNth_apply_same]
    · rintro ⟨l, hl⟩
      exact j.succAbove_ne l hl
  · refine ((facet i b).apply_free w l).trans ?_
    simp [facet, faceInclusion, turn]

/-- Every point of a cube lies in the interior of a subcube glued to a cube. -/
theorem exists_rep {n : ℕ} (e : K.cell n) (q : Cube n) :
    ∃ (m : ℕ) (φ : Subcube m n) (e' : K.cell m) (w : Cube m),
      IsInterior w ∧ φ.apply w = q ∧ K.IsFace e φ e' := by
  induction n with
  | zero => exact ⟨0, Subcube.refl 0, e, q, fun i => i.elim0, Subcube.refl_apply q, isFace_refl e⟩
  | succ k ih =>
    by_cases hq : IsInterior q
    · exact ⟨k + 1, Subcube.refl _, e, q, hq, Subcube.refl_apply q, isFace_refl e⟩
    obtain ⟨i, b, x, rfl⟩ := exists_faceInclusion_eq hq
    obtain ⟨e', σ, hσ⟩ := K.exists_face e i b
    let τ : Subcube k k := ⟨σ.perm.toEmbedding, σ.flip, fun _ => false⟩
    have hτ : ∀ w, σ.apply (τ.apply w) = w := fun w => funext fun j => by
      have h1 : τ.apply w (σ.perm j) = turn (σ.flip j) (w j) := τ.apply_free w j
      change turn (σ.flip j) (τ.apply w (σ.perm j)) = w j
      rw [h1, turn_turn]
    have hf : K.IsFace e ((facet i b).comp τ) e' := fun w => by
      rw [Subcube.comp_apply, facet_apply, hσ, hτ]
    obtain ⟨m, ψ, e'', w, hw, hq', hψ⟩ := ih e' (σ.apply x)
    refine ⟨m, ((facet i b).comp τ).comp ψ, e'', w, hw, ?_, hf.comp hψ⟩
    rw [Subcube.comp_apply, hq', Subcube.comp_apply, facet_apply]
    congr 1
    funext l
    obtain ⟨j, rfl⟩ : ∃ j, σ.perm j = l := σ.perm.surjective l
    exact (τ.apply_free _ j).trans (turn_turn _ _)

/-- A subcube glued to a cube at an interior point is glued in one way only. -/
theorem IsFace.apply_eq {K : CubeComplex X} {m n : ℕ} {e : K.cell n} {φ φ' : Subcube m n}
    {e' : K.cell m} {w : Cube m} (hw : IsInterior w) (h : φ.apply w = φ'.apply w)
    (hφ : K.IsFace e φ e') (hφ' : K.IsFace e φ' e') : φ.apply = φ'.apply := by
  have hr : ∀ j, j ∈ Set.range φ.free ↔ j ∈ Set.range φ'.free := fun j => by
    rw [φ.mem_range_free_iff hw, φ'.mem_range_free_iff hw, h]
  have hv : ∀ j, j ∉ Set.range φ.free → endPoint (φ.value j) = endPoint (φ'.value j) :=
    fun j hj => by
      rw [← φ.apply_fixed w hj, h, φ'.apply_fixed w (hj ∘ (hr j).2)]
  have hint : ∀ u, IsInterior u → φ.apply u = φ'.apply u := by
    intro u hu
    have hz : φ.apply (φ.pull (φ'.apply u)) = φ'.apply u :=
      φ.apply_pull fun j hj => by rw [φ'.apply_fixed _ (hj ∘ (hr j).2), hv j hj]
    have hi : IsInterior (φ.pull (φ'.apply u)) := fun i =>
      turn_mem_Ioo _ ((φ'.mem_range_free_iff hu _).1 ((hr _).1 ⟨i, rfl⟩))
    have he : K.map e' (φ.pull (φ'.apply u)) = K.map e' u := by
      rw [← hφ, hz, hφ']
    have := K.eq_of_interior_eq hi hu he
    simp only [Sigma.mk.injEq, true_and, heq_eq_eq, Prod.mk.injEq] at this
    rw [this] at hz
    exact hz
  let u : Cube m := fun i => ⟨1 / ((i : ℝ) + 3), by positivity, by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]⟩
  have hsmall : ∀ i, 0 < (u i : ℝ) ∧ (u i : ℝ) < 1 / 2 := fun i => by
    refine ⟨by simp only [u]; positivity, ?_⟩
    simp only [u]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hu : IsInterior u := fun i => ⟨(hsmall i).1, (hsmall i).2.trans (by norm_num)⟩
  refine funext fun z => funext fun j => ?_
  by_cases hj : j ∈ Set.range φ.free
  · obtain ⟨i', hi'⟩ := (hr j).1 hj
    obtain ⟨i, rfl⟩ := hj
    have := congrFun (hint u hu) (φ.free i)
    rw [φ.apply_free, ← hi', φ'.apply_free] at this
    have hval := congrArg Subtype.val this
    rw [coe_turn, coe_turn] at hval
    have hflip : φ.flip i = φ'.flip i' := by
      cases ha : φ.flip i <;> cases hb : φ'.flip i' <;> simp only [ha, hb] at hval ⊢ <;>
        norm_num at hval ⊢ <;> linarith [hsmall i, hsmall i', (hsmall i).1, (hsmall i).2,
          (hsmall i').1, (hsmall i').2]
    have hii : (i : ℝ) = (i' : ℝ) := by
      have : (u i : ℝ) = u i' := by
        cases hb : φ'.flip i' <;> simp only [hflip, hb] at hval <;> norm_num at hval <;> linarith
      simp only [u] at this
      field_simp at this
      linarith
    rw [φ.apply_free, ← hi', φ'.apply_free, hflip, Fin.ext (Nat.cast_injective hii)]
  · rw [φ.apply_fixed _ hj, φ'.apply_fixed _ (hj ∘ (hr j).2), hv j hj]

/-- Subcubes with one image at an interior point have the same varying coordinates, so the same
dimension. -/
theorem dim_eq_of_apply_eq {m m' n : ℕ} (φ : Subcube m n) (φ' : Subcube m' n) {w : Cube m}
    {w' : Cube m'} (hw : IsInterior w) (hw' : IsInterior w') (h : φ.apply w = φ'.apply w') :
    m = m' := by
  have hr : Set.range φ.free = Set.range φ'.free := Set.ext fun j => by
    rw [φ.mem_range_free_iff hw, φ'.mem_range_free_iff hw', h]
  have := congrArg Set.ncard hr
  simpa [Set.ncard_range_of_injective φ.free.injective,
    Set.ncard_range_of_injective φ'.free.injective] using this

/-- The interior representation of a point of a cube is unique up to the inclusion. -/
theorem rep_unique {m m' n : ℕ} {e : K.cell n} {φ : Subcube m n} {φ' : Subcube m' n}
    {e₁ : K.cell m} {e₂ : K.cell m'} {w : Cube m} {w' : Cube m'} (hw : IsInterior w)
    (hw' : IsInterior w') (h : φ.apply w = φ'.apply w') (hφ : K.IsFace e φ e₁)
    (hφ' : K.IsFace e φ' e₂) :
    (⟨m, e₁, w⟩ : Σ k, K.cell k × Cube k) = ⟨m', e₂, w'⟩ ∧ φ.applyCorner (fun _ => false) =
      φ'.applyCorner fun _ => false := by
  have he := K.eq_of_interior_eq hw hw' (by rw [← hφ, h, hφ'] : K.map e₁ w = K.map e₂ w')
  refine ⟨he, ?_⟩
  simp only [Sigma.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  simp only [heq_eq_eq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [φ.applyCorner_eq_of_apply_eq (hφ.apply_eq hw h hφ')]

/-- Every subcube is glued to a cube, after a change of its coordinates. -/
theorem exists_face_of {m n : ℕ} (e : K.cell n) (φ : Subcube m n) :
    ∃ (e' : K.cell m) (ψ : Subcube m n), Set.range ψ.free = Set.range φ.free ∧
      (∀ j, j ∉ Set.range φ.free → ψ.value j = φ.value j) ∧ K.IsFace e ψ e' := by
  obtain ⟨k, ψ, e', w, hw, hq, hψ⟩ := K.exists_rep e (φ.apply (midpoint m))
  obtain rfl := dim_eq_of_apply_eq ψ φ hw (isInterior_midpoint m) hq
  have hr : Set.range ψ.free = Set.range φ.free := Set.ext fun j => by
    rw [ψ.mem_range_free_iff hw, φ.mem_range_free_iff (isInterior_midpoint _), hq]
  refine ⟨e', ψ, hr, fun j hj => StandardCube.endPoint_injective ?_, hψ⟩
  rw [← φ.apply_fixed (midpoint _) hj, ← hq, ψ.apply_fixed _ (hr ▸ hj)]

/-- Every side at every corner of a cube is the edge of an end. -/
theorem exists_isEdgeAt {n : ℕ} (e : K.cell n) (c : Fin n → Bool) (i : Fin n) :
    ∃ a, K.IsEdgeAt e c i a := by
  obtain ⟨e', ψ, hr, hv, hψ⟩ := K.exists_face_of e
    (m := 1) ⟨⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩, fun _ => false, c⟩
  obtain ⟨k, hk⟩ : i ∈ Set.range ψ.free := hr ▸ ⟨0, rfl⟩
  obtain rfl : k = 0 := Subsingleton.elim _ _
  refine ⟨(e', xor (ψ.flip 0) (c i)), fun t => ?_⟩
  change _ = K.map e' fun _ => turn (xor (ψ.flip 0) (c i)) t
  rw [← hψ]
  congr 1
  funext j
  rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self]
    conv_rhs => rw [← hk]
    rw [ψ.apply_free, hk, ← turn_xor]
    simp [turn]
  · rw [Function.update_of_ne hj, ψ.apply_fixed]
    · rw [hv]
      · rfl
      · rintro ⟨l, rfl⟩
        exact hj rfl
    · rintro ⟨l, rfl⟩
      exact hj (by rw [Subsingleton.elim l 0, hk])

/-- The end of the side of the cube `e` at the corner `c` in direction `i`. -/
def side {n : ℕ} (e : K.cell n) (c : Fin n → Bool) (i : Fin n) : K.End :=
  (K.exists_isEdgeAt e c i).choose

/-- The defining property of `side`. -/
theorem isEdgeAt_side {n : ℕ} (e : K.cell n) (c : Fin n → Bool) (i : Fin n) :
    K.IsEdgeAt e c i (K.side e c i) :=
  (K.exists_isEdgeAt e c i).choose_spec

variable {K}

/-- The end at a side is `side`. -/
theorem IsEdgeAt.eq_side {n : ℕ} {e : K.cell n} {c : Fin n → Bool} {i : Fin n} {a : K.End}
    (h : K.IsEdgeAt e c i a) : a = K.side e c i :=
  h.unique K (K.isEdgeAt_side e c i)

variable (K)

/-- The ends at a corner are the sides there. -/
theorem endsAt_eq_range {n : ℕ} (e : K.cell n) (c : Fin n → Bool) :
    K.endsAt e c = Set.range (K.side e c) :=
  Set.ext fun _ => ⟨fun ⟨i, hi⟩ => ⟨i, hi.eq_side.symm⟩,
    fun ⟨i, hi⟩ => ⟨i, hi ▸ K.isEdgeAt_side e c i⟩⟩

/-- A side starts at its corner. -/
theorem origin_side {n : ℕ} (e : K.cell n) (c : Fin n → Bool) (i : Fin n) :
    (K.side e c i).origin = K.map e (corner c) := by
  have h := K.isEdgeAt_side e c i 0
  have h1 : (fun _ : Fin 1 => endPoint (K.side e c i).2) =
      fun _ => if (K.side e c i).2 then unitInterval.symm 0 else 0 := by
    cases (K.side e c i).2 <;> simp [endPoint]
  rw [End.origin, h1, ← h]
  congr 1
  rw [Function.update_eq_self_iff]
  cases hc : c i <;> simp [corner, endPoint, hc]

/-- The side seen from its other corner is the reversed end. -/
theorem side_update {n : ℕ} (e : K.cell n) (c : Fin n → Bool) (i : Fin n) :
    K.side e (Function.update c i (!c i)) i = (K.side e c i).reverse := by
  refine (IsEdgeAt.eq_side (fun t => ?_)).symm
  have h := K.isEdgeAt_side e c i (unitInterval.symm t)
  have hu : Function.update (corner (Function.update c i (!c i))) i
      (if (Function.update c i (!c i)) i then unitInterval.symm t else t) =
      Function.update (corner c) i
        (if c i then unitInterval.symm (unitInterval.symm t) else unitInterval.symm t) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · cases c j <;> simp
    · simp [corner, Function.update_of_ne hj]
  rw [hu, h]
  cases hb : (K.side e c i).2 <;> simp [End.reverse, hb]

/-- The other end of a side is at the neighbouring corner. -/
theorem origin_reverse_side {n : ℕ} (e : K.cell n) (c : Fin n → Bool) (i : Fin n) :
    (K.side e c i).reverse.origin = K.map e (corner (Function.update c i (!c i))) := by
  rw [← side_update, origin_side]

variable {K}

/-- The sides of a face are sides of the cube. -/
theorem IsFace.side_eq {m n : ℕ} {e : K.cell n} {φ : Subcube m n} {e' : K.cell m}
    (h : K.IsFace e φ e') (c : Fin m → Bool) (i : Fin m) :
    K.side e (φ.applyCorner c) (φ.free i) = K.side e' c i := by
  refine (IsEdgeAt.eq_side fun t => ?_).symm
  refine Eq.trans ?_ (K.isEdgeAt_side e' c i t)
  rw [← h, Subcube.apply_update, Subcube.apply_corner]
  congr 2
  simp only [Subcube.applyCorner_free]
  cases φ.flip i <;> cases c i <;> simp [turn]

end CubeComplex
