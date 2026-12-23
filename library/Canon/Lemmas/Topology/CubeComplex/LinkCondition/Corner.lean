/-
The cubes of a cube complex seen from their corners.
-/
import Canon.Lemmas.Topology.CubeComplex.Subcube

/-!
# Cubes seen from a corner

The characteristic map of a cube is read in the coordinates that vanish at one of its corners. A
point of the half-open cube at a corner lies in an open face at that corner, and every other cube
through the point has this face at a corner glued to the same vertex. So what lies near a vertex
is put together from the cubes at their corners there.

## Main definitions

* `CubeComplex.fromCorner`: the characteristic map in the coordinates of a corner.
* `CubeComplex.IsCornerFace`: the face of a cube at a corner in some of the directions.

## Main results

* `CubeComplex.exists_cornerFace_of_eq`: the lift of a corner from one cube to another.
-/

noncomputable section

universe u

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X) {l m n : ℕ}

/-- The characteristic map of a cube in the coordinates that vanish at the corner `c`. -/
def fromCorner (e : K.cell n) (c : Fin n → Bool) (x : Cube n) : X :=
  K.map e fun i => turn (c i) (x i)

/-- The face of the cube `e` at the corner `c` in the directions `ι` is the cube `e₀` at its
corner `c₀`. -/
def IsCornerFace (e : K.cell n) (c : Fin n → Bool) (ι : Fin m ↪ Fin n) (e₀ : K.cell m)
    (c₀ : Fin m → Bool) : Prop :=
  ∀ y, K.fromCorner e c (Function.extend ι y 0) = K.fromCorner e₀ c₀ y

/-- The corner itself. -/
theorem fromCorner_zero (e : K.cell n) (c : Fin n → Bool) :
    K.fromCorner e c 0 = K.map e (corner c) := by
  rw [fromCorner]
  congr 1
  funext i
  simpa [corner, endPoint] using turn_endPoint (c i) false

variable {K}

/-- A subcube with a corner is a face at that corner. -/
theorem IsFace.isCornerFace {e : K.cell n} {φ : Subcube m n} {e₀ : K.cell m}
    (h : K.IsFace e φ e₀) (c₀ : Fin m → Bool) :
    K.IsCornerFace e (φ.applyCorner c₀) φ.free e₀ c₀ := fun y => by
  rw [fromCorner, fromCorner, ← h]
  congr 1
  funext j
  by_cases hj : j ∈ Set.range φ.free
  · obtain ⟨i, rfl⟩ := hj
    rw [φ.free.injective.extend_apply, φ.applyCorner_free, φ.apply_free, turn_xor]
  · rw [Function.extend_apply' _ _ _ hj, φ.applyCorner_fixed _ hj, φ.apply_fixed _ hj]
    simpa [endPoint] using turn_endPoint (φ.value j) false

/-- The extension of the corner itself is the corner. -/
theorem extend_zero (ι : Fin m ↪ Fin n) : Function.extend ι (0 : Cube m) (0 : Cube n) = 0 :=
  funext fun j => by
    by_cases hj : ∃ i, ι i = j
    · obtain ⟨i, rfl⟩ := hj
      exact ι.injective.extend_apply _ _ i
    · exact Function.extend_apply' _ _ _ hj

/-- Faces at a corner have the same vertex. -/
theorem IsCornerFace.fromCorner_zero {e : K.cell n} {c : Fin n → Bool} {ι : Fin m ↪ Fin n}
    {e₀ : K.cell m} {c₀ : Fin m → Bool} (h : K.IsCornerFace e c ι e₀ c₀) :
    K.fromCorner e c 0 = K.fromCorner e₀ c₀ 0 := by
  rw [← h, extend_zero]

/-- The side in a direction, in the coordinates of the corner. -/
theorem isEdgeAt_iff {e : K.cell n} {c : Fin n → Bool} {i : Fin n} {a : K.End} :
    K.IsEdgeAt e c i a ↔ ∀ t, K.fromCorner e c (Function.update 0 i t) =
      K.map a.1 fun _ => turn a.2 t := by
  refine forall_congr' fun t => ?_
  have : (Function.update (corner c) i (if c i then unitInterval.symm t else t) : Cube n) =
      fun j => turn (c j) (Function.update (0 : Cube n) i t j) := funext fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simp [turn]
    · simpa [Function.update_of_ne hj, corner, endPoint] using (turn_endPoint (c j) false).symm
  rw [this]
  rfl

/-- The sides of a face at a corner are sides of the cube. -/
theorem IsCornerFace.side_eq {e : K.cell n} {c : Fin n → Bool} {ι : Fin m ↪ Fin n}
    {e₀ : K.cell m} {c₀ : Fin m → Bool} (h : K.IsCornerFace e c ι e₀ c₀) (i : Fin m) :
    K.side e c (ι i) = K.side e₀ c₀ i := by
  refine (IsEdgeAt.eq_side <| isEdgeAt_iff.2 fun t => ?_).symm
  rw [← isEdgeAt_iff.1 (K.isEdgeAt_side e₀ c₀ i) t, ← h]
  congr 1
  funext j
  by_cases hj : j ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hj
    rw [ι.injective.extend_apply]
    rcases eq_or_ne k i with rfl | hk
    · simp
    · rw [Function.update_of_ne hk, Function.update_of_ne (ι.injective.ne hk)]
      rfl
  · rw [Function.extend_apply' _ _ _ hj, Function.update_of_ne fun h => hj ⟨i, h.symm⟩]

/-- The ends at a face are those in its directions. -/
theorem IsCornerFace.endsAt_eq {e : K.cell n} {c : Fin n → Bool} {ι : Fin m ↪ Fin n}
    {e₀ : K.cell m} {c₀ : Fin m → Bool} (h : K.IsCornerFace e c ι e₀ c₀) :
    K.endsAt e₀ c₀ = K.side e c '' Set.range ι := by
  rw [endsAt_eq_range, ← Set.range_comp]
  exact congrArg Set.range (funext fun i => (h.side_eq i).symm)

/-- A cube has a face at each corner in any set of directions. -/
theorem exists_isCornerFace (e : K.cell n) (c : Fin n → Bool) {s : Finset (Fin n)}
    (hs : s.card = m) : ∃ (ι : Fin m ↪ Fin n) (e₀ : K.cell m) (c₀ : Fin m → Bool),
      Set.range ι = s ∧ K.IsCornerFace e c ι e₀ c₀ := by
  subst hs
  obtain ⟨e₀, ψ, hr, hv, hψ⟩ := K.exists_face_of e
    ⟨(s.orderEmbOfFin rfl).toEmbedding, fun _ => false, c⟩
  have hc : ψ.applyCorner (fun i => xor (ψ.flip i) (c (ψ.free i))) = c := funext fun j => by
    by_cases hj : j ∈ Set.range ψ.free
    · obtain ⟨i, rfl⟩ := hj
      simp
    · rw [ψ.applyCorner_fixed _ hj, hv j (hr ▸ hj)]
  exact ⟨ψ.free, e₀, _, hr.trans (s.range_orderEmbOfFin rfl), hc ▸ hψ.isCornerFace _⟩

/-- Points of one open face at a corner are different in the complex. -/
theorem eq_of_fromCorner_eq {e : K.cell n} {c : Fin n → Bool} {x y : Cube n}
    (hx : ∀ i, (x i : ℝ) < 1) (hy : ∀ i, (y i : ℝ) < 1) (hs : ∀ i, x i = 0 ↔ y i = 0)
    (h : K.fromCorner e c x = K.fromCorner e c y) : x = y := by
  obtain ⟨m, φ, e₀, w, hw, hq, hφ⟩ := K.exists_rep e fun i => turn (c i) (x i)
  set z : Cube n := fun i => turn (c i) (y i) with hz
  have hxw : ∀ j, turn (c j) (φ.apply w j) = x j := fun j => by rw [hq, turn_turn]
  have hfix : ∀ j, j ∉ Set.range φ.free → z j = endPoint (φ.value j) := fun j hj => by
    have h1 : x j = endPoint (xor (c j) (φ.value j)) := by
      rw [← turn_endPoint, ← φ.apply_fixed w hj, hxw]
    have h2 : x j = 0 := by
      have := hx j
      rw [h1] at this ⊢
      generalize (xor (c j) (φ.value j)) = b at this ⊢
      cases b <;> simp [endPoint] at this ⊢
    rw [hz, ← φ.apply_fixed w hj, hq]
    simp only [h2, (hs j).1 h2]
  have hint : IsInterior (φ.pull z) := fun i => turn_mem_Ioo _ <| turn_mem_Ioo _
    ⟨lt_of_le_of_ne (y _).2.1 fun h0 => ?_, hy _⟩
  · have := K.eq_of_interior_eq hw hint (by rw [← hφ, ← hφ, φ.apply_pull hfix, hq]; exact h)
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at this
    rw [this, φ.apply_pull hfix] at hxw
    exact funext fun j => by rw [← hxw, hz, turn_turn]
  · have h1 := (hs (φ.free i)).2 (Subtype.ext h0.symm)
    have h2 := (turn_mem_Ioo (c (φ.free i)) (turn_mem_Ioo (φ.flip i) (hw i))).1
    rw [← φ.apply_free, hxw, h1] at h2
    exact lt_irrefl _ h2

/-- When a point of a subcube lies in the half-open cube at a corner, this is a corner of
the subcube. -/
theorem Subcube.exists_applyCorner_eq {φ : Subcube m n} {w : Cube m}
    {c : Fin n → Bool} {x : Cube n} (hx : ∀ i, (x i : ℝ) < 1)
    (h : φ.apply w = fun i => turn (c i) (x i)) :
    ∃ c₀, φ.applyCorner c₀ = c ∧
      x = Function.extend φ.free (fun i => turn (c₀ i) (w i)) 0 := by
  have hfix : ∀ j, j ∉ Set.range φ.free → φ.value j = c j ∧ x j = 0 := fun j hj => by
    have h1 : x j = endPoint (xor (c j) (φ.value j)) := by
      rw [← turn_endPoint, ← φ.apply_fixed w hj, h, turn_turn]
    have h2 := hx j
    rw [h1] at h2 ⊢
    cases h3 : φ.value j <;> cases h4 : c j <;> simp [h3, h4, endPoint] at h2 ⊢
  refine ⟨fun i => xor (φ.flip i) (c (φ.free i)), funext fun j => ?_, funext fun j => ?_⟩
  · by_cases hj : j ∈ Set.range φ.free
    · obtain ⟨i, rfl⟩ := hj
      simp
    · rw [φ.applyCorner_fixed _ hj, (hfix j hj).1]
  · by_cases hj : j ∈ Set.range φ.free
    · obtain ⟨i, rfl⟩ := hj
      have h1 := congrFun h (φ.free i)
      rw [φ.apply_free] at h1
      rw [φ.free.injective.extend_apply, ← turn_turn (c (φ.free i)) (x (φ.free i)), ← h1,
        ← turn_xor, Bool.xor_comm]
    · rw [Function.extend_apply' _ _ _ hj, (hfix j hj).2]
      rfl

/-- A point of the half-open cube at a corner and a point of another cube that are glued together
lie in a common open face, at a corner of both cubes. -/
theorem exists_cornerFace_of_eq {e : K.cell n} {c : Fin n → Bool} {x : Cube n} {e' : K.cell l}
    {p : Cube l} (hx : ∀ i, (x i : ℝ) < 1) (h : K.fromCorner e c x = K.map e' p) :
    ∃ (m : ℕ) (e₀ : K.cell m) (c₀ : Fin m → Bool) (w : Cube m) (ι : Fin m ↪ Fin n)
      (c' : Fin l → Bool) (ι' : Fin m ↪ Fin l), IsInterior w ∧
      K.IsCornerFace e c ι e₀ c₀ ∧ K.IsCornerFace e' c' ι' e₀ c₀ ∧
      x = Function.extend ι w 0 ∧ p = fun j => turn (c' j) (Function.extend ι' w 0 j) := by
  obtain ⟨m, φ, e₀, w, hw, hq, hφ⟩ := K.exists_rep e fun i => turn (c i) (x i)
  obtain ⟨m', ψ, e₁, w', hw', rfl, hψ⟩ := K.exists_rep e' p
  have he := K.eq_of_interior_eq hw hw' (by rw [← hφ, hq, ← hψ]; exact h)
  simp only [Sigma.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  simp only [heq_eq_eq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨c₀, rfl, hx'⟩ := Subcube.exists_applyCorner_eq hx hq
  refine ⟨m, e₀, c₀, fun i => turn (c₀ i) (w i), φ.free, ψ.applyCorner c₀, ψ.free,
    fun i => turn_mem_Ioo _ (hw i), hφ.isCornerFace c₀, hψ.isCornerFace c₀, hx',
    funext fun j => ?_⟩
  by_cases hj : j ∈ Set.range ψ.free
  · obtain ⟨i, rfl⟩ := hj
    rw [ψ.free.injective.extend_apply, ψ.apply_free, ψ.applyCorner_free, turn_xor, turn_turn]
  · rw [Function.extend_apply' _ _ _ hj, ψ.apply_fixed _ hj, ψ.applyCorner_fixed _ hj]
    simpa [endPoint] using (turn_endPoint (ψ.value j) false).symm

end CubeComplex
