/-
CAT(0) cube complexes with their length metrics.
-/
import Canon.Lemmas.RefinedNotions.CubeMetric.LengthSpace
import Canon.Lemmas.RefinedNotions.CubeMetric.Median
import Canon.Lemmas.Topology.CubeComplex.CATZero.Halfspaces

/-!
# CAT(0) cube complexes with their length metrics

Every point of a CAT(0) cube complex has a coordinate for each hyperplane: the coordinate of its
cube in the direction that crosses the hyperplane, or else the side on which the cube lies.  So the
complex is the cube complex of the median graph of its vertices, and its length metric is CAT(0).

## Main results

* `RefinedNotions.CubeMetric.isCATZero_lengthSpace`
-/

open Set Function Metric CubeComplex HalfspaceSystem

universe u

namespace RefinedNotions.CubeMetric

/-- A property of the corners of a cube that holds at the first corner and spreads along the sides
holds at every corner. -/
theorem corner_induction {n : ℕ} {motive : (Fin n → Bool) → Prop} (h₀ : motive fun _ => false)
    (h : ∀ c i, c i = false → motive c → motive (update c i true)) (c : Fin n → Bool) :
    motive c := by
  suffices key : ∀ s : Finset (Fin n), motive fun i => decide (i ∈ s) by
    simpa using key (Finset.univ.filter fun i => c i = true)
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h₀
  | insert a s ha ih =>
    convert h _ a (by simpa using ha) ih using 1
    funext i
    rcases eq_or_ne i a with rfl | hi <;> simp [*]

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X} {n : ℕ} (e : K.cell n)

/-- The vertex at a corner of a cube. -/
noncomputable def cornerVertex (c : Fin n → Bool) : K.cell 0 :=
  (K.exists_vertexPoint_eq e c).choose

theorem vertexPoint_cornerVertex (c : Fin n → Bool) :
    K.vertexPoint (cornerVertex e c) = K.map e (corner c) :=
  (K.exists_vertexPoint_eq e c).choose_spec

theorem originVertex_side (c : Fin n → Bool) (i : Fin n) :
    K.originVertex (K.side e c i) = cornerVertex e c :=
  K.vertexPoint_injective <| by
    rw [vertexPoint_originVertex, vertexPoint_cornerVertex, origin_side]

/-- The hyperplane dual to the sides of a cube in one direction. -/
noncomputable def wall (i : Fin n) : K.Hyperplane :=
  hyperplaneOf (K.side e (fun _ => false) i)

theorem hyperplaneOf_side (c : Fin n → Bool) (i : Fin n) :
    hyperplaneOf (K.side e c i) = wall e i := by
  induction c using corner_induction with
  | h₀ => rfl
  | h c j hj ih =>
    rw [← ih]
    rw [← Bool.not_false, ← hj]
    rcases eq_or_ne i j with rfl | hij
    · rw [side_update]
      exact (hyperplaneOf_eq_iff.2 (sameHyperplane_reverse _)).symm
    · obtain ⟨e', c', k, l, hkl, h1, -, h2⟩ := K.exists_square e c hij
      rw [h1, h2]
      exact (hyperplaneOf_eq_iff.2 (Or.inl (.rel _ _
        ⟨e', c', k, l, hkl, K.isEdgeAt_side _ _ _, K.isEdgeAt_side _ _ _⟩))).symm

variable (hK : K.IsCATZero)

include hK in
theorem wall_injective : Injective (wall e) := fun i j h =>
  Labelling.side_injective hK.2 e _ (hK.eq_of_hyperplaneOf_eq (by rw [origin_side, origin_side]) h)

theorem step_cornerVertex (c : Fin n → Bool) (i : Fin n) :
    hK.halfspaceSystem.Step (cornerVertex e c) (wall e i) (cornerVertex e (update c i (!c i))) :=
  hK.step_iff.2 ⟨K.side e c i, originVertex_side e c i,
    by rw [← side_update, originVertex_side], hyperplaneOf_side e c i⟩

theorem side_wall (c : Fin n → Bool) (i : Fin n) :
    hK.halfspaceSystem.side (wall e i) (cornerVertex e c) =
      xor (hK.halfspaceSystem.side (wall e i) (cornerVertex e fun _ => false)) (c i) := by
  induction c using corner_induction with
  | h₀ => simp
  | h c j hj ih =>
    have h := step_cornerVertex e hK c j
    rw [hj, Bool.not_false] at h
    rcases eq_or_ne i j with rfl | hij
    · rw [Bool.eq_not_of_ne h.side_ne.symm, ih, hj]
      simp
    · rw [← h.side_eq ((wall_injective e hK).ne hij), ih, update_of_ne hij]

theorem side_of_notMem {P : K.Hyperplane} (hP : P ∉ range (wall e)) (c : Fin n → Bool) :
    hK.halfspaceSystem.side P (cornerVertex e c) =
      hK.halfspaceSystem.side P (cornerVertex e fun _ => false) := by
  induction c using corner_induction with
  | h₀ => rfl
  | h c j hj ih =>
    have h := step_cornerVertex e hK c j
    rw [hj, Bool.not_false] at h
    rw [← h.side_eq fun e' => hP ⟨j, e'.symm⟩, ih]

/-- The coordinates of a point of a cube. -/
noncomputable def coord (z : Cube n) : K.Hyperplane → ℝ :=
  extend (wall e)
    (fun i => (turn (hK.halfspaceSystem.side (wall e i) (cornerVertex e fun _ => false)) (z i) : ℝ))
    fun P => (endPoint (hK.halfspaceSystem.side P (cornerVertex e fun _ => false)) : ℝ)

theorem coord_wall (z : Cube n) (i : Fin n) : coord e hK z (wall e i) =
    turn (hK.halfspaceSystem.side (wall e i) (cornerVertex e fun _ => false)) (z i) :=
  (wall_injective e hK).extend_apply _ _ i

theorem coord_of_notMem (z : Cube n) {P : K.Hyperplane} (hP : P ∉ range (wall e)) :
    coord e hK z P =
      endPoint (hK.halfspaceSystem.side P (cornerVertex e fun _ => false)) :=
  extend_apply' _ _ _ hP

theorem coord_face {m : ℕ} {e' : K.cell m} {φ : Subcube m n} (h : K.IsFace e φ e') (w : Cube m) :
    coord e hK (φ.apply w) = coord e' hK w := by
  have hwall : ∀ i, wall e' i = wall e (φ.free i) := fun i => by
    rw [wall, ← h.side_eq, hyperplaneOf_side]
  have hv : cornerVertex e' (fun _ => false) = cornerVertex e (φ.applyCorner fun _ => false) :=
    K.vertexPoint_injective <| by
      rw [vertexPoint_cornerVertex, vertexPoint_cornerVertex, ← h, Subcube.apply_corner]
  funext P
  by_cases hP : P ∈ range (wall e)
  · obtain ⟨j, rfl⟩ := hP
    rw [coord_wall]
    by_cases hj : j ∈ range φ.free
    · obtain ⟨i, rfl⟩ := hj
      rw [← hwall, coord_wall, hv, hwall, side_wall e hK (φ.applyCorner _), φ.apply_free,
        φ.applyCorner_free, Bool.xor_false, turn_xor]
    · rw [coord_of_notMem e' hK w, hv, side_wall e hK (φ.applyCorner _), φ.apply_fixed _ hj,
        φ.applyCorner_fixed _ hj, turn_endPoint]
      rintro ⟨i, hi⟩
      exact hj ⟨i, wall_injective e hK (by rw [← hwall, hi])⟩
  · rw [coord_of_notMem e hK _ hP, coord_of_notMem e' hK, hv,
      side_of_notMem e hK hP (φ.applyCorner _)]
    rintro ⟨i, rfl⟩
    exact hP ⟨_, (hwall i).symm⟩

theorem isPoint_coord (z : Cube n) : IsPoint hK.halfspaceSystem univ (coord e hK z) := by
  refine ⟨fun P => ?_, (finite_range (wall e)).subset fun P hP => ?_, fun c => ?_⟩
  · by_cases hP : P ∈ range (wall e)
    · obtain ⟨i, rfl⟩ := hP
      rw [coord_wall]
      exact Subtype.prop _
    · rw [coord_of_notMem e hK z hP]
      exact Subtype.prop _
  · by_contra h
    rw [mem_ofPred_eq, coord_of_notMem e hK z h, endPoint] at hP
    split_ifs at hP <;> simp at hP
  · refine ⟨cornerVertex e fun i => if (z i : ℝ) = 0 then false else if (z i : ℝ) = 1 then true else
      xor (hK.halfspaceSystem.side (wall e i) (cornerVertex e fun _ => false)) (c (wall e i)),
      mem_univ _, fun P => ?_⟩
    by_cases hP : P ∈ range (wall e)
    · obtain ⟨i, rfl⟩ := hP
      rw [side_wall, coord_wall, coe_turn]
      cases hK.halfspaceSystem.side (wall e i) (cornerVertex e fun _ => false)
      · simp
      · by_cases h0 : (z i : ℝ) = 0
        · simp [h0]
        by_cases h1 : (z i : ℝ) = 1
        · simp [h1]
        · simp [h0, h1, sub_eq_zero, Ne.symm h1]
    · rw [side_of_notMem e hK hP, coord_of_notMem e hK z hP]
      cases hK.halfspaceSystem.side P (cornerVertex e fun _ => false) <;> simp [endPoint]

theorem coord_mem_Ioo_iff {z : Cube n} (hz : IsInterior z) {P : K.Hyperplane} :
    coord e hK z P ∈ Ioo (0 : ℝ) 1 ↔ P ∈ range (wall e) := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hP
    rw [coord_of_notMem e hK z hP, endPoint] at h
    split_ifs at h <;> simp at h
  · rintro ⟨i, rfl⟩
    rw [coord_wall]
    exact turn_mem_Ioo _ (hz i)

theorem map_eq_of_coord_eq {n' : ℕ} {e' : K.cell n'} {z : Cube n} {z' : Cube n'}
    (hz : IsInterior z) (hz' : IsInterior z') (h : coord e hK z = coord e' hK z') :
    K.map e z = K.map e' z' := by
  have hr : range (wall e) = range (wall e') := Set.ext fun P => by
    rw [← coord_mem_Ioo_iff e hK hz, h, coord_mem_Ioo_iff e' hK hz']
  obtain rfl : n = n' := by
    have := congrArg Set.ncard hr
    rwa [Set.ncard_range_of_injective (wall_injective e hK),
      Set.ncard_range_of_injective (wall_injective e' hK), Nat.card_fin, Nat.card_fin] at this
  -- the corners on the sides named by `false`
  obtain ⟨d, hd⟩ : ∃ d : Fin n → Bool, ∀ i,
      hK.halfspaceSystem.side (wall e i) (cornerVertex e d) = false :=
    ⟨fun i => hK.halfspaceSystem.side (wall e i) (cornerVertex e fun _ => false), fun i => by
      rw [side_wall, Bool.xor_self]⟩
  obtain ⟨d', hd'⟩ : ∃ d : Fin n → Bool, ∀ i,
      hK.halfspaceSystem.side (wall e' i) (cornerVertex e' d) = false :=
    ⟨fun i => hK.halfspaceSystem.side (wall e' i) (cornerVertex e' fun _ => false), fun i => by
      rw [side_wall, Bool.xor_self]⟩
  have hv : cornerVertex e d = cornerVertex e' d' := hK.halfspaceSystem.ext_side _ _ fun P => by
    by_cases hP : P ∈ range (wall e)
    · obtain ⟨j, hj⟩ := hr.subset hP
      obtain ⟨i, rfl⟩ := hP
      rw [hd, ← hj, hd']
    · have := congrFun h P
      rw [coord_of_notMem e hK z hP, coord_of_notMem e' hK z' (hr ▸ hP)] at this
      rw [side_of_notMem e hK hP, side_of_notMem e' hK (hr ▸ hP)]
      exact StandardCube.endPoint_injective (Subtype.ext this)
  have hends : K.endsAt e d = K.endsAt e' d' := by
    have key : ∀ {e e' : K.cell n} {d d' : Fin n → Bool}, range (wall e) = range (wall e') →
        cornerVertex e d = cornerVertex e' d' → K.endsAt e d ⊆ K.endsAt e' d' :=
      fun {e e' d d'} hr hv => by
        rw [endsAt_eq_range, endsAt_eq_range]
        rintro _ ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := hr.subset ⟨i, rfl⟩
        refine ⟨j, hK.eq_of_hyperplaneOf_eq ?_ ?_⟩
        · rw [← K.originVertex_eq_iff, originVertex_side, originVertex_side, hv]
        · rw [hyperplaneOf_side, hyperplaneOf_side, hj]
    exact (key hr hv).antisymm (key hr.symm hv.symm)
  cases n with
  | zero =>
    have := congrArg K.vertexPoint hv
    rwa [vertexPoint_cornerVertex, vertexPoint_cornerVertex, Subsingleton.elim (corner d) z,
      Subsingleton.elim (corner d') z'] at this
  | succ k =>
    obtain ⟨rfl, rfl⟩ := hK.2.2.1 k e e' d d' hends
    congr 1
    funext i
    have := congrFun h (wall e i)
    rw [coord_wall, coord_wall] at this
    exact Involutive.injective (turn_turn _) (Subtype.ext this)

theorem exists_coord_eq {ξ : K.Hyperplane → ℝ} (h : IsPoint hK.halfspaceSystem univ ξ) :
    ∃ (n : ℕ) (e : K.cell n) (z : Cube n), IsInterior z ∧ coord e hK z = ξ := by
  classical
  have hout : ∀ {p}, ¬ξ p ∈ Ioo (0 : ℝ) 1 → ξ p = 0 ∨ ξ p = 1 := fun {p} hp => by
    rcases eq_or_lt_of_le (h.mem_Icc p).1 with h0 | h0
    · exact Or.inl h0.symm
    · exact Or.inr (le_antisymm (h.mem_Icc p).2 (not_lt.1 fun h1 => hp ⟨h0, h1⟩))
  obtain ⟨v, -, hv⟩ := h.exists_corner fun _ => false
  have hend : ∀ p, ξ p ∈ Ioo (0 : ℝ) 1 → ∃ a : K.End, K.originVertex a = v ∧ hyperplaneOf a = p :=
    fun p hp => by
      obtain ⟨w, -, hw⟩ := h.exists_corner fun q => decide (q = p)
      have hs : hK.halfspaceSystem.Step v p w := fun q => by
        rw [hv, hw]
        by_cases h0 : ξ q = 0
        · simpa [h0] using fun e : q = p => hp.1.ne' (e ▸ h0)
        by_cases h1 : ξ q = 1
        · simpa [h1] using fun e : q = p => hp.2.ne (e ▸ h1)
        · simp [h0, h1]
      obtain ⟨a, ha, -, hap⟩ := hK.step_iff.1 hs
      exact ⟨a, ha, hap⟩
  rcases {p | ξ p ∈ Ioo (0 : ℝ) 1}.eq_empty_or_nonempty with hF | ⟨p₀, hp₀⟩
  · refine ⟨0, v, fun i => i.elim0, fun i => i.elim0, funext fun P => ?_⟩
    have e : cornerVertex v (fun _ => false) = v := K.vertexPoint_injective <| by
      rw [vertexPoint_cornerVertex]
      exact congrArg (K.map v) (Subsingleton.elim _ _)
    rw [coord_of_notMem _ _ _ fun ⟨i, _⟩ => i.elim0, e, hv]
    rcases hout (p := P) fun h => hF.subset h with h0 | h0 <;> simp [h0, endPoint]
  have : Nonempty K.End := ⟨(hend p₀ hp₀).choose⟩
  choose! a ha hap using hend
  obtain ⟨n, e, c, hc⟩ := hK.exists_cube_of_crosses (s := h.finite.toFinset.image a)
    ⟨a p₀, by simpa using ⟨p₀, hp₀, rfl⟩⟩ (by
      simp only [Finset.mem_image, Finite.mem_toFinset]
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      rw [← K.originVertex_eq_iff, ha p hp, ha q hq]) (by
      simp only [Finset.mem_image, Finite.mem_toFinset]
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq b b'
      rw [hap p hp, hap q hq]
      obtain ⟨u, -, hu⟩ := h.exists_corner fun r => if r = p then b else b'
      have hqp : q ≠ p := fun e => hpq (by rw [e])
      exact ⟨u, by simp [hu, hp.1.ne', hp.2.ne], by simp [hu, hq.1.ne', hq.2.ne, hqp]⟩)
  rw [endsAt_eq_range, Finset.coe_image, Finite.coe_toFinset] at hc
  have hwall : ∀ i, ξ (wall e i) ∈ Ioo (0 : ℝ) 1 := fun i => by
    obtain ⟨p, hp, hpi⟩ := hc.subset ⟨i, rfl⟩
    rwa [← hyperplaneOf_side e c, ← hpi, hap p hp]
  have hwall' : ∀ p, ξ p ∈ Ioo (0 : ℝ) 1 → p ∈ range (wall e) := fun p hp => by
    obtain ⟨i, hi⟩ := hc.symm.subset ⟨p, hp, rfl⟩
    exact ⟨i, by rw [← hyperplaneOf_side e c, hi, hap p hp]⟩
  have hcv : cornerVertex e c = v := by
    obtain ⟨i, hi⟩ := hc.symm.subset ⟨p₀, hp₀, rfl⟩
    rw [← originVertex_side e c i, hi, ha p₀ hp₀]
  refine ⟨n, e, fun i => turn (hK.halfspaceSystem.side (wall e i) (cornerVertex e fun _ => false))
    ⟨ξ (wall e i), h.mem_Icc _⟩, fun i => turn_mem_Ioo _ (hwall i), funext fun P => ?_⟩
  by_cases hP : P ∈ range (wall e)
  · obtain ⟨i, rfl⟩ := hP
    rw [coord_wall, turn_turn]
  · rw [coord_of_notMem e hK _ hP, ← side_of_notMem e hK hP c, hcv, hv]
    rcases hout (mt (hwall' P) hP) with h0 | h0 <;> simp [h0, endPoint]

theorem sqDist_coord (z w : Cube n) :
    sqDist (coord e hK z) (coord e hK w) = cubeDist z w ^ 2 := by
  rw [sqDist, finsum_eq_sum_of_support_subset (s := Finset.univ.map ⟨wall e, wall_injective e hK⟩)
    _ fun P hP => ?_, Finset.sum_map, sq_cubeDist]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sq_abs, Embedding.coeFn_mk, coord_wall, coord_wall, abs_turn_sub, sq_abs]
  · by_contra h
    have hP' : P ∉ range (wall e) := fun ⟨i, hi⟩ => h (by simp [← hi])
    exact hP (by simp [coord_of_notMem e hK _ hP'])

theorem abs_coord_sub_le (z w : Cube n) (P : K.Hyperplane) :
    |coord e hK z P - coord e hK w P| ≤ cubeDist z w := by
  by_cases hP : P ∈ range (wall e)
  · obtain ⟨i, rfl⟩ := hP
    rw [coord_wall, coord_wall, abs_turn_sub]
    exact abs_sub_le_cubeDist z w i
  · rw [coord_of_notMem e hK _ hP, coord_of_notMem e hK _ hP, sub_self, abs_zero]
    exact cubeDist_nonneg z w

theorem coord_cubeMid (z w : Cube n) :
    coord e hK (cubeMid z w) = midpoint ℝ (coord e hK z) (coord e hK w) := funext fun P => by
  by_cases hP : P ∈ range (wall e)
  · obtain ⟨i, rfl⟩ := hP
    rw [midpoint_apply, coord_wall, coord_wall, coord_wall, coe_turn, coe_turn, coe_turn, cubeMid]
    split_ifs <;> ring
  · rw [midpoint_apply, coord_of_notMem e hK _ hP, coord_of_notMem e hK _ hP,
      coord_of_notMem e hK _ hP]
    ring

theorem exists_coord_of_midpoint {u : Cube n} {ξ η : K.Hyperplane → ℝ}
    (h : coord e hK u = midpoint ℝ ξ η) (hξ : ∀ P, ξ P ∈ Icc (0 : ℝ) 1)
    (hη : ∀ P, η P ∈ Icc (0 : ℝ) 1) : ∃ z, coord e hK z = ξ := by
  refine ⟨fun i => turn (hK.halfspaceSystem.side (wall e i) (cornerVertex e fun _ => false))
    ⟨ξ (wall e i), hξ _⟩, funext fun P => ?_⟩
  by_cases hP : P ∈ range (wall e)
  · obtain ⟨i, rfl⟩ := hP
    rw [coord_wall, turn_turn]
  · have := congrFun h P
    rw [coord_of_notMem e hK _ hP, midpoint_apply] at this
    rw [coord_of_notMem e hK _ hP]
    have h1 := hξ P
    have h2 := hη P
    cases hb : hK.halfspaceSystem.side P (cornerVertex e fun _ => false) <;>
      simp only [hb, endPoint, Bool.false_eq_true, if_false, if_true, Icc.coe_zero,
        Icc.coe_one] at this ⊢
    · linarith [h1.1, h2.1]
    · linarith [h1.2, h2.2]

include hK in
/-- **A CAT(0) cube complex is a CAT(0) space** with its length metric. -/
theorem isCATZero_lengthSpace : EMetric.IsCATZero (LengthSpace K) := by
  have := hK.1
  obtain ⟨φ, hφ⟩ := exists_function (K := K) (fun e z => coord e hK z) fun h => coord_face _ hK h
  have hφ' : ∀ e z, φ (cubeMap K e z) = coord e.2 hK z.ofLp := fun e z => hφ e.2 z.ofLp
  have hinj : Injective φ := fun x y h => by
    obtain ⟨m, e, z, hz, rfl⟩ := K.exists_interior x
    obtain ⟨m', e', z', hz', rfl⟩ := K.exists_interior y
    rw [hφ, hφ] at h
    exact map_eq_of_coord_eq e hK hz hz' h
  have hpoint : ∀ x, IsPoint hK.halfspaceSystem univ (φ x) := fun x => by
    obtain ⟨m, e, z, hz, rfl⟩ := K.exists_interior x
    rw [hφ]
    exact isPoint_coord e hK z
  have hsep : ∀ x y : LengthSpace K, edist x y = 0 → x = y := fun x y h =>
    hinj <| funext fun P => by
      refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_lt_add fun ε hε => ?_))
      obtain ⟨L, hL, hxy⟩ := exists_chain_of_edist_lt (h.trans_lt (ENNReal.ofReal_pos.2 hε))
      refine (hxy.abs_sub_le (fun x => φ x P) fun i p q => ?_).trans_lt (by rwa [zero_add])
      rw [hφ', hφ']
      exact abs_coord_sub_le _ hK p.ofLp q.ofLp P
  let m : MetricSpace (LengthSpace K) :=
    @EMetricSpace.toMetricSpace _ { eq_of_edist_eq_zero := fun {x y} => hsep x y } edist_ne_top
  have hcube : IsCubeSpace hK.halfspaceSystem (M := LengthSpace K) φ := by
    refine ⟨hinj, hpoint, fun ξ hξ => ?_, fun x y hxy => ?_, fun x y ε hε => ?_⟩
    · obtain ⟨n, e, z, -, rfl⟩ := exists_coord_eq hK hξ
      exact ⟨K.map e z, hφ e z⟩
    · obtain ⟨n, e, u, -, he⟩ := exists_coord_eq hK hxy
      obtain ⟨z, hz⟩ := exists_coord_of_midpoint e hK he (hpoint x).mem_Icc (hpoint y).mem_Icc
      obtain ⟨w, hw⟩ := exists_coord_of_midpoint e hK (he.trans (midpoint_comm _ _))
        (hpoint y).mem_Icc (hpoint x).mem_Icc
      obtain rfl : K.map e z = x := hinj ((hφ _ _).trans hz)
      obtain rfl : K.map e w = y := hinj ((hφ _ _).trans hw)
      rw [hφ, hφ, sqDist_coord, Real.sqrt_sq (cubeDist_nonneg z w)]
      exact ENNReal.toReal_le_of_le_ofReal (cubeDist_nonneg z w) (edist_map_le e z w)
    · obtain ⟨L, hL, hxy⟩ := exists_chain_of_edist_lt (x := x) (y := y) (r := dist x y + ε) (by
        rw [edist_dist]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
      refine ⟨L, hL.le, ?_⟩
      clear hL
      induction hxy with
      | refl => exact .refl
      | step i p q _ ih =>
        have h := ih.step (z := cubeMap K i q) (by
          rw [hφ', hφ', ← coord_cubeMid]
          exact isPoint_coord _ hK _)
        rwa [hφ', hφ', sqDist_coord, Real.sqrt_sq (cubeDist_nonneg _ _)] at h
  exact hcube.isCATZero

end RefinedNotions.CubeMetric
