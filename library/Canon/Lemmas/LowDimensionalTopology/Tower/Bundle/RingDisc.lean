/-
A charted disc carried onto a disc with few triangles.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.InversePieces
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.PolygonChart
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.SegmentMap
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# A charted disc carried onto a disc with few triangles

A family of triangles with a chart on a convex polygon is carried onto the cone over another
closed list, with a ring of vertices half way to the apex, by a map and an inverse with boundedly
many affine pieces.  On the boundary the map is a given linear map of the two circles of edges.
The ring makes every triangle meet the boundary in at most one side.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.closedEdges`, `ringTriangles`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.exists_disc`: **the disc with few triangles**.
-/

open Set Jordan LowDimensionalTopology.Tower.Plane

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

variable {W : Type*}

/-- The edges of a closed list. -/
def closedEdges [DecidableEq W] (l : List W) : Set (Finset W) :=
  pathEdges (l ++ l.take 1)

/-- The triangles of a cone over a closed list with a ring of vertices half way. -/
def ringTriangles [DecidableEq W] (M : List W) : Finset (Finset (Option W ⊕ W)) :=
  (sidesFrom (M ++ M.take 1)).toFinset.biUnion fun p =>
    {{.inl none, .inl (some p.1), .inl (some p.2)}, {.inl (some p.1), .inr p.1, .inr p.2},
      {.inl (some p.1), .inr p.2, .inl (some p.2)}}

/-- The pairs of successive members of a mapped list. -/
theorem sidesFrom_map {V : Type*} (f : W → V) (l : List W) :
    sidesFrom (l.map f) = (sidesFrom l).map (Prod.map f f) := by
  rw [sidesFrom, sidesFrom, ← List.map_tail, List.zip_map]

/-- A closed list has as many sides as members. -/
theorem length_sidesFrom_closed (l : List W) : (sidesFrom (l ++ l.take 1)).length = l.length := by
  cases l <;> simp [sidesFrom]

/-- The ends of a side of a closed list are members. -/
theorem mem_of_mem_closedSides {l : List W} {e : W × W}
    (he : e ∈ sidesFrom (l ++ l.take 1)) : e.1 ∈ l ∧ e.2 ∈ l := by
  obtain ⟨h1, h2⟩ := fst_mem_of_mem_sidesFrom he
  simp only [List.mem_append] at h1 h2
  exact ⟨h1.elim id List.mem_of_mem_take, h2.elim id List.mem_of_mem_take⟩

/-- No side of a closed list without repeats is a loop or is run both ways. -/
theorem not_mem_closedSides_swap {l : List W} (hnd : l.Nodup) (hlen : 3 ≤ l.length) {a b : W}
    (h : (a, b) ∈ sidesFrom (l ++ l.take 1)) : (b, a) ∉ sidesFrom (l ++ l.take 1) := by
  classical
  intro h'
  obtain ⟨p, hp⟩ := exists_isConvexCycle hnd
  obtain ⟨u, hu, hua, hub⟩ : ∃ u ∈ l, u ≠ a ∧ u ≠ b := by
    by_contra hno
    push Not at hno
    have hs : l.toFinset ⊆ {a, b} := fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact or_iff_not_imp_left.2 (hno u (List.mem_toFinset.1 hu))
    have h3 := (Finset.card_le_card hs).trans Finset.card_le_two
    rw [List.toFinset_card_of_nodup hnd] at h3
    omega
  have h1 := hp.chordSide_pos_of_side h hu hua hub
  have h2 := hp.chordSide_pos_of_side h' hu hub hua
  simp only [chordSide_eq] at h1 h2
  linarith

theorem ne_of_mem_closedSides {l : List W} (hnd : l.Nodup) (hlen : 3 ≤ l.length) {a b : W}
    (h : (a, b) ∈ sidesFrom (l ++ l.take 1)) : a ≠ b := fun e =>
  not_mem_closedSides_swap hnd hlen h (by subst e; exact h)

/-- Two sides of a closed list without repeats end differently. -/
theorem closedSides_left_unique {l : List W} (hnd : l.Nodup) {a b c : W}
    (h : (a, b) ∈ sidesFrom (l ++ l.take 1)) (h' : (c, b) ∈ sidesFrom (l ++ l.take 1)) :
    c = a := by
  rcases l with _ | ⟨w, t⟩
  · simp [sidesFrom] at h
  have hnd' : ((sidesFrom (w :: t ++ [w])).map Prod.snd).Nodup := by
    rw [sidesFrom, List.map_snd_zip (by simp)]
    simpa using List.perm_append_singleton w t |>.nodup_iff.2 hnd
  exact (Prod.ext_iff.1 (List.inj_on_of_nodup_map hnd' h' h rfl)).1

variable [Fintype W] [DecidableEq W]

/-- Weights on the edges of a closed list. -/
theorem mem_trianglesSpace_closedEdges {l : List W} {y : W → ℝ} :
    y ∈ trianglesSpace (closedEdges l) ↔
      ∃ e ∈ sidesFrom (l ++ l.take 1), y ∈ weightsOn {e.1, e.2} := by
  constructor
  · intro h
    obtain ⟨_, ⟨e, he, rfl⟩, hy⟩ := mem_iUnion₂.1 h
    exact ⟨e, he, hy⟩
  · rintro ⟨e, he, hy⟩
    exact mem_iUnion₂.2 ⟨_, ⟨e, he, rfl⟩, hy⟩

/-- The fan of the closed list with the apex `none`. -/
def coneFan (l : List W) : Set (Finset (Option W)) :=
  fanTriangles none (sidesFrom (l.map some ++ (l.map some).take 1))

omit [Fintype W] in
theorem mem_coneFan {l : List W} {σ : Finset (Option W)} :
    σ ∈ coneFan l ↔
      ∃ e ∈ sidesFrom (l ++ l.take 1), σ = {none, some e.1, some e.2} := by
  simp only [coneFan, fanTriangles, ← List.map_take, ← List.map_append, sidesFrom_map,
    mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, ⟨e, he, rfl⟩, rfl⟩

omit [Fintype W] in
theorem ncard_coneFan_le (l : List W) : (coneFan l).ncard ≤ l.length := by
  have h : coneFan l = ↑(((sidesFrom (l ++ l.take 1)).toFinset).image
      fun e => ({none, some e.1, some e.2} : Finset (Option W))) := by
    ext σ
    simp [mem_coneFan, eq_comm]
  rw [h, Set.ncard_coe_finset]
  exact (Finset.card_image_le.trans (List.toFinset_card_le _)).trans_eq (length_sidesFrom_closed l)

omit [Fintype W] in
theorem card_ringTriangles_le (M : List W) : (ringTriangles M).card ≤ 3 * M.length := by
  refine (Finset.card_biUnion_le_card_mul _ _ 3 fun e _ => Finset.card_le_three).trans ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_left 3 ((List.toFinset_card_le _).trans_eq (length_sidesFrom_closed M))

/-- A weight at the apex and weights on a circle. -/
def circleConePoint (t : ℝ) (y : W → ℝ) (v : Option W) : ℝ :=
  v.elim t ((1 - t) • y)

omit [DecidableEq W] in
theorem sum_circleConePoint (t : ℝ) (y : W → ℝ) :
    ∑ v, circleConePoint t y v = t + (1 - t) * ∑ w, y w := by
  simp [circleConePoint, Fintype.sum_option, Finset.mul_sum]

/-- The weights on the fan are a weight at the apex and weights on the circle. -/
theorem mem_trianglesSpace_coneFan {l : List W} {z : Option W → ℝ} :
    z ∈ trianglesSpace (coneFan l) ↔
      ∃ t ∈ Icc (0 : ℝ) 1, ∃ y ∈ trianglesSpace (closedEdges l), z = circleConePoint t y := by
  constructor
  · intro h
    obtain ⟨σ, hσ, h0, h1, hz⟩ := mem_iUnion₂.1 h
    obtain ⟨e, he, rfl⟩ := mem_coneFan.1 hσ
    rw [Fintype.sum_option] at h1
    have hs : 0 ≤ ∑ w, z (some w) := Finset.sum_nonneg fun w _ => h0 _
    refine ⟨z none, ⟨h0 none, by linarith⟩, ?_⟩
    rcases eq_or_lt_of_le (show z none ≤ 1 by linarith) with h2 | h2
    · refine ⟨Pi.single e.1 1, mem_trianglesSpace_closedEdges.2 ⟨e, he, fun w => ?_, by simp,
        fun w hw => ?_⟩, funext fun v => ?_⟩
      · rw [Pi.single_apply]; split_ifs <;> norm_num
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        simp [hw.1]
      · rcases v with _ | w
        · rfl
        · have := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => h0 (some w)).1
            (by linarith) w (Finset.mem_univ w)
          simp [circleConePoint, h2, this]
    · refine ⟨(1 - z none)⁻¹ • fun w => z (some w), mem_trianglesSpace_closedEdges.2
        ⟨e, he, fun w => mul_nonneg (inv_nonneg.2 (by linarith)) (h0 _), ?_, fun w hw => ?_⟩,
        funext fun v => ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [show ∑ w, z (some w) = 1 - z none by linarith, inv_mul_cancel₀ (by linarith)]
      · have := hz (some w) (by simpa using hw)
        simp [this]
      · rcases v with _ | w
        · rfl
        · simp only [circleConePoint, Option.elim_some, Pi.smul_apply, smul_eq_mul]
          rw [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
  · rintro ⟨t, ⟨h0, h1⟩, y, hy, rfl⟩
    obtain ⟨e, he, g0, g1, hz⟩ := mem_trianglesSpace_closedEdges.1 hy
    refine mem_iUnion₂.2 ⟨_, mem_coneFan.2 ⟨e, he, rfl⟩, fun v => ?_, ?_, fun v hv => ?_⟩
    · rcases v with _ | w
      · exact h0
      · exact mul_nonneg (by linarith) (g0 w)
    · rw [sum_circleConePoint, g1]; ring
    · rcases v with _ | w
      · simp at hv
      · simp [circleConePoint, hz w (by simpa using hv)]

/-- A linear map of the circle extended to the cone. -/
def coneMapOf (P : (W → ℝ) →ₗ[ℝ] (W → ℝ)) : (Option W → ℝ) →ₗ[ℝ] (Option W → ℝ) :=
  LinearMap.pi fun v => v.elim (LinearMap.proj none)
    fun w => LinearMap.proj w ∘ₗ P ∘ₗ LinearMap.funLeft ℝ ℝ some

omit [Fintype W] [DecidableEq W] in
theorem coneMapOf_circleConePoint (P : (W → ℝ) →ₗ[ℝ] (W → ℝ)) (t : ℝ) (y : W → ℝ) :
    coneMapOf P (circleConePoint t y) = circleConePoint t (P y) := by
  funext v
  rcases v with _ | w
  · simp [coneMapOf, circleConePoint]
  · have : LinearMap.funLeft ℝ ℝ some (circleConePoint t y) = (1 - t) • y := rfl
    simp [coneMapOf, this, circleConePoint]

theorem bijOn_coneMapOf {l M : List W}
    {P : (W → ℝ) →ₗ[ℝ] (W → ℝ)}
    (hP : BijOn P (trianglesSpace (closedEdges l)) (trianglesSpace (closedEdges M))) :
    BijOn (coneMapOf P) (trianglesSpace (coneFan l)) (trianglesSpace (coneFan M)) := by
  refine ⟨fun z hz => ?_, fun z hz z' hz' he => ?_, fun z hz => ?_⟩
  · obtain ⟨t, ht, y, hy, rfl⟩ := mem_trianglesSpace_coneFan.1 hz
    exact mem_trianglesSpace_coneFan.2 ⟨t, ht, P y, hP.mapsTo hy, coneMapOf_circleConePoint P t y⟩
  · obtain ⟨t, ht, y, hy, rfl⟩ := mem_trianglesSpace_coneFan.1 hz
    obtain ⟨t', ht', y', hy', rfl⟩ := mem_trianglesSpace_coneFan.1 hz'
    rw [coneMapOf_circleConePoint, coneMapOf_circleConePoint] at he
    obtain rfl : t = t' := congrFun he none
    funext v
    rcases v with _ | w
    · rfl
    rcases eq_or_ne (1 - t) 0 with h | h
    · simp [circleConePoint, h]
    · have : P y = P y' := funext fun w => mul_left_cancel₀ h (congrFun he (some w))
      rw [hP.injOn hy hy' this]
  · obtain ⟨t, ht, y, hy, rfl⟩ := mem_trianglesSpace_coneFan.1 hz
    obtain ⟨x, hx, rfl⟩ := hP.surjOn hy
    exact ⟨_, mem_trianglesSpace_coneFan.2 ⟨t, ht, x, hx, rfl⟩, coneMapOf_circleConePoint P t x⟩

/-- The ring forgotten: a ring vertex is half way from its vertex to the apex. -/
def ringCollapse : (Option W ⊕ W → ℝ) →ₗ[ℝ] (Option W → ℝ) where
  toFun z v := v.elim (z (.inl none) + ∑ w, z (.inl (some w)) / 2)
    fun a => z (.inr a) + z (.inl (some a)) / 2
  map_add' z z' := by
    funext v
    rcases v with _ | a <;>
      simp only [Option.elim_none, Option.elim_some, Pi.add_apply, add_div,
        Finset.sum_add_distrib] <;> ring
  map_smul' c z := by
    funext v
    rcases v with _ | a <;>
      simp only [Option.elim_none, Option.elim_some, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, mul_add, Finset.mul_sum, mul_div_assoc]

/-- Half the weight of a ring vertex, read in the fan. -/
def ringHeight (M : List W) (y : Option W → ℝ) (a : W) : ℝ :=
  min (y (some a)) (max (y none -
    ∑ c ∈ Finset.univ.filter (fun c => (c, a) ∈ sidesFrom (M ++ M.take 1)), y (some c)) 0)

/-- The weights with a ring, read in the fan. -/
def ringWeights (M : List W) (y : Option W → ℝ) : Option W ⊕ W → ℝ :=
  Sum.elim (fun v => v.elim (y none - ∑ w, ringHeight M y w) fun a => 2 * ringHeight M y a)
    fun a => y (some a) - ringHeight M y a

theorem ringCollapse_ringWeights (M : List W) (y : Option W → ℝ) :
    ringCollapse (ringWeights M y) = y := by
  funext v
  rcases v with _ | a <;> simp [ringCollapse, ringWeights]

omit [DecidableEq W] in
theorem sum_ringCollapse (z : Option W ⊕ W → ℝ) : ∑ v, ringCollapse z v = ∑ v, z v := by
  simp only [ringCollapse, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_option, Option.elim_none,
    Option.elim_some, Fintype.sum_sum_type, Finset.sum_add_distrib, div_eq_mul_inv,
    ← Finset.sum_mul]
  ring

/-- The heights on the triangle of a side. -/
theorem ringHeight_of_side {M : List W} (hnd : M.Nodup) (hlen : 3 ≤ M.length) {a b : W}
    (he : (a, b) ∈ sidesFrom (M ++ M.take 1)) {y : Option W → ℝ}
    (hy : y ∈ weightsOn {none, some a, some b}) (w : W) :
    ringHeight M y w = if w = a then min (y (some a)) (y none) else
      if w = b then min (y (some b)) (max (y none - y (some a)) 0) else 0 := by
  have hab := ne_of_mem_closedSides hnd hlen he
  have hz : ∀ c, c ≠ a → c ≠ b → y (some c) = 0 := fun c h1 h2 => hy.2.2 _ (by simp [h1, h2])
  split_ifs with h1 h2
  · subst h1
    rw [ringHeight, Finset.sum_eq_zero, sub_zero, max_eq_left (hy.1 none)]
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine hz c (ne_of_mem_closedSides hnd hlen hc) fun e => ?_
    subst e
    exact not_mem_closedSides_swap hnd hlen he hc
  · subst h2
    rw [ringHeight, Finset.sum_eq_single a]
    · exact fun c hc hca => absurd (closedSides_left_unique hnd he
        (by simpa using hc)) hca
    · exact fun h => absurd (by simp [he]) h
  · rw [ringHeight, hz w h1 h2]
    exact min_eq_left (le_max_right _ _)

omit [Fintype W] in
theorem mem_ringTriangles {M : List W} {σ : Finset (Option W ⊕ W)} :
    σ ∈ ringTriangles M ↔ ∃ e ∈ sidesFrom (M ++ M.take 1),
      σ = {.inl none, .inl (some e.1), .inl (some e.2)} ∨
      σ = {.inl (some e.1), .inr e.1, .inr e.2} ∨
      σ = {.inl (some e.1), .inr e.2, .inl (some e.2)} := by
  simp [ringTriangles]

theorem bijOn_ringCollapse {M : List W} (hnd : M.Nodup) (hlen : 3 ≤ M.length) :
    BijOn ringCollapse (trianglesSpace ↑(ringTriangles M)) (trianglesSpace (coneFan M)) ∧
      LeftInvOn (ringWeights M) ringCollapse (trianglesSpace ↑(ringTriangles M)) := by
  have hto : MapsTo ringCollapse (trianglesSpace ↑(ringTriangles M))
      (trianglesSpace (coneFan M)) := by
    intro z hz
    obtain ⟨σ, hσ, h0, h1, hz⟩ := mem_iUnion₂.1 hz
    obtain ⟨e, he, hσ⟩ := mem_ringTriangles.1 hσ
    refine mem_iUnion₂.2 ⟨_, mem_coneFan.2 ⟨e, he, rfl⟩, fun v => ?_,
      (sum_ringCollapse z).trans h1, fun v hv => ?_⟩
    · rcases v with _ | a
      · exact add_nonneg (h0 _) (Finset.sum_nonneg fun w _ => div_nonneg (h0 _) zero_le_two)
      · exact add_nonneg (h0 _) (div_nonneg (h0 _) zero_le_two)
    · rcases v with _ | a
      · simp at hv
      · simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, reduceCtorEq,
          false_or, not_or] at hv
        have : z (.inr a) = 0 ∧ z (.inl (some a)) = 0 := by
          constructor <;> refine hz _ ?_ <;> rcases hσ with rfl | rfl | rfl <;>
            simp [hv.1, hv.2]
        simp [ringCollapse, this]
  have hinv : LeftInvOn (ringWeights M) ringCollapse (trianglesSpace ↑(ringTriangles M)) := by
    intro z hz
    have hy := hto hz
    obtain ⟨σ, hσ, h0, h1, hz⟩ := mem_iUnion₂.1 hz
    obtain ⟨⟨a, b⟩, he, hσ⟩ := mem_ringTriangles.1 hσ
    have hab := ne_of_mem_closedSides hnd hlen he
    set y := ringCollapse z with hyd
    have hsub : σ ⊆ {.inl none, .inl (some a), .inl (some b), .inr a, .inr b} := by
      rcases hσ with rfl | rfl | rfl <;> simp [Finset.insert_subset_iff]
    have hz' : ∀ w, w ≠ a → w ≠ b → z (.inl (some w)) = 0 ∧ z (.inr w) = 0 := fun w h1 h2 =>
      ⟨hz _ fun h => by simpa [h1, h2] using hsub h, hz _ fun h => by simpa [h1, h2] using hsub h⟩
    have hmem : y ∈ weightsOn {none, some a, some b} := by
      refine ⟨fun v => ?_, (sum_ringCollapse z).trans h1, fun v hv => ?_⟩
      · rcases v with _ | w
        · exact add_nonneg (h0 _) (Finset.sum_nonneg fun w _ => div_nonneg (h0 _) zero_le_two)
        · exact add_nonneg (h0 _) (div_nonneg (h0 _) zero_le_two)
      · rcases v with _ | w
        · simp at hv
        · simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, reduceCtorEq,
            false_or, not_or] at hv
          simp [hyd, ringCollapse, hz' w hv.1 hv.2]
    have hnone : y none = z (.inl none) + (z (.inl (some a)) + z (.inl (some b))) / 2 := by
      show z (.inl none) + ∑ w, z (.inl (some w)) / 2 = _
      rw [Fintype.sum_eq_add a b hab fun w hw => by simp [(hz' w hw.1 hw.2).1]]
      ring
    have hA : y (some a) = z (.inr a) + z (.inl (some a)) / 2 := rfl
    have hB : y (some b) = z (.inr b) + z (.inl (some b)) / 2 := rfl
    have key : ∀ w, ringHeight M y w = z (.inl (some w)) / 2 := by
      intro w
      rw [ringHeight_of_side hnd hlen he hmem, hnone, hA, hB]
      have p1 := h0 (.inl none)
      have p2 := h0 (.inl (some a))
      have p3 := h0 (.inl (some b))
      have p4 := h0 (.inr a)
      have p5 := h0 (.inr b)
      split_ifs with g1 g2
      · subst g1
        rcases hσ with rfl | rfl | rfl
        · rw [hz (.inr w) (by simp), zero_add, min_eq_left (by linarith)]
        · rw [hz (.inl none) (by simp), hz (.inl (some b)) (by simp [hab.symm]),
            min_eq_right (by linarith)]
          ring
        · rw [hz (.inr w) (by simp [hab]), zero_add, min_eq_left (by linarith)]
      · subst g2
        rcases hσ with rfl | rfl | rfl
        · rw [hz (.inr a) (by simp), hz (.inr w) (by simp), zero_add,
            max_eq_left (by linarith), min_eq_left (by linarith)]
        · rw [hz (.inl none) (by simp), hz (.inl (some w)) (by simp [hab.symm]),
            max_eq_right (by linarith), min_eq_right (by linarith)]
          ring
        · rw [hz (.inl none) (by simp), hz (.inr a) (by simp [hab]),
            max_eq_left (by linarith), min_eq_right (by linarith)]
          ring
      · simp [(hz' w g1 g2).1]
    funext v
    rcases v with (_ | w) | w
    · simp only [ringWeights, Sum.elim_inl, Option.elim_none, key]
      show z (.inl none) + ∑ w, z (.inl (some w)) / 2 - _ = _
      ring
    · simp only [ringWeights, Sum.elim_inl, Option.elim_some, key]
      ring
    · simp only [ringWeights, Sum.elim_inr, key]
      show z (.inr w) + z (.inl (some w)) / 2 - _ = _
      ring
  refine ⟨⟨hto, hinv.injOn, fun y hy => ⟨ringWeights M y, ?_, ringCollapse_ringWeights M y⟩⟩, hinv⟩
  obtain ⟨σ, hσ, hmem⟩ := mem_iUnion₂.1 hy
  obtain ⟨⟨a, b⟩, he, rfl⟩ := mem_coneFan.1 hσ
  have hab := ne_of_mem_closedSides hnd hlen he
  obtain ⟨h0, h1, hz⟩ := hmem
  have hh := ringHeight_of_side hnd hlen he ⟨h0, h1, hz⟩
  have hw : ∀ w, w ≠ a → w ≠ b → y (some w) = 0 := fun w h1 h2 => hz _ (by simp [h1, h2])
  have hsum : ∑ w, ringHeight M y w =
      min (y (some a)) (y none) + min (y (some b)) (max (y none - y (some a)) 0) := by
    rw [Fintype.sum_eq_add a b hab fun w hw => by simp [hh, hw.1, hw.2]]
    simp [hh, hab.symm]
  have h1' : ∑ v, ringWeights M y v = 1 := by
    rw [← sum_ringCollapse, ringCollapse_ringWeights, h1]
  have hnn : ∀ v, 0 ≤ ringWeights M y v := by
    have p1 := h0 none
    have p2 := h0 (some a)
    have p3 := h0 (some b)
    intro v
    rcases v with (_ | w) | w
    · simp only [ringWeights, Sum.elim_inl, Option.elim_none, hsum]
      rcases le_total (y (some a)) (y none) with g | g
      · rw [min_eq_left g, max_eq_left (by linarith)]
        linarith [min_le_right (y (some b)) (y none - y (some a))]
      · rw [min_eq_right g, max_eq_right (by linarith), min_eq_right p3]
        linarith
    · simp only [ringWeights, Sum.elim_inl, Option.elim_some]
      exact mul_nonneg zero_le_two (le_min (h0 _) (le_max_right _ _))
    · simp only [ringWeights, Sum.elim_inr, sub_nonneg]
      exact min_le_left _ _
  have hsupp : ∀ v, v ∉ ({.inl none, .inl (some a), .inl (some b), .inr a, .inr b} :
      Finset (Option W ⊕ W)) → ringWeights M y v = 0 := by
    intro v hv
    rcases v with (_ | w) | w <;> simp at hv
    all_goals simp [ringWeights, hh, hv.1, hv.2, hw w hv.1 hv.2]
  rcases le_total (y none) (y (some a)) with g | g
  · refine mem_iUnion₂.2 ⟨_, mem_ringTriangles.2 ⟨_, he, .inr (.inl rfl)⟩, hnn, h1', ?_⟩
    have ha : ringHeight M y a = y none := by simp [hh, g]
    have hb : ringHeight M y b = 0 := by simp [hh, hab.symm, g, h0]
    intro v hv
    by_cases hv' : v ∈ ({.inl none, .inl (some a), .inl (some b), .inr a, .inr b} :
        Finset (Option W ⊕ W))
    swap
    · exact hsupp v hv'
    simp at hv hv'
    rcases hv' with rfl | rfl | rfl | rfl | rfl <;> simp at hv
    · simp [ringWeights, hsum, g, h0]
    · simp [ringWeights, hb]
  rcases le_total (y none - y (some a)) (y (some b)) with g' | g'
  · refine mem_iUnion₂.2 ⟨_, mem_ringTriangles.2 ⟨_, he, .inr (.inr rfl)⟩, hnn, h1', ?_⟩
    have ha : ringHeight M y a = y (some a) := by simp [hh, g]
    have hb : ringHeight M y b = y none - y (some a) := by simp [hh, hab.symm, g, g']
    intro v hv
    by_cases hv' : v ∈ ({.inl none, .inl (some a), .inl (some b), .inr a, .inr b} :
        Finset (Option W ⊕ W))
    swap
    · exact hsupp v hv'
    simp at hv hv'
    rcases hv' with rfl | rfl | rfl | rfl | rfl <;> simp at hv
    · simp [ringWeights, hsum, g, g']
    · simp [ringWeights, ha]
  · refine mem_iUnion₂.2 ⟨_, mem_ringTriangles.2 ⟨_, he, .inl rfl⟩, hnn, h1', ?_⟩
    have ha : ringHeight M y a = y (some a) := by simp [hh, g]
    have hb : ringHeight M y b = y (some b) := by simp [hh, hab.symm, g, g']
    intro v hv
    by_cases hv' : v ∈ ({.inl none, .inl (some a), .inl (some b), .inr a, .inr b} :
        Finset (Option W ⊕ W))
    swap
    · exact hsupp v hv'
    simp at hv hv'
    rcases hv' with rfl | rfl | rfl | rfl | rfl <;> simp at hv
    · simp [ringWeights, ha]
    · simp [ringWeights, hb]

/-- **A charted disc with few triangles.** -/
theorem exists_disc {K : Set (Finset W)} {l M : List W}
    (h : IsPolygonChart K l ∅) (hnd : l.Nodup) (hlen : 3 ≤ l.length)
    (hM : M.Nodup) (hMlen : 3 ≤ M.length)
    (P : (W → ℝ) →ₗ[ℝ] (W → ℝ))
    (hP : BijOn P (trianglesSpace (closedEdges l)) (trianglesSpace (closedEdges M))) :
    ∃ (f : (W → ℝ) → Option W ⊕ W → ℝ) (g : (Option W ⊕ W → ℝ) → W → ℝ) (N : ℕ),
      N ≤ (K.ncard + 1) * (l.length + 1) * (3 * M.length + 1) ∧
      BijOn f (trianglesSpace K) (trianglesSpace ↑(ringTriangles M)) ∧
      InvOn g f (trianglesSpace K) (trianglesSpace ↑(ringTriangles M)) ∧
      ContinuousOn f (trianglesSpace K) ∧ ContinuousOn g (trianglesSpace ↑(ringTriangles M)) ∧
      LowDimensionalTopology.Tower.HasPiecesOn N f (trianglesSpace K) ∧
      LowDimensionalTopology.Tower.HasPiecesOn N g (trianglesSpace ↑(ringTriangles M)) ∧
      EqOn f (fun x => Sum.elim 0 (P x)) (trianglesSpace (closedEdges l)) := by
  -- the disc and the fan over one convex polygon
  obtain ⟨p, hp⟩ := exists_isConvexCycle hnd
  obtain ⟨q, hq, -, hqK⟩ := h p hp
  obtain ⟨q', hq', -, hqF⟩ := isPolygonChart_fan (l := l.map some) (v := none)
    (hnd.map (Option.some_injective W)) (by simpa) (by simp) (fun v => v.elim 0 p) (by
      intro a b c ht
      obtain ⟨t, hsl, he⟩ := List.sublist_map_iff.1 ht
      rcases t with _ | ⟨a', _ | ⟨b', _ | ⟨c', _ | ⟨d, t⟩⟩⟩⟩ <;> simp at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact hp _ _ _ hsl)
  rw [show polygonOf (fun v : Option W => v.elim 0 p) (l.map some) = polygonOf p l by
    refine congrArg (convexHull ℝ) (Set.ext fun x => ?_)
    simp] at hqF
  set A := Fintype.linearCombination ℝ q with hAd
  set B := Fintype.linearCombination ℝ q' with hBd
  change BijOn A (trianglesSpace K) (polygonOf p l) at hqK
  change BijOn B (trianglesSpace (coneFan l)) (polygonOf p l) at hqF
  set T := coneMapOf P with hTd
  have hT : BijOn T (trianglesSpace (coneFan l)) (trianglesSpace (coneFan M)) :=
    bijOn_coneMapOf hP
  obtain ⟨hR, hRinv⟩ := bijOn_ringCollapse hM hMlen
  set G := ringWeights M with hGd
  have hRG : InvOn G ringCollapse (trianglesSpace ↑(ringTriangles M))
      (trianglesSpace (coneFan M)) := ⟨hRinv, fun y _ => ringCollapse_ringWeights M y⟩
  -- the inverses
  set iA := Function.invFunOn A (trianglesSpace K)
  set iB := Function.invFunOn B (trianglesSpace (coneFan l))
  set iT := Function.invFunOn T (trianglesSpace (coneFan l))
  have hA' : InvOn iA A (trianglesSpace K) (polygonOf p l) := hqK.invOn_invFunOn
  have hB' : InvOn iB B (trianglesSpace (coneFan l)) (polygonOf p l) := hqF.invOn_invFunOn
  have hT' : InvOn iT T (trianglesSpace (coneFan l)) (trianglesSpace (coneFan M)) :=
    hT.invOn_invFunOn
  have biA : BijOn iA (polygonOf p l) (trianglesSpace K) := hqK.symm hA'.symm
  have biB : BijOn iB (polygonOf p l) (trianglesSpace (coneFan l)) := hqF.symm hB'.symm
  have biT : BijOn iT (trianglesSpace (coneFan M)) (trianglesSpace (coneFan l)) := hT.symm hT'.symm
  have biG : BijOn G (trianglesSpace (coneFan M)) (trianglesSpace ↑(ringTriangles M)) :=
    hR.symm hRG.symm
  have ciA : ContinuousOn iA (polygonOf p l) := hqK.image_eq ▸
    continuousOn_leftInverse A.continuous_of_finiteDimensional hA'.1
  have ciB : ContinuousOn iB (polygonOf p l) := hqF.image_eq ▸
    continuousOn_leftInverse B.continuous_of_finiteDimensional hB'.1
  have ciT : ContinuousOn iT (trianglesSpace (coneFan M)) := hT.image_eq ▸
    continuousOn_leftInverse T.continuous_of_finiteDimensional hT'.1
  have ciG : ContinuousOn G (trianglesSpace (coneFan M)) := hR.image_eq ▸
    continuousOn_leftInverse ringCollapse.continuous_of_finiteDimensional hRG.1
  have piA : LowDimensionalTopology.Tower.HasPiecesOn K.ncard iA (polygonOf p l) := hqK.image_eq ▸
    hasPiecesOn_leftInverse A.toAffineMap hA'.1
  have piB : LowDimensionalTopology.Tower.HasPiecesOn l.length iB (polygonOf p l) :=
    (hqF.image_eq ▸ hasPiecesOn_leftInverse B.toAffineMap hB'.1).mono (ncard_coneFan_le l)
  have piT : LowDimensionalTopology.Tower.HasPiecesOn l.length iT (trianglesSpace (coneFan M)) :=
    (hT.image_eq ▸ hasPiecesOn_leftInverse T.toAffineMap hT'.1).mono (ncard_coneFan_le l)
  have piG : LowDimensionalTopology.Tower.HasPiecesOn (3 * M.length) G (trianglesSpace (coneFan M)) := by
    have := hasPiecesOn_leftInverse (K := (↑(ringTriangles M) : Set (Finset (Option W ⊕ W))))
      ringCollapse.toAffineMap hRG.1
    rw [LinearMap.coe_toAffineMap, hR.image_eq, Set.ncard_coe_finset] at this
    exact this.mono (card_ringTriangles_le M)
  have pA : LowDimensionalTopology.Tower.HasPiecesOn 1 A (trianglesSpace K) :=
    hasPiecesOn_affine A.toAffineMap _
  have pB : LowDimensionalTopology.Tower.HasPiecesOn 1 B (trianglesSpace (coneFan l)) :=
    hasPiecesOn_affine B.toAffineMap _
  have pT : LowDimensionalTopology.Tower.HasPiecesOn 1 T (trianglesSpace (coneFan l)) :=
    hasPiecesOn_affine T.toAffineMap _
  have pR : LowDimensionalTopology.Tower.HasPiecesOn 1 ringCollapse
      (trianglesSpace (V := Option W ⊕ W) ↑(ringTriangles M)) :=
    hasPiecesOn_affine (ringCollapse (W := W)).toAffineMap _
  have bf : BijOn (fun x => G (T (iB (A x)))) (trianglesSpace K)
      (trianglesSpace ↑(ringTriangles M)) := biG.comp (hT.comp (biB.comp hqK))
  refine ⟨fun x => G (T (iB (A x))), fun z => iA (B (iT (ringCollapse z))),
    (K.ncard + 1) * (l.length + 1) * (3 * M.length + 1), le_rfl, bf,
    ⟨fun x hx => ?_, fun z hz => ?_⟩, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · show iA (B (iT (ringCollapse (G (T (iB (A x))))))) = x
    rw [ringCollapse_ringWeights, hT'.1 (biB.mapsTo (hqK.mapsTo hx)), hB'.2 (hqK.mapsTo hx),
      hA'.1 hx]
  · show G (T (iB (A (iA (B (iT (ringCollapse z))))))) = z
    have g1 := biT.mapsTo (hR.mapsTo hz)
    rw [hA'.2 (hqF.mapsTo g1), hB'.1 g1, hT'.2 (hR.mapsTo hz), hRinv hz]
  · exact ciG.comp (T.continuous_of_finiteDimensional.comp_continuousOn
      (ciB.comp A.continuous_of_finiteDimensional.continuousOn hqK.mapsTo))
      (hT.mapsTo.comp (biB.mapsTo.comp hqK.mapsTo))
  · exact ciA.comp (B.continuous_of_finiteDimensional.comp_continuousOn
      (ciT.comp ringCollapse.continuous_of_finiteDimensional.continuousOn hR.mapsTo))
      (hqF.mapsTo.comp (biT.mapsTo.comp hR.mapsTo))
  · refine (piG.comp (pT.comp (piB.comp pA hqK.mapsTo) (biB.mapsTo.comp hqK.mapsTo))
      (hT.mapsTo.comp (biB.mapsTo.comp hqK.mapsTo))).mono ?_
    calc 3 * M.length * (1 * (l.length * 1)) = 1 * l.length * (3 * M.length) := by ring
      _ ≤ _ := by gcongr <;> omega
  · refine (piA.comp (pB.comp (piT.comp pR hR.mapsTo) (biT.mapsTo.comp hR.mapsTo))
      (hqF.mapsTo.comp (biT.mapsTo.comp hR.mapsTo))).mono ?_
    calc K.ncard * (1 * (l.length * 1)) = K.ncard * l.length * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · -- the boundary
    obtain ⟨e, he, hxe⟩ := mem_trianglesSpace_closedEdges.1 hx
    have hz : circleConePoint 0 x ∈ trianglesSpace (coneFan l) :=
      mem_trianglesSpace_coneFan.2 ⟨0, ⟨le_rfl, zero_le_one⟩, x, hx, rfl⟩
    have hB : B (circleConePoint 0 x) = A x := by
      simp only [hAd, hBd, Fintype.linearCombination_apply, Fintype.sum_option, circleConePoint,
        Option.elim_none, Option.elim_some, zero_smul, zero_add, sub_zero, one_smul]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : w ∈ ({e.1, e.2} : Finset W)
      · have hwl : w ∈ l := by
          rcases Finset.mem_insert.1 hw with rfl | hw
          · exact (mem_of_mem_closedSides he).1
          · exact Finset.mem_singleton.1 hw ▸ (mem_of_mem_closedSides he).2
        rw [hq w hwl, hq' (some w) (List.mem_map_of_mem hwl)]
        rfl
      · simp [hxe.2.2 w hw]
    obtain ⟨e', he', hxe'⟩ := mem_trianglesSpace_closedEdges.1 (hP.mapsTo hx)
    have hmem : Sum.elim (0 : Option W → ℝ) (P x) ∈
        trianglesSpace (V := Option W ⊕ W) ↑(ringTriangles M) := by
      refine mem_iUnion₂.2 ⟨_, mem_ringTriangles.2 ⟨e', he', .inr (.inl rfl)⟩, fun v => ?_, ?_,
        fun v hv => ?_⟩
      · rcases v with v | w
        · exact le_rfl
        · exact hxe'.1 w
      · simp [Fintype.sum_sum_type, hxe'.2.1]
      · rcases v with v | w
        · rfl
        · exact hxe'.2.2 w (by simp at hv ⊢; exact hv)
    show G (T (iB (A x))) = Sum.elim (0 : Option W → ℝ) (P x)
    rw [← hB, hB'.1 hz, hTd, coneMapOf_circleConePoint, ← hRinv hmem]
    congr 1
    funext v
    rcases v with _ | w <;> simp [ringCollapse, circleConePoint]

end LowDimensionalTopology.Tower.Bundle
