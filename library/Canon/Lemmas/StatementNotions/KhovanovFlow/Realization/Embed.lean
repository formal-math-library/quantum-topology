/-
The cells of a homotopy colimit in the cells of a framed flow category.
-/
import Canon.Lemmas.Burnside.CubeConstantVanishing
import Canon.Lemmas.StatementNotions.FlowRealization.Cells
import Canon.Lemmas.StatementNotions.KhovanovFlow.CubePlusChain
import Canon.Lemmas.StatementNotions.KhovanovFlow.Realization.Boxes

/-!
# The cells of a homotopy colimit in the cells of a framed flow category

The flow category of a diagram on the cube is immersed by old coordinates, which come from a framing
of the cube flow category, and by new coordinates.  Let `x` be an object over the vertex `u`.  Its
cell in the space of the framed flow category is a box, and its cell in the homotopy colimit of a
spatial refinement is the product of an interval, a permutohedron and a cube.  The permutohedron is
the space of morphisms from `u` to the vertex `(0, …, 0)`, so the tube around its image embeds the
second cell in the first one.

## Main definitions

* `StatementNotions.KhovanovFlow.embed`: this embedding.

## Main results

* `StatementNotions.KhovanovFlow.embed_injective`: it is injective.
* `StatementNotions.KhovanovFlow.eventually_exists_embed_eq`: it is open over the interior of the
  cube.
* `StatementNotions.KhovanovFlow.embed_glue`: over a facet of the permutohedron it is compatible with
  the identifications of the cells.
-/

universe u

open CategoryTheory Bicategory Burnside Topology

namespace StatementNotions.KhovanovFlow

variable {n N b : ℕ} {d e : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}
  {u v w : Burnside.Cube n}

/-- The morphism of the cube flow category given by an arrow and a point of a permutohedron. -/
noncomputable def cubeHom (f : u ⟶ v) (p : permutohedron (dropped u v)) :
    (FlowCategory.mk u PUnit.unit : CubeFlowCategory n) ⟶ FlowCategory.mk v PUnit.unit :=
  (FlowCategory.pointSheet f, p)

theorem weight_bottom : (bottom n).weight = 0 := by
  simp [Cube.weight]

variable (J : FlowFraming (CubeFlowCategory n) (FlowCategory.level b) d) (ε R : ℝ)

/-- The coefficients of the frames at the point with the coordinates `t` in the cube. -/
def coefficient (t : SphereCoordinate b d e → ℝ) (k : Σ i : Fin N, Fin (d i)) : ℝ :=
  ε * (2 * t (.inr (.inl k)) - 1)

/-- The old coordinates of the point of a cell. -/
noncomputable def embedOld (s : ℝ) (p : permutohedron (dropped u (bottom n)))
    (t : SphereCoordinate b d e → ℝ) : FlowSpace d :=
  WithLp.toLp 2 (Sum.elim
    (fun i => if h : (i : ℕ) < b then R * t (.inl ⟨i, h⟩) else if (i : ℕ) = b then R * s else
      J.tube (cubeHom (toBottom u) p) (coefficient ε t) (.inl i))
    fun k => if (k.1 : ℕ) < b then R * (2 * t (.inr (.inl k)) - 1) else
      if (k.1 : ℕ) < b + u.weight then
        J.tube (cubeHom (toBottom u) p) (coefficient ε t) (.inr k) else coefficient ε t k)

/-- The point of the cell of an object over the vertex `u` that belongs to a number `s`, a point `p`
of the permutohedron on the coordinates in which `u` is `1`, and a point `t` of the cube. -/
noncomputable def embed (s : ℝ) (p : permutohedron (dropped u (bottom n)))
    (t : SphereCoordinate b d e → ℝ) : FlowSpace fun i => d i + e i :=
  join (embedOld J ε R s p t) fun l =>
    (if (l.1 : ℕ) < b + u.weight then R else ε) * (2 * t (.inr (.inr l)) - 1)

section Coordinates

variable {J ε R} {s : ℝ} {p : permutohedron (dropped u (bottom n))} {t : SphereCoordinate b d e → ℝ}

theorem embed_inl_of_lt {i : Fin N} (h : (i : ℕ) < b) :
    embed J ε R s p t (.inl i) = R * t (.inl ⟨i, h⟩) :=
  dif_pos h

theorem embed_inl_of_eq {i : Fin N} (h : (i : ℕ) = b) : embed J ε R s p t (.inl i) = R * s :=
  (dif_neg h.not_lt).trans (if_pos h)

theorem embed_inl_of_gt {i : Fin N} (h : b < i) :
    embed J ε R s p t (.inl i) = J.tube (cubeHom (toBottom u) p) (coefficient ε t) (.inl i) :=
  (dif_neg h.not_gt).trans (if_neg h.ne')

theorem embed_old (k : Σ i : Fin N, Fin (d i)) :
    embed J ε R s p t (.inr ⟨k.1, Fin.castAdd _ k.2⟩) =
      if (k.1 : ℕ) < b then R * (2 * t (.inr (.inl k)) - 1) else if (k.1 : ℕ) < b + u.weight then
        J.tube (cubeHom (toBottom u) p) (coefficient ε t) (.inr k) else coefficient ε t k :=
  join_castAdd _ _ k.1 k.2

theorem embed_new (l : Σ i : Fin N, Fin (e i)) :
    embed J ε R s p t (.inr ⟨l.1, Fin.natAdd _ l.2⟩) =
      (if (l.1 : ℕ) < b + u.weight then R else ε) * (2 * t (.inr (.inr l)) - 1) :=
  join_natAdd _ _ l.1 l.2

end Coordinates

variable {J}

/-- The tube of the morphisms to the vertex `(0, …, 0)` lies above the level `b`. -/
theorem isBetween_tube_cubeHom (p : permutohedron (dropped u (bottom n)))
    (c : (Σ i : Fin N, Fin (d i)) → ℝ) :
    (J.tube (cubeHom (toBottom u) p) c).IsBetween b (b + u.weight) := by
  have h := J.isBetween_tube (cubeHom (toBottom u) p) c
  rw [FlowCategory.level, weight_bottom, add_zero] at h
  exact h

/-- A point lies in a cell if its old and its new coordinates do. -/
theorem mem_cell_iff {ε R : ℝ} {m : ℕ} {a : FlowSpace fun i => d i + e i} :
    a ∈ FlowSpace.cell _ ε R m ↔
      (∀ i : Fin N, if (i : ℕ) < m then 0 ≤ a (.inl i) ∧ a (.inl i) ≤ R else a (.inl i) = 0) ∧
      (∀ k : Σ i : Fin N, Fin (d i), |a (.inr ⟨k.1, Fin.castAdd _ k.2⟩)| ≤
        if (k.1 : ℕ) < m then R else ε) ∧
      ∀ l : Σ i : Fin N, Fin (e i), |a (.inr ⟨l.1, Fin.natAdd _ l.2⟩)| ≤
        if (l.1 : ℕ) < m then R else ε := by
  refine ⟨fun h => ⟨fun i => (h i).1, fun k => (h k.1).2 _, fun l => (h l.1).2 _⟩,
    fun h i => ⟨h.1 i, fun j => ?_⟩⟩
  exact Fin.addCases (fun j => h.2.1 ⟨i, j⟩) (fun j => h.2.2 ⟨i, j⟩) j

theorem abs_coefficient_le {ε : ℝ} (hε : 0 < ε) {t : SphereCoordinate b d e → ℝ}
    (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) (k : Σ i : Fin N, Fin (d i)) : |coefficient ε t k| ≤ ε := by
  have h := ht (.inr (.inl k))
  rw [coefficient, abs_mul, abs_of_pos hε]
  exact mul_le_of_le_one_right hε.le (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩)

/-- The vertex `(0, …, 0)` has a lower level than a vertex `u` with a level above `b`. -/
theorem level_bottom_lt {i : ℕ} (h : b ≤ i) (h' : i < b + u.weight) :
    FlowCategory.level b (.mk (bottom n) PUnit.unit : CubeFlowCategory n) <
      FlowCategory.level b (.mk u PUnit.unit : CubeFlowCategory n) := by
  rw [FlowCategory.level, FlowCategory.level, weight_bottom]
  exact h.trans_lt h'

/-- The point belongs to the cell. -/
theorem embed_mem_cell (T : J.Thickening) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hu : u = bottom n → s = 0) (p : permutohedron (dropped u (bottom n)))
    {t : SphereCoordinate b d e → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) :
    embed J T.radius T.bound s p t ∈ FlowSpace.cell _ T.radius T.bound (b + u.weight) := by
  have hscale : ∀ (ρ : ℝ), 0 < ρ → ∀ j, |ρ * (2 * t j - 1)| ≤ ρ := fun ρ hρ j => by
    have h := ht j
    rw [abs_mul, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩)
  refine mem_cell_iff.2 ⟨fun i => ?_, fun k => ?_, fun l => ?_⟩
  · rcases lt_trichotomy (i : ℕ) b with hi | hi | hi
    · rw [if_pos (hi.trans_le (Nat.le_add_right _ _)), embed_inl_of_lt hi]
      have h := ht (.inl ⟨i, hi⟩)
      exact ⟨mul_nonneg T.bound_pos.le h.1, mul_le_of_le_one_right T.bound_pos.le h.2⟩
    · rw [embed_inl_of_eq hi]
      split_ifs with him
      · exact ⟨mul_nonneg T.bound_pos.le hs.1, mul_le_of_le_one_right T.bound_pos.le hs.2⟩
      · rw [hu (Cube.eq_zero_of_weight_eq_zero (by omega)), mul_zero]
    · rw [embed_inl_of_gt hi]
      split_ifs with him
      · have h := level_bottom_lt hi.le him
        exact ⟨(T.tube_nonneg _ _ h (abs_coefficient_le T.radius_pos ht) i).1,
          (abs_lt.1 (T.tube_lt _ _ h (abs_coefficient_le T.radius_pos ht) _)).2.le⟩
      · exact (isBetween_tube_cubeHom _ _).1 i fun h => him h.2
  · rw [embed_old]
    split_ifs with h₁ h₂ h₃
    · exact hscale _ T.bound_pos _
    · omega
    · exact (T.tube_lt _ _ (level_bottom_lt (not_lt.1 h₁) h₃)
        (abs_coefficient_le T.radius_pos ht) _).le
    · exact abs_coefficient_le T.radius_pos ht k
  · rw [embed_new]
    split_ifs
    · exact hscale _ T.bound_pos _
    · exact hscale _ T.radius_pos _

/-- A point lies in the interior of a cell if its old and its new coordinates do. -/
theorem mem_interior_iff {ε R : ℝ} {m : ℕ} {a : FlowSpace fun i => d i + e i} :
    a ∈ FlowSpace.interior _ ε R m ↔
      (∀ i : Fin N, if (i : ℕ) < m then 0 < a (.inl i) ∧ a (.inl i) < R else a (.inl i) = 0) ∧
      (∀ k : Σ i : Fin N, Fin (d i), |a (.inr ⟨k.1, Fin.castAdd _ k.2⟩)| <
        if (k.1 : ℕ) < m then R else ε) ∧
      ∀ l : Σ i : Fin N, Fin (e i), |a (.inr ⟨l.1, Fin.natAdd _ l.2⟩)| <
        if (l.1 : ℕ) < m then R else ε := by
  refine ⟨fun h => ⟨fun i => (h i).1, fun k => (h k.1).2 _, fun l => (h l.1).2 _⟩,
    fun h i => ⟨h.1 i, fun j => ?_⟩⟩
  exact Fin.addCases (fun j => h.2.1 ⟨i, j⟩) (fun j => h.2.2 ⟨i, j⟩) j

theorem abs_coefficient_lt {ε : ℝ} (hε : 0 < ε) {t : SphereCoordinate b d e → ℝ}
    (ht : ∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) (k : Σ i : Fin N, Fin (d i)) : |coefficient ε t k| < ε := by
  have h := ht (.inr (.inl k))
  rw [coefficient, abs_mul, abs_of_pos hε]
  exact mul_lt_of_lt_one_right hε (abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩)

/-- The point of a cell that belongs to a number less than `1` and to a point in the interior of the
cube lies in the interior of the cell, unless a coordinate `rᵢ` with `i ≥ b` is zero. -/
theorem embed_mem_interior (T : J.Thickening) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (hu : u = bottom n → s = 0) (p : permutohedron (dropped u (bottom n)))
    {t : SphereCoordinate b d e → ℝ} (ht : ∀ j, t j ∈ Set.Ioo (0 : ℝ) 1)
    (h0 : ∀ i : Fin N, b ≤ i → (i : ℕ) < b + u.weight →
      embed J T.radius T.bound s p t (.inl i) ≠ 0) :
    embed J T.radius T.bound s p t ∈ FlowSpace.interior _ T.radius T.bound (b + u.weight) := by
  have hcell := mem_cell_iff.1 (embed_mem_cell T (Set.Ico_subset_Icc_self hs) hu p
    fun j => Set.Ioo_subset_Icc_self (ht j))
  have hscale : ∀ (ρ : ℝ), 0 < ρ → ∀ j, |ρ * (2 * t j - 1)| < ρ := fun ρ hρ j => by
    have h := ht j
    rw [abs_mul, abs_of_pos hρ]
    exact mul_lt_of_lt_one_right hρ (abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩)
  refine mem_interior_iff.2 ⟨fun i => ?_, fun k => ?_, fun l => ?_⟩
  · have h₁ := hcell.1 i
    split_ifs at h₁ ⊢ with him
    · rcases lt_trichotomy (i : ℕ) b with hi | hi | hi
      · rw [embed_inl_of_lt hi]
        have h := ht (.inl ⟨i, hi⟩)
        exact ⟨mul_pos T.bound_pos h.1, mul_lt_of_lt_one_right T.bound_pos h.2⟩
      · refine ⟨h₁.1.lt_of_ne' (h0 i hi.ge him), ?_⟩
        rw [embed_inl_of_eq hi]
        exact mul_lt_of_lt_one_right T.bound_pos hs.2
      · refine ⟨h₁.1.lt_of_ne' (h0 i hi.le him), ?_⟩
        rw [embed_inl_of_gt hi]
        exact (abs_lt.1 (T.tube_lt _ _ (level_bottom_lt hi.le him)
          (fun k => (abs_coefficient_lt T.radius_pos ht k).le) _)).2
    · exact h₁
  · rw [embed_old]
    split_ifs with h₁ h₂ h₃
    · exact hscale _ T.bound_pos _
    · omega
    · exact T.tube_lt _ _ (level_bottom_lt (not_lt.1 h₁) h₃)
        (fun k => (abs_coefficient_lt T.radius_pos ht k).le) _
    · exact abs_coefficient_lt T.radius_pos ht k
  · rw [embed_new]
    split_ifs
    · exact hscale _ T.bound_pos _
    · exact hscale _ T.radius_pos _

/-- The permutohedron on the coordinates of the vertex `(0, …, 0)` is a point. -/
instance subsingleton_permutohedron_bottom :
    Subsingleton (permutohedron (dropped (bottom n) (bottom n))) := by
  refine ⟨fun p q => Subtype.ext (funext fun i => ?_)⟩
  have h : i ∉ dropped (bottom n) (bottom n) := by
    rw [dropped_self]
    exact Finset.notMem_empty i
  rw [p.2.1 i h, q.2.1 i h]

/-- The point of a cell determines the point of the tube. -/
theorem tube_eq_of_embed_eq {ε R s s' : ℝ} {p p' : permutohedron (dropped u (bottom n))}
    {t t' : SphereCoordinate b d e → ℝ} (h : embed J ε R s p t = embed J ε R s' p' t') :
    J.tube (cubeHom (toBottom u) p) (coefficient ε t) =
      J.tube (cubeHom (toBottom u) p') (coefficient ε t') := by
  ext κ
  rcases κ with i | k
  · by_cases hi : b < i
    · have h₁ := congrArg (fun a : FlowSpace fun i => d i + e i => a (.inl i)) h
      dsimp only at h₁
      rwa [embed_inl_of_gt hi, embed_inl_of_gt hi] at h₁
    · rw [(isBetween_tube_cubeHom p _).1 i fun h => hi h.1,
        (isBetween_tube_cubeHom p' _).1 i fun h => hi h.1]
  · by_cases hk : b ≤ k.1 ∧ k.1 < b + u.weight
    · have h₁ := congrArg
        (fun a : FlowSpace fun i => d i + e i => a (.inr ⟨k.1, Fin.castAdd _ k.2⟩)) h
      dsimp only at h₁
      rwa [embed_old, embed_old, if_neg (not_lt.2 hk.1), if_pos hk.2, if_neg (not_lt.2 hk.1),
        if_pos hk.2] at h₁
    · rw [(isBetween_tube_cubeHom p _).2 k hk, (isBetween_tube_cubeHom p' _).2 k hk]

/-- The point of a cell determines the number `s`, the point `p` and the point `t`. -/
theorem embed_injective (T : J.Thickening) (hN : b + u.weight ≤ N) {s s' : ℝ}
    (hu : u = bottom n → s = s') {p p' : permutohedron (dropped u (bottom n))}
    {t t' : SphereCoordinate b d e → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1)
    (ht' : ∀ j, t' j ∈ Set.Icc (0 : ℝ) 1)
    (h : embed J T.radius T.bound s p t = embed J T.radius T.bound s' p' t') :
    s = s' ∧ p = p' ∧ t = t' := by
  have hr := T.radius_pos
  have hb := T.bound_pos
  have hp : p = p' ∧ ∀ k : Σ i : Fin N, Fin (d i), b ≤ k.1 → (k.1 : ℕ) < b + u.weight →
      coefficient T.radius t k = coefficient T.radius t' k := by
    by_cases hu0 : u = bottom n
    · subst hu0
      refine ⟨Subsingleton.elim _ _, fun k hk hk' => ?_⟩
      rw [weight_bottom] at hk'
      omega
    · have hw : u.weight ≠ 0 := fun h => hu0 (Cube.eq_zero_of_weight_eq_zero h)
      obtain ⟨h₁, h₂⟩ := T.tube_injective (cubeHom (toBottom u) p) (cubeHom (toBottom u) p') _ _ rfl
        rfl (level_bottom_lt le_rfl (by omega)) (abs_coefficient_le hr ht)
        (abs_coefficient_le hr ht') (tube_eq_of_embed_eq h)
      refine ⟨?_, fun k hk hk' => h₂ k ?_ hk'⟩
      · have h₃ := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h₁).2)).2
        exact congrArg Prod.snd h₃
      · rw [FlowCategory.level, weight_bottom]
        exact hk
  refine ⟨?_, hp.1, funext fun j => ?_⟩
  · by_cases hu0 : u = bottom n
    · exact hu hu0
    · have hw : u.weight ≠ 0 := fun h => hu0 (Cube.eq_zero_of_weight_eq_zero h)
      obtain ⟨i, hi⟩ : ∃ i : Fin N, (i : ℕ) = b := ⟨⟨b, by omega⟩, rfl⟩
      have h₁ := congrArg (fun a : FlowSpace fun i => d i + e i => a (.inl i)) h
      dsimp only at h₁
      rw [embed_inl_of_eq hi, embed_inl_of_eq hi] at h₁
      exact mul_left_cancel₀ hb.ne' h₁
  · rcases j with ⟨i, hi⟩ | k | l
    · have h₁ := congrArg (fun a : FlowSpace fun i => d i + e i => a (.inl i)) h
      dsimp only at h₁
      rw [embed_inl_of_lt hi, embed_inl_of_lt hi] at h₁
      exact mul_left_cancel₀ hb.ne' h₁
    · have h₁ := congrArg
        (fun a : FlowSpace fun i => d i + e i => a (.inr ⟨k.1, Fin.castAdd _ k.2⟩)) h
      dsimp only at h₁
      rw [embed_old, embed_old] at h₁
      have h₂ : coefficient T.radius t k = coefficient T.radius t' k → t (.inr (.inl k)) =
          t' (.inr (.inl k)) := fun h => by
        have := mul_left_cancel₀ hr.ne' h
        linarith
      split_ifs at h₁ with h₃ h₄
      · have := mul_left_cancel₀ hb.ne' h₁
        linarith
      · exact h₂ (hp.2 k (not_lt.1 h₃) h₄)
      · exact h₂ h₁
    · have h₁ := congrArg
        (fun a : FlowSpace fun i => d i + e i => a (.inr ⟨l.1, Fin.natAdd _ l.2⟩)) h
      dsimp only at h₁
      rw [embed_new, embed_new] at h₁
      have h₂ : (if (l.1 : ℕ) < b + u.weight then T.bound else T.radius) ≠ 0 := by
        split_ifs
        · exact hb.ne'
        · exact hr.ne'
      have h₃ := mul_left_cancel₀ h₂ h₁
      linarith

/-- The old coordinates of a point of the larger space between two levels. -/
noncomputable def middle (a c : ℕ) (v : FlowSpace fun i => d i + e i) : FlowSpace d :=
  WithLp.toLp 2 (Sum.elim (fun i => if a < i ∧ i < c then v (.inl i) else 0)
    fun k => if a ≤ k.1 ∧ k.1 < c then v (.inr ⟨k.1, Fin.castAdd _ k.2⟩) else 0)

theorem continuous_middle (a c : ℕ) : Continuous (middle (d := d) (e := e) a c) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun κ => ?_)
  rcases κ with i | k
  · simp only [Sum.elim_inl]
    split_ifs
    · exact PiLp.continuous_apply 2 _ _
    · exact continuous_const
  · simp only [Sum.elim_inr]
    split_ifs
    · exact PiLp.continuous_apply 2 _ _
    · exact continuous_const

theorem isBetween_middle (a c : ℕ) (v : FlowSpace fun i => d i + e i) :
    (middle a c v).IsBetween a c :=
  ⟨fun _ hi => if_neg hi, fun _ hk => if_neg hk⟩

/-- The old coordinates of the point of a cell above the level `b` are those of the tube. -/
theorem middle_embed {ε R s : ℝ} {p : permutohedron (dropped u (bottom n))}
    {t : SphereCoordinate b d e → ℝ} : middle b (b + u.weight) (embed J ε R s p t) =
      J.tube (cubeHom (toBottom u) p) (coefficient ε t) := by
  ext κ
  rcases κ with i | k
  · by_cases hi : b < i ∧ i < b + u.weight
    · exact (if_pos hi).trans (embed_inl_of_gt hi.1)
    · exact (if_neg hi).trans ((isBetween_tube_cubeHom p _).1 i hi).symm
  · by_cases hk : b ≤ k.1 ∧ k.1 < b + u.weight
    · refine (if_pos hk).trans ((embed_old k).trans ?_)
      rw [if_neg (not_lt.2 hk.1), if_pos hk.2]
    · exact (if_neg hk).trans ((isBetween_tube_cubeHom p _).2 k hk).symm

/-- A point of a cell whose old coordinates above the level `b` are those of a point of the tube
belongs to a number `s`, to the point `p` and to a point `t`. -/
theorem exists_embed_eq {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) {a : FlowSpace fun i => d i + e i}
    (ha : a ∈ FlowSpace.cell _ ε R (b + u.weight)) {p : permutohedron (dropped u (bottom n))}
    {c : (Σ i : Fin N, Fin (d i)) → ℝ} (hc : ∀ k, |c k| ≤ ε)
    (h : J.tube (cubeHom (toBottom u) p) c = middle b (b + u.weight) a) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, (u = bottom n → s = 0) ∧ ∃ t : SphereCoordinate b d e → ℝ,
      (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) ∧ embed J ε R s p t = a := by
  rw [mem_cell_iff] at ha
  have hdiv : ∀ {x ρ : ℝ}, 0 < ρ → |x| ≤ ρ → (x / ρ + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    intro x ρ hρ hx
    have h₁ := abs_le.1 hx
    have h₂ : -1 ≤ x / ρ := by
      rw [le_div_iff₀ hρ]
      linarith
    have h₃ : x / ρ ≤ 1 := (div_le_one hρ).2 h₁.2
    constructor <;> linarith
  have hmul : ∀ {x ρ : ℝ}, 0 < ρ → ρ * (2 * ((x / ρ + 1) / 2) - 1) = x := fun hρ => by
    field_simp
    ring
  obtain ⟨s, hs, hs0, hsb⟩ : ∃ s ∈ Set.Icc (0 : ℝ) 1, (u = bottom n → s = 0) ∧
      ∀ i : Fin N, (i : ℕ) = b → R * s = a (.inl i) := by
    by_cases hb : b < N
    · have h₁ := ha.1 ⟨b, hb⟩
      refine ⟨a (.inl ⟨b, hb⟩) / R, ?_, fun hu => ?_, fun i hi => ?_⟩
      · split_ifs at h₁
        · exact ⟨div_nonneg h₁.1 hR.le, (div_le_one hR).2 h₁.2⟩
        · rw [h₁, zero_div]
          exact Set.left_mem_Icc.2 zero_le_one
      · rw [if_neg (by rw [hu, weight_bottom]; exact lt_irrefl _)] at h₁
        rw [h₁, zero_div]
      · rw [mul_div_cancel₀ _ hR.ne']
        exact congrArg (fun i => a (.inl i)) (Fin.ext hi.symm)
    · exact ⟨0, Set.left_mem_Icc.2 zero_le_one, fun _ => rfl, fun i hi => absurd (hi ▸ i.2) hb⟩
  obtain ⟨t, ht⟩ : ∃ t : SphereCoordinate b d e → ℝ, t = Sum.elim (fun i => a (.inl i.1) / R)
    (Sum.elim (fun k => if (k.1 : ℕ) < b then (a (.inr ⟨k.1, Fin.castAdd _ k.2⟩) / R + 1) / 2 else
      if (k.1 : ℕ) < b + u.weight then (c k / ε + 1) / 2 else
        (a (.inr ⟨k.1, Fin.castAdd _ k.2⟩) / ε + 1) / 2)
    fun l => (a (.inr ⟨l.1, Fin.natAdd _ l.2⟩) /
      (if (l.1 : ℕ) < b + u.weight then R else ε) + 1) / 2) := ⟨_, rfl⟩
  have htube : J.tube (cubeHom (toBottom u) p) (coefficient ε t) = middle b (b + u.weight) a := by
    rw [← h]
    refine J.tube_congr _ fun k hk hk' => ?_
    rw [FlowCategory.level, weight_bottom, add_zero] at hk
    rw [coefficient, ht]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [if_neg (not_lt.2 hk), if_pos (show (k.1 : ℕ) < b + u.weight from hk'), hmul hε]
  refine ⟨s, hs, hs0, t, ?_, ?_⟩
  · subst ht
    rintro (i | k | l)
    · have h₁ := ha.1 i.1
      rw [if_pos (i.2.trans_le (Nat.le_add_right _ _))] at h₁
      exact ⟨div_nonneg h₁.1 hR.le, (div_le_one hR).2 h₁.2⟩
    · simp only [Sum.elim_inl, Sum.elim_inr]
      have h₁ := ha.2.1 k
      split_ifs with h₂ h₃
      · exact hdiv hR (h₁.trans_eq (if_pos (h₂.trans_le (Nat.le_add_right _ _))))
      · exact hdiv hε (hc k)
      · exact hdiv hε (h₁.trans_eq (if_neg h₃))
    · simp only [Sum.elim_inr]
      refine hdiv ?_ (ha.2.2 l)
      split_ifs
      · exact hR
      · exact hε
  · refine ext_coordinates (fun i => ?_) (fun i j => ?_) fun i j => ?_
    · rcases lt_trichotomy (i : ℕ) b with hi | hi | hi
      · rw [embed_inl_of_lt hi, ht]
        exact mul_div_cancel₀ _ hR.ne'
      · rw [embed_inl_of_eq hi, hsb i hi]
      · rw [embed_inl_of_gt hi, htube]
        have h₁ := ha.1 i
        split_ifs at h₁ with h₂
        · exact if_pos ⟨hi, h₂⟩
        · exact (if_neg fun h => h₂ h.2).trans h₁.symm
    · refine (embed_old ⟨i, j⟩).trans ?_
      split_ifs with h₁ h₂
      · rw [ht]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [if_pos h₁, hmul hR]
      · rw [htube]
        exact if_pos ⟨not_lt.1 h₁, h₂⟩
      · rw [coefficient, ht]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [if_neg h₁, if_neg h₂, hmul hε]
    · subst ht
      refine (embed_new ⟨i, j⟩).trans (hmul ?_)
      split_ifs
      · exact hR
      · exact hε

/-- There is no vector between a level and itself. -/
theorem eq_zero_of_isBetween_self {a : ℕ} {v : FlowSpace d} (h : v.IsBetween a a) : v = 0 := by
  ext κ
  exact h.apply_eq_zero fun h => absurd h.2 (not_lt.2 h.1)

/-- A morphism of the cube flow category to the vertex `(0, …, 0)` is given by a point of a
permutohedron. -/
theorem eq_cubeHom (f : (FlowCategory.mk u PUnit.unit : CubeFlowCategory n) ⟶
    FlowCategory.mk (bottom n) PUnit.unit) : f = cubeHom (toBottom u) f.2 :=
  Prod.ext (Subsingleton.elim _ _) rfl

/-- The points of the cell near one that belongs to a point `t` in the interior of the cube belong
to such data, too. -/
theorem eventually_exists_embed_eq (T : J.Thickening) {s : ℝ}
    {p : permutohedron (dropped u (bottom n))} {t : SphereCoordinate b d e → ℝ}
    (ht : ∀ k, |coefficient T.radius t k| < T.radius) :
    ∀ᶠ a in 𝓝 (embed J T.radius T.bound s p t),
      a ∈ FlowSpace.cell _ T.radius T.bound (b + u.weight) → ∃ s' ∈ Set.Icc (0 : ℝ) 1,
        (u = bottom n → s' = 0) ∧ ∃ (p' : permutohedron (dropped u (bottom n)))
          (t' : SphereCoordinate b d e → ℝ), (∀ j, t' j ∈ Set.Icc (0 : ℝ) 1) ∧
            embed J T.radius T.bound s' p' t' = a := by
  by_cases hu : u = bottom n
  · refine Filter.Eventually.of_forall fun a ha => ?_
    obtain ⟨s', hs', hs0, t', ht', h⟩ := exists_embed_eq (J := J) (p := p) (c := 0) T.radius_pos
      T.bound_pos ha (fun k => by rw [Pi.zero_apply, abs_zero]; exact T.radius_pos.le) (by
        have hb : b + u.weight = b := by rw [hu, weight_bottom, add_zero]
        have h₁ := isBetween_tube_cubeHom (J := J) p 0
        have h₂ := isBetween_middle b (b + u.weight) a
        rw [hb] at h₁ h₂
        rw [hb, eq_zero_of_isBetween_self h₁, eq_zero_of_isBetween_self h₂])
    exact ⟨s', hs', hs0, p, t', ht', h⟩
  · have hw : u.weight ≠ 0 := fun h => hu (Cube.eq_zero_of_weight_eq_zero h)
    have h₁ := T.tube_surjective (cubeHom (toBottom u) p) (coefficient T.radius t)
      (level_bottom_lt le_rfl (by omega)) ht
    rw [← middle_embed (R := T.bound) (s := s)] at h₁
    filter_upwards [(continuous_middle b (b + u.weight)).continuousAt.eventually h₁] with a h₂ ha
    obtain ⟨f, c, hc, hf⟩ := h₂ (by
      rw [FlowCategory.level, weight_bottom]
      exact isBetween_middle b (b + u.weight) a) fun i => by
        change 0 ≤ if b < i ∧ i < b + u.weight then a (.inl i) else 0
        split_ifs with hi
        · have h := (ha i).1
          rw [if_pos hi.2] at h
          exact h.1
        · exact le_rfl
    rw [eq_cubeHom f] at hf
    obtain ⟨s', hs', hs0, t', ht', h⟩ := exists_embed_eq T.radius_pos T.bound_pos ha hc hf
    exact ⟨s', hs', hs0, f.2, t', ht', h⟩

/-- A composite in the cube flow category. -/
theorem tube_cubeHom_of_eq_glue (f : u ⟶ v) {p : permutohedron (dropped u v)}
    {q : permutohedron (dropped v (bottom n))} {c : permutohedron (dropped u (bottom n))}
    (hc : c.1 = glue (dropped u v) (dropped v (bottom n)) p q)
    (t : (Σ i : Fin N, Fin (d i)) → ℝ) : J.tube (cubeHom (toBottom u) c) t =
      J.tube (cubeHom f p) t + J.tube (cubeHom (toBottom v) q) t := by
  rw [← J.tube_comp]
  exact congrArg (fun m => J.tube m t) (Prod.ext (Subsingleton.elim _ _) (Subtype.ext hc))

/-- **The point of a cell over a facet of the permutohedron.**  If `c` is made up of `p` and `q`,
then the point of a cell that belongs to `c` and to a point in the little box of a morphism `m` over
`p` is glued by `m` to the point of a lower cell that belongs to `q`. -/
theorem embed_glue {κ : Shift (FlowCategory F) (FlowCategory.level b) e} {x y : FlowCategory F}
    (m : x ⟶ y) (hxy : y.vertex.weight < x.vertex.weight) {ε R : ℝ} (hR : R ≠ 0) {s : ℝ}
    (hs : y.vertex = bottom n → s = 0) {q : permutohedron (dropped y.vertex (bottom n))}
    {c : permutohedron (dropped x.vertex (bottom n))}
    (hc : c.1 = glue (dropped x.vertex y.vertex) (dropped y.vertex (bottom n)) m.2 q)
    (t : SphereCoordinate b d e → ℝ) (j : FlowCoordinate fun i => d i + e i) :
    embed J ε R s c (fun j => place ε R (κ.shift m) (b + y.vertex.weight) (b + x.vertex.weight) j
      (t j)) j = if y.level b ≤ j.level ∧ j.level < x.level b then
        ((J.pullback F).extend κ).tube m (fun k => embed J ε R s q t (.inr k)) j else
        embed J ε R s q t j := by
  have ha : b ≤ b + y.vertex.weight := Nat.le_add_right _ _
  have ham : b + y.vertex.weight < b + x.vertex.weight := Nat.add_lt_add_left hxy b
  change _ = if b + y.vertex.weight ≤ j.level ∧ j.level < b + x.vertex.weight then _ else _
  -- the old coordinates of the tube
  have hold : (J.pullback F).tube m (old fun k => embed J ε R s q t (.inr k)) =
      J.tube (cubeHom m.1.1 m.2) (coefficient ε t) := by
    refine (J.pullback F).tube_congr m fun k hk _ => ?_
    refine (embed_old k).trans ?_
    have hk : b + y.vertex.weight ≤ k.1 := hk
    rw [if_neg (by omega), if_neg (not_lt.2 hk)]
  have hp : (J.tube (cubeHom m.1.1 m.2) (coefficient ε t)).IsBetween (b + y.vertex.weight)
      (b + x.vertex.weight) := J.isBetween_tube (cubeHom m.1.1 m.2) _
  have hq := isBetween_tube_cubeHom (J := J) q (coefficient ε t)
  have hct : coefficient ε (fun j : SphereCoordinate b d e => place ε R (κ.shift m)
      (b + y.vertex.weight) (b + x.vertex.weight) j (t j)) = coefficient ε t := rfl
  rw [FlowFraming.tube_extend, hold]
  rcases j with i | ⟨i, j⟩
  · rw [join_inl]
    change _ = if b + y.vertex.weight ≤ i ∧ i < b + x.vertex.weight then _ else _
    rcases lt_trichotomy (i : ℕ) b with hi | hi | hi
    · rw [embed_inl_of_lt hi, embed_inl_of_lt hi, if_neg (by omega)]
      rfl
    · rw [embed_inl_of_eq hi, embed_inl_of_eq hi]
      split_ifs with h
      · rw [hs (Cube.eq_zero_of_weight_eq_zero (by omega)), mul_zero, hp.1 i (by omega)]
      · rfl
    · rw [embed_inl_of_gt hi, embed_inl_of_gt hi, hct, tube_cubeHom_of_eq_glue m.1.1 hc,
        PiLp.add_apply]
      split_ifs with h
      · rw [hq.1 i (by omega), add_zero]
      · rw [hp.1 i (by omega), zero_add]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [join_castAdd]
      change _ = if b + y.vertex.weight ≤ i ∧ i < b + x.vertex.weight then _ else _
      refine (embed_old ⟨i, j⟩).trans (Eq.trans ?_
        (if_congr Iff.rfl rfl (embed_old ⟨i, j⟩).symm))
      rw [hct, tube_cubeHom_of_eq_glue m.1.1 hc, PiLp.add_apply]
      dsimp only
      by_cases h : b + y.vertex.weight ≤ i ∧ i < b + x.vertex.weight
      · rw [if_pos h, if_neg (by omega), if_pos h.2, hq.2 ⟨i, j⟩ (by dsimp only; omega), add_zero]
      · rw [if_neg h, hp.2 ⟨i, j⟩ h, zero_add]
        split_ifs
        · rfl
        · rfl
        · omega
        · omega
        · rfl
    · rw [join_natAdd]
      change _ = if b + y.vertex.weight ≤ i ∧ i < b + x.vertex.weight then _ else _
      refine (embed_new ⟨i, j⟩).trans (Eq.trans ?_
        (if_congr Iff.rfl rfl (embed_new ⟨i, j⟩).symm))
      change _ = if _ then κ.shift m ⟨i, j⟩ + (if b + y.vertex.weight ≤ i ∧
        i < b + x.vertex.weight then embed J ε R s q t (.inr ⟨i, Fin.natAdd _ j⟩) else 0) else _
      dsimp only [place]
      by_cases h : b + y.vertex.weight ≤ i ∧ i < b + x.vertex.weight
      · rw [if_pos h, if_pos h, if_pos h, if_pos h.2, embed_new ⟨i, j⟩]
        dsimp only
        rw [if_neg (by omega)]
        field_simp
        ring
      · rw [if_neg h, if_neg h]
        split_ifs
        · rfl
        · omega
        · omega
        · rfl

/-- The points of the tube are continuous in the morphism and in the numbers. -/
theorem continuous_tube {C : Type*} [Category C] [∀ x y : C, TopologicalSpace (x ⟶ y)] {g : C → ℕ}
    (I : FlowFraming C g d) (x y : C) :
    Continuous fun q : (x ⟶ y) × ((Σ i : Fin N, Fin (d i)) → ℝ) => I.tube q.1 q.2 :=
  ((I.continuous_immersion x y).comp continuous_fst).add (continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp continuous_snd).smul
      ((I.continuous_frame x y k).comp continuous_fst))

/-- The point of a cell is continuous in its data. -/
theorem continuous_embed (ε R : ℝ) :
    Continuous fun q : ℝ × permutohedron (dropped u (bottom n)) × (SphereCoordinate b d e → ℝ) =>
      embed J ε R q.1 q.2.1 q.2.2 := by
  have ht : ∀ j, Continuous fun q : ℝ × permutohedron (dropped u (bottom n)) ×
      (SphereCoordinate b d e → ℝ) => q.2.2 j := fun j =>
    (continuous_apply j).comp (continuous_snd.comp continuous_snd)
  have hc : Continuous fun q : ℝ × permutohedron (dropped u (bottom n)) ×
      (SphereCoordinate b d e → ℝ) => coefficient ε q.2.2 := continuous_pi fun k =>
    continuous_const.mul ((continuous_const.mul (ht _)).sub continuous_const)
  have hp : Continuous fun q : ℝ × permutohedron (dropped u (bottom n)) ×
      (SphereCoordinate b d e → ℝ) => cubeHom (toBottom u) q.2.1 :=
    continuous_const.prodMk (continuous_fst.comp continuous_snd)
  have hJ := (continuous_tube J _ _).comp (hp.prodMk hc)
  refine continuous_join ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun κ => ?_))
    (continuous_pi fun l => continuous_const.mul ((continuous_const.mul (ht _)).sub
      continuous_const))
  rcases κ with i | k
  · simp only [Sum.elim_inl]
    split_ifs
    · exact continuous_const.mul (ht _)
    · exact continuous_const.mul continuous_fst
    · exact (PiLp.continuous_apply 2 _ _).comp hJ
  · simp only [Sum.elim_inr]
    split_ifs
    · exact continuous_const.mul ((continuous_const.mul (ht _)).sub continuous_const)
    · exact (PiLp.continuous_apply 2 _ _).comp hJ
    · exact (continuous_apply k).comp hc

end StatementNotions.KhovanovFlow
