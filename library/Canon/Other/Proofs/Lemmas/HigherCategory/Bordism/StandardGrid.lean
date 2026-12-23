import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Knots
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Transport

/-!
# Standardising families of intervals

A configuration of `k + 1` intervals contains the disjoint intervals between increasing knots,
two in each, depending continuously on it. Interpolating from the identity to the change of time
which sends the knots to equally spaced points gives a path of configurations, and of changes of
time, from the given configuration to a standard one, natural in the parameter.

## Main definitions

* `Canon.Bordism.IntervalFamily.timeMap`: the changes of time at a stage of the path.
* `Canon.Bordism.IntervalFamily.standardize`: the configurations at a stage of the path.
-/

open CategoryTheory Set
open scoped ContDiff

namespace Canon.Bordism

namespace IntervalFamily

variable {k l : ℕ}

/-- The index of the interval containing the node `r`. -/
def nodeIndex (r : Fin (2 * k + 2)) : Fin (k + 1) := ⟨r / 2, by omega⟩

/-- The nodes of a configuration: `2k + 2` increasing points, two in each interval. -/
noncomputable def node (I : IntervalFamily k l) (s : TopologicalSimplex l)
    (r : Fin (2 * k + 2)) : ℝ :=
  (1 - (r : ℕ) / (2 * k + 1 : ℕ)) * I.lo (nodeIndex r) s +
    (r : ℕ) / (2 * k + 1 : ℕ) * I.hi (nodeIndex r) s

theorem continuous_node (I : IntervalFamily k l) : Continuous (I.node) :=
  continuous_pi fun _ ↦ (continuous_const.mul (I.continuous_lo _)).add
    (continuous_const.mul (I.continuous_hi _))

theorem strictMono_node (I : IntervalFamily k l) (s : TopologicalSimplex l) :
    StrictMono (I.node s) := by
  refine Fin.strictMono_iff_lt_succ.2 fun r ↦ ?_
  have hlo := I.monotone_lo s (show nodeIndex r.castSucc ≤ nodeIndex r.succ from
    Nat.div_le_div_right (by simp))
  have hhi := I.monotone_hi s (show nodeIndex r.castSucc ≤ nodeIndex r.succ from
    Nat.div_le_div_right (by simp))
  have hlt := I.lo_lt_hi (nodeIndex r.succ) s
  have h1 : ((r : ℕ) : ℝ) + 1 ≤ (2 * k + 1 : ℕ) := by exact_mod_cast r.isLt
  have hpos : (0 : ℝ) < (2 * k + 1 : ℕ) := by positivity
  simp only [node, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  have hr₀ : (0 : ℝ) ≤ (r : ℕ) / (2 * k + 1 : ℕ) := by positivity
  have hr₁ : ((r : ℕ) : ℝ) / (2 * k + 1 : ℕ) ≤ 1 := (div_le_one hpos).2 (by linarith)
  have hd : ((r : ℕ) + 1 : ℝ) / (2 * k + 1 : ℕ) =
      (r : ℕ) / (2 * k + 1 : ℕ) + 1 / (2 * k + 1 : ℕ) := add_div _ _ _
  have he : (0 : ℝ) < 1 / (2 * k + 1 : ℕ) := by positivity
  push_cast at *
  rw [hd]
  nlinarith

theorem node_zero (I : IntervalFamily k l) (s : TopologicalSimplex l) :
    I.node s 0 = I.lo 0 s := by
  simp [node, nodeIndex]

theorem node_last (I : IntervalFamily k l) (s : TopologicalSimplex l) :
    I.node s (Fin.last _) = I.hi (Fin.last k) s := by
  have h : nodeIndex (k := k) (Fin.last _) = Fin.last k := Fin.ext (by simp [nodeIndex]; omega)
  simp only [node, h, Fin.val_last]
  rw [div_self (by positivity)]
  ring

/-- The node at the left end of the `j`-th standard interval. -/
def leftNode (j : Fin (k + 1)) : Fin (2 * k + 2) := ⟨2 * j, by omega⟩

/-- The node at the right end of the `j`-th standard interval. -/
def rightNode (j : Fin (k + 1)) : Fin (2 * k + 2) := ⟨2 * j + 1, by omega⟩

theorem node_mem_Icc (I : IntervalFamily k l) (s : TopologicalSimplex l)
    (r : Fin (2 * k + 2)) :
    I.node s r ∈ Icc (I.lo (nodeIndex r) s) (I.hi (nodeIndex r) s) := by
  have hpos : (0 : ℝ) < (2 * k + 1 : ℕ) := by positivity
  have h₀ : (0 : ℝ) ≤ (r : ℕ) / (2 * k + 1 : ℕ) := by positivity
  have h₁ : ((r : ℕ) : ℝ) / (2 * k + 1 : ℕ) ≤ 1 := (div_le_one hpos).2
    (Nat.cast_le.2 (Nat.le_of_lt_succ r.isLt))
  have := (I.lo_lt_hi (nodeIndex r) s).le
  constructor <;> simp only [node] <;> nlinarith

theorem nodeIndex_leftNode (j : Fin (k + 1)) : nodeIndex (leftNode j) = j :=
  Fin.ext (by simp [nodeIndex, leftNode])

theorem nodeIndex_rightNode (j : Fin (k + 1)) : nodeIndex (rightNode j) = j :=
  Fin.ext (by simp [nodeIndex, rightNode]; omega)

variable (I : IntervalFamily k l) (u : C(TopologicalSimplex l, unitInterval))

/-- The change of time at the stage `u` of the standardising. -/
noncomputable def timeMap (q : ℝ × TopologicalSimplex l) : ℝ :=
  (1 - (u q.2 : ℝ)) * q.1 + (u q.2 : ℝ) * knotMap (I.node q.2) q.1

theorem isSmoothAlongFibres_timeMap : IsSmoothAlongFibres (I.timeMap u) univ := by
  have hu : Continuous fun s ↦ (u s : ℝ) := continuous_subtype_val.comp u.continuous
  have h₁ : IsSmoothAlongFibres
      (fun q : ℝ × TopologicalSimplex l ↦ (1 - (u q.2 : ℝ)) * q.1) univ :=
    IsSmoothAlongFibres.of_contDiff_param (g := fun x : ℝ × ℝ ↦ (1 - x.2) * x.1) (by fun_prop)
      hu univ
  have hmul : IsSmoothAlongFibres
      (fun q : ℝ × TopologicalSimplex l ↦ (u q.2 : ℝ) * q.1) univ :=
    IsSmoothAlongFibres.of_contDiff_param (g := fun x : ℝ × ℝ ↦ x.2 * x.1) (by fun_prop) hu univ
  exact h₁.add ((hmul.comp (isSmoothAlongFibres_knotMap I.continuous_node I.strictMono_node)
    isOpen_univ isOpen_univ (mapsTo_univ _ _)).congr isOpen_univ fun q _ ↦ rfl)

theorem deriv_timeMap_pos (t : ℝ) (s : TopologicalSimplex l) :
    0 < deriv (fun r ↦ I.timeMap u (r, s)) t := by
  have hg : DifferentiableAt ℝ (knotMap (I.node s)) t :=
    ((contDiff_knotMap _).differentiable (by simp)) t
  have h : HasDerivAt (fun r ↦ (1 - (u s : ℝ)) * r + (u s : ℝ) * knotMap (I.node s) r)
      ((1 - (u s : ℝ)) + u s * deriv (knotMap (I.node s)) t) t :=
    (((hasDerivAt_id t).const_mul _).congr_deriv (mul_one _)).add (hg.hasDerivAt.const_mul _)
  rw [show (fun r ↦ I.timeMap u (r, s)) =
    fun r ↦ (1 - (u s : ℝ)) * r + (u s : ℝ) * knotMap (I.node s) r from rfl, h.deriv]
  have hp := deriv_knotMap_pos (I.strictMono_node s) t
  rcases (u s).2.2.lt_or_eq with h | h
  · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg (u s).2.1 hp.le)
  · simp [h, hp]

theorem strictMono_timeMap (s : TopologicalSimplex l) : StrictMono fun t ↦ I.timeMap u (t, s) :=
  strictMono_of_deriv_pos (I.deriv_timeMap_pos u · s)

theorem continuous_timeMap {t : TopologicalSimplex l → ℝ} (ht : Continuous t) :
    Continuous fun s ↦ I.timeMap u (t s, s) :=
  (continuousOn_univ.1 (I.isSmoothAlongFibres_timeMap u).continuousOn).comp
    (ht.prodMk continuous_id)

/-- The left end point in the original line of the `j`-th interval at the stage `u`. -/
noncomputable def preLo (j : Fin (k + 1)) (s : TopologicalSimplex l) : ℝ :=
  (1 - (u s : ℝ)) * I.lo j s + (u s : ℝ) * I.node s (leftNode j)

/-- The right end point in the original line of the `j`-th interval at the stage `u`. -/
noncomputable def preHi (j : Fin (k + 1)) (s : TopologicalSimplex l) : ℝ :=
  (1 - (u s : ℝ)) * I.hi j s + (u s : ℝ) * I.node s (rightNode j)

/-- The configuration at the stage `u` of the standardising. -/
noncomputable def standardize : IntervalFamily k l where
  lo j s := I.timeMap u (I.preLo u j s, s)
  hi j s := I.timeMap u (I.preHi u j s, s)
  continuous_lo j := by
    refine I.continuous_timeMap u ?_
    have hu : Continuous fun s ↦ (u s : ℝ) := continuous_subtype_val.comp u.continuous
    exact ((continuous_const.sub hu).mul (I.continuous_lo j)).add
      (hu.mul ((continuous_apply _).comp I.continuous_node))
  continuous_hi j := by
    refine I.continuous_timeMap u ?_
    have hu : Continuous fun s ↦ (u s : ℝ) := continuous_subtype_val.comp u.continuous
    exact ((continuous_const.sub hu).mul (I.continuous_hi j)).add
      (hu.mul ((continuous_apply _).comp I.continuous_node))
  lo_lt_hi j s := by
    refine I.strictMono_timeMap u s (a := I.preLo u j s) (b := I.preHi u j s) ?_
    have h₁ := I.lo_lt_hi j s
    have h₂ := (I.strictMono_node s)
      (show leftNode j < rightNode j from Fin.lt_def.2 (Nat.lt_succ_self _))
    simp only [preLo, preHi]
    rcases eq_or_lt_of_le (u s).2.2 with h | h
    · rw [h]; simpa using h₂
    · nlinarith [(u s).2.1]
  monotone_lo s i j h := by
    refine (I.strictMono_timeMap u s).monotone ?_
    have h₁ := I.monotone_lo s h
    have h₂ := ((I.strictMono_node s)).monotone
      (show leftNode i ≤ leftNode j from Nat.mul_le_mul_left 2 h)
    simp only [preLo]
    nlinarith [(u s).2.1, (u s).2.2]
  monotone_hi s i j h := by
    refine (I.strictMono_timeMap u s).monotone ?_
    have h₁ := I.monotone_hi s h
    have h₂ := ((I.strictMono_node s)).monotone
      (show rightNode i ≤ rightNode j from Nat.succ_le_succ (Nat.mul_le_mul_left 2 h))
    simp only [preHi]
    nlinarith [(u s).2.1, (u s).2.2]

/-- The times over the standardised intervals come from times over the original intervals. -/
theorem mem_Icc_of_timeMap_mem (j : Fin (k + 1)) {s : TopologicalSimplex l} {t : ℝ}
    (ht : I.timeMap u (t, s) ∈ Icc ((I.standardize u).lo j s) ((I.standardize u).hi j s)) :
    t ∈ Icc (I.lo j s) (I.hi j s) := by
  have h₁ := (I.strictMono_timeMap u s).le_iff_le.1 ht.1
  have h₂ := (I.strictMono_timeMap u s).le_iff_le.1 ht.2
  have hl := (I.node_mem_Icc s (leftNode j)).1
  have hr := (I.node_mem_Icc s (rightNode j)).2
  rw [nodeIndex_leftNode] at hl
  rw [nodeIndex_rightNode] at hr
  simp only [preLo, preHi] at h₁ h₂
  constructor <;> nlinarith [(u s).2.1, (u s).2.2]

theorem standardize_lo_zero (s : TopologicalSimplex l) :
    (I.standardize u).lo 0 s = I.timeMap u (I.lo 0 s, s) := by
  refine congrArg (fun t ↦ I.timeMap u (t, s)) ?_
  have : leftNode (0 : Fin (k + 1)) = 0 := rfl
  rw [preLo, this, node_zero]
  ring

theorem standardize_hi_last (s : TopologicalSimplex l) :
    (I.standardize u).hi (Fin.last k) s = I.timeMap u (I.hi (Fin.last k) s, s) := by
  refine congrArg (fun t ↦ I.timeMap u (t, s)) ?_
  have : rightNode (Fin.last k) = Fin.last (2 * k + 1) := rfl
  rw [preHi, this, node_last]
  ring

/-- Before the standardising starts the map of the line is the identity. -/
theorem timeMap_of_eq_zero {s : TopologicalSimplex l} (h : u s = 0) (t : ℝ) :
    I.timeMap u (t, s) = t := by
  simp [timeMap, h]

/-- The standard configuration `[2j / (2k + 1), (2j + 1) / (2k + 1)]`. -/
noncomputable def standard (k l : ℕ) : IntervalFamily k l where
  lo j _ := ((2 * j : ℕ) : ℝ) / ((2 * k : ℕ) + 1)
  hi j _ := ((2 * j + 1 : ℕ) : ℝ) / ((2 * k : ℕ) + 1)
  continuous_lo _ := continuous_const
  continuous_hi _ := continuous_const
  lo_lt_hi _ _ := div_lt_div_of_pos_right (Nat.cast_lt.2 (Nat.lt_succ_self _)) (by positivity)
  monotone_lo _ _ _ h := div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.mul_le_mul_left 2 h))
    (by positivity)
  monotone_hi _ _ _ h := div_le_div_of_nonneg_right
    (Nat.cast_le.2 (Nat.succ_le_succ (Nat.mul_le_mul_left 2 h))) (by positivity)

theorem standardize_eq_self (h : ∀ s, u s = 0) : I.standardize u = I := by
  ext j s <;> simp [standardize, timeMap, preLo, preHi, h s]

theorem standardize_eq_standard (h : ∀ s, u s = 1) : I.standardize u = standard k l := by
  ext j s <;>
    simp [standardize, timeMap, preLo, preHi, h s, knotMap_knot (I.strictMono_node s), standard,
      leftNode, rightNode]

end IntervalFamily

variable {n l : ℕ} {k : Fin n → ℕ}

/-- The standardised grid. -/
noncomputable def IntervalGrid.standardize (I : IntervalGrid k l)
    (u : C(TopologicalSimplex l, unitInterval)) : IntervalGrid k l :=
  fun i ↦ (I i).standardize u

end Canon.Bordism
