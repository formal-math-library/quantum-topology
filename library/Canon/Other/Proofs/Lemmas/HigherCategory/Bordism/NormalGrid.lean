import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Restrict
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.StandardGrid

/-!
# Normal grids and their shrinkings

For the Segal condition in a direction `i` at a marked interval a grid is normal when it is standard
in the other directions and the marked interval is `[0, 1]`. Pulling the ends of all intervals
towards each other by up to a quarter gives a path of finer grids, commuting with reindexing.

## Main definitions

* `Canon.Bordism.IntervalGrid.shrink`: the intervals pulled in by `u / 4` of their lengths.
* `Canon.Bordism.IntervalGrid.IsNormal`: grids normal at a marked interval in a direction.
* `Canon.Bordism.IntervalGrid.comap`: grids pulled back along continuous maps of parameters.
-/

open CategoryTheory Set

namespace Canon.Bordism

variable {n l : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}

/-- The intervals of a family pulled in by `u / 4` of their lengths at both ends. -/
noncomputable def IntervalFamily.shrink {k : ℕ} (I : IntervalFamily k l)
    (u : C(TopologicalSimplex l, unitInterval)) : IntervalFamily k l where
  lo t s := (1 - (u s : ℝ) / 4) * I.lo t s + (u s : ℝ) / 4 * I.hi t s
  hi t s := (1 - (u s : ℝ) / 4) * I.hi t s + (u s : ℝ) / 4 * I.lo t s
  continuous_lo t := by
    have h₁ := I.continuous_lo t
    have h₂ := I.continuous_hi t
    have h₃ : Continuous fun s ↦ (u s : ℝ) := continuous_subtype_val.comp u.continuous
    fun_prop
  continuous_hi t := by
    have h₁ := I.continuous_lo t
    have h₂ := I.continuous_hi t
    have h₃ : Continuous fun s ↦ (u s : ℝ) := continuous_subtype_val.comp u.continuous
    fun_prop
  lo_lt_hi t s := by
    nlinarith [I.lo_lt_hi t s, (u s).2.1, (u s).2.2]
  monotone_lo s t t' h := by
    have h₁ := mul_le_mul_of_nonneg_left (I.monotone_lo s h)
      (show (0 : ℝ) ≤ 1 - (u s : ℝ) / 4 by linarith [(u s).2.2])
    have h₂ := mul_le_mul_of_nonneg_left (I.monotone_hi s h)
      (show (0 : ℝ) ≤ (u s : ℝ) / 4 by linarith [(u s).2.1])
    linarith
  monotone_hi s t t' h := by
    have h₁ := mul_le_mul_of_nonneg_left (I.monotone_hi s h)
      (show (0 : ℝ) ≤ 1 - (u s : ℝ) / 4 by linarith [(u s).2.2])
    have h₂ := mul_le_mul_of_nonneg_left (I.monotone_lo s h)
      (show (0 : ℝ) ≤ (u s : ℝ) / 4 by linarith [(u s).2.1])
    linarith

theorem IntervalFamily.lo_le_shrink {k : ℕ} (I : IntervalFamily k l)
    (u : C(TopologicalSimplex l, unitInterval)) (t : Fin (k + 1)) (s : TopologicalSimplex l) :
    I.lo t s ≤ (I.shrink u).lo t s ∧ (I.shrink u).hi t s ≤ I.hi t s := by
  simp only [shrink]
  constructor <;> nlinarith [I.lo_lt_hi t s, (u s).2.1, (u s).2.2]

namespace IntervalGrid

/-- All intervals of a grid pulled in by `u / 4` of their lengths at both ends. -/
noncomputable def shrink (I : IntervalGrid k l) (u : C(TopologicalSimplex l, unitInterval)) :
    IntervalGrid k l :=
  fun i ↦ (I i).shrink u

theorem refines_shrink (I : IntervalGrid k l) (u : C(TopologicalSimplex l, unitInterval)) :
    (I.shrink u).Refines I (ContinuousMap.id _) :=
  fun i j s ↦ ⟨j, (I i).lo_le_shrink u j s⟩

/-- Shrinking commutes with reindexing. -/
theorem shrink_reindex (I : IntervalGrid k b.len) (u : C(TopologicalSimplex b.len, unitInterval))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    (I.shrink u).reindex g f = (I.reindex g f).shrink (u.comp (TopologicalSimplex.map f)) :=
  rfl

theorem shrink_eq_self (I : IntervalGrid k l) {u : C(TopologicalSimplex l, unitInterval)}
    (hu : ∀ s, (u s : ℝ) = 0) : I.shrink u = I := by
  funext i
  ext t s <;> simp [shrink, IntervalFamily.shrink, hu]

/-- A grid is normal at the `t`-th interval in the direction `i` when this is `[0, 1]` and all
other directions carry the standard intervals. -/
def IsNormal (I : IntervalGrid k l) (i : Fin n) (t : Fin (k i + 1)) : Prop :=
  (∀ j, j ≠ i → I j = IntervalFamily.standard (k j) l) ∧
    ∀ s, (I i).lo t s = 0 ∧ (I i).hi t s = 1

/-- Where the level in direction `i` is `0` all normal grids have the same intervals at all
parameters. -/
theorem IsNormal.lo_hi_eq {l' : ℕ} {i : Fin n} {I : IntervalGrid k l}
    {I' : IntervalGrid k l'} {t t' : Fin (k i + 1)} (h : I.IsNormal i t) (h' : I'.IsNormal i t')
    (hk : k i = 0) (j : Fin n) (e : Fin (k j + 1)) (s : TopologicalSimplex l)
    (s' : TopologicalSimplex l') : (I j).lo e s = (I' j).lo e s' ∧ (I j).hi e s =
        (I' j).hi e s' := by
  rcases eq_or_ne j i with rfl | hj
  · have hsub : ∀ e' : Fin (k j + 1), e' = e := fun e' ↦ Fin.ext (by omega)
    obtain ⟨h₁, h₂⟩ := h.2 s
    obtain ⟨h₃, h₄⟩ := h'.2 s'
    rw [hsub t] at h₁ h₂
    rw [hsub t'] at h₃ h₄
    exact ⟨h₁.trans h₃.symm, h₂.trans h₄.symm⟩
  · rw [h.1 j hj, h'.1 j hj]
    exact ⟨rfl, rfl⟩

/-- A grid pulled back along a continuous map of parameters. -/
def comap {l' : ℕ} (I : IntervalGrid k l)
    (c : C(TopologicalSimplex l', TopologicalSimplex l)) : IntervalGrid k l' := fun j ↦
  { lo := fun t ↦ (I j).lo t ∘ c
    hi := fun t ↦ (I j).hi t ∘ c
    continuous_lo := fun t ↦ ((I j).continuous_lo t).comp c.continuous
    continuous_hi := fun t ↦ ((I j).continuous_hi t).comp c.continuous
    lo_lt_hi := fun t _ ↦ (I j).lo_lt_hi t _
    monotone_lo := fun _ ↦ (I j).monotone_lo _
    monotone_hi := fun _ ↦ (I j).monotone_hi _ }

/-- A pulled back grid refines the grid. -/
theorem refines_comap {l' : ℕ} (I : IntervalGrid k l)
    (c : C(TopologicalSimplex l', TopologicalSimplex l)) : (I.comap c).Refines I c :=
  fun _ t _ ↦ ⟨t, le_rfl, le_rfl⟩

/-- Pulling back commutes with reindexing the intervals. -/
theorem comap_reindex_id (I : IntervalGrid k b.len)
    (g : ∀ j, Fin (k' j + 1) →o Fin (k j + 1))
    (c : C(TopologicalSimplex a.len, TopologicalSimplex b.len)) :
    (I.reindex g (𝟙 b)).comap c = (I.comap c).reindex g (𝟙 a) := by
  funext j
  ext t s <;> simp [comap, reindex, IntervalFamily.reindex]

/-- Pulling back keeps normal grids normal. -/
theorem IsNormal.comap {l' : ℕ} {i : Fin n} {I : IntervalGrid k l} {t : Fin (k i + 1)}
    (h : I.IsNormal i t) (c : C(TopologicalSimplex l', TopologicalSimplex l)) :
    (I.comap c).IsNormal i t := by
  refine ⟨fun j hj ↦ ?_, fun s ↦ h.2 (c s)⟩
  ext e s
  · exact congrArg (fun J : IntervalFamily _ _ ↦ J.lo e (c s)) (h.1 j hj)
  · exact congrArg (fun J : IntervalFamily _ _ ↦ J.hi e (c s)) (h.1 j hj)

end IntervalGrid

end Canon.Bordism
