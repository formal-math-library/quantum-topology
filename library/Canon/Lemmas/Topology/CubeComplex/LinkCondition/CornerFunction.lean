/-
Lipschitz functions near the vertices of a cube complex.
-/
import Canon.Lemmas.Topology.CubeComplex.LengthMetric
import Canon.Lemmas.Topology.CubeComplex.LinkCondition.Corner

/-!
# Functions near a vertex of a cube complex

A function of the coordinates at the corners of the cubes that is compatible with faces and does
not increase distances on each cube gives lower bounds for the length metric near the vertices,
because a short string of points in cubes never leaves the cubes at the vertex.

## Main definitions

* `CubeComplex.CornerFunction K`: a compatible function that does not increase distances.

## Main results

* `CubeComplex.CornerFunction.ofReal_le_edist`: the lower bound.
-/

noncomputable section

universe u

namespace CubeComplex

/-- Less than halfway from an end the end is determined. -/
theorem eq_of_turn_eq {a b : Bool} {s t : unitInterval} (hs : (s : ℝ) < 1 / 2)
    (ht : (t : ℝ) < 1 / 2) (h : turn a s = turn b t) : a = b ∧ s = t := by
  have hv := congrArg Subtype.val h
  rw [coe_turn, coe_turn] at hv
  cases a <;> cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hv
  · exact ⟨rfl, Subtype.ext hv⟩
  · linarith
  · linarith
  · exact ⟨rfl, Subtype.ext (by linarith)⟩

/-- The coordinates on a face are bounded by those on another cube with this face. -/
theorem extend_lt_of_extend_lt {l m n : ℕ} {ι : Fin m ↪ Fin n} {ι' : Fin m ↪ Fin l} {w : Cube m}
    {ρ : ℝ} (hρ : 0 < ρ) (h : ∀ i, ((Function.extend ι w (0 : Cube n) i : unitInterval) : ℝ) < ρ)
    (j : Fin l) : ((Function.extend ι' w (0 : Cube l) j : unitInterval) : ℝ) < ρ := by
  by_cases hj : j ∈ Set.range ι'
  · obtain ⟨i, rfl⟩ := hj
    have := h (ι i)
    rw [ι.injective.extend_apply] at this
    rwa [ι'.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hj]
    exact hρ

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X)

/-- A function of the points of the cubes, in the coordinates of their corners, that is the same on
a face as on the cube and does not increase distances. -/
structure CornerFunction where
  /-- The function in the coordinates of a corner. -/
  toFun {n : ℕ} : K.cell n → (Fin n → Bool) → Cube n → ℝ
  face {m n : ℕ} {e : K.cell n} {c : Fin n → Bool} {ι : Fin m ↪ Fin n} {e₀ : K.cell m}
    {c₀ : Fin m → Bool} : K.IsCornerFace e c ι e₀ c₀ →
      ∀ y, toFun e c (Function.extend ι y 0) = toFun e₀ c₀ y
  sq_sub_le {n : ℕ} (e : K.cell n) (c : Fin n → Bool) (x y : Cube n) :
    (toFun e c x - toFun e c y) ^ 2 ≤ ∑ i, ((x i : ℝ) - y i) ^ 2

namespace CornerFunction

variable {K} (F : K.CornerFunction) {m n : ℕ} {e : K.cell n} {c : Fin n → Bool} {x : Cube n}

/-- The function does not depend on the cube and the corner near which a point is seen. -/
theorem eq_of_fromCorner_eq {e' : K.cell m} {c' : Fin m → Bool} {y : Cube m}
    (hx : ∀ i, (x i : ℝ) < 1 / 2) (hy : ∀ i, (y i : ℝ) < 1 / 2)
    (h : K.fromCorner e c x = K.fromCorner e' c' y) : F.toFun e c x = F.toFun e' c' y := by
  obtain ⟨l, e₀, c₀, w, ι, c'', ι', hw, h1, h2, rfl, h3⟩ :=
    exists_cornerFace_of_eq (fun i => (hx i).trans (by norm_num)) h
  have hj := fun j => eq_of_turn_eq (hy j) (extend_lt_of_extend_lt one_half_pos hx j)
    (congrFun h3 j)
  obtain rfl : c' = c'' := funext fun j => (hj j).1
  rw [show y = Function.extend ι' w 0 from funext fun j => (hj j).2, F.face h1, F.face h2]

/-- A short string of points stays near the corner, and the function changes by at most its
length. -/
theorem exists_of_chain {ρ L : ℝ} {p q : K.LengthSpace}
    (h : Metric.Glued.Chain K.euclideanMap p q L) (hρ : 0 < ρ) (hL : ρ + L ≤ 1 / 2)
    (hx : ∀ i, (x i : ℝ) < ρ) (hp : K.fromCorner e c x = p) :
    ∃ (m : ℕ) (e' : K.cell m) (c' : Fin m → Bool) (y : Cube m), K.fromCorner e' c' y = q ∧
      (∀ i, (y i : ℝ) < ρ + L) ∧ |F.toFun e c x - F.toFun e' c' y| ≤ L := by
  induction h with
  | refl => exact ⟨n, e, c, x, hp, by simpa using hx, by simp⟩
  | @step L f p' q' h ih =>
    have hd := dist_nonneg (x := p') (y := q')
    obtain ⟨m, e', c', y, hy, hyL, hF⟩ := ih (by linarith)
    obtain ⟨l, e₀, c₀, w, ι, c'', ι', hw, h1, h2, rfl, h3⟩ :=
      exists_cornerFace_of_eq (e' := f.2) (p := p'.ofLp) (fun i => by linarith [hyL i]) hy
    have hpq : ∀ j, |((Function.extend ι' w (0 : Cube f.1) j : unitInterval) : ℝ) -
        turn (c'' j) (q' j)| = |(p' j : ℝ) - q' j| := fun j => by
      rw [congrFun h3 j, ← abs_turn_sub (c'' j), turn_turn]
    have hsum : ∑ j, (((Function.extend ι' w (0 : Cube f.1) j : unitInterval) : ℝ) -
        turn (c'' j) (q' j)) ^ 2 = dist p' q' ^ 2 := by
      rw [EuclideanCube.sq_dist_eq]
      exact Finset.sum_congr rfl fun j _ => sq_eq_sq_iff_abs_eq_abs _ _ |>.2 (hpq j)
    refine ⟨f.1, f.2, c'', fun j => turn (c'' j) (q' j), ?_, fun j => ?_, ?_⟩
    · simp only [fromCorner, turn_turn]
      rfl
    · have h4 : |((Function.extend ι' w (0 : Cube f.1) j : unitInterval) : ℝ) -
          turn (c'' j) (q' j)| ≤ dist p' q' :=
        abs_le_of_sq_le_sq (hsum ▸ Finset.single_le_sum (f := fun j =>
          (((Function.extend ι' w (0 : Cube f.1) j : unitInterval) : ℝ) - turn (c'' j) (q' j)) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ j)) hd
      have h5 := extend_lt_of_extend_lt (ι' := ι') (by linarith [h.nonneg]) hyL j
      linarith [(abs_le.1 h4).1]
    · have h4 : |F.toFun f.2 c'' (Function.extend ι' w 0) -
          F.toFun f.2 c'' fun j => turn (c'' j) (q' j)| ≤ dist p' q' :=
        abs_le_of_sq_le_sq ((F.sq_sub_le _ _ _ _).trans hsum.le) hd
      rw [F.face h1, ← F.face h2] at hF
      exact (abs_sub_le _ _ _).trans (add_le_add hF h4)

/-- **Lower bounds for the length metric near a vertex.** -/
theorem ofReal_le_edist {e' : K.cell m} {c' : Fin m → Bool} {y : Cube m} {d : ℝ}
    (hx : ∀ i, (x i : ℝ) < 1 / 4) (hy : ∀ i, (y i : ℝ) < 1 / 4) (hd : d ≤ 1 / 4)
    (h : d ≤ |F.toFun e c x - F.toFun e' c' y|) {p q : K.LengthSpace}
    (hp : K.fromCorner e c x = p) (hq : K.fromCorner e' c' y = q) :
    ENNReal.ofReal d ≤ edist p q := by
  refine le_iInf₂ fun L hL => ENNReal.ofReal_le_ofReal ?_
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨l, e'', c'', z, hz, hzL, hF⟩ := F.exists_of_chain hL (by norm_num) (by linarith) hx hp
  rw [F.eq_of_fromCorner_eq (fun i => by linarith [hzL i]) (fun i => by linarith [hy i])
    (hz.trans hq.symm)] at hF
  linarith

end CornerFunction

end CubeComplex
