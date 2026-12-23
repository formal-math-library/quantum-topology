/-
The length metric of a cube complex.
-/
import Canon.Lemmas.Geometry.Metric.GluedDistance
import Canon.Lemmas.Topology.CubeComplex.Subcube
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# The length metric of a cube complex

The cubes are unit cubes in a Euclidean space.  The length of a chain of points, any two consecutive
ones of which lie in one cube, is the sum of their distances in these cubes, and the distance of two
points of the complex is the infimum of the lengths of the chains between them.  It is infinite when
there are none.

## Main definitions

* `RefinedNotions.CubeMetric.LengthSpace K`: the points of the complex with this distance.
-/

open Set Metric CubeComplex

universe u

namespace RefinedNotions.CubeMetric

section Cube

/-- The cube `[0,1]ⁿ` with the Euclidean distance. -/
abbrev EuclideanCube (n : ℕ) : Type := PiLp 2 fun _ : Fin n => unitInterval

variable {m n : ℕ}

/-- The Euclidean distance of two points of a cube. -/
noncomputable def cubeDist (z w : Cube n) : ℝ :=
  dist (WithLp.toLp 2 z : EuclideanCube n) (WithLp.toLp 2 w)

theorem cubeDist_nonneg (z w : Cube n) : 0 ≤ cubeDist z w :=
  dist_nonneg

theorem cubeDist_self (z : Cube n) : cubeDist z z = 0 :=
  dist_self _

theorem cubeDist_comm (z w : Cube n) : cubeDist z w = cubeDist w z :=
  dist_comm _ _

theorem cubeDist_triangle (z w u : Cube n) : cubeDist z u ≤ cubeDist z w + cubeDist w u :=
  dist_triangle _ _ _

theorem sq_cubeDist (z w : Cube n) : cubeDist z w ^ 2 = ∑ i, ((z i : ℝ) - w i) ^ 2 := by
  rw [cubeDist, PiLp.dist_eq_sum (by norm_num), ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.sum_nonneg fun i _ => by positivity)]
  simp [Subtype.dist_eq, Real.dist_eq]

theorem abs_sub_le_cubeDist (z w : Cube n) (i : Fin n) : |(z i : ℝ) - w i| ≤ cubeDist z w :=
  PiLp.dist_apply_le (WithLp.toLp 2 z) (WithLp.toLp 2 w) i

/-- The middle of two points of a cube. -/
noncomputable def cubeMid (z w : Cube n) : Cube n :=
  fun i => ⟨((z i : ℝ) + w i) / 2, by linarith [(z i).2.1, (w i).2.1],
    by linarith [(z i).2.2, (w i).2.2]⟩

/-- The inclusion of a subcube is an isometry. -/
theorem cubeDist_apply (φ : Subcube m n) (z w : Cube m) :
    cubeDist (φ.apply z) (φ.apply w) = cubeDist z w := by
  refine (sq_eq_sq₀ (cubeDist_nonneg _ _) (cubeDist_nonneg _ _)).1 ?_
  rw [sq_cubeDist, sq_cubeDist]
  refine (Fintype.sum_of_injective φ.free φ.free.injective _ _ (fun j hj => ?_) fun i => ?_).symm
  · simp [φ.apply_fixed _ hj]
  · rw [φ.apply_free, φ.apply_free]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).2 (abs_turn_sub _ _ _).symm

end Cube

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X}

/-- The points of a cube complex with the length metric. -/
def LengthSpace (_ : CubeComplex X) : Type u := X

/-- The characteristic map of a cube as a map from the Euclidean cube. -/
def cubeMap (K : CubeComplex X) (e : Σ n, K.cell n) (z : EuclideanCube e.1) : LengthSpace K :=
  K.map e.2 z.ofLp

noncomputable instance : PseudoEMetricSpace (LengthSpace K) where
  edist x y := ⨅ (L : ℝ) (_ : Glued.Chain (cubeMap K) x y L), ENNReal.ofReal L
  edist_self x := le_antisymm ((iInf₂_le 0 .refl).trans_eq ENNReal.ofReal_zero) bot_le
  edist_comm x y := le_antisymm (le_iInf₂ fun L hL => iInf₂_le L hL.symm)
    (le_iInf₂ fun L hL => iInf₂_le L hL.symm)
  edist_triangle x y z := ENNReal.le_iInf₂_add_iInf₂ fun L hL L' hL' => by
    rw [← ENNReal.ofReal_add hL.nonneg hL'.nonneg]
    exact iInf₂_le _ (hL.trans hL')

/-- There are chains that are hardly longer than the distance. -/
theorem exists_chain_of_edist_lt {x y : LengthSpace K} {r : ℝ} (h : edist x y < ENNReal.ofReal r) :
    ∃ L < r, Glued.Chain (cubeMap K) x y L := by
  obtain ⟨L, hL⟩ := iInf_lt_iff.1 h
  obtain ⟨hc, hL⟩ := iInf_lt_iff.1 hL
  exact ⟨L, (ENNReal.ofReal_lt_ofReal_iff'.1 hL).1, hc⟩

/-- The distance in the complex is at most that in a cube. -/
theorem edist_map_le {n : ℕ} (e : K.cell n) (z w : Cube n) :
    edist (α := LengthSpace K) (K.map e z) (K.map e w) ≤ ENNReal.ofReal (cubeDist z w) := by
  have h := Glued.Chain.refl.step (κ := cubeMap K) ⟨n, e⟩ (WithLp.toLp 2 z) (WithLp.toLp 2 w)
  rw [zero_add] at h
  exact iInf₂_le _ h

/-- In a connected complex the distances are finite. -/
theorem edist_ne_top [PreconnectedSpace X] (x y : LengthSpace K) : edist x y ≠ ⊤ := by
  let U : Set X := {y | edist (α := LengthSpace K) x y ≠ ⊤}
  have hU : ∀ {n : ℕ} (e : K.cell n), K.map e ⁻¹' U = ∅ ∨ K.map e ⁻¹' U = univ := fun {n} e => by
    refine or_iff_not_imp_left.2 fun h => eq_univ_of_forall fun w => ?_
    obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.2 h
    exact ((edist_triangle _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hz,
      (edist_map_le e z w).trans_lt ENNReal.ofReal_lt_top⟩)).ne
  have hclopen : IsClopen U := by
    refine ⟨K.isClosed_of_preimage _ fun n e => ?_,
      isClosed_compl_iff.1 (K.isClosed_of_preimage _ fun n e => ?_)⟩
    · rcases hU e with h | h <;> simp [h]
    · rw [preimage_compl]
      rcases hU e with h | h <;> simp [h]
  have : y ∈ U := hclopen.eq_univ ⟨x, show edist (α := LengthSpace K) x x ≠ ⊤ by simp⟩ ▸ mem_univ y
  exact this

/-- Functions on the cubes that agree on the faces are the restrictions of one function. -/
theorem exists_function {α : Sort*} (g : ∀ {n : ℕ}, K.cell n → Cube n → α)
    (h : ∀ {m n : ℕ} {e : K.cell n} {φ : Subcube m n} {e' : K.cell m}, K.IsFace e φ e' →
      ∀ w, g e (φ.apply w) = g e' w) :
    ∃ f : X → α, ∀ {n : ℕ} (e : K.cell n) (z : Cube n), f (K.map e z) = g e z := by
  choose d e₀ w₀ hw₀ hx using K.exists_interior
  refine ⟨fun x => g (e₀ x) (w₀ x), fun e z => ?_⟩
  obtain ⟨m, φ, e', w, hw, rfl, hφ⟩ := K.exists_rep e z
  rw [h hφ, hφ]
  exact congrArg (fun p : Σ k, K.cell k × Cube k => g p.2.1 p.2.2)
    (K.eq_of_interior_eq (hw₀ _) hw (hx _))

end RefinedNotions.CubeMetric
