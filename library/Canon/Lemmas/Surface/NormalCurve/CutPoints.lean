/-
Normal multicurves of an ideal triangulation: the cut points of a cut closed curve as points of
the sides of the faces, and the periodicity of a cut structure.
-/
import Canon.Lemmas.Surface.NormalCurve.SideRank

/-!
# The cut points of a cut closed curve

A cut structure (`Surface.IdealTriangulation.IsCutStructure`) of a closed curve gives, for every
piece `j`, a starting point on a side of a face and an end point on a side of the same face.

## Main results

* `Surface.IdealTriangulation.IsCutStructure.isSidePoint_start`, `isSidePoint_stop`: the two ends
  of the piece `j` are the points of the sides `a j`, `b j` of the face `f j` at the parameters
  read off from the lift.
* `Surface.IdealTriangulation.IsCutStructure.start_succ`, `sideRank_start_succ`: at a cut point
  the parameters on the two sides of the edge add up to `1`, and the ranks are reversed.
* `Surface.IdealTriangulation.IsCutStructure.t_add_mul`, `f_add_mul`, `a_add_mul`, `b_add_mul`,
  `y_add_mul`: the periodicity over any number of periods.
* `Surface.IdealTriangulation.IsCutStructure.exists_eq_add_mul`: two cut times with the same
  point have indices which differ by a multiple of the number of pieces.
* `Surface.IsCurveSystem.eq_add_int_of_mul`, `Surface.IsCurveSystem.periodic_mul`,
  `Surface.IdealTriangulation.range_mul_eq`: a curve run backwards.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

section CurveSystem

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- A curve of a curve system, run forwards or backwards, is injective up to the period. -/
theorem IsCurveSystem.eq_add_int_of_mul {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ)
    (i : Fin n) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (s s' : ℝ) (h : γ i (ε * s) = γ i (ε * s')) :
    ∃ K : ℤ, s' = s + K := by
  obtain ⟨-, K, hK⟩ := hγ.eq_imp i i _ _ h
  rcases hε with rfl | rfl
  · exact ⟨K, by linarith⟩
  · exact ⟨-K, by push_cast; linarith⟩

/-- A curve of a curve system, run forwards or backwards, has period `1`. -/
theorem IsCurveSystem.periodic_mul {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ)
    (i : Fin n) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : Function.Periodic (fun s => γ i (ε * s)) 1 := by
  intro s
  rcases hε with rfl | rfl
  · show γ i (1 * (s + 1)) = γ i (1 * s)
    rw [one_mul, one_mul]
    exact hγ.periodic i s
  · show γ i (-1 * (s + 1)) = γ i (-1 * s)
    have h := hγ.periodic i (-1 * (s + 1))
    rw [← h]
    congr 1
    ring

end CurveSystem

namespace IdealTriangulation

/-- The range of a curve run forwards or backwards is the range of the curve. -/
theorem range_mul_eq {S : Type*} {γ : ℝ → S} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (range fun s => γ (ε * s)) = range γ := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨ε * s, rfl⟩
  · rintro ⟨s, rfl⟩
    refine ⟨ε * s, ?_⟩
    show γ (ε * (ε * s)) = γ s
    rcases hε with rfl | rfl <;> congr 1 <;> ring

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

/-- The starting point of the piece `j` of a cut closed curve is the point of the side `a j` of
the face `f j` at the parameter given by the lift. -/
theorem IsCutStructure.isSidePoint_start (h : lam.IsCutStructure γ m t f a b y) (j : ℤ) :
    lam.IsSidePoint (f j) (a j) (y j (t j) (a j + 1)) (γ (t j)) := by
  obtain ⟨hx, hs⟩ := h.lift j (t j) ⟨le_rfl, (h.strictMono (lt_add_one j)).le⟩
  exact ⟨⟨y j (t j), hx⟩, h.start j, rfl, hs⟩

/-- The end point of the piece `j` of a cut closed curve is the point of the side `b j` of the
face `f j` at the parameter given by the lift. -/
theorem IsCutStructure.isSidePoint_stop (h : lam.IsCutStructure γ m t f a b y) (j : ℤ) :
    lam.IsSidePoint (f j) (b j) (y j (t (j + 1)) (b j + 1)) (γ (t (j + 1))) := by
  obtain ⟨hx, hs⟩ := h.lift j (t (j + 1)) ⟨(h.strictMono (lt_add_one j)).le, le_rfl⟩
  exact ⟨⟨y j (t (j + 1)), hx⟩, h.stop j, rfl, hs⟩

/-- At a cut point the parameters on the two sides of the edge add up to `1`. -/
theorem IsCutStructure.start_succ (h : lam.IsCutStructure γ m t f a b y) (j : ℤ) :
    y (j + 1) (t (j + 1)) (a (j + 1) + 1) = 1 - y j (t (j + 1)) (b j + 1) :=
  (h.isSidePoint_start (j + 1)).param_eq
    ((h.isSidePoint_stop j).opposite (h.side_ne j) (h.side_eq j))

/-- At a cut point the ranks on the two sides of the edge are reversed. -/
theorem IsCutStructure.sideRank_start_succ (h : lam.IsCutStructure γ m t f a b y) {C : Set S}
    (hC : range γ ⊆ C) (hfin : ∀ g k, (lam.sideParams C g k).Finite) (j : ℤ) :
    lam.sideRank C (f (j + 1)) (a (j + 1)) (y (j + 1) (t (j + 1)) (a (j + 1) + 1)) +
      lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1)) + 1 =
      (lam.sideParams C (f j) (b j)).ncard := by
  rw [h.start_succ j]
  exact sideRank_opposite (h.side_ne j) (h.side_eq j) (hfin _ _)
    ⟨γ (t (j + 1)), hC (mem_range_self _), h.isSidePoint_stop j⟩

/-- The cut times over `K` periods. -/
theorem IsCutStructure.t_add_mul (h : lam.IsCutStructure γ m t f a b y) (j K : ℤ) :
    t (j + K * m) = t j + K := by
  induction K using Int.induction_on with
  | zero => simp
  | succ K ih =>
    have h1 := h.t_add (j + K * m)
    rw [show j + ((K : ℤ) + 1) * m = j + K * m + m by ring, h1, ih]
    push_cast
    ring
  | pred K ih =>
    have h1 := h.t_add (j + (-(K : ℤ) - 1) * m)
    rw [show j + (-(K : ℤ) - 1) * m + m = j + -(K : ℤ) * m by ring, ih] at h1
    push_cast at h1 ⊢
    linarith

/-- The faces of a cut structure are periodic. -/
theorem IsCutStructure.f_add_mul (h : lam.IsCutStructure γ m t f a b y) (j K : ℤ) :
    f (j + K * m) = f j :=
  ((show Function.Periodic f (m : ℤ) from h.f_add).int_mul K) j

/-- The starting sides of a cut structure are periodic. -/
theorem IsCutStructure.a_add_mul (h : lam.IsCutStructure γ m t f a b y) (j K : ℤ) :
    a (j + K * m) = a j :=
  ((show Function.Periodic a (m : ℤ) from h.a_add).int_mul K) j

/-- The end sides of a cut structure are periodic. -/
theorem IsCutStructure.b_add_mul (h : lam.IsCutStructure γ m t f a b y) (j K : ℤ) :
    b (j + K * m) = b j :=
  ((show Function.Periodic b (m : ℤ) from h.b_add).int_mul K) j

/-- The lifts of a cut structure are periodic. -/
theorem IsCutStructure.y_add_mul (h : lam.IsCutStructure γ m t f a b y) (j K : ℤ) (s : ℝ) :
    y (j + K * m) (s + K) = y j s := by
  induction K using Int.induction_on generalizing s with
  | zero => simp
  | succ K ih =>
    have h1 := h.y_add (j + K * m) (s + K)
    have h2 := ih s
    push_cast at h2
    rw [show j + ((K : ℤ) + 1) * m = j + K * m + m by ring]
    push_cast
    rw [← add_assoc, h1, h2]
  | pred K ih =>
    have h1 := h.y_add (j + (-(K : ℤ) - 1) * m) (s + (-(K : ℝ) - 1))
    rw [show j + (-(K : ℤ) - 1) * m + m = j + -(K : ℤ) * m by ring,
      show s + (-(K : ℝ) - 1) + 1 = s + ((-(K : ℤ) : ℤ) : ℝ) by push_cast; ring, ih] at h1
    push_cast
    exact h1.symm

/-- Two cut times at which a curve that is injective up to the period takes the same value
have indices which differ by a multiple of the number of pieces. -/
theorem IsCutStructure.exists_eq_add_mul (h : lam.IsCutStructure γ m t f a b y)
    (hinj : ∀ s s', γ s = γ s' → ∃ K : ℤ, s' = s + K) {j j' : ℤ} (hjj : γ (t j) = γ (t j')) :
    ∃ K : ℤ, j' = j + K * m := by
  obtain ⟨K, hK⟩ := hinj _ _ hjj
  exact ⟨K, h.strictMono.injective (by rw [h.t_add_mul, hK])⟩

end IdealTriangulation

end Surface
