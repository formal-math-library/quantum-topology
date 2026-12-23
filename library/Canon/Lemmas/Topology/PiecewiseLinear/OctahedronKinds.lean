/-
Charts of the surface of the octahedron.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.SquareKinds

/-!
# The octahedron as a simple polyhedron

* `SimplePolyhedronSanity.octahedron`: the surface `|x 0| + |x 1| + |x 2| = 1`.
* `SimplePolyhedronSanity.isCompactPolyhedron_octahedron`: it is a compact polyhedron.
* `SimplePolyhedronSanity.kind_octahedron`: each of its points has a chart from the square.
-/

noncomputable section

namespace SimplePolyhedronSanity

open Set Topology Geometry.SimplicialComplex SpineModel

/-- The octahedron. -/
def octahedron : Set (Fin 3 → ℝ) :=
  Icc (-1) 1 ∩ {x | |x 0| + |x 1| + |x 2| - 1 = 0}

/-- The octahedron is a compact polyhedron. -/
theorem isCompactPolyhedron_octahedron : IsCompactPolyhedron octahedron := by
  classical
  let l : Fin 3 → (Fin 3 → ℝ) →ₗ[ℝ] ℝ := fun i => LinearMap.proj i
  obtain ⟨T, hT, hsp, hsign⟩ := exists_space_eq_Icc (-1 : Fin 3 → ℝ) 1
    (finite_range fun i => (l i).toAffineMap)
  obtain ⟨Z, hZ, hZs, -⟩ := exists_space_eq_zeroSet T hT
    (fun x => |x 0| + |x 1| + |x 2| - 1) fun σ hσ => by
      have h : ∀ i, ∃ c : ℝ, ∀ x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)), |x i| = c * x i := fun i =>
        (hsign σ hσ _ ⟨i, rfl⟩).elim (fun h => ⟨1, fun x hx => by
          rw [one_mul]; exact abs_of_nonneg (h x hx)⟩) fun h => ⟨-1, fun x hx => by
          rw [neg_one_mul]; exact abs_of_nonpos (h x hx)⟩
      choose c hc using h
      exact ⟨(c 0 • l 0 + c 1 • l 1 + c 2 • l 2).toAffineMap - AffineMap.const ℝ _ 1,
        fun x hx => by simp [l, hc 0 x hx, hc 1 x hx, hc 2 x hx]⟩
  exact ⟨Z, hZ, hZs.trans (by rw [hsp]; rfl)⟩

/-- Every point of the octahedron has a chart from the square, a graph over two coordinates. -/
theorem kind_octahedron {x : Fin 3 → ℝ} (hx : x ∈ octahedron) :
    IsPLPointOfKind octahedron disc x := by
  classical
  have hsum : |x 0| + |x 1| + |x 2| = 1 := by linarith [hx.2.out]
  obtain ⟨i, j, k, hij, hik, hjk, hk⟩ : ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x k ≠ 0 := by
    by_contra! h
    have := h 1 2 0 (by decide) (by decide) (by decide)
    have := h 2 0 1 (by decide) (by decide) (by decide)
    have := h 0 1 2 (by decide) (by decide) (by decide)
    simp_all
  have h3 : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by
    intro l; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all
  have hperm : ∀ z : Fin 3 → ℝ, |z i| + |z j| + |z k| = |z 0| + |z 1| + |z 2| := by
    intro z
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring
  set ε := |x k| / 2 with hεdef
  have hε : 0 < ε := by positivity
  set s : ℝ := if 0 ≤ x k then 1 else -1 with hsdef
  have hs2 : s * s = 1 := by rw [hsdef]; split_ifs <;> norm_num
  have hsx : ∀ z : ℝ, |z - x k| < ε → |z| = s * z := by
    intro z hz
    rw [abs_lt] at hz
    rw [hsdef]
    split_ifs with h
    · rw [hεdef, abs_of_nonneg h] at hz
      rw [one_mul, abs_of_nonneg (by linarith)]
    · rw [hεdef, abs_of_neg (lt_of_not_ge h)] at hz
      rw [neg_one_mul, abs_of_nonpos (by linarith)]
  let f : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y l =>
    if l = i then x i + ε * y 0 else if l = j then x j + ε * y 1
      else s * (1 - |x i + ε * y 0| - |x j + ε * y 1|)
  have fi : ∀ y, f y i = x i + ε * y 0 := fun y => if_pos rfl
  have fj : ∀ y, f y j = x j + ε * y 1 := fun y => by simp [f, hij.symm]
  have fk : ∀ y, f y k = s * (1 - |f y i| - |f y j|) := fun y => by
    rw [fi, fj]; simp [f, hik.symm, hjk.symm]
  have hk0 : |x k - x k| < ε := by simpa using hε
  let l0 : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
    (ε • LinearMap.proj 0 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).toAffineMap + AffineMap.const ℝ _ (x i)
  let l1 : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
    (ε • LinearMap.proj 1 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).toAffineMap + AffineMap.const ℝ _ (x j)
  have hl0 : ∀ y, l0 y = x i + ε * y 0 := fun y => by simp [l0]; ring
  have hl1 : ∀ y, l1 y = x j + ε * y 1 := fun y => by simp [l1]; ring
  obtain ⟨T, hT, hsp, hsign⟩ := exists_space_eq_Icc (![-1, -1, 0] : Fin 3 → ℝ) ![1, 1, 0]
    (toFinite ({l0, l1} : Set _))
  refine ⟨f, isPLEmbeddingOn_of_cells T hT (hsp.trans disc_eq_Icc.symm) ?_ fun σ hσ => ?_,
    ?_, ?_, ?_⟩
  · intro y hy z hz h
    have e0 := congrFun h i
    have e1 := congrFun h j
    rw [fi, fi] at e0
    rw [fj, fj] at e1
    ext l
    fin_cases l
    · show y 0 = z 0
      exact mul_left_cancel₀ hε.ne' (by linarith)
    · show y 1 = z 1
      exact mul_left_cancel₀ hε.ne' (by linarith)
    · exact hy.1.trans hz.1.symm
  · obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ y ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)), |l0 y| = a * l0 y :=
      (hsign σ hσ l0 (Or.inl rfl)).elim (fun h => ⟨1, fun y hy => by
        rw [one_mul]; exact abs_of_nonneg (h y hy)⟩) fun h => ⟨-1, fun y hy => by
        rw [neg_one_mul]; exact abs_of_nonpos (h y hy)⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ y ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)), |l1 y| = b * l1 y :=
      (hsign σ hσ l1 (Or.inr rfl)).elim (fun h => ⟨1, fun y hy => by
        rw [one_mul]; exact abs_of_nonneg (h y hy)⟩) fun h => ⟨-1, fun y hy => by
        rw [neg_one_mul]; exact abs_of_nonpos (h y hy)⟩
    let g : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) := AffineMap.pi fun l =>
      if l = i then l0 else if l = j then l1 else
        s • (AffineMap.const ℝ _ 1 - a • l0 - b • l1)
    refine ⟨g, fun y hy => ?_⟩
    ext l
    rcases h3 l with rfl | rfl | rfl
    · simp [g, fi, hl0]
    · simp [g, fj, hl1, hij.symm]
    · rw [fk, fi, fj, ← hl0, ← hl1, ha y hy, hb y hy]
      simp [g, hik.symm, hjk.symm]
  · ext l
    rcases h3 l with rfl | rfl | rfl
    · simp [fi]
    · simp [fj]
    · rw [fk, fi, fj]
      have := hperm x
      simp only [Pi.zero_apply, mul_zero, add_zero]
      rw [show 1 - |x i| - |x j| = |x l| by linarith, hsx _ hk0, ← mul_assoc, hs2, one_mul]
  · rintro _ ⟨y, ⟨-, h0, h1⟩, rfl⟩
    have hij' : |f y i| + |f y j| ≤ 1 := by
      rw [fi, fj]
      have e0 : |ε * y 0| ≤ ε := by rw [abs_mul, abs_of_pos hε]; nlinarith
      have e1 : |ε * y 1| ≤ ε := by rw [abs_mul, abs_of_pos hε]; nlinarith
      linarith [abs_add_le (x i) (ε * y 0), abs_add_le (x j) (ε * y 1), hperm x]
    have hkk : |f y k| = 1 - |f y i| - |f y j| := by
      rw [fk, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - |f y i| - |f y j|),
        show |s| = 1 by rw [hsdef]; split_ifs <;> simp, one_mul]
    have hs' : |f y 0| + |f y 1| + |f y 2| = 1 := by rw [← hperm]; linarith
    refine ⟨?_, by simp only [mem_ofPred_eq]; linarith⟩
    simp only [mem_Icc, Pi.le_def, Fin.forall_fin_succ]
    have := abs_le.1 (show |f y 0| ≤ 1 by linarith [abs_nonneg (f y 1), abs_nonneg (f y 2)])
    have := abs_le.1 (show |f y 1| ≤ 1 by linarith [abs_nonneg (f y 0), abs_nonneg (f y 2)])
    have := abs_le.1 (show |f y 2| ≤ 1 by linarith [abs_nonneg (f y 0), abs_nonneg (f y 1)])
    simp
    grind
  · refine mem_nhdsWithin_box hε fun z hz hzx => ?_
    refine ⟨![(z i - x i) / ε, (z j - x j) / ε, 0], ⟨by simp, ?_, ?_⟩, ?_⟩
    · simpa [abs_div, abs_of_pos hε, div_le_one hε] using (hzx i).le
    · simpa [abs_div, abs_of_pos hε, div_le_one hε] using (hzx j).le
    · have ei : f ![(z i - x i) / ε, (z j - x j) / ε, 0] i = z i := by
        rw [fi]; simp [mul_div_cancel₀ _ hε.ne']
      have ej : f ![(z i - x i) / ε, (z j - x j) / ε, 0] j = z j := by
        rw [fj]; simp [mul_div_cancel₀ _ hε.ne']
      ext l
      rcases h3 l with rfl | rfl | rfl
      · exact ei
      · exact ej
      · rw [fk, ei, ej, show 1 - |z i| - |z j| = |z l| by linarith [hperm z, hz.2.out],
          hsx _ (hzx l), ← mul_assoc, hs2, one_mul]

end SimplePolyhedronSanity
