import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DifferentialUniqueness
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.Subtype
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Manifold.Torsion.Subdivision

/-!
# The cells of a cellular subdivision

A cell of a subdivision has at most the dimension of the cell that carries it, so the old
skeleton of each dimension lies in the new one, and an old subcomplex is a subcomplex of the
subdivision.
-/

noncomputable section

open Metric Set Topology

namespace Canon

/-- There is no continuous injection of an open ball into a space of smaller dimension. -/
theorem le_of_continuousOn_injOn_ball {k n : ℕ} {g : (Fin k → ℝ) → (Fin n → ℝ)}
    (hg : ContinuousOn g (ball 0 1)) (hinj : InjOn g (ball 0 1)) : k ≤ n := by
  by_contra h
  push Not at h
  let e : (Fin n → ℝ) → (Fin k → ℝ) :=
    fun v i ↦ if hi : (i : ℕ) < n then v ⟨i, hi⟩ else 0
  have he : Continuous e := continuous_pi fun i ↦ by
    by_cases hi : (i : ℕ) < n <;> simp only [e, hi, dif_pos, dif_neg, not_false_iff] <;> fun_prop
  have hei : Function.Injective e := fun v w hvw ↦ funext fun i ↦ by
    have := congrFun hvw ⟨i, i.2.trans h⟩
    simpa [e, i.2] using this
  have hopen := isOpen_image_of_continuousOn_injOn isOpen_ball (he.comp_continuousOn hg)
    (hei.comp_injOn hinj)
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hopen (e (g 0)) ⟨0, mem_ball_self one_pos, rfl⟩
  let y : Fin k → ℝ := Function.update (e (g 0)) ⟨n, h⟩ (ε / 2)
  have hy : y ∈ ball (e (g 0)) ε := by
    rw [mem_ball_iff_norm]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos hε).le).2 fun i ↦ ?_)
      (half_lt_self hε)
    rw [Pi.sub_apply, Real.norm_eq_abs]
    rcases eq_or_ne i ⟨n, h⟩ with rfl | hi
    · simp [y, e, abs_of_pos (half_pos hε)]
    · simp [y, Function.update_of_ne hi, (half_pos hε).le]
  obtain ⟨v, -, hv⟩ := hsub hy
  have := congrFun hv ⟨n, h⟩
  simp [e, y] at this
  linarith

namespace CellularSubdivision

variable {X : Type} [TopologicalSpace X] [CWComplex (univ : Set X)] (X' : CellularSubdivision X)

/-- A cell of a subdivision has at most the dimension of its carrier. -/
theorem dim_le_carrier (b : Σ n, Cell X'.Space n) : b.1 ≤ (X'.carrier b).1 := by
  let φ := RelCWComplex.map (C := (univ : Set X'.Space)) b.1 b.2
  let ψ := RelCWComplex.map (C := (univ : Set X)) (X'.carrier b).1 (X'.carrier b).2
  have hmem : ∀ v ∈ ball (0 : Fin b.1 → ℝ) 1, φ v ∈ ψ.target := fun v hv ↦ by
    rw [← ψ.image_source_eq_target, RelCWComplex.source_eq]
    exact X'.openCell_subset b ⟨v, hv, rfl⟩
  refine le_of_continuousOn_injOn_ball (g := fun v ↦ ψ.symm (φ v)) ?_ ?_
  · exact (RelCWComplex.continuousOn_symm (C := (univ : Set X)) _ _).comp
      ((RelCWComplex.continuousOn (C := (univ : Set X'.Space)) _ _).mono ball_subset_closedBall)
      hmem
  · intro v hv w hw hvw
    have h := congrArg ψ hvw
    rw [ψ.right_inv (hmem v hv), ψ.right_inv (hmem w hw)] at h
    exact φ.injOn (by rwa [RelCWComplex.source_eq]) (by rwa [RelCWComplex.source_eq]) h

/-- Every point lies in an open cell of the subdivision. -/
theorem exists_mem_openCell [T2Space X] (p : X'.Space) :
    ∃ b : Σ n, Cell X'.Space n, p ∈ RelCWComplex.openCell b.1 b.2 := by
  have hp : p ∈ (RelCWComplex.skeletonLT (univ : Set X'.Space) (⊤ : ℕ∞) : Set X'.Space) := by
    rw [CWComplex.skeletonLT_top]
    exact mem_univ p
  obtain ⟨m, -, j, hj⟩ := CWComplex.mem_skeletonLT_iff.1 hp
  exact ⟨⟨m, j⟩, hj⟩

variable [T2Space X]

/-- The cell that carries a new cell is of dimension less than `k` exactly when the new cell lies
in the old skeleton of that dimension. -/
theorem carrier_lt_iff {b : Σ n, Cell X'.Space n} {p : X} {k : ℕ}
    (hp : p ∈ RelCWComplex.openCell (X := X'.Space) (C := univ) b.1 b.2) :
    (X'.carrier b).1 < k ↔
      p ∈ (RelCWComplex.skeletonLT (X := X) (univ : Set X) (k : ℕ) : Set X) := by
  refine ⟨fun h ↦ CWComplex.mem_skeletonLT_iff.2
    ⟨_, by exact_mod_cast h, _, X'.openCell_subset b hp⟩, fun h ↦ ?_⟩
  obtain ⟨m, hm, j, hj⟩ := CWComplex.mem_skeletonLT_iff.1 h
  rw [X'.carrier_eq (a := ⟨m, j⟩) hp hj]
  exact_mod_cast hm

/-- A point of a new cell lies in an old subcomplex exactly when the carrier is one of its
cells. -/
theorem mem_subcomplex_iff (E : RelCWComplex.Subcomplex (univ : Set X)) {b : Σ n, Cell X'.Space n}
    {p : X} (hp : p ∈ RelCWComplex.openCell (X := X'.Space) (C := univ) b.1 b.2) :
    p ∈ (E : Set X) ↔ (X'.carrier b).2 ∈ E.I (X'.carrier b).1 := by
  refine ⟨fun h ↦ ?_, fun h ↦
    RelCWComplex.Subcomplex.openCell_subset_of_mem E h (X'.openCell_subset b hp)⟩
  by_contra hne
  exact disjoint_left.1 (RelCWComplex.Subcomplex.disjoint_openCell_subcomplex_of_not_mem E hne)
    (X'.openCell_subset b hp) h

/-- An old subcomplex, as a subcomplex of the subdivision: it consists of the cells carried by
its cells. -/
def restrict (E : RelCWComplex.Subcomplex (univ : Set X)) :
    RelCWComplex.Subcomplex (univ : Set X'.Space) where
  carrier := (E : Set X)
  I n := {b | (X'.carrier ⟨n, b⟩).2 ∈ E.I (X'.carrier ⟨n, b⟩).1}
  closed' := E.closed
  union' := by
    refine Subset.antisymm (fun p hp ↦ ?_) fun p hp ↦ ?_
    · simp only [empty_union, mem_iUnion] at hp
      obtain ⟨n, ⟨b, hb⟩, hp⟩ := hp
      exact (X'.mem_subcomplex_iff E (b := ⟨n, b⟩) hp).2 hb
    · obtain ⟨⟨n, b⟩, hb⟩ := X'.exists_mem_openCell p
      simp only [empty_union, mem_iUnion]
      exact ⟨n, ⟨b, (X'.mem_subcomplex_iff E (b := ⟨n, b⟩) hb).1 hp⟩, hb⟩

/-- An old skeleton lies in the new skeleton of the same dimension. -/
theorem skeleton_subset (k : ℕ) :
    (RelCWComplex.skeletonLT (X := X) (univ : Set X) (k : ℕ) : Set X) ⊆
      (RelCWComplex.skeletonLT (univ : Set X'.Space) (k : ℕ) : Set X'.Space) := fun p hp ↦ by
  obtain ⟨b, hb⟩ := X'.exists_mem_openCell p
  have h := (X'.dim_le_carrier b).trans_lt ((X'.carrier_lt_iff hb).2 hp)
  exact (CWComplex.mem_skeletonLT_iff (X := X'.Space) (C := univ)).2 ⟨b.1, by exact_mod_cast h,
    b.2, hb⟩

/-- Every old cell carries a cell of the subdivision. -/
theorem exists_carrier_eq (a : Σ m, Cell X m) : ∃ b, X'.carrier b = a := by
  obtain ⟨b, hb⟩ := X'.exists_mem_openCell (cellCenter a.1 a.2 : X)
  exact ⟨b, X'.carrier_eq hb (RelCWComplex.map_zero_mem_openCell a.1 a.2)⟩

end CellularSubdivision

end Canon
