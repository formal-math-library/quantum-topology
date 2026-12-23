/-
The local models of the nodes of surfaces with boundary.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# The models of nodes

A surface with boundary has interior nodes, which look like the origin of `x y = 0`, and two kinds
of boundary nodes, which look like the origin of half of `x² - y² = 0` or of `x² + y² = 0`.  The
half of the first of these real curves consists of two half-planes, that of the second is one
plane.

## Main definitions

* `SkeinsOnBranes.NodeKind`: the three kinds of nodes.
* `SkeinsOnBranes.NodeKind.model`: their models.

## Main results

* `SkeinsOnBranes.NodeKind.hyperbolic_half`, `SkeinsOnBranes.NodeKind.elliptic_half`: the models of
  the boundary nodes are halves of real curves.
* `SkeinsOnBranes.NodeKind.mem_model_iff`: the branches of the models.
-/

open Complex Set
open scoped ComplexConjugate

noncomputable section

namespace SkeinsOnBranes

/-- The kinds of nodes of a surface with boundary: the nodes in its interior, and the hyperbolic and
the elliptic nodes on its boundary. -/
inductive NodeKind
  | interior
  | hyperbolic
  | elliptic

namespace NodeKind

/-- The **model of a node**: the curve `x y = 0` for a node in the interior, the half `Im x ≥ 0` of
the curve `x² - y² = 0` for a hyperbolic boundary node, and the half `x = i y` of the curve
`x² + y² = 0` for an elliptic one. -/
def model : NodeKind → Set (ℂ × ℂ)
  | interior => {w | w.1 * w.2 = 0}
  | hyperbolic => {w | w.1 ^ 2 - w.2 ^ 2 = 0 ∧ 0 ≤ w.1.im}
  | elliptic => {w | w.1 = I * w.2}

/-- The model of a hyperbolic node is half of `x² - y² = 0`: together with its conjugate it is this
curve, and it has only the real points in common with its conjugate. -/
theorem hyperbolic_half (w : ℂ × ℂ) :
    (w.1 ^ 2 - w.2 ^ 2 = 0 ↔ w ∈ hyperbolic.model ∨ (conj w.1, conj w.2) ∈ hyperbolic.model) ∧
      (w ∈ hyperbolic.model → ((conj w.1, conj w.2) ∈ hyperbolic.model ↔
        conj w.1 = w.1 ∧ conj w.2 = w.2)) := by
  have h1 : conj w.1 ^ 2 - conj w.2 ^ 2 = 0 ↔ w.1 ^ 2 - w.2 ^ 2 = 0 := by
    rw [← map_pow, ← map_pow, ← map_sub, map_eq_zero]
  simp only [model, mem_ofPred_eq, h1, conj_im, ← and_or_left]
  refine ⟨(and_iff_left ((le_total 0 _).imp_right neg_nonneg.2)).symm, fun h => ?_⟩
  refine ⟨fun h2 => ?_, fun h2 => ⟨h.1, ?_⟩⟩
  · have h3 : conj w.1 = w.1 := conj_eq_iff_im.2 (le_antisymm (neg_nonneg.1 h2.2) h.2)
    refine ⟨h3, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 h.1) with h4 | h4
    · rwa [← h4]
    · rw [← neg_eq_iff_eq_neg.2 h4, map_neg, h3]
  · rw [conj_eq_iff_im.1 h2.1, neg_zero]

/-- The model of an elliptic node is half of `x² + y² = 0`: together with its conjugate it is this
curve, and it has only the real points in common with its conjugate. -/
theorem elliptic_half (w : ℂ × ℂ) :
    (w.1 ^ 2 + w.2 ^ 2 = 0 ↔ w ∈ elliptic.model ∨ (conj w.1, conj w.2) ∈ elliptic.model) ∧
      (w ∈ elliptic.model → ((conj w.1, conj w.2) ∈ elliptic.model ↔
        conj w.1 = w.1 ∧ conj w.2 = w.2)) := by
  have h1 : conj w.1 = I * conj w.2 ↔ w.1 = -(I * w.2) := by
    rw [← (RingHom.injective (starRingEnd ℂ)).eq_iff (a := conj w.1)]
    simp
  simp only [model, mem_ofPred_eq]
  refine ⟨?_, fun h => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩
  · rw [h1, ← sq_eq_sq_iff_eq_or_eq_neg, mul_pow, I_sq, neg_one_mul, eq_neg_iff_add_eq_zero]
  · have h3 : I * w.2 = 0 := self_eq_neg.1 (h.symm.trans (h1.1 h2))
    have h4 : w.2 = 0 := by simpa using h3
    simp [h, h4]
  · rw [h2.1, h2.2, h]

/-- The directions of the two branches of a node; the half of an elliptic node has one branch
only. -/
def dir : NodeKind → Bool → ℂ × ℂ
  | interior, false => (1, 0)
  | interior, true => (0, 1)
  | hyperbolic, false => (1, 1)
  | hyperbolic, true => (1, -1)
  | elliptic, _ => (I, 1)

/-- The values of the coordinate on a branch: a plane, or the upper half-plane for the half of a
hyperbolic node. -/
def half (k : NodeKind) : Set ℂ :=
  {t | k = hyperbolic → 0 ≤ t.im}

/-- The coordinate on the branches. -/
def coord : NodeKind → ℂ × ℂ →L[ℂ] ℂ
  | interior => .fst ℂ ℂ ℂ + .snd ℂ ℂ ℂ
  | hyperbolic => .fst ℂ ℂ ℂ
  | elliptic => .snd ℂ ℂ ℂ

variable {k : NodeKind} {i j : Bool} {s t : ℂ} {w : ℂ × ℂ}

/-- The coordinate on a branch. -/
theorem coord_smul_dir (k : NodeKind) (i : Bool) (t : ℂ) : k.coord (t • k.dir i) = t := by
  cases k <;> cases i <;> simp [coord, dir]

/-- **A node consists of its branches.** -/
theorem mem_model_iff : w ∈ k.model ↔ ∃ i, ∃ t ∈ k.half, t • k.dir i = w := by
  obtain ⟨x, y⟩ := w
  cases k
  · simp [model, half, dir, Prod.ext_iff, or_comm, eq_comm]
  · simp only [model, mem_ofPred_eq, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro ⟨h | h, h0⟩
      · exact ⟨false, x, fun _ => h0, by simp [dir, h]⟩
      · exact ⟨true, x, fun _ => h0, by simp [dir, h]⟩
    · rintro ⟨_ | _, t, ht, h⟩ <;> cases h
      · exact ⟨.inl rfl, by simpa [dir] using ht rfl⟩
      · exact ⟨.inr (by simp [dir]), by simpa [dir] using ht rfl⟩
  · simp [model, half, dir, Prod.ext_iff, mul_comm, eq_comm]

/-- Different branches meet only in the node. -/
theorem smul_dir_eq_iff : s • k.dir i = t • k.dir j ↔ s = t ∧ (t = 0 ∨ k = elliptic ∨ i = j) := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := congrArg k.coord h
    rw [coord_smul_dir, coord_smul_dir] at h1
    subst h1
    refine ⟨rfl, ?_⟩
    cases k <;> cases i <;> cases j <;> simp [dir, self_eq_neg, neg_eq_self] at h ⊢ <;> tauto
  · rintro ⟨rfl, rfl | rfl | rfl⟩
    · rw [zero_smul, zero_smul]
    · rfl
    · rfl

/-- The values of the coordinate on a branch are a closed set. -/
theorem isClosed_half (k : NodeKind) : IsClosed k.half := by
  by_cases hk : k = hyperbolic
  · simpa [half, hk] using isClosed_le continuous_const continuous_im
  · simp [half, hk]

/-- The points of a node with small coordinates are a compact set. -/
theorem isCompact_setOf_norm_coord_le (k : NodeKind) (r : ℝ) :
    IsCompact {w : k.model | ‖k.coord w‖ ≤ r} := by
  have h2 : Subtype.val '' {w : k.model | ‖k.coord w‖ ≤ r} =
      ⋃ i, (fun t : ℂ => t • k.dir i) '' (k.half ∩ Metric.closedBall 0 r) := by
    ext w
    simp only [mem_image, mem_iUnion, mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right, mem_inter_iff, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨hw, h⟩
      obtain ⟨i, t, ht, rfl⟩ := mem_model_iff.1 hw
      exact ⟨i, t, ⟨ht, by rwa [coord_smul_dir] at h⟩, rfl⟩
    · rintro ⟨i, t, ⟨ht, h⟩, rfl⟩
      exact ⟨mem_model_iff.2 ⟨i, t, ht, rfl⟩, by rwa [coord_smul_dir]⟩
  rw [Subtype.isCompact_iff, h2]
  exact isCompact_iUnion fun i =>
    ((isCompact_closedBall 0 r).inter_left k.isClosed_half).image (by fun_prop)

/-- A map of a part of a node is continuous if it is continuous on both branches. -/
theorem continuousOn_of_branches {Y : Type*} [TopologicalSpace Y] {f : k.model → Y}
    {K : Set k.model} (hK : IsClosed K)
    (h : ∀ i, ContinuousOn f (K ∩ {w | k.coord w • k.dir i = w})) : ContinuousOn f K := by
  have h1 (i : Bool) : IsClosed (K ∩ {w : k.model | k.coord w • k.dir i = w}) :=
    hK.inter (isClosed_eq (by fun_prop) continuous_subtype_val)
  refine ((h false).union_of_isClosed (h true) (h1 false) (h1 true)).mono fun w hw => ?_
  obtain ⟨i, t, -, ht⟩ := mem_model_iff.1 w.2
  have h2 : k.coord w • k.dir i = w := by rw [← ht, coord_smul_dir]
  cases i
  exacts [.inl ⟨hw, h2⟩, .inr ⟨hw, h2⟩]

end NodeKind

end SkeinsOnBranes
