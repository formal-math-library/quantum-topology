import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The branching line

`BranchingLine` is the space obtained from two copies of the real line by identifying each
negative number with its twin: a line that forks at `0` into two half-lines `[0, ∞)`.

* The two copies (`BranchingLine.copy`) are open subsets that cover it, each a copy of the line,
  and they meet in the common open half-line of negative numbers, again a copy of the line
  (`BranchingLine.sheetDiffeomorph`, `BranchingLine.overlapDiffeomorph`,
  `BranchingLine.sheet_sup_sheet`).
* With the inverses of the two copies as charts it is a smooth manifold modelled on `ℝ¹`.
* The two copies of `0` cannot be separated: it is connected and not Hausdorff
  (`BranchingLine.not_t2Space`).

It is the standard example of a smooth "manifold" with a finite good cover that fails only the
Hausdorff axiom.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

/-- The equivalence relation on two copies of the line `ℝ¹` that identifies each point of
negative coordinate with its twin. -/
def branchingLineSetoid : Setoid (EuclideanSpace ℝ (Fin 1) × Bool) where
  r p q := p.1 = q.1 ∧ (p.2 = q.2 ∨ p.1.ofLp 0 < 0)
  iseqv :=
    ⟨fun _ => ⟨rfl, Or.inl rfl⟩,
      fun {p q} h => ⟨h.1.symm, h.2.imp Eq.symm fun hlt => h.1 ▸ hlt⟩,
      fun {p q r} h h' => ⟨h.1.trans h'.1, by
        rcases h.2 with h2 | h2
        · rcases h'.2 with h3 | h3
          · exact Or.inl (h2.trans h3)
          · exact Or.inr (h.1 ▸ h3)
        · exact Or.inr h2⟩⟩

/-- The branching line: two copies of the line `ℝ¹` glued along the open half-line of negative
numbers. -/
def BranchingLine : Type :=
  Quotient branchingLineSetoid

namespace BranchingLine

/-- The quotient topology on the branching line. -/
instance : TopologicalSpace BranchingLine :=
  inferInstanceAs (TopologicalSpace (Quotient branchingLineSetoid))

/-- The copy of index `k` of the line in the branching line. -/
def copy (k : Bool) (x : EuclideanSpace ℝ (Fin 1)) : BranchingLine :=
  Quotient.mk branchingLineSetoid (x, k)

/-- Two points of the copies agree in the branching line exactly when they are the same number and
lie in the same copy or are negative. -/
theorem copy_eq_copy_iff {k l : Bool} {x y : EuclideanSpace ℝ (Fin 1)} :
    copy k x = copy l y ↔ x = y ∧ (k = l ∨ x.ofLp 0 < 0) :=
  Quotient.eq (r := branchingLineSetoid)

/-- Each copy of the line is a continuous map into the branching line. -/
theorem continuous_copy (k : Bool) : Continuous (copy k) :=
  continuous_quotient_mk'.comp (Continuous.prodMk_left k)

/-- Each copy of the line is an injective map into the branching line. -/
theorem copy_injective (k : Bool) : Function.Injective (copy k) := fun _ _ h =>
  (copy_eq_copy_iff.mp h).1

/-- Every point lies in one of the two copies. -/
theorem exists_copy_eq (p : BranchingLine) : ∃ k x, copy k x = p := by
  induction p using Quotient.inductionOn with
  | _ a => exact ⟨a.2, a.1, rfl⟩

/-- The number under a point of the branching line. -/
def coord : BranchingLine → EuclideanSpace ℝ (Fin 1) :=
  Quotient.lift Prod.fst fun _ _ h => h.1

/-- The number under the point `copy k x` of the branching line is `x`. -/
@[simp]
theorem coord_copy (k : Bool) (x : EuclideanSpace ℝ (Fin 1)) : coord (copy k x) = x :=
  rfl

/-- The two copies are open embeddings. -/
theorem isOpenEmbedding_copy (k : Bool) : IsOpenEmbedding (copy k) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_copy k)
    (copy_injective k) fun U hU => ?_
  change IsOpen (Quotient.mk branchingLineSetoid ⁻¹' (copy k '' U))
  have h : Quotient.mk branchingLineSetoid ⁻¹' (copy k '' U) =
      U ×ˢ {k} ∪ (U ∩ {x | x.ofLp 0 < 0}) ×ˢ univ := by
    ext ⟨y, b⟩
    simp only [mem_preimage, mem_union, mem_prod, mem_singleton_iff, mem_inter_iff,
      mem_ofPred_eq, mem_univ, and_true]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨rfl, h2⟩ := copy_eq_copy_iff.mp h
      rcases h2 with h2 | h2
      · exact Or.inl ⟨hx, h2.symm⟩
      · exact Or.inr ⟨hx, h2⟩
    · rintro (⟨hy, rfl⟩ | ⟨hy, hlt⟩)
      · exact ⟨y, hy, rfl⟩
      · exact ⟨y, hy, copy_eq_copy_iff.mpr ⟨rfl, Or.inr hlt⟩⟩
  rw [h]
  exact (hU.prod (isOpen_discrete _)).union
    ((hU.inter (isOpen_lt (by fun_prop) continuous_const)).prod isOpen_univ)

/-- The two copies of `0` cannot be separated: the branching line is not Hausdorff. -/
theorem not_t2Space : ¬ T2Space BranchingLine := by
  intro h
  have hne : copy false 0 ≠ copy true 0 := fun h' => by
    have := (copy_eq_copy_iff.mp h').2
    simp at this
  obtain ⟨V₀, V₁, hV₀, hV₁, h0, h1, hd⟩ := t2_separation hne
  have hW : IsOpen (copy false ⁻¹' V₀ ∩ copy true ⁻¹' V₁) :=
    (hV₀.preimage (continuous_copy false)).inter (hV₁.preimage (continuous_copy true))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW 0 ⟨h0, h1⟩
  have hy : EuclideanSpace.single (0 : Fin 1) (-(ε / 2)) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) ε := by
    rw [mem_ball_zero_iff, PiLp.norm_single, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨hy0, hy1⟩ := hball hy
  have h2 : copy false (EuclideanSpace.single (0 : Fin 1) (-(ε / 2))) =
      copy true (EuclideanSpace.single (0 : Fin 1) (-(ε / 2))) :=
    copy_eq_copy_iff.mpr ⟨rfl, Or.inr (by simpa using half_pos hε)⟩
  rw [mem_preimage, h2] at hy0
  exact disjoint_left.mp hd hy0 hy1

/-- The chart of index `k`: the inverse of the copy of index `k` of the line. -/
def chart (k : Bool) : OpenPartialHomeomorph BranchingLine (EuclideanSpace ℝ (Fin 1)) :=
  ((isOpenEmbedding_copy k).toOpenPartialHomeomorph (copy k)).symm

/-- The source of the chart of index `k` of the branching line is the copy of index `k` of the line.
-/
@[simp]
theorem chart_source (k : Bool) : (chart k).source = range (copy k) := by
  simp [chart]

/-- The target of the chart of index `k` of the branching line is the whole line. -/
@[simp]
theorem chart_target (k : Bool) : (chart k).target = univ := by
  simp [chart]

/-- The inverse of the chart of index `k` of the branching line is the copy of index `k` of the
line. -/
@[simp]
theorem chart_symm_apply (k : Bool) (x : EuclideanSpace ℝ (Fin 1)) :
    (chart k).symm x = copy k x :=
  rfl

/-- On the copy of index `k`, the chart of index `k` reads off the number under a point. -/
theorem chart_apply_of_mem {k : Bool} {p : BranchingLine} (hp : p ∈ range (copy k)) :
    chart k p = coord p := by
  obtain ⟨x, rfl⟩ := hp
  exact (isOpenEmbedding_copy k).toOpenPartialHomeomorph_left_inv (copy k)

/-- The branching line is covered by the charts inverse to its two copies of the line. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin 1)) BranchingLine where
  atlas := range chart
  chartAt p := open Classical in if p ∈ range (copy false) then chart false else chart true
  mem_chart_source p := by
    split_ifs with h
    · simpa using h
    · obtain ⟨k, x, rfl⟩ := exists_copy_eq p
      cases k
      · exact (h (mem_range_self x)).elim
      · simp
  chart_mem_atlas p := by
    split_ifs
    · exact mem_range_self false
    · exact mem_range_self true

/-- The chart of index `k` belongs to the atlas of the branching line. -/
theorem chart_mem_atlas (k : Bool) : chart k ∈ atlas (EuclideanSpace ℝ (Fin 1)) BranchingLine :=
  mem_range_self k

/-- The two charts change into each other by the identity of the negative half-line: the
branching line is a smooth manifold. -/
instance : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ BranchingLine := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
  refine contDiffOn_id.congr fun x hx => ?_
  have hx' : copy k x ∈ range (copy l) := by simpa using hx
  simp [chart_apply_of_mem hx']

/-! ### The good cover by the two copies -/

/-- Each copy of the line is a smooth map into the branching line. -/
theorem contMDiff_copy (k : Bool) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ (copy k) := by
  have h := contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) (n := ∞)
    (IsManifold.subset_maximalAtlas (chart_mem_atlas k))
  rw [chart_target, contMDiffOn_univ] at h
  exact h

/-- The number under a point is a smooth function on each copy of the line. -/
theorem contMDiffOn_coord (k : Bool) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ coord
      (range (copy k)) := by
  have h := contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) (n := ∞)
    (IsManifold.subset_maximalAtlas (chart_mem_atlas k))
  rw [chart_source] at h
  exact h.congr fun p hp => (chart_apply_of_mem hp).symm

/-- The copy of index `k` of the line, as an open subset of the branching line. -/
def sheet (k : Bool) : TopologicalSpace.Opens BranchingLine :=
  ⟨range (copy k), (isOpenEmbedding_copy k).isOpen_range⟩

/-- The two copies of the line cover the branching line. -/
theorem sheet_sup_sheet : sheet false ⊔ sheet true = ⊤ := by
  refine eq_top_iff.2 fun p _ => ?_
  obtain ⟨k, x, rfl⟩ := exists_copy_eq p
  cases k
  · exact Or.inl (mem_range_self x)
  · exact Or.inr (mem_range_self x)

/-- The two copies of the line meet in the points over the negative numbers. -/
theorem mem_sheet_inf_sheet_iff {p : BranchingLine} :
    p ∈ sheet false ⊓ sheet true ↔ (coord p).ofLp 0 < 0 := by
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    obtain ⟨rfl, h2⟩ := copy_eq_copy_iff.mp hy
    simpa using h2
  · intro h
    obtain ⟨k, x, rfl⟩ := exists_copy_eq p
    have hx : x.ofLp 0 < 0 := h
    exact ⟨⟨x, copy_eq_copy_iff.mpr ⟨rfl, Or.inr hx⟩⟩, ⟨x, copy_eq_copy_iff.mpr ⟨rfl, Or.inr hx⟩⟩⟩

/-- Each copy of the line in the branching line is diffeomorphic to the line. -/
def sheetDiffeomorph (k : Bool) :
    sheet k ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))⟯
      EuclideanSpace ℝ (Fin 1) where
  toFun p := coord p.1
  invFun x := ⟨copy k x, mem_range_self x⟩
  left_inv := by rintro ⟨_, x, rfl⟩; rfl
  right_inv _ := rfl
  contMDiff_toFun := (contMDiffOn_coord k).comp_contMDiff contMDiff_subtype_val fun p => p.2
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1 (contMDiff_copy k)

/-- The map `t ↦ (t)` from `ℝ` to `ℝ¹` is smooth. -/
theorem single_contDiff :
    ContDiff ℝ ∞ fun t : ℝ => (EuclideanSpace.single (0 : Fin 1) t : EuclideanSpace ℝ (Fin 1)) := by
  have h : (fun t : ℝ => (EuclideanSpace.single (0 : Fin 1) t : EuclideanSpace ℝ (Fin 1))) =
      fun t => t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    funext t
    ext i
    simp
  rw [h]
  exact contDiff_id.smul contDiff_const

/-- The overlap of the two copies of the line, the half-line of negative numbers, is diffeomorphic
to the line, through `x ↦ log (-x)` and `y ↦ -exp y`. -/
def overlapDiffeomorph :
    (sheet false ⊓ sheet true : TopologicalSpace.Opens BranchingLine)
      ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))⟯
      EuclideanSpace ℝ (Fin 1) where
  toFun p := EuclideanSpace.single 0 (Real.log (-(coord p.1).ofLp 0))
  invFun y := ⟨copy false (EuclideanSpace.single 0 (-Real.exp (y.ofLp 0))),
    mem_sheet_inf_sheet_iff.2 (by simp [Real.exp_pos])⟩
  left_inv := by
    rintro ⟨p, hp⟩
    have h := mem_sheet_inf_sheet_iff.1 hp
    obtain ⟨k, x, rfl⟩ := exists_copy_eq p
    have hx : x.ofLp 0 < 0 := h
    refine Subtype.ext (copy_eq_copy_iff.mpr ⟨?_, Or.inr (by simp [Real.exp_pos])⟩)
    ext i
    rw [Fin.eq_zero i]
    simp [Real.exp_log_eq_abs hx.ne, abs_of_neg hx]
  right_inv y := by
    ext i
    rw [Fin.eq_zero i]
    simp
  contMDiff_toFun := by
    have hp : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 1) => z.ofLp 0 :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
    have hl : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
        (fun z : EuclideanSpace ℝ (Fin 1) => EuclideanSpace.single (0 : Fin 1)
          (Real.log (-z.ofLp 0))) {z | z.ofLp 0 < 0} := by
      refine contMDiffOn_iff_contDiffOn.2 fun z hz => ContDiffAt.contDiffWithinAt ?_
      have hz' : -z.ofLp 0 ≠ 0 := (neg_pos.2 hz).ne'
      have h1 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 1) => Real.log (-z.ofLp 0)) z :=
        (hp.neg.contDiffAt (x := z)).log hz'
      exact single_contDiff.contDiffAt.comp z h1
    exact (hl.comp ((contMDiffOn_coord false).mono fun p hp => hp.1) fun p hp =>
      mem_sheet_inf_sheet_iff.1 hp).comp_contMDiff contMDiff_subtype_val fun p => p.2
  contMDiff_invFun := by
    refine (ContMDiff.subtypeVal_comp_iff _ _).1 ?_
    have hp : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 1) => z.ofLp 0 :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
    exact (contMDiff_copy false).comp
      (single_contDiff.comp (Real.contDiff_exp.comp hp).neg).contMDiff

end BranchingLine
