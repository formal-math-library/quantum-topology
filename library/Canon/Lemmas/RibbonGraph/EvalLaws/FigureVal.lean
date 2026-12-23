/-
The value of a ribbon diagram without annuli depends only on its figure.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.Reshaping
import Canon.Lemmas.RibbonGraph.EvalLaws.ReparamCurve
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureRelabel
import Canon.Lemmas.RibbonGraph.EvalLaws.RelabelCut
import Canon.Lemmas.RibbonGraph.EvalLaws.CuttingExists
import Canon.Lemmas.RibbonGraph.EvalLaws.FamilyVal

/-!
# The value of a diagram depends only on its figure

Two ribbon diagrams without annuli that have one figure have the same value. The first diagram
is relabelled into the graph of the second; the relabelled diagram has the same value, since
the cut construction does not see the numbers of the ribbons and coupons. The second diagram
is then a reshaping of the relabelled one: its ribbons are the same arcs run at other speeds,
its framings lie in the same classes and its squares agree on the unit square. A reshaping is
joined to the diagram by two smooth families of diagrams, along which the value is constant.

## Main results

* `RibbonGraphB.Diagram.Relabelling.val_relabel`: the relabelled diagram has the same value.
* `RibbonGraphB.Diagram.Reshaping.val_eq`: a diagram with the data of a reshaping has the value
  of the diagram.
* `RibbonGraphB.Diagram.exists_reshaping_of_figure_eq`: the second of two diagrams with one
  figure is a reshaping of the first relabelled.
* `RibbonGraphB.Diagram.val_eq_of_figure_eq`: diagrams without annuli with one figure have the
  same value.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

namespace Diagram

section Figure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {W X : Diagram A B} (h : W.figure = X.figure)
  (hann : ∀ r, W.graph.annular r = false)

include h hann in
/-- A diagram with the figure of a diagram without annuli has no annuli. -/
theorem annular_eq_false_of_figure_eq (r : Fin X.graph.ribbons) : X.graph.annular r = false := by
  obtain ⟨r, rfl⟩ := (ribbonEquiv h).surjective r
  rw [annular_ribbonEquiv h r]
  exact hann r

/-- The ribbons of the relabelled diagram correspond to the ribbons of the second diagram with
the same numbers. -/
theorem ribbonEquiv_relabelOfFigureEq (r : Fin X.graph.ribbons) :
    ribbonEquiv (figure_relabelOfFigureEq h hann) r = r := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 := relabelOfFigureEq_strand_level h hann r false
  exact (eq_ribbonEquiv (figure_relabelOfFigureEq h hann) (r := r) (r' := r) (s := 0) (s' := 0)
    h0 h0 (by simpa [level] using h1.symm)).symm

/-- Over a point of a ribbon of the relabelled diagram, the ribbon of the second diagram with
the same number has a positive multiple of its velocity, and its framing vector is a positive
multiple of the framing vector up to a multiple of the velocity. -/
theorem exists_param_relabelOfFigureEq (r : Fin X.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ u ∈ Icc (0 : ℝ) 1, X.strand r u = (relabelOfFigureEq h hann).strand r s ∧
      (∃ a > (0 : ℝ), deriv ((relabelOfFigureEq h hann).strand r) s = a • deriv (X.strand r) u) ∧
      ∃ b > (0 : ℝ), ∃ c : ℝ, X.framing r u = b • (relabelOfFigureEq h hann).framing r s +
        c • deriv ((relabelOfFigureEq h hann).strand r) s := by
  obtain ⟨u, hu, h1, -, ⟨a, ha, h2⟩, b, hb, c, h3⟩ :=
    exists_strand_ribbonEquiv (figure_relabelOfFigureEq h hann) r hs
  rw [ribbonEquiv_relabelOfFigureEq] at h1 h2 h3
  have h2' : a • deriv (X.strand r) u = deriv ((relabelOfFigureEq h hann).strand r) s := by
    have ho : outward (X.graph.dir r) ≠ 0 := by cases X.graph.dir r <;> simp [outward]
    refine smul_right_injective _ ho ?_
    show outward (X.graph.dir r) • a • deriv (X.strand r) u = _
    rw [smul_smul, mul_comm]
    exact h2
  refine ⟨u, hu, h1, ⟨a, ha, h2'.symm⟩, b⁻¹, inv_pos.2 hb, -(c / (b * a)), ?_⟩
  have e : b⁻¹ * c + -(c / (b * a)) * a = 0 := by
    field_simp
    ring
  rw [← h3, ← h2', smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hb.ne', one_smul,
    add_assoc, ← add_smul, e, zero_smul, add_zero]


/-- A free end of a ribbon of the relabelled diagram that ends vertically at a point with a
framing vector is an end of the ribbon of the second diagram that ends vertically at the same
point with the same framing vector: both are the framing vector of the point of the boundary at
the end. -/
theorem isVerticalEnd_of_relabelOfFigureEq {b : Fin X.graph.ribbons × Bool}
    (hb : X.graph.IsFree b) {top : Bool} {p v : ℝ × ℝ}
    (hv : IsVerticalEnd ((relabelOfFigureEq h hann).strand b.1)
      ((relabelOfFigureEq h hann).framing b.1) b.2 top p v) :
    IsVerticalEnd (X.strand b.1) (X.framing b.1) b.2 top p v := by
  obtain ⟨top', a', ha', -, -, hv'⟩ := X.free_end b hb
  obtain ⟨top₀, a₀, ha₀, -, -, hv₀⟩ := (relabelOfFigureEq h hann).free_end b hb
  have e1 := hv.1.symm.trans hv₀.1
  have e2 := hv.2.1.symm.trans hv₀.2.1
  have e3 := hv'.1.symm.trans
    ((relabelOfFigureEq_strand_level h hann b.1 b.2).symm.trans hv₀.1)
  simp only [Prod.mk.injEq] at e1 e2 e3
  obtain rfl : top = top₀ := level_inj e1.2.2
  obtain rfl : top' = top := level_inj e3.2.2
  obtain rfl : a' = a₀ := Boundary.position_injective _ a' ha' a₀ ha₀ (Prod.ext e3.1 e3.2.1)
  obtain rfl : p = a'.1 := Prod.ext e1.1 e1.2.1
  obtain rfl : v = a'.2.1 := Prod.ext e2.1 e2.2.1
  exact hv'

/-- **The second of two diagrams with one figure is a reshaping of the first relabelled**: its
ribbons are the ribbons of the relabelled diagram run at other speeds, its framing vectors lie
in the same classes, and its squares are the same on the unit square. -/
theorem exists_reshaping_of_figure_eq :
    ∃ Q : (relabelOfFigureEq h hann).Reshaping,
      Q.strand = X.strand ∧ Q.framing = X.framing ∧ Q.plaque = X.plaque := by
  have hannX := annular_eq_false_of_figure_eq h hann
  have hinj : ∀ r, InjOn (X.strand r) (Icc 0 1) := by
    intro r s hs s' hs' hss
    rcases (X.strand_injective r r s s' hs hs' hss).2 with h1 | ⟨h1, -⟩
    · exact h1
    · rw [hannX r] at h1
      exact absurd h1 Bool.false_ne_true
  have hφ : ∀ r, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      φ s ∈ Icc (0 : ℝ) 1 ∧ X.strand r (φ s) = (relabelOfFigureEq h hann).strand r s ∧
        0 < deriv φ s := by
    intro r
    refine exists_contDiff_reparam ((relabelOfFigureEq h hann).strand_contDiff r)
      (X.strand_contDiff r) (hinj r) (fun u hu => (X.framing_independent r u hu).ne_zero 0) ?_ ?_ ?_
    · simpa [level] using relabelOfFigureEq_strand_level h hann r false
    · simpa [level] using relabelOfFigureEq_strand_level h hann r true
    · intro s hs
      obtain ⟨u, hu, h1, h2, -⟩ := exists_param_relabelOfFigureEq h hann r hs
      exact ⟨u, hu, h1, h2⟩
  choose φ hφ1 hφ2 hφ3 hφ4 using hφ
  refine ⟨{ strand := X.strand
            framing := X.framing
            plaque := X.plaque
            φ := φ
            strand_contDiff := X.strand_contDiff
            framing_contDiff := X.framing_contDiff
            plaque_contDiff := X.plaque_contDiff
            φ_contDiff := hφ1
            φ_zero := hφ2
            φ_one := hφ3
            φ_mem := fun r s hs => (hφ4 r s hs).1
            deriv_φ_pos := fun r s hs => (hφ4 r s hs).2.2
            strand_eq := fun r s hs => (hφ4 r s hs).2.1
            framing_eq := ?_
            plaque_eq := fun c q hq => (relabelOfFigureEq_plaque h hann c hq).symm
            vertical := fun b hb top p v hv => isVerticalEnd_of_relabelOfFigureEq h hann hb hv },
    rfl, rfl, rfl⟩
  intro r s hs
  obtain ⟨u, hu, h1, -, h3⟩ := exists_param_relabelOfFigureEq h hann r hs
  obtain rfl : u = φ r s := hinj r hu (hφ4 r s hs).1 (h1.trans (hφ4 r s hs).2.1.symm)
  exact h3

end Figure

section Value

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  {A B : Boundary V} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **The relabelled diagram has the same value**, for a diagram without annuli: a cutting of
the diagram is a cutting of the relabelled diagram with the same value. -/
theorem Relabelling.val_relabel {D : Diagram A B} {Γ : RibbonGraphB} {col : Γ.Colouring V}
    (R : D.Relabelling Γ col) (hann : ∀ r, D.graph.annular r = false) (hA : A.IsCentred)
    (hB : B.IsCentred) : (D.relabel R).val hθ hA hB = D.val hθ hA hB := by
  obtain ⟨X⟩ := D.nonempty_cutting
  have hR : ∀ r, (D.relabel R).graph.annular r = false := fun r => by
    obtain ⟨r, rfl⟩ := R.ribbon.surjective r
    exact (R.annular r).trans (hann r)
  rw [val_eq_cutting_val hθ hR hA hB (R.cutting X), val_eq_cutting_val hθ hann hA hB X]
  exact R.val_cutting_plug hθ X hA hB

/-- **A diagram with the data of a reshaping has the value of the diagram**, for a diagram
without annuli: the value is constant along the two smooth families that join them. -/
theorem Reshaping.val_eq {D : Diagram A B} (Q : D.Reshaping)
    (hann : ∀ r, D.graph.annular r = false) {X : Diagram A B}
    (hX : X.shape = ⟨D.graph, D.colouring, Q.strand, Q.framing, Q.plaque⟩) (hA : A.IsCentred)
    (hB : B.IsCentred) : D.val hθ hA hB = X.val hθ hA hB := by
  have h1 := (Q.mixFamily hann).val_eq hθ hA hB isOpen_univ (isPreconnected_univ (α := ℝ))
    hann (mem_univ 0) (mem_univ 1)
  have h2 := (Q.speedFamily hann hX).val_eq hθ hA hB isOpen_univ
    (isPreconnected_univ (α := ℝ)) hann (mem_univ 0) (mem_univ 1)
  rw [Q.mixFamily_diagram_zero hann, Q.mixFamily_diagram_one hann hX] at h1
  rw [Q.speedFamily_diagram_one hann hX] at h2
  exact h1.trans h2

/-- **The value of a diagram without annuli depends only on its figure.** -/
theorem val_eq_of_figure_eq {W X : Diagram A B} (h : W.figure = X.figure)
    (hann : ∀ r, W.graph.annular r = false) (hA : A.IsCentred) (hB : B.IsCentred) :
    W.val hθ hA hB = X.val hθ hA hB := by
  obtain ⟨Q, h1, h2, h3⟩ := exists_reshaping_of_figure_eq h hann
  have hannX := annular_eq_false_of_figure_eq h hann
  have hX : X.shape = ⟨(relabelOfFigureEq h hann).graph, (relabelOfFigureEq h hann).colouring,
      Q.strand, Q.framing, Q.plaque⟩ := by
    rw [h1, h2, h3]
    rfl
  exact ((relabellingOfFigureEq h hann).val_relabel hθ hann hA hB).symm.trans
    (Q.val_eq hθ hannX hX hA hB)

end Value

end Diagram

end RibbonGraphB
