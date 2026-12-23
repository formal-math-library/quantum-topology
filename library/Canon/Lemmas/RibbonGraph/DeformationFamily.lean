/-
Deformations of ribbon diagrams as smooth families of ribbon diagrams.
-/
import Canon.RibbonGraph.Deformation
import Canon.RibbonGraph.Family
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Separation.Lemmas

/-!
# Deformations of ribbon diagrams and smooth families

One smooth deformation through ribbon diagrams is the same as a smooth family of ribbon diagrams
over the times `[0, 1]`. A smooth step of the time extends it to a family over all times.

## Main definitions

* `RibbonGraphB.Diagram.Family.extendTime`: a family over `[0, 1]` as a family over all times.

## Main results

* `RibbonGraphB.Diagram.isDeformationStep_iff_exists_family`: a deformation step is a smooth
  family over `[0, 1]`.
* `RibbonGraphB.Diagram.Family.isDeformableTo`: the ends of a family are deformable into each
  other.
* `RibbonGraphB.Diagram.IsDeformationStep.exists_family`: its ends are two members of a family over
  all times.
* `RibbonGraphB.Diagram.isDeformationWithin_iff_exists_family`: the same for a deformation inside a
  set of space.
* `RibbonGraphB.Diagram.Family.strand_free_eq`: over an interval of times the free ends of the
  diagrams of a family do not move.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D D' D'' : Diagram A B}

/-- Two diagrams with the same figure are deformable into each other. -/
theorem isDeformableTo_of_figure_eq (h : D.figure = D'.figure) : D.IsDeformableTo D' :=
  Relation.EqvGen.rel _ _ (Or.inl h)

/-- A diagram is deformable into itself. -/
theorem IsDeformableTo.refl (D : Diagram A B) : D.IsDeformableTo D :=
  Relation.EqvGen.refl _

/-- Being deformable into each other is symmetric. -/
theorem IsDeformableTo.symm (h : D.IsDeformableTo D') : D'.IsDeformableTo D :=
  Relation.EqvGen.symm _ _ h

/-- Being deformable into each other is transitive. -/
theorem IsDeformableTo.trans (h : D.IsDeformableTo D') (h' : D'.IsDeformableTo D'') :
    D.IsDeformableTo D'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Diagrams with the same data have the same shape. -/
theorem shape_eq_of_data_eq {S : Diagram A B} {Γ : RibbonGraphB} {col : Γ.Colouring C}
    {γ ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ} {κ : Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : S.data = ⟨Γ, col, γ, ν, κ⟩) : S.shape = ⟨Γ, col, γ, ν, κ⟩ :=
  congrArg (fun p => (⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩ : Shape C)) h

/-- Diagrams with the same shape have the same data. -/
theorem data_eq_of_shape_eq {S : Diagram A B} {F : Shape C} (h : S.shape = F) :
    S.data = ⟨F.graph, F.colouring, F.strand, F.framing, F.plaque⟩ := by
  subst h
  rfl

/-- A deformation step is the same thing as a smooth family over `[0, 1]` with these two ends. -/
theorem isDeformationStep_iff_exists_family {E E' : Diagram A B} :
    E.IsDeformationStep E' ↔ ∃ F : Family A B (Icc (0 : ℝ) 1),
      E.shape = F.shapeAt 0 ∧ E'.shape = F.shapeAt 1 := by
  constructor
  · rintro ⟨γ, ν, κ, hγ, hν, hκ, hS, h₀, h₁⟩
    exact ⟨⟨E.graph, E.colouring, γ, ν, κ, hγ, hν, hκ,
      fun t ht => (hS t ht).imp fun _ h => shape_eq_of_data_eq h⟩,
      shape_eq_of_data_eq h₀, shape_eq_of_data_eq h₁⟩
  · rintro ⟨F, h₀, h₁⟩
    obtain rfl := F.eq_diagram (left_mem_Icc.2 zero_le_one) h₀
    exact ⟨F.strand, F.framing, F.plaque, F.strand_contDiffOn, F.framing_contDiffOn,
      F.plaque_contDiffOn, fun t ht => (F.exists_diagram t ht).imp fun _ h => data_eq_of_shape_eq h,
      rfl, data_eq_of_shape_eq h₁⟩

/-- The two ends of a smooth family over `[0, 1]` are deformable into each other. -/
theorem Family.isDeformableTo (F : Family A B (Icc (0 : ℝ) 1)) :
    (F.diagram 0 (left_mem_Icc.2 zero_le_one)).IsDeformableTo
      (F.diagram 1 (right_mem_Icc.2 zero_le_one)) :=
  Relation.EqvGen.rel _ _ (Or.inr (isDeformationStep_iff_exists_family.2 ⟨F, rfl, rfl⟩))

/-- A family over `[0, 1]` followed by the smooth step of the time: a family over all times. -/
def Family.extendTime (F : Family A B (Icc (0 : ℝ) 1)) : Family A B univ where
  graph := F.graph
  colouring := F.colouring
  strand r z := F.strand r (Real.smoothTransition z.1, z.2)
  framing r z := F.framing r (Real.smoothTransition z.1, z.2)
  plaque c z := F.plaque c (Real.smoothTransition z.1, z.2)
  strand_contDiffOn r := (F.strand_contDiffOn r).comp
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun _ _ => ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, trivial⟩
  framing_contDiffOn r := (F.framing_contDiffOn r).comp
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun _ _ => ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, trivial⟩
  plaque_contDiffOn c := (F.plaque_contDiffOn c).comp
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun _ _ => ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, trivial⟩
  exists_diagram t _ :=
    F.exists_diagram _ ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

/-- The two ends of a deformation step are two members of a smooth family over all times. -/
theorem IsDeformationStep.exists_family {E E' : Diagram A B} (h : E.IsDeformationStep E') :
    ∃ F : Family A B univ, E = F.diagram 0 (mem_univ 0) ∧ E' = F.diagram 1 (mem_univ 1) := by
  obtain ⟨F, h₀, h₁⟩ := isDeformationStep_iff_exists_family.1 h
  exact ⟨F.extendTime, F.extendTime.eq_diagram (mem_univ 0) (h₀.trans (by
    simp [Family.shapeAt, Family.extendTime])), F.extendTime.eq_diagram (mem_univ 1) (h₁.trans (by
    simp [Family.shapeAt, Family.extendTime]))⟩

/-- A diagram is reached from another one by a smooth deformation inside the set `N` exactly when
the two are the ends of a smooth family of diagrams over `[0, 1]` inside `N`. -/
theorem isDeformationWithin_iff_exists_family {N : Set (ℝ × ℝ × ℝ)} {E E' : Diagram A B} :
    E.IsDeformationWithin N E' ↔ ∃ F : Family A B (Icc (0 : ℝ) 1),
      (∀ t (ht : t ∈ Icc (0 : ℝ) 1), (F.diagram t ht).support ⊆ N) ∧
        F.diagram 0 (left_mem_Icc.2 zero_le_one) = E ∧
        F.diagram 1 (right_mem_Icc.2 zero_le_one) = E' := by
  constructor
  · rintro ⟨γ, ν, κ, hγ, hν, hκ, hS, h0, h1⟩
    let F : Family A B (Icc (0 : ℝ) 1) :=
      ⟨E.graph, E.colouring, γ, ν, κ, hγ, hν, hκ,
        fun t ht => (hS t ht).imp fun _ h => shape_eq_of_data_eq h.2⟩
    have hF : ∀ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {S : Diagram A B},
        S.data = ⟨E.graph, E.colouring, fun r s => γ r (t, s), fun r s => ν r (t, s),
          fun c q => κ c (t, q)⟩ → F.diagram t ht = S := fun {_} ht {_} h =>
      (F.eq_diagram ht (shape_eq_of_data_eq h)).symm
    refine ⟨F, fun t ht => ?_, hF _ h0, hF _ h1⟩
    obtain ⟨S, hN, hd⟩ := hS t ht
    rw [hF ht hd]
    exact hN
  · rintro ⟨F, hN, rfl, rfl⟩
    exact ⟨F.strand, F.framing, F.plaque, F.strand_contDiffOn, F.framing_contDiffOn,
      F.plaque_contDiffOn, fun t ht => ⟨F.diagram t ht, hN t ht, rfl⟩, rfl, rfl⟩

namespace Family

variable {I : Set ℝ} (F : Family A B I)

/-- Over an interval of times a free end of the diagrams of a family does not move: it is one
of the finitely many points of the two boundaries. -/
theorem strand_free_eq (hI : IsPreconnected I) {b : Fin F.graph.ribbons × Bool}
    (hb : F.graph.IsFree b) {t t' : ℝ} (ht : t ∈ I) (ht' : t' ∈ I) :
    F.strand b.1 (t, level b.2) = F.strand b.1 (t', level b.2) := by
  have hfin : ((fun t => F.strand b.1 (t, level b.2)) '' I).Finite := by
    refine ((A.finite.image fun a => (a.1.1, a.1.2, level false)).union
      (B.finite.image fun a => (a.1.1, a.1.2, level true))).subset ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨top, a, ha, -, -, hv⟩ := (F.diagram u hu).free_end b hb
    cases top
    · exact Or.inl ⟨a, ha, hv.1.symm⟩
    · exact Or.inr ⟨a, ha, hv.1.symm⟩
  have hcont : ContinuousOn (fun t => F.strand b.1 (t, level b.2)) I :=
    (F.strand_contDiffOn b.1).continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun u hu => ⟨hu, mem_univ _⟩
  exact hfin.countable.isTotallyDisconnected _ subset_rfl (hI.image _ hcont) (mem_image_of_mem _ ht)
    (mem_image_of_mem _ ht')

end Family

end RibbonGraphB.Diagram

end
