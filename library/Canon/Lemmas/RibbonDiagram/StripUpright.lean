/-
The isotopy classes of coloured ribbon graphs in the strip are those of the ribbon diagrams over the
square.
-/
import Canon.Lemmas.FurtherNotions.RibbonIsotopy.Stages
import Canon.Lemmas.RibbonDiagram.StripFamily
import Canon.Lemmas.RibbonDiagram.StripMotion
import Canon.Lemmas.RibbonDiagram.StripStraightening
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.Diagrams

/-!
# Upright forms of ribbon graphs in the strip

The coupons of a ribbon graph in the strip `ℝ² × [0, 1]` may lie in any position, and the graph may
be as wide as it likes.  A motion of the points between the two planes turns the coupons upright and
brings the graph over the open unit square: the result, a ribbon diagram over the square, is an
upright form of the graph.  Isotopic graphs have isotopic upright forms.

## Main definitions and results

* `RibbonGraphB.StripGraph.IsUpright`, `RibbonGraphB.StripGraph.exists_isUpright`: upright forms.
* `RibbonGraphB.StripGraph.IsIsotopic.uprightClass_eq`: isotopic graphs have isotopic upright forms.
* `RibbonGraphB.StripGraph.classEquiv`: the isotopy classes of the diagrams over the square are
  those of the graphs in the strip.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology
open CompactFamily (IsIsotopy)

universe v u

noncomputable section

namespace RibbonGraphB.StripGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {K : Set (ℝ × ℝ × ℝ)} {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The diagram `D` over the square is an upright form of the graph `E` in the strip: a motion of
the points between the planes carries `E` onto `D`. -/
def IsUpright (E : StripGraph A B) (D : Diagram A B) : Prop :=
  ∃ K G, IsIsotopy K G ∧ K ⊆ inner ∧ D.figure = E.figure.map (G 1)

/-- The motion `G` puts the graph `E` in the strip upright and over the square. -/
structure IsStraightening (E : StripGraph A B) (K : Set (ℝ × ℝ × ℝ))
    (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  isIsotopy : IsIsotopy K G
  subset : K ⊆ inner
  upward : ∀ c, ∀ q ∈ unitSquare,
    0 < (fderiv ℝ (G 1) (E.plaque c q) (fderiv ℝ (E.plaque c) q (0, 1))).2.2
  mem_openCube : ∀ p ∈ E.support, p ∈ inner → G 1 p ∈ openCube

/-- Every graph in the strip can be put upright and over the square. -/
theorem exists_isStraightening (E : StripGraph A B) : ∃ K G, E.IsStraightening K G := by
  obtain ⟨K, G, hG, hK, h1, h2, h3⟩ := E.exists_straightening
  refine ⟨K, G, hG, hK, h3, ?_⟩
  rintro p (hp | hp) hps
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
    exact h1 r s hs hps
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact h2 c q hq

/-- Two upright forms of one graph can be deformed into each other. -/
theorem IsUpright.isDeformableTo {E : StripGraph A B} {D D' : Diagram A B} (h : E.IsUpright D)
    (h' : E.IsUpright D') : D.IsDeformableTo D' := by
  obtain ⟨K, G, hG, hK, hD⟩ := h
  obtain ⟨K', G', hG', hK', hD'⟩ := h'
  exact Diagram.isDeformableTo_of_figure_map hG hK hG' hK' hD hD'

namespace IsStraightening

variable {E : StripGraph A B} (h : E.IsStraightening K G)
include h

/-- The end of the motion. -/
theorem isMap : IsMap K (G 1) :=
  .of_isIsotopy h.isIsotopy h.subset 1

/-- The coupons of the image climb. -/
theorem map_upward : ∀ c, ∀ q ∈ unitSquare,
    0 < (fderiv ℝ ((E.map h.isMap).plaque c) q (0, 1)).2.2 := by
  intro c q hq
  have e : fderiv ℝ ((E.map h.isMap).plaque c) q (0, 1) = _ :=
    fderiv_comp_space (h.isMap.differentiable _)
      (((E.plaque_contDiff c).differentiable (by simp)).differentiableAt) _
  rw [e]
  exact h.upward c q hq

/-- The image lies over the square. -/
theorem map_mem_openCube : ∀ p ∈ (E.map h.isMap).support, p ∈ inner → p ∈ openCube := by
  rintro p (hp | hp) hps
  · obtain ⟨r, s, hs', rfl⟩ := mem_iUnion.1 hp
    exact h.mem_openCube _ (.inl (mem_iUnion.2 ⟨r, s, hs', rfl⟩)) (h.isMap.mem_inner_iff.1 hps)
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact h.mem_openCube _ (.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩)) (h.isMap.mem_inner_iff.1 hps)

/-- A graph that is put upright has an upright form. -/
theorem isUpright : E.IsUpright ((E.map h.isMap).toDiagram h.map_upward h.map_mem_openCube) :=
  ⟨K, G, h.isIsotopy, h.subset, figure_map E h.isMap⟩

end IsStraightening

/-- **Every graph in the strip has an upright form.** -/
theorem exists_isUpright (E : StripGraph A B) : ∃ D, E.IsUpright D :=
  let ⟨_, _, h⟩ := E.exists_isStraightening
  ⟨_, h.isUpright⟩

/-- A diagram over the square is an upright form of itself. -/
theorem isUpright_toStripGraph (D : Diagram A B) : D.toStripGraph.IsUpright D :=
  ⟨∅, _, CompactFamily.isIsotopy_id, empty_subset _, (Figure.map_id _).symm⟩

/-- A graph in the strip is isotopic to its upright forms. -/
theorem IsUpright.isIsotopic {E : StripGraph A B} {D : Diagram A B} (h : E.IsUpright D) :
    E.IsIsotopic D.toStripGraph := by
  obtain ⟨K, G, hG, hK, hD⟩ := h
  exact .trans _ _ _ (E.isIsotopic_map hG hK)
    (.rel _ _ (.inl ((figure_map E (.of_isIsotopy hG hK 1)).trans hD.symm)))

/-- The isotopy class of the upright forms of a graph in the strip. -/
def uprightClass (E : StripGraph A B) : Quot (Diagram.Isomorphic (A := A) (B := B)) :=
  Quot.mk _ E.exists_isUpright.choose

/-- The class of the upright forms is the class of each of them. -/
theorem IsUpright.uprightClass_eq {E : StripGraph A B} {D : Diagram A B} (h : E.IsUpright D) :
    E.uprightClass = Quot.mk _ D :=
  Quot.sound (E.exists_isUpright.choose_spec.isDeformableTo h).isomorphic

/-- In a smooth family the class of the upright forms does not change. -/
theorem Family.uprightClass_eq (F : Family A B) (t t' : ℝ) :
    (F.member t).uprightClass = (F.member t').uprightClass := by
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace
    (f := fun t => (F.member t).uprightClass)
    ((IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_) t t'
  obtain ⟨K, G, h⟩ := (F.member t₀).exists_isStraightening
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_upright h.isMap h.map_upward h.map_mem_openCube)
  filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
  have hsub : uIcc t₀ t ⊆ Metric.ball t₀ ε := by
    rw [← segment_eq_uIcc]
    exact (convex_ball t₀ ε).segment_subset (Metric.mem_ball_self hε) ht
  have key := isDeformableTo h.isMap (fun u hu => (hball u (hsub hu)).1)
    fun u hu => (hball u (hsub hu)).2
  have h₀ : (F.member t₀).IsUpright (((F.member t₀).map h.isMap).toDiagram
      (hball _ (hsub left_mem_uIcc)).1 (hball _ (hsub left_mem_uIcc)).2) :=
    ⟨K, G, h.isIsotopy, h.subset, figure_map (F.member t₀) h.isMap⟩
  have h₁ : (F.member t).IsUpright (((F.member t).map h.isMap).toDiagram
      (hball _ (hsub right_mem_uIcc)).1 (hball _ (hsub right_mem_uIcc)).2) :=
    ⟨K, G, h.isIsotopy, h.subset, figure_map (F.member t) h.isMap⟩
  rw [h₀.uprightClass_eq, h₁.uprightClass_eq]
  exact Quot.sound key.symm.isomorphic

/-- **Isotopic graphs in the strip have isotopic upright forms.** -/
theorem IsIsotopic.uprightClass_eq {E E' : StripGraph A B} (h : E.IsIsotopic E') :
    E.uprightClass = E'.uprightClass := by
  induction h with
  | rel E E' h =>
    rcases h with h | h
    · obtain ⟨K, G, hG, hK, hD⟩ := E.exists_isUpright.choose_spec
      exact (IsUpright.uprightClass_eq ⟨K, G, hG, hK, h ▸ hD⟩).symm
    · obtain ⟨F, rfl, rfl⟩ := h.exists_family
      exact F.uprightClass_eq 0 1
  | refl E => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

variable (A B) in
/-- **The isotopy classes of the diagrams over the square are those of the graphs in the strip.** -/
def classEquiv : Quot (Diagram.Isomorphic (A := A) (B := B)) ≃ Quot (IsIsotopic (A := A) (B := B))
    where
  toFun := Quot.map Diagram.toStripGraph fun _ _ h =>
    (FurtherNotions.RibbonIsotopy.isDeformableTo_of_isomorphic h).isIsotopic_toStripGraph
  invFun := Quot.lift uprightClass fun _ _ h => h.uprightClass_eq
  left_inv := by
    rintro ⟨D⟩
    exact (isUpright_toStripGraph D).uprightClass_eq
  right_inv := by
    rintro ⟨E⟩
    obtain ⟨D, h⟩ := E.exists_isUpright
    show Quot.map _ _ E.uprightClass = _
    rw [h.uprightClass_eq]
    exact (Quot.sound h.isIsotopic).symm

/-- The class of the upright forms of a graph goes to the class of the graph. -/
theorem IsUpright.classEquiv_mk {E : StripGraph A B} {D : Diagram A B} (h : E.IsUpright D) :
    classEquiv A B (Quot.mk _ D) = Quot.mk _ E :=
  (Quot.sound h.isIsotopic).symm

end RibbonGraphB.StripGraph

end
