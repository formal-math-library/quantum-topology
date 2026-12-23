/-
Isotopies of ribbon diagrams with surgery ribbons: what they carry, and what they keep.
-/
import Canon.SurgeredRibbon.Basic
import Canon.Lemmas.SurgeredRibbon.Closed
import Canon.Lemmas.RibbonGraph.FamilyPieces
import Canon.Lemmas.RibbonGraph.Isotopies
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureSubset

/-!
# Isotopies of ribbon diagrams with surgery ribbons

An isotopy of ribbon diagrams with surgery ribbons carries the surgery ribbons of the first onto
those of the second.  Isotopic diagrams with surgery ribbons both have surgery ribbons or both
have none, and their graphs both have ribbons or both have none.  Without surgery ribbons, they are
isotopic exactly when their graphs are isomorphic ribbon diagrams.

## Main results

* `RibbonGraphB.Figure.bands_map`: the stripped ribbons of the image of a figure.
* `RibbonGraphB.ESRG.Rep.IsIsotopy.ribbons_eq`: an isotopy carries the surgery ribbons
  onto the surgery ribbons.
* `RibbonGraphB.ESRG.Rep.Isotopic.ribbons_eq_empty_iff`,
  `RibbonGraphB.ESRG.Rep.Isotopic.ribbons_graph_eq_zero_iff`: two invariants.
* `RibbonGraphB.ESRG.Rep.isotopic_iff_isomorphic`: without surgery ribbons, diagrams are isotopic
  exactly when their graphs are isomorphic.
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB

open FurtherNotions.CouponTurn

variable {C : Type u} [Category.{v} C]

namespace Figure

/-- The stripped ribbons of a union of two figures are those of the two figures. -/
theorem bands_sup (S T : Figure C) : (S ⊔ T).bands = S.bands ∪ T.bands := by
  ext z
  constructor
  · rintro ⟨w, hw | hw, a, ha, rfl⟩
    exacts [Or.inl ⟨w, hw, a, ha, rfl⟩, Or.inr ⟨w, hw, a, ha, rfl⟩]
  · rintro (⟨w, hw, a, ha, rfl⟩ | ⟨w, hw, a, ha, rfl⟩)
    exacts [⟨w, Or.inl hw, a, ha, rfl⟩, ⟨w, Or.inr hw, a, ha, rfl⟩]

/-- A figure has no stripped ribbon exactly when it has no point of a ribbon. -/
theorem bands_eq_empty_iff (T : Figure C) : T.bands = ∅ ↔ T.1 = ∅ := by
  constructor
  · intro h
    ext w
    simp only [mem_empty_iff_false, iff_false]
    intro hw
    have hm : (w.1, (1 : ℝ) • w.2.1, w.2.2.1) ∈ T.bands := ⟨w, hw, 1, one_ne_zero, rfl⟩
    rw [h] at hm
    exact hm
  · intro h
    ext z
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨w, hw, -⟩
    rw [h] at hw
    exact hw

/-- The stripped ribbons of the image of a figure under a map of space: points are moved by the
map, tangent and framing vectors by its derivative. -/
theorem bands_map (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : Figure C) :
    (T.map h).bands = (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      (h z.1, fderiv ℝ h z.1 z.2.1, fderiv ℝ h z.1 z.2.2)) '' T.bands := by
  ext z
  constructor
  · rintro ⟨w, ⟨w₀, hw₀, rfl⟩, a, ha, rfl⟩
    exact ⟨(w₀.1, a • w₀.2.1, w₀.2.2.1), ⟨w₀, hw₀, a, ha, rfl⟩, by simp⟩
  · rintro ⟨z₀, ⟨w₀, hw₀, a, ha, rfl⟩, rfl⟩
    exact ⟨_, ⟨w₀, hw₀, rfl⟩, a, ha, by simp⟩

end Figure

variable [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}

namespace Diagram

/-- The figure of a diagram without ribbons and without coupons is empty. -/
theorem figure_eq_bot (D : Diagram A B) (h : D.figure.bands = ∅) (h' : D.graph.coupons = 0) :
    D.figure = ⊥ :=
  Prod.ext ((Figure.bands_eq_empty_iff _).1 h) (Diagram.figure_snd_eq_empty h')

/-- The diagram with no ribbon and no coupon is a family of closed ribbons beside every
diagram, with no surgery ribbon. -/
theorem isSurgeryLink_void (Γ : Diagram A B) :
    Γ.IsSurgeryLink ∅ (void Boundary.empty_pts Boundary.empty_pts) := by
  refine ⟨rfl, ?_, ?_⟩
  · have hv : (void Boundary.empty_pts Boundary.empty_pts :
        Diagram (Boundary.empty : Boundary C) Boundary.empty).support = ∅ := by
      rw [support_eq_image_figure, void_figure]
      simp
    rw [hv]
    exact disjoint_empty _
  · rw [Figure.bands_eq_empty_iff, void_figure]

/-- The points of the surgery ribbons lie in the open cube, off the diagram. -/
theorem IsSurgeryLink.fst_mem {Γ : Diagram A B}
    {S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} (h : Γ.IsSurgeryLink S Λ)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hz : z ∈ S) :
    z.1 ∈ openCube ∧ z.1 ∉ Γ.support := by
  rw [← h.2.2] at hz
  obtain ⟨w, hw, a, -, rfl⟩ := hz
  have hw' := Λ.fst_mem_support_of_mem_figure hw
  obtain ⟨r, s, hs, a', -, b, -, c, rfl⟩ := hw
  exact ⟨Λ.strand_mem_openCube_of_empty r hs, fun hΓ => disjoint_left.1 h.2.1 hΓ hw'⟩

/-- A smooth deformation through ribbon diagrams that lie in a given set of space is a smooth
deformation through ribbon diagrams. -/
theorem IsDeformationWithin.isDeformationStep {N : Set (ℝ × ℝ × ℝ)} {D D' : Diagram A B}
    (h : D.IsDeformationWithin N D') : D.IsDeformationStep D' := by
  obtain ⟨γ, ν, κ, hγ, hν, hκ, hS, h0, h1⟩ := h
  exact ⟨γ, ν, κ, hγ, hν, hκ, fun t ht => (hS t ht).imp fun S hS => hS.2, h0, h1⟩

/-- A smooth deformation through ribbon diagrams keeps the coloured graph. -/
theorem IsDeformationStep.colouring_eq {D D' : Diagram A B} (h : D.IsDeformationStep D') :
    (⟨D'.graph, D'.colouring⟩ : Σ Γ : RibbonGraphB, Γ.Colouring C) = ⟨D.graph, D.colouring⟩ := by
  obtain ⟨γ, ν, κ, -, -, -, -, -, h1⟩ := h
  exact congrArg (fun d => (⟨d.1, d.2.1⟩ : Σ Γ : RibbonGraphB, Γ.Colouring C)) h1

end Diagram

namespace ESRG.Rep

variable {P : Set C}

/-- The ribbons of the graph of a ribbon diagram with surgery ribbons have their colours in the
given set. -/
theorem colour_mem (R : ESRG.Rep P A B) (r : Fin R.graph.graph.ribbons) :
    R.graph.colouring.ribbon r ∈ P :=
  R.2.1 r

/-- Some family of closed ribbons beside the graph puts directions and colours on the surgery
ribbons. -/
theorem exists_link (R : ESRG.Rep P A B) :
    ∃ Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      R.graph.IsSurgeryLink R.ribbons Λ :=
  R.2.2

/-- A ribbon diagram with surgery ribbons is determined by its graph and its surgery
ribbons. -/
theorem eq_of_graph_eq {R R' : ESRG.Rep P A B} (hg : R.graph = R'.graph)
    (hr : R.ribbons = R'.ribbons) : R = R' :=
  Subtype.ext (Prod.ext hg hr)

/-- An isotopy of ribbon diagrams with surgery ribbons carries the closed ribbons put on the
surgery ribbons of the first onto those put on the surgery ribbons of the second. -/
theorem figure_link_eq {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {R R' : ESRG.Rep P A B}
    {Λ Λ' : Diagram (Boundary.empty : Boundary C) Boundary.empty} {E E' : Diagram A B}
    (hΛ : R.graph.IsSurgeryLink R.ribbons Λ) (hΛ' : R'.graph.IsSurgeryLink R'.ribbons Λ')
    (hE : E.figure = R.graph.figure ⊔ Λ.figure) (hE' : E'.figure = R'.graph.figure ⊔ Λ'.figure)
    (hH : E.IsIsotopy H E')
    (hg : forgetParameters R'.graph.figure = forgetParameters (R.graph.figure.map (H 1))) :
    Λ'.figure = Λ.figure.map (H 1) := by
  have hg1 : R'.graph.figure.1 = (R.graph.figure.map (H 1)).1 := (congrArg Prod.fst hg :)
  have hinj : InjOn (H 1) E.support := (hH.2.2.2.1 1 (by simp)).1
  have hsupp := E.support_eq_union_of_figure_eq_sup R.graph Λ hE
  have e : E'.figure.1 = (E.figure.map (H 1)).1 := (congrArg Prod.fst hH.2.2.2.2 :)
  rw [hE', hE, Figure.map_sup] at e
  refine Prod.ext ?_ ?_
  · have e1 : R'.graph.figure.1 ∪ Λ'.figure.1 = R'.graph.figure.1 ∪ (Λ.figure.map (H 1)).1 :=
      e.trans (congrArg (· ∪ (Λ.figure.map (H 1)).1) hg1.symm)
    have d1 : Disjoint R'.graph.figure.1 Λ'.figure.1 := by
      refine disjoint_left.2 fun w hw hw' => ?_
      exact disjoint_left.1 hΛ'.2.1 (R'.graph.fst_mem_support_of_mem_figure hw)
        (Λ'.fst_mem_support_of_mem_figure hw')
    have d2 : Disjoint R'.graph.figure.1 (Λ.figure.map (H 1)).1 := by
      refine disjoint_left.2 fun w hw hw' => ?_
      rw [hg1] at hw
      obtain ⟨w₁, hw₁, rfl⟩ := hw
      obtain ⟨w₂, hw₂, e2⟩ := hw'
      have h1 := R.graph.fst_mem_support_of_mem_figure hw₁
      have h2 := Λ.fst_mem_support_of_mem_figure hw₂
      have e3 : H 1 w₂.1 = H 1 w₁.1 := congrArg Prod.fst e2
      have e4 : w₂.1 = w₁.1 :=
        hinj (hsupp ▸ Or.inr h2) (hsupp ▸ Or.inl h1) e3
      exact disjoint_left.1 hΛ.2.1 h1 (e4 ▸ h2)
    have e1' : Λ'.figure.1 ∪ R'.graph.figure.1 =
        (Λ.figure.map (H 1)).1 ∪ R'.graph.figure.1 := by
      rw [union_comm, e1, union_comm]
    exact eq_of_inf_eq_sup_eq (d1.symm.eq_bot.trans d2.symm.eq_bot.symm) e1'
  · rw [Diagram.figure_snd_eq_empty hΛ'.1]
    show ∅ = _ '' Λ.figure.2
    rw [Diagram.figure_snd_eq_empty hΛ.1, image_empty]

/-- An isotopy of ribbon diagrams with surgery ribbons carries the surgery ribbons of the first
onto the surgery ribbons of the second: their points are moved by the last stage of the
deformation, and their tangent and framing vectors by its derivative. -/
theorem IsIsotopy.ribbons_eq {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {R R' : ESRG.Rep P A B}
    (h : R.IsIsotopy H R') :
    R'.ribbons = (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      (H 1 z.1, fderiv ℝ (H 1) z.1 z.2.1, fderiv ℝ (H 1) z.1 z.2.2)) '' R.ribbons := by
  obtain ⟨Λ, Λ', E, E', hΛ, hΛ', hE, hE', hH, hg⟩ := h
  rw [← hΛ'.2.2, ← hΛ.2.2, figure_link_eq hΛ hΛ' hE hE' hH hg, Figure.bands_map]

/-- Two ribbon diagrams with surgery ribbons related by one isotopy both have surgery ribbons,
or both have none. -/
theorem IsIsotopy.ribbons_eq_empty_iff {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {R R' : ESRG.Rep P A B} (h : R.IsIsotopy H R') : R.ribbons = ∅ ↔ R'.ribbons = ∅ := by
  rw [h.ribbons_eq, image_eq_empty]

/-- The graphs of two ribbon diagrams with surgery ribbons related by one isotopy both have
ribbons, or both have none. -/
theorem IsIsotopy.ribbons_graph_eq_zero_iff {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {R R' : ESRG.Rep P A B} (h : R.IsIsotopy H R') :
    R.graph.graph.ribbons = 0 ↔ R'.graph.graph.ribbons = 0 := by
  obtain ⟨Λ, Λ', E, E', hΛ, hΛ', hE, hE', hH, hg⟩ := h
  rw [← Diagram.figure_fst_eq_empty_iff, ← Diagram.figure_fst_eq_empty_iff,
    show R'.graph.figure.1 = (R.graph.figure.map (H 1)).1 from (congrArg Prod.fst hg :)]
  exact image_eq_empty.symm

/-- Isotopic ribbon diagrams with surgery ribbons both have surgery ribbons, or both have
none. -/
theorem Isotopic.ribbons_eq_empty_iff {R R' : ESRG.Rep P A B} (h : R.Isotopic R') :
    R.ribbons = ∅ ↔ R'.ribbons = ∅ := by
  induction h with
  | rel R R' hr =>
    obtain ⟨H, hH⟩ | ⟨hr, -⟩ := hr
    · exact hH.ribbons_eq_empty_iff
    · rw [hr]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The graphs of isotopic ribbon diagrams with surgery ribbons both have ribbons, or both have
none. -/
theorem Isotopic.ribbons_graph_eq_zero_iff {R R' : ESRG.Rep P A B} (h : R.Isotopic R') :
    R.graph.graph.ribbons = 0 ↔ R'.graph.graph.ribbons = 0 := by
  induction h with
  | rel R R' hr =>
    obtain ⟨H, hH⟩ | ⟨-, hD⟩ := hr
    · exact hH.ribbons_graph_eq_zero_iff
    · rw [congrArg (fun d => d.1.ribbons) hD.isDeformationStep.colouring_eq]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The graphs of isotopic ribbon diagrams without surgery ribbons are isomorphic. -/
theorem Isotopic.isomorphic_graph {R R' : ESRG.Rep P A B} (h : R.Isotopic R')
    (h0 : R.ribbons = ∅) : R.graph.Isomorphic R'.graph := by
  induction h with
  | rel R R' hr =>
    obtain ⟨H, hH⟩ | ⟨-, hD⟩ := hr
    · have h0' := hH.ribbons_eq_empty_iff.1 h0
      obtain ⟨Λ, Λ', E, E', hΛ, hΛ', hE, hE', hH, hg⟩ := hH
      have e1 : E.figure = R.graph.figure := by
        rw [hE, Λ.figure_eq_bot (hΛ.2.2.trans h0) hΛ.1, sup_bot_eq]
      have e2 : E'.figure = R'.graph.figure := by
        rw [hE', Λ'.figure_eq_bot (hΛ'.2.2.trans h0') hΛ'.1, sup_bot_eq]
      exact .trans _ _ _ (.rel _ _ (.inl ⟨_, Diagram.isIsotopy_id e1⟩))
        (.trans _ _ _ (.rel _ _ (.inl ⟨H, hH⟩))
          (.rel _ _ (.inl ⟨_, Diagram.isIsotopy_id e2.symm⟩)))
    · exact .rel _ _ (.inr ⟨_, _, rfl, hD.isDeformationStep, rfl⟩)
  | refl _ => exact .refl _
  | symm _ _ h ih => exact .symm _ _ (ih ((Isotopic.ribbons_eq_empty_iff h).2 h0))
  | trans _ _ _ h _ ih ih' =>
    exact .trans _ _ _ (ih h0) (ih' ((Isotopic.ribbons_eq_empty_iff h).1 h0))

/-- A deformation of space that is an isotopy from one graph to another makes the ribbon diagrams
without surgery ribbons on these graphs isotopic. -/
theorem isotopic_of_isIsotopy {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {R R' : ESRG.Rep P A B}
    (h : R.ribbons = ∅) (h' : R'.ribbons = ∅) (hH : R.graph.IsIsotopy H R'.graph) :
    R.Isotopic R' := by
  have hv : ∀ E : Diagram A B, E.figure = E.figure ⊔ (Diagram.void Boundary.empty_pts
      Boundary.empty_pts : Diagram (Boundary.empty : Boundary C) Boundary.empty).figure := by
    intro E
    rw [Diagram.void_figure]
    exact (sup_bot_eq E.figure).symm
  exact Relation.EqvGen.rel _ _ (.inl ⟨H, _, _, R.graph, R'.graph, h ▸ R.graph.isSurgeryLink_void,
    h' ▸ R'.graph.isSurgeryLink_void, hv _, hv _, hH, hH.2.2.2.2⟩)

/-- A diagram isomorphic to the graph of a ribbon diagram with surgery ribbons is the graph of a
ribbon diagram without surgery ribbons. -/
theorem exists_graph_eq_of_isomorphic (R : ESRG.Rep P A B) {D : Diagram A B}
    (hD : R.graph.Isomorphic D) : ∃ S : ESRG.Rep P A B, S.graph = D ∧ S.ribbons = ∅ := by
  refine ⟨⟨(D, ∅), fun r => ?_, _, D.isSurgeryLink_void⟩, rfl, rfl⟩
  have hr : D.colouring.ribbon r ∈ D.figure.colours := by
    rw [D.colours_figure]
    exact mem_range_self r
  rw [← hD.colours_eq, R.graph.colours_figure] at hr
  obtain ⟨r', hr'⟩ := hr
  exact hr' ▸ R.colour_mem r'

/-- Ribbon diagrams without surgery ribbons are isotopic when their graphs are isomorphic. -/
theorem isotopic_of_isomorphic {R R' : ESRG.Rep P A B} (h : R.ribbons = ∅) (h' : R'.ribbons = ∅)
    (hi : R.graph.Isomorphic R'.graph) : R.Isotopic R' := by
  have key : ∀ D D' : Diagram A B, D.Isomorphic D' → ∀ R R' : ESRG.Rep P A B, R.graph = D →
      R'.graph = D' → R.ribbons = ∅ → R'.ribbons = ∅ → R.Isotopic R' := by
    intro D D' hD
    induction hD with
    | rel D D' hD =>
      rintro R R' rfl rfl h h'
      obtain ⟨H, hH⟩ | ⟨E, E', e, hD, e'⟩ := hD
      · exact isotopic_of_isIsotopy h h' hH
      · have hE : R.graph.IsIsotopy (fun _ p => p) E := Diagram.isIsotopy_id e
        have hE' : E'.IsIsotopy (fun _ p => p) R'.graph := Diagram.isIsotopy_id e'.symm
        obtain ⟨S, rfl, hS⟩ := R.exists_graph_eq_of_isomorphic (.rel _ _ (.inl ⟨_, hE⟩))
        obtain ⟨S', rfl, hS'⟩ := S.exists_graph_eq_of_isomorphic
          (.rel _ _ (.inr ⟨_, _, rfl, hD, rfl⟩))
        obtain ⟨γ, ν, κ, hγ, hν, hκ, hT, h0, h1⟩ := hD
        refine .trans _ S _ (isotopic_of_isIsotopy h hS hE) (.trans _ S' _ (.rel _ _ (.inr
          ⟨hS'.trans hS.symm, γ, ν, κ, hγ, hν, hκ, fun t ht => (hT t ht).imp fun T hT =>
            ⟨fun p _ z hz => ?_, hT⟩, h0, h1⟩)) (isotopic_of_isIsotopy hS' h' hE'))
        rw [hS] at hz
        exact absurd hz (notMem_empty z)
    | refl D =>
      rintro R R' rfl e h h'
      rw [eq_of_graph_eq e.symm (h.trans h'.symm)]
      exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact fun R R' e e' h h' => Relation.EqvGen.symm _ _ (ih R' R e' e h' h)
    | trans _ D _ h₁ _ ih ih' =>
      rintro R R' rfl e' h h'
      obtain ⟨S, hS, hS'⟩ := R.exists_graph_eq_of_isomorphic h₁
      exact Relation.EqvGen.trans _ S _ (ih R S rfl hS h hS') (ih' S R' hS e' hS' h')
  exact key _ _ hi R R' rfl rfl h h'

/-- Without surgery ribbons, ribbon diagrams with surgery ribbons are isotopic exactly when their
graphs are isomorphic. -/
theorem isotopic_iff_isomorphic {R R' : ESRG.Rep P A B} (h : R.ribbons = ∅)
    (h' : R'.ribbons = ∅) : R.Isotopic R' ↔ R.graph.Isomorphic R'.graph :=
  ⟨fun hi => hi.isomorphic_graph h, isotopic_of_isomorphic h h'⟩

/-- Two ribbon diagrams with surgery ribbons give the same extended surgered ribbon graph
exactly when they are isotopic. -/
theorem esrg_eq_iff {R R' : ESRG.Rep P A B} :
    @Eq (ESRG P A B) (Quot.mk _ R) (Quot.mk _ R') ↔ R.Isotopic R' :=
  Quot.eq.trans (Relation.EqvGen.is_equivalence _).eqvGen_iff

end ESRG.Rep

end RibbonGraphB
