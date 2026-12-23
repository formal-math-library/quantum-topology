/-
Ribbon diagrams over two disjoint open pieces of a surface, placed beside each other.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscUnion.Union
import Canon.Lemmas.RibbonGraph.Surface.LevelStack
import Canon.Lemmas.RibbonGraph.Surface.StackSupport

/-!
# Diagrams beside each other

Let `V` and `W` be disjoint open subsets of the surface `U`. A diagram over `V` and one over `W`
form a diagram over `U`, and this operation respects each of the relations of the skein category:
isotopies and cubes of one of the two pieces leave the other alone, and stacks and vertical
ribbons are formed piece by piece.

## Main definitions

* `RibbonGraphB.SurfaceBoundary.juxtapose`: boundaries beside each other.
* `RibbonGraphB.SurfaceDiagram.juxtapose`: diagrams beside each other.

## Main statements

* `RibbonGraphB.SurfaceDiagram.isomorphic_glue`: isotopies extend by a fixed piece.
* `RibbonGraphB.SurfaceDiagram.isCubeRelation_glue`: so do cube relations.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace FurtherNotions.CouponTurn
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

variable {U V W : Opens M} (hV : V ≤ U) (hW : W ≤ U) (hVW : Disjoint (V : Set M) W)

omit [Category.{v} C] in
/-- A boundary over `V` and one over `W` beside each other, as a boundary over `U`. -/
def SurfaceBoundary.juxtapose (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C)
    (Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C) : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C :=
  (X.inclusion hV).union (Y.inclusion hW) fun a ha b hb e =>
    disjoint_left.1 hVW (X.mem_surface a ha) (e ▸ Y.mem_surface b hb)

/-- The vertical ribbons over two boundaries beside each other are those over both. -/
theorem SurfaceBoundary.cylinder_juxtapose (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C)
    (Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C) :
    (X.juxtapose hV hW hVW Y).cylinder = X.cylinder ⊔ Y.cylinder := by
  refine Prod.ext ?_ (union_empty (∅ : Set ((unitSquare → M × ℝ) × Arrow C))).symm
  ext z
  constructor
  · rintro ⟨a, ha | ha, h⟩
    · exact Or.inl ⟨a, ha, h⟩
    · exact Or.inr ⟨a, ha, h⟩
  · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
    · exact ⟨a, Or.inl ha, h⟩
    · exact ⟨a, Or.inr ha, h⟩

variable [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M]

namespace SurfaceDiagram

variable {A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C} {A' B' D' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C}

include hVW in
/-- Diagrams over disjoint pieces have no point in common. -/
theorem disjoint_support_of_disjoint (T : SurfaceDiagram V A B) (S : SurfaceDiagram W A' B') :
    Disjoint T.support S.support :=
  disjoint_left.2 fun _ hT hS =>
    disjoint_left.1 hVW (T.fst_mem_of_mem_support hT) (S.fst_mem_of_mem_support hS)

/-- A diagram over `V` and one over `W` beside each other, as a diagram over `U`. -/
def juxtapose (T : SurfaceDiagram V A B) (S : SurfaceDiagram W A' B') :
    SurfaceDiagram U (A.juxtapose hV hW hVW A') (B.juxtapose hV hW hVW B') :=
  (T.inclusion hV).union (S.inclusion hW) (disjoint_support_of_disjoint hVW T S) rfl rfl

/-- The figure of two diagrams beside each other is the union of their figures. -/
theorem figure_juxtapose (T : SurfaceDiagram V A B) (S : SurfaceDiagram W A' B') :
    (juxtapose hV hW hVW T S).figure = T.figure ⊔ S.figure :=
  figure_union (T.inclusion hV) (S.inclusion hW) _ rfl rfl

variable {hV hW hVW}

/-- Stacks are formed piece by piece. -/
theorem IsStack.juxtapose {F : SurfaceDiagram V A B} {G : SurfaceDiagram V B D}
    {H : SurfaceDiagram V A D} {F' : SurfaceDiagram W A' B'} {G' : SurfaceDiagram W B' D'}
    {H' : SurfaceDiagram W A' D'} (h : F.IsStack G H) (h' : F'.IsStack G' H') :
    (SurfaceDiagram.juxtapose hV hW hVW F F').IsStack (SurfaceDiagram.juxtapose hV hW hVW G G')
      (SurfaceDiagram.juxtapose hV hW hVW H H') := by
  have e : H.figure = F.figure.mapSpace (surfaceSqueeze false) ⊔
      G.figure.mapSpace (surfaceSqueeze true) := Prod.ext h.1 h.2
  have e' : H'.figure = F'.figure.mapSpace (surfaceSqueeze false) ⊔
      G'.figure.mapSpace (surfaceSqueeze true) := Prod.ext h'.1 h'.2
  have key : (SurfaceDiagram.juxtapose hV hW hVW H H').figure =
      (SurfaceDiagram.juxtapose hV hW hVW F F').figure.mapSpace (surfaceSqueeze false) ⊔
        (SurfaceDiagram.juxtapose hV hW hVW G G').figure.mapSpace (surfaceSqueeze true) := by
    rw [figure_juxtapose, figure_juxtapose, figure_juxtapose, SurfaceFigure.mapSpace_sup,
      SurfaceFigure.mapSpace_sup, e, e', sup_sup_sup_comm]
  exact ⟨congrArg Prod.fst key, congrArg Prod.snd key⟩

/-- Vertical ribbons are formed piece by piece. -/
theorem IsVertical.juxtapose {E : SurfaceDiagram V A A} {E' : SurfaceDiagram W A' A'}
    (h : E.IsVertical) (h' : E'.IsVertical) :
    (SurfaceDiagram.juxtapose hV hW hVW E E').IsVertical := by
  unfold IsVertical at h h' ⊢
  rw [figure_juxtapose, SurfaceBoundary.cylinder_juxtapose, h, h']

omit [Category.{v} C] [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MonoidalCategory C]
  [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- A function applied to two finite families in succession. -/
theorem comp_append {α β : Type*} {m n : ℕ} (e : α → β) (f : Fin m → α) (g : Fin n → α) :
    Fin.append (fun r => e (f r)) (fun r => e (g r)) = fun r => e (Fin.append f g r) :=
  funext fun r => Fin.addCases (fun r => by simp) (fun r => by simp) r

open FurtherNotions.RibbonGraphB.SurfaceDiagram in
/-- Deformations through ribbon diagrams are formed piece by piece. -/
theorem isDeformationStep_juxtapose {T T' : SurfaceDiagram V A B} {S S' : SurfaceDiagram W A' B'}
    (h : IsDeformationStep T T') (h' : IsDeformationStep S S') :
    IsDeformationStep (SurfaceDiagram.juxtapose hV hW hVW T S)
      (SurfaceDiagram.juxtapose hV hW hVW T' S') := by
  obtain ⟨γ, ν, κ, hs, hR, h0, h1⟩ := h
  obtain ⟨γ', ν', κ', hs', hR', h0', h1'⟩ := h'
  have key : ∀ (R : SurfaceDiagram V A B) (R' : SurfaceDiagram W A' B') (t : ℝ),
      data R = dataAt T.colouring γ ν κ t → data R' = dataAt S.colouring γ' ν' κ' t →
      data (SurfaceDiagram.juxtapose hV hW hVW R R') =
        dataAt (Γ := T.graph.sum S.graph) (T.colouring.sum S.colouring) (Fin.append γ γ')
          (Fin.append ν ν') (Fin.append κ κ') t := by
    intro R R' t e e'
    have h : data (SurfaceDiagram.juxtapose hV hW hVW R R') =
        (fun d d' : Data C M => (⟨d.1.sum d'.1, d.2.1.sum d'.2.1, Fin.append d.2.2.1 d'.2.2.1,
          Fin.append d.2.2.2.1 d'.2.2.2.1, Fin.append d.2.2.2.2 d'.2.2.2.2⟩ : Data C M))
          (data R) (data R') := rfl
    rw [h, e, e']
    exact congrArg (fun z => (⟨T.graph.sum S.graph, T.colouring.sum S.colouring, z⟩ : Data C M))
      (Prod.ext (comp_append (fun (h : ℝ × ℝ → M × ℝ) s => h (t, s)) γ γ')
        (Prod.ext (comp_append (fun (h : ℝ × ℝ → ℝ × ℝ × ℝ) s => h (t, s)) ν ν')
          (comp_append (fun (h : ℝ × ℝ × ℝ → M × ℝ) q => h (t, q)) κ κ')))
  have hsm : IsSmoothFamily (Icc 0 1) (Fin.append γ γ') (Fin.append ν ν') (Fin.append κ κ') := by
    refine ⟨fun r => ?_, fun r => ?_, fun c => ?_⟩
    · refine Fin.addCases (fun r => ?_) (fun r => ?_) r
      · rw [Fin.append_left]
        exact hs.strand r
      · rw [Fin.append_right]
        exact hs'.strand r
    · refine Fin.addCases (fun r => ?_) (fun r => ?_) r
      · rw [Fin.append_left, Fin.append_left]
        exact hs.framing r
      · rw [Fin.append_right, Fin.append_right]
        exact hs'.framing r
    · refine Fin.addCases (fun c => ?_) (fun c => ?_) c
      · rw [Fin.append_left]
        exact hs.plaque c
      · rw [Fin.append_right]
        exact hs'.plaque c
  refine ⟨Fin.append γ γ', Fin.append ν ν', Fin.append κ κ', hsm, fun t ht => ?_,
    key T S 0 h0 h0', key T' S' 1 h1 h1'⟩
  obtain ⟨R, hR⟩ := hR t ht
  obtain ⟨R', hR'⟩ := hR' t ht
  exact ⟨SurfaceDiagram.juxtapose hV hW hVW R R', key R R' t hR hR'⟩

section Glue

variable {P Q : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (S : SurfaceDiagram W A' B')
  (glue : SurfaceDiagram V A B → SurfaceDiagram U P Q)
  (hglue : ∀ T, (glue T).figure = T.figure ⊔ S.figure)

open FurtherNotions.RibbonGraphB.SurfaceDiagram (IsDeformationStep) in
include hV hVW hglue in
/-- **Isotopies of one piece.** Beside a fixed diagram over `W`, isomorphic diagrams over `V`
give isomorphic diagrams over `U`. -/
theorem isomorphic_glue
    (hstep : ∀ {T T' : SurfaceDiagram V A B}, IsDeformationStep T T' →
      IsDeformationStep (glue T) (glue T'))
    {T T' : SurfaceDiagram V A B} (h : T.Isomorphic T') : (glue T).Isomorphic (glue T') := by
  induction h with
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  | rel x y r =>
    obtain ⟨H, h1, h2, ⟨K, hK, hKV, hKfix⟩, h4, h5⟩ | r := r
    swap
    · exact Relation.EqvGen.rel _ _ (.inr (hstep r))
    have hfix : ∀ t, ∀ q : M × ℝ, q.1 ∈ W → H t q = q := fun t q hq => hKfix t q fun hi =>
      disjoint_left.1 (hVW.closure_left W.isOpen) (hKV (interior_subset hi)).1 hq
    have hSfix : ∀ t, S.figure.mapSpace (H t) = S.figure := fun t => by
      refine ((SurfaceFigure.across_congr S.figure (Θ' := id) (fun z hz => ?_)
        fun w hw q => ?_)).trans (SurfaceFigure.mapSpace_id _)
      · have hz' : z.1 ∈ S.support := by
          rw [support_eq_figure]
          exact Or.inl (mem_image_of_mem _ hz)
        filter_upwards [(W.isOpen.preimage continuous_fst).mem_nhds
          (S.fst_mem_of_mem_support hz')] with q hq
        exact hfix t q hq
      · refine hfix t _ (S.fst_mem_of_mem_support ?_)
        rw [support_eq_figure]
        exact Or.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self q⟩)
    have hsupp : ∀ R : SurfaceDiagram V A B, (glue R).support = R.support ∪ S.support := fun R => by
      simp only [support_eq_figure, hglue, Prod.fst_sup, Prod.snd_sup, sup_eq_union, image_union,
        biUnion_union]
      exact union_union_union_comm _ _ _ _
    refine Relation.EqvGen.rel _ _ (.inl ⟨H, h1, h2, ⟨K, hK,
      hKV.trans (prod_mono (closure_mono hV) Subset.rfl), hKfix⟩, fun t ht => ?_, ?_⟩)
    · obtain ⟨hinj, E, hE⟩ := h4 t ht
      have hE' : ∀ p ∈ x.support, (H t p).1 ∈ V := fun p hp => E.fst_mem_of_mem_support (by
        rw [support_eq_figure, hE, SurfaceFigure.points_mapSpace, ← support_eq_figure]
        exact mem_image_of_mem _ hp)
      refine ⟨?_, glue E, ?_⟩
      · rw [hsupp]
        rintro p (hp | hp) q (hq | hq) hpq
        · exact hinj hp hq hpq
        · exact absurd (hpq ▸ hE' p hp) fun hv => disjoint_left.1 hVW hv
            ((hfix t q (S.fst_mem_of_mem_support hq)).symm ▸ S.fst_mem_of_mem_support hq)
        · exact absurd (hpq.symm ▸ hE' q hq) fun hv => disjoint_left.1 hVW hv
            ((hfix t p (S.fst_mem_of_mem_support hp)).symm ▸ S.fst_mem_of_mem_support hp)
        · rwa [hfix t p (S.fst_mem_of_mem_support hp), hfix t q (S.fst_mem_of_mem_support hq)]
            at hpq
      · rw [hglue, hglue, hE, SurfaceFigure.mapSpace_sup, hSfix]
    · rw [hglue, hglue, SurfaceFigure.mapSpace_sup, hSfix, forgetParameters_sup,
        forgetParameters_sup, h5]

variable [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

include hV hVW hglue in
/-- **Cubes of one piece.** Beside a fixed diagram over `W`, a combination of diagrams over `V`
that vanishes in a cube gives one over `U`. -/
theorem isCubeRelation_glue {n : ℕ} {c : Fin n → k} {T : Fin n → SurfaceDiagram V A B}
    (h : IsCubeRelation k θ c T) : IsCubeRelation k θ c fun i => glue (T i) := by
  obtain ⟨hθ, ε, P', Q', D, hε, hin, hout, hsum⟩ := h
  have hK : ∀ p ∈ ε '' Icc 0 1, p ∉ S.support := by
    rintro _ ⟨x, hx, rfl⟩ hp
    exact disjoint_left.1 hVW (hε.2.2.2 x hx).1 (S.fst_mem_of_mem_support hp)
  have h1 : ∀ z ∈ S.figure.1, z.1 ∉ ε '' Icc 0 1 := fun z hz hzK => hK _ hzK (by
    rw [support_eq_figure]
    exact Or.inl (mem_image_of_mem _ hz))
  have h2 : ∀ w ∈ S.figure.2, Disjoint (range w.1) (ε '' Icc 0 1) := fun w hw =>
    disjoint_left.2 fun p hp hpK => hK p hpK (by
      rw [support_eq_figure]
      exact Or.inr (mem_iUnion₂.2 ⟨w, hw, hp⟩))
  have hins : ∀ R : SurfaceDiagram V A B,
      (glue R).figure.inside (ε '' Icc 0 1) = R.figure.inside (ε '' Icc 0 1) := fun R => by
    rw [hglue]
    refine Prod.ext ?_ ?_
    · ext z
      simp only [SurfaceFigure.inside, Prod.fst_sup, sup_eq_union, mem_union, mem_ofPred_eq]
      exact ⟨fun h => ⟨h.1.resolve_right fun hz => h1 z hz h.2, h.2⟩,
        fun h => ⟨Or.inl h.1, h.2⟩⟩
    · ext w
      simp only [SurfaceFigure.inside, Prod.snd_sup, sup_eq_union, mem_union, mem_ofPred_eq]
      exact ⟨fun h => ⟨h.1.resolve_right fun hw =>
          h.2.ne_empty (h2 w hw).inter_eq, h.2⟩, fun h => ⟨Or.inl h.1, h.2⟩⟩
  refine ⟨hθ, ε, P', Q', D, hε.mono hV, fun i => ?_, fun i j => ?_, hsum⟩
  · rw [hins]
    exact hin i
  · have key : ∀ R : SurfaceDiagram V A B, (glue R).figure.outside (ε '' Icc 0 1) =
        R.figure.outside (ε '' Icc 0 1) ⊔ S.figure := fun R => by
      rw [hglue]
      refine Prod.ext ?_ ?_
      · ext z
        simp only [SurfaceFigure.outside, Prod.fst_sup, sup_eq_union, mem_union, mem_ofPred_eq]
        exact ⟨fun h => h.1.imp (fun hz => ⟨hz, h.2⟩) id,
          fun h => h.elim (fun hz => ⟨Or.inl hz.1, hz.2⟩) fun hz => ⟨Or.inr hz, h1 z hz⟩⟩
      · ext w
        simp only [SurfaceFigure.outside, Prod.snd_sup, sup_eq_union, mem_union, mem_ofPred_eq]
        exact ⟨fun h => h.1.imp (fun hw => ⟨hw, h.2⟩) id,
          fun h => h.elim (fun hw => ⟨Or.inl hw.1, hw.2⟩) fun hw => ⟨Or.inr hw, h2 w hw⟩⟩
    rw [key, key, hout i j]

end Glue

end SurfaceDiagram

end RibbonGraphB

end
