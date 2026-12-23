/-
The surgery invariant of a link with all its components reversed.
-/
import Canon.Lemmas.RefinedNotions.ColourDegeneration.Colours
import Canon.Lemmas.RefinedNotions.ColourDegeneration.Common
import Canon.Lemmas.RefinedNotions.ColourDegeneration.Projective
import Canon.Lemmas.RefinedNotions.ColourDegeneration.Value

/-!
# The surgery invariant of a reversed link

All components of a link in an oriented 3-manifold are reversed, and keep their colours, any weight
modules of the unrolled quantum group of `sl(2)`.  The renormalised invariant and the surgery
invariant do not change, the latter for the opposite class.  So it plays no role whether a component
stands for its colour where it is directed upwards or where it is directed downwards.

The reversed link with the colours `c V` in place of `V`, where the dual of `c V` is the twist of
`V` by the Cartan involution, has the values of the link.  The modules `V` and `c V` degenerate to
one module, so the colours may be exchanged.

## Main definitions

* `RefinedNotions.ColourDegeneration.IsReversedLink`: a link with all its components reversed.

## Main results

* `RefinedNotions.ColourDegeneration.isRenormalizedValue_reverseWith`: the renormalised invariant.
* `RefinedNotions.ColourDegeneration.isSurgeryValue_iff_of_isReversedLink`: the surgery invariant.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB CGP CGP.ReversedRibbons
open AlgebraicTopology QuantumGroup UnrolledSl2 WeightModuleB Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.ColourDegeneration

section Colours

variable {r : ℕ} [NeZero r] {V W : WeightModuleB r}

/-- The relation between a module and a module whose dual is its twist by the Cartan involution is
symmetric. -/
theorem nonempty_cartan_iso_symm (h : Nonempty ((cartan r).obj V ≅ (Wᘁ : WeightModuleB r))) :
    Nonempty ((cartan r).obj W ≅ (Vᘁ : WeightModuleB r)) := by
  obtain ⟨i⟩ := h
  have j : (cartan r).obj (Vᘁ : WeightModuleB r) ≅ W :=
    @dualIso _ _ _ _ _ _ _ (cartan r) _ V (Wᘁ : WeightModuleB r) W
      (objDualRowPairing (isRibbon_twist r) (FreeMonoidalCategory.of (W, false))) i
  exact ⟨((cartanSquareIso (isWeightModule r) cartanTwist_weight_conditions _) ≪≫
    (cartan r).mapIso j).symm⟩

/-- The link of a self-dual module with itself. -/
def reflLink (hV : IsSelfDual V) : ColourLink V V :=
  ⟨.ofIso (Iso.refl V), V, hV⟩

/-- A self-dual module linked with itself is a rigid pair. -/
theorem isRigidPair_reflLink (hV : IsSelfDual V) :
    IsRigidPair (⟨V, V, reflLink hV⟩ : (colourLinking r).Pair) :=
  ⟨rfl, fun f => by
    have h : f.left = f.right := by
      ext1
      exact Hopf.FDRep.hom_ext ((ConvergesTo.const _).unique f.rel)
    rw [eqToHom_refl, Category.comp_id, Category.id_comp]
    exact h⟩

/-- A module and the module whose dual is its twist by the Cartan involution are linked to one
module. -/
theorem exists_pairs (V W : WeightModuleB r)
    (h : Nonempty ((cartan r).obj V ≅ (Wᘁ : WeightModuleB r))) (hW : IsSelfDual V → W = V) :
    ∃ p p' : (colourLinking r).Pair, p.link.colour = W ∧ p'.link.colour = V ∧ p.right = p'.right ∧
      (Projective V →
        (IsRigidPair p ∧ Projective p.left) ∧ IsRigidPair p' ∧ Projective p'.left) := by
  by_cases hV : IsSelfDual V
  · exact ⟨⟨V, V, reflLink hV⟩, ⟨V, V, reflLink hV⟩, (hW hV).symm, rfl, rfl, fun hP =>
      ⟨⟨isRigidPair_reflLink hV, hP⟩, isRigidPair_reflLink hV, hP⟩⟩
  · obtain ⟨X, ⟨d⟩, ⟨d'⟩⟩ := exists_common_degeneration h
    exact ⟨⟨V, X, ⟨d, W, h⟩⟩, ⟨W, X, ⟨d', V, nonempty_cartan_iso_symm h⟩⟩, rfl, rfl, rfl,
      fun hP => absurd (isSelfDual_of_projective hP) hV⟩

/-- **The renormalised invariant of a link does not change when all its components are reversed**,
with the same colours. -/
theorem isRenormalizedValue_reverseWith {Λ : ClosedDiagram r} (h0 : Λ.graph.coupons = 0)
    {K : (reverseGraph Λ.graph).Colouring (WeightModuleB r)} (hK : K.ribbon = Λ.colouring.ribbon)
    {x : ℂ} (h : IsRenormalizedValue r Λ x) : IsRenormalizedValue r (reverseWith Λ K) x := by
  obtain ⟨-, t, -, E, ⟨D, hD, hdef⟩, -, V, hV, T, hT, -⟩ := id h
  -- a component with a projective colour
  obtain ⟨ρ, hρ⟩ : ∃ ρ, Projective (Λ.colouring.ribbon ρ) :=
    let ⟨ρ, hρ⟩ := (Diagram.colours_figure_eq_range Λ).le
      (mem_colours_figure_of_isotopic_closure hT hD hdef.isomorphic)
    ⟨ρ, hρ ▸ hV⟩
  obtain ⟨c, hc, ⟨ι⟩⟩ := exists_colour (r := r)
  choose p p' h1 h2 h3 h4 using fun V => exists_pairs V (c V) ⟨ι V⟩ (hc V)
  have ι₁ : ∀ X : (colourLinking r).Pair, ((colourLinking r).fst ⋙ cartan r).obj X ≅
      (X.link.colourᘁ : WeightModuleB r) := fun X => X.link.nonempty_iso.some
  have ι₂ : ∀ X : (colourLinking r).Pair, ((colourLinking r).snd ⋙ cartan r).obj X ≅
      ((c X.right)ᘁ : WeightModuleB r) := fun X => ι X.right
  have e1 := isRenormalizedValue_reverseWith_iff h0 (fun ρ => p (Λ.colouring.ribbon ρ)) ι₁ ι₂
    (K₁ := reverseColouring (isRibbon_twist r) (cartan r) ι Λ.graph Λ.colouring)
    (K₂ := linkColouring (Γ := reverseGraph Λ.graph) h0 fun ρ => c (p (Λ.colouring.ribbon ρ)).right)
    (fun ρ => (h1 _).symm) (fun ρ => rfl) ⟨ρ, (h4 _ hρ).1⟩ (x := x)
  have e2 := isRenormalizedValue_reverseWith_iff h0 (fun ρ => p' (Λ.colouring.ribbon ρ)) ι₁ ι₂
    (K₁ := K)
    (K₂ := linkColouring (Γ := reverseGraph Λ.graph) h0 fun ρ => c (p (Λ.colouring.ribbon ρ)).right)
    (fun ρ => (congrFun hK ρ).trans (h2 _).symm) (fun ρ => congrArg c (h3 _)) ⟨ρ, (h4 _ hρ).2⟩
    (x := x)
  exact e2.2 (e1.1 (isRenormalizedValue_reverse ι h))

end Colours

section Graph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {Λ Λ' : Diagram (Boundary.empty : Boundary C) Boundary.empty}
  {K : (reverseGraph Λ.graph).Colouring C} {K' : (reverseGraph Λ'.graph).Colouring C}
  {T T' : InManifold C o}

/-- The ribbons of a reversed diagram with the same colours. -/
theorem strandFigure_reverseWith (hK : K.ribbon = Λ.colouring.ribbon) :
    (reverseWith Λ K).strandFigure = (fun z => (z.1, -z.2.1, z.2.2)) '' Λ.strandFigure := by
  refine Set.ext fun z => mem_strandFigure_reverseWith_iff.trans ⟨?_, ?_⟩
  · rintro ⟨ρ, -, hc, hz⟩
    exact ⟨_, hz, Prod.ext rfl (Prod.ext (neg_neg _) (Prod.ext rfl
      (hc.trans (congrFun hK ρ)).symm))⟩
  · rintro ⟨_, ⟨ρ, s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
    exact ⟨ρ, ⟨s, hs, rfl⟩, (congrFun hK ρ).symm, ρ, s, hs, a, ha, b, hb, e,
      Prod.ext rfl (Prod.ext (neg_neg _) rfl)⟩

omit [IsManifold I ∞ M] in
/-- The ribbons of a reversed diagram with the same colours in a manifold. -/
theorem image_partFigure_reverseWith (hK : K.ribbon = Λ.colouring.ribbon) {N : Set (ℝ × ℝ × ℝ)}
    {ψ : ℝ × ℝ × ℝ → M} : (Figure.image I ψ (partFigure (reverseWith Λ K) N)).1 =
      (fun z => ⟨z.1, -z.2.1, z.2.2⟩) '' (Figure.image I ψ (partFigure Λ N)).1 := by
  have h : (partFigure (reverseWith Λ K) N).1 =
      (fun z => (z.1, -z.2.1, z.2.2)) '' (partFigure Λ N).1 := by
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨hz, hn⟩
      obtain ⟨y, hy, rfl⟩ := (strandFigure_reverseWith hK).le hz
      exact ⟨y, ⟨hy, hn⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
      exact ⟨(strandFigure_reverseWith hK).ge ⟨y, hy, rfl⟩, hn⟩
  simp only [Figure.image, h, image_image]
  exact image_congr fun z _ => congrArg
    (fun τ => (⟨ψ z.1, τ, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : M, TangentSpace I x × TangentSpace I x × C))
    (ContinuousLinearMap.map_neg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ z.1) z.2.1)

/-- A diagram without coupons. -/
theorem coupons_eq_zero_iff : Λ.graph.coupons = 0 ↔ Λ.figure.2 = ∅ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine eq_empty_of_forall_notMem fun w => ?_
    rintro ⟨k, -⟩
    exact (Fin.cast h k).elim0
  · by_contra hn
    exact notMem_empty _ (h.le ⟨⟨0, Nat.pos_of_ne_zero hn⟩, rfl⟩)

omit [IsManifold I ∞ M] in
/-- A diagram without coupons shows no coupons in a manifold. -/
theorem image_partFigure_snd_eq_empty_iff {N : Set (ℝ × ℝ × ℝ)} {ψ : ℝ × ℝ × ℝ → M} :
    (Figure.image I ψ (partFigure Λ N)).2 = ∅ ↔ Λ.graph.coupons = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hn
    let k : Fin Λ.graph.coupons := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hk : (ψ ∘ unitSquare.domRestrict (Λ.plaque k), Arrow.mk (Λ.colouring.coupon k)) ∈
        (Figure.image I ψ (partFigure Λ N)).2 := ⟨_, ⟨k, rfl⟩, rfl, IsSameCoupon.refl _⟩
    exact notMem_empty _ (h.le hk)
  · refine eq_empty_of_forall_notMem fun w => ?_
    rintro ⟨_, ⟨k, rfl⟩, -⟩
    exact (Fin.cast h k).elim0

/-- A recoloured diagram with its ribbons reversed. -/
theorem isRecolouring_reverseWith {n : ℕ} {κ : Fin n → Fin Λ.graph.ribbons}
    (hκ : ∀ i, Λ.graph.annular (κ i) = true) {V : Fin n → C} (h0 : Λ.graph.coupons = 0)
    (hK : K.ribbon = Λ.colouring.ribbon) (hK' : K'.ribbon = Λ'.colouring.ribbon)
    (h : Λ.IsRecolouring κ V Λ') :
    (reverseWith Λ K).IsRecolouring κ V (reverseWith Λ' K') := by
  have h0' : Λ'.graph.coupons = 0 := coupons_eq_zero_iff.2 (h.1.trans (coupons_eq_zero_iff.1 h0))
  refine ⟨((coupons_eq_zero_iff (Λ := reverseWith Λ' K')).1 h0').trans
    ((coupons_eq_zero_iff (Λ := reverseWith Λ K)).1 h0).symm, Set.ext fun z => ?_⟩
  have hs : (reverseWith Λ K).figure.1 = (fun z => (z.1, -z.2.1, z.2.2)) '' Λ.figure.1 :=
    strandFigure_reverseWith hK
  have hs' : (reverseWith Λ' K').figure.1 = (fun z => (z.1, -z.2.1, z.2.2)) '' Λ'.figure.1 :=
    strandFigure_reverseWith hK'
  have hκ' (i : Fin n) (s : ℝ) : (reverseWith Λ K).strand (κ i) s = Λ.strand (κ i) (1 - s) := by
    change Λ.strand (κ i) (flipParam (Λ.graph.annular (κ i)) s) = _
    rw [hκ i, flipParam_true]
  simp only [hκ']
  rw [hs, hs', h.2]
  constructor
  · rintro ⟨y, ⟨X, hX, hy⟩, rfl⟩
    exact ⟨X, ⟨_, hX, rfl⟩, hy.imp (fun hy => ⟨fun i s hs => hy.1 i _ (Icc.one_sub_mem hs), hy.2⟩)
      fun ⟨i, s, hs, e, hy⟩ => ⟨i, 1 - s, Icc.one_sub_mem hs,
        e.trans (congrArg (Λ.strand (κ i)) (sub_sub_cancel 1 s).symm), hy⟩⟩
  · obtain ⟨p, τ, ν, W⟩ := z
    rintro ⟨X, ⟨⟨y, y', y'', Y⟩, hy, e⟩, hz⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ : y = p ∧ -y' = τ ∧ y'' = ν ∧ Y = X := by
      simpa only [Prod.mk.injEq] using e
    obtain ⟨hn, rfl⟩ | ⟨i, s, hs, hi, rfl⟩ := hz
    · exact ⟨(y, y', y'', W), ⟨W, hy, Or.inl ⟨fun i s hs hi => hn i _ (Icc.one_sub_mem hs)
        (hi.trans (congrArg (Λ.strand (κ i)) (sub_sub_cancel 1 s).symm)), rfl⟩⟩, rfl⟩
    · exact ⟨(y, y', y'', V i), ⟨Y, hy, Or.inr ⟨i, 1 - s, Icc.one_sub_mem hs, hi, rfl⟩⟩, rfl⟩

/-- The link `T'` is the link `T` with all its components reversed, with the same colours. -/
structure IsReversedLink (T T' : InManifold C o) : Prop where
  coupons : T.coupons = ∅
  coupons' : T'.coupons = ∅
  strands : T'.strands = (fun z => ⟨z.1, -z.2.1, z.2.2⟩) '' T.strands

/-- Reversing a link twice. -/
theorem IsReversedLink.symm (h : IsReversedLink T T') : IsReversedLink T' T := by
  refine ⟨h.coupons', h.coupons, ?_⟩
  rw [h.strands, image_image]
  simp

/-- Drawings of a link and of the reversed link. -/
theorem IsReversedLink.exists_drawing [Nonempty M] (h : IsReversedLink T T') :
    ∃ P P' : InManifold.Drawing C o, P.graph = T ∧ P'.graph = T' ∧ P'.chart = P.chart ∧
      ∃ K : (reverseGraph P.diagram.graph).Colouring C, K.ribbon = P.diagram.colouring.ribbon ∧
        P'.diagram = reverseWith P.diagram K := by
  obtain ⟨P, hP⟩ := T.exists_graph_eq
  have h0 : P.diagram.graph.coupons = 0 := image_partFigure_snd_eq_empty_iff.1
    ((congrArg Prod.snd (figure_graph_eq P)).symm.trans ((congrArg InManifold.coupons hP).trans
      h.coupons))
  let K : (reverseGraph P.diagram.graph).Colouring C :=
    linkColouring (Γ := reverseGraph P.diagram.graph) h0 P.diagram.colouring.ribbon
  have hs : (reverseWith P.diagram K).support = P.diagram.support :=
    congrArg₂ (· ∪ ·) (iUnion_congr fun ρ => image_strand_reverseWith K ρ) rfl
  let P' : InManifold.Drawing C o :=
    ⟨(reverseWith P.diagram K, P.nhd, P.chart), P.2.1, hs.trans_subset P.2.2.1, P.2.2.2⟩
  refine ⟨P, P', hP, InManifold.ext_figure ((figure_graph_eq P').trans (Prod.ext ?_ ?_)), rfl, K,
    rfl, rfl⟩
  · refine (image_partFigure_reverseWith (I := I) (Λ := P.diagram) rfl).trans
      (Eq.trans ?_ h.strands.symm)
    exact congrArg _ ((congrArg Prod.fst (figure_graph_eq P)).symm.trans
      (congrArg InManifold.strands hP))
  · exact ((image_partFigure_snd_eq_empty_iff (I := I) (Λ := reverseWith P.diagram K)).2 h0).trans
      h.coupons'.symm

/-- A reversed link has the same points. -/
theorem IsReversedLink.support_eq [Nonempty M] (h : IsReversedLink T T') :
    T'.support = T.support := by
  obtain ⟨P, P', rfl, rfl, hc, K, -, hK⟩ := h.exists_drawing
  rw [P.support_graph, P'.support_graph, hc, hK]
  exact congrArg (P.chart '' ·)
    (congrArg₂ (· ∪ ·) (iUnion_congr fun ρ => image_strand_reverseWith K ρ) rfl)

/-- The components of a reversed link have the same colours. -/
theorem IsReversedLink.isEdge [T2Space M] (h : IsReversedLink T T') {e : Set M} {X : C}
    (he : T.IsEdge e X) : T'.IsEdge e X := by
  have : Nonempty M := by
    obtain ⟨P, ρ, -⟩ := he
    exact ⟨P.chart (P.diagram.strand ρ 0)⟩
  obtain ⟨P, P', hP, rfl, hc, K, hcol, hK⟩ := h.exists_drawing
  subst hP
  obtain ⟨ρ, hρ, rfl⟩ := (InManifold.Drawing.isEdge_iff P).1 he
  obtain ⟨⟨D, N, χ⟩, hD⟩ := P'
  obtain rfl : χ = P.chart := hc
  obtain rfl : D = reverseWith P.diagram K := hK
  exact (InManifold.Drawing.isEdge_iff _).2 ⟨ρ, (congrArg (P.chart '' ·)
    (image_strand_reverseWith K ρ)).trans hρ, congrFun hcol ρ⟩

/-- The meridians of a reversed link are the meridians of the link, run backwards. -/
theorem IsReversedLink.isMeridian [T2Space M] (h : IsReversedLink T T') {e : Set M}
    {μ : C(Circle, ↥(T.support)ᶜ)} {μ' : C(Circle, ↥(T'.support)ᶜ)}
    (hμ : ∀ z, (μ' z : M) = μ z⁻¹) (hm : T.IsMeridian e μ) : T'.IsMeridian e μ' :=
  have : Nonempty M := ⟨μ 1⟩
  Checks.RibbonGraph.isMeridian_of_reversed h.support_eq (fun _ _ _ ν X hX hz =>
    ⟨ν, X, h.isEdge hX, h.strands.ge (mem_image_of_mem _ hz)⟩) hm hμ

end Graph

section Value

variable {r : ℕ} [NeZero r]

/-- **The renormalised invariant with Kirby colours does not change when all components of a link
are reversed**, with the same colours. -/
theorem isKirbyColouredValue_reverseWith {Λ : ClosedDiagram r} (h0 : Λ.graph.coupons = 0)
    {K : (reverseGraph Λ.graph).Colouring (WeightModuleB r)} (hK : K.ribbon = Λ.colouring.ribbon)
    {n : ℕ} {κ : Fin n → Fin Λ.graph.ribbons} (hκ : ∀ i, Λ.graph.annular (κ i) = true)
    {α : Fin n → ℂ} {x : ℂ} (h : IsKirbyColouredValue r Λ κ α x) :
    IsKirbyColouredValue r (reverseWith Λ K) κ α x := by
  obtain ⟨hr, v, hv, rfl⟩ := h
  refine ⟨hr, v, fun W hW => ?_, rfl⟩
  obtain ⟨Λ', hrec, hval⟩ := hv W hW
  have h0' : Λ'.graph.coupons = 0 :=
    coupons_eq_zero_iff.2 (hrec.1.trans (coupons_eq_zero_iff.1 h0))
  exact ⟨reverseWith Λ' (linkColouring (Γ := reverseGraph Λ'.graph) h0' Λ'.colouring.ribbon),
    isRecolouring_reverseWith hκ h0 hK rfl hrec, isRenormalizedValue_reverseWith h0' rfl hval⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {T T' : InManifold (WeightModuleB r) o}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

/-- A value of the surgery invariant of a link is one of the reversed link in the same colours, for
opposite classes. -/
theorem isSurgeryValue_of_isReversedLink (h : IsReversedLink T T') (hw : AreOpposite w w') {x : ℂ}
    (hx : IsSurgeryValue r T w x) : IsSurgeryValue r T' w' x := by
  obtain ⟨h4, hT, n, L, Tb, φ, Λ, κ, g, α, v, hP, hα, hv, rfl⟩ := hx
  have : T2Space M := hP.1.1.1.1
  have : Nonempty M := ⟨φ ⟨_, (NormedSpace.sphere_nonempty.2 zero_le_one).some_mem⟩⟩
  have hfig : T.figure = Figure.image I (φ ∘ sphereChart)
      (partFigure Λ {p | ∀ i s, p ≠ Λ.strand (κ i) s}) := hP.1.1.2.2.2
  have h0 : Λ.graph.coupons = 0 :=
    image_partFigure_snd_eq_empty_iff.1 ((congrArg Prod.snd hfig).symm.trans h.coupons)
  let K : (reverseGraph Λ.graph).Colouring (WeightModuleB r) :=
    linkColouring (Γ := reverseGraph Λ.graph) h0 Λ.colouring.ribbon
  have hP' : IsSurgeryPresentation Tb.rev φ (reverseWith Λ K) κ T' :=
    isSurgeryPresentation_reverseWith hP.1.1 (Prod.ext
      (h.strands.trans ((congrArg _ (congrArg Prod.fst hfig)).trans
        (image_partFigure_reverseWith (K := K) rfl).symm))
      (h.coupons'.trans
        ((image_partFigure_snd_eq_empty_iff (I := I) (Λ := reverseWith Λ K)).2 h0).symm))
  refine ⟨h4, fun e X he μ' hμ' => ?_, n, L.reverse, Tb.rev, φ, reverseWith Λ K, κ, g, α, v,
    ⟨isPresentationColouring_reverseWith h.support_eq hw hP.1 hP', hP.2⟩, hα,
    isKirbyColouredValue_reverseWith h0 rfl (fun i => (hP.1.1.2.2.1 i).1) hv,
    by rw [linkingMatrix_rev]⟩
  obtain ⟨μ, hμ⟩ := exists_inverse_loop (compl_subset_compl.2 h.support_eq.ge) μ'
  have hμ2 (z) : (μ' z : M) = μ z⁻¹ := by rw [hμ, inv_inv]
  rw [hw μ μ' hμ2]
  exact hT e X (h.symm.isEdge he) μ (h.symm.isMeridian hμ hμ')

/-- **The surgery invariant of a link does not change when all its components are reversed**, with
the same colours, for opposite classes. -/
theorem isSurgeryValue_iff_of_isReversedLink (h : IsReversedLink T T')
    {j : C(↥(T'.support)ᶜ, ↥(T.support)ᶜ)} (hj : ∀ y, (j y : M) = y) {x : ℂ} :
    IsSurgeryValue r T'
        (-singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 j w) x ↔
      IsSurgeryValue r T w x :=
  have hw := areOpposite_neg_map (w := w) hj
  ⟨isSurgeryValue_of_isReversedLink h.symm hw.symm, isSurgeryValue_of_isReversedLink h hw⟩

end Value

end RefinedNotions.ColourDegeneration
