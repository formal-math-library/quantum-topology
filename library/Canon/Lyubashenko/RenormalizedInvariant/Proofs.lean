/-
The renormalised Lyubashenko invariant is well defined.
-/
import Canon.Bridge.Proofs.CGP.Graph.Strands
import Canon.Bridge.Proofs.CGP.PresentationExistence
import Canon.Lyubashenko.Proofs.Bichrome.CoendExistence
import Canon.Lyubashenko.Proofs.Bichrome.CutPresentation
import Canon.Lyubashenko.Proofs.Bichrome.CutValueAt
import Canon.Lyubashenko.Proofs.Bichrome.FreshColours
import Canon.Lyubashenko.Proofs.Bichrome.PresentationInvariance
import Canon.Lyubashenko.Proofs.Bichrome.RedLoops
import Canon.Lyubashenko.Proofs.Bichrome.RenormalizedSetting
import Canon.Lyubashenko.RenormalizedInvariant.Statements

/-!
# The renormalised Lyubashenko invariant is well defined

A cut value of a presentation equals the value of the rest with red loops of one colour, which
obeys the laws of the surgery formula.

## Main results

* `Lyubashenko.renormalized_invariant_proved`
-/

open CategoryTheory MonoidalCategory Set
open Canon TensorCat Lyubashenko.Contraction Lyubashenko.Bichrome
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace Lyubashenko

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {m : F ⊗ F ⟶ F} {ε : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L} {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {G : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin G.graph.ribbons} {T : RibbonGraphB.InManifold C o}

omit [IsAlgClosed k] [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The colours of the rest are colours of the presentation off the link. -/
private theorem strandColour_restGraph_mem (h : CGP.IsSurgeryPresentation Tb φ G κ T)
    (R : h.rest.Realisation) (e : (restGraph h R).1.Strand) :
    ∃ r, r ∉ range κ ∧ G.colouring.ribbon r = (restGraph h R).1.strandColour e := by
  rw [show (restGraph h R).1.strandColour e = _ from
    RibbonGraphB.Diagram.Realisation.strandColour_embedded R _ _ _ _ e]
  exact ⟨_, fun ⟨a, ha⟩ => ((G.graph.keptRibbon (Finset.univ.image κ)) _).2
    (Finset.mem_image.2 ⟨a, Finset.mem_univ a, ha⟩), rfl⟩

/-- A cut value is the value of the rest with red loops of one fresh colour. -/
theorem cutValue_eq_graphValue (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C)) (hF : IsDualCoend (𝟭 C) F i)
    (hm : IsDualCoendMul (𝟭 C) hF m) (hε : IsCoendCounit (𝟭 C) F i ε)
    (hΛ : IsTwoSidedIntegral m ε Λ)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (h : CGP.IsSurgeryPresentation Tb φ G κ T) (R : h.rest.Realisation)
    {e : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C} (he : e ∈ T.strands)
    (hP : Projective e.2.2.2) {V : C} {x : k} (hx : IsCutValueAt k θ hF Λ t G κ V x)
    {ρ : C} (hρV : ρ ≠ V) (hρ : ∀ r, r ∉ range κ → G.colouring.ribbon r ≠ ρ) :
    letI := toOtherRibbonCategory θ hθ
    x = graphValue (toRightCoendLeg i) Λ (fun X => X = ρ) (fun P f => t P f)
      (RibbonValue.withLoops (restGraph h R)
        (G.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toFramedLink (fun _ => ρ)
        (disjoint_framedLink_restGraph h R)) := by
  classical
  let _ := toOtherRibbonCategory θ hθ
  obtain ⟨-, -, hV, S, f, hS, hf, rfl⟩ := hx
  obtain ⟨Y, hY, hYS, hepi⟩ := exists_freshColours hC h1 hF n
    (insert V (insert ρ (range G.colouring.ribbon)))
    ((((finite_range _).insert ρ)).insert V)
  simp only [mem_insert_iff, mem_range, not_or, not_exists] at hYS
  have hYV : ∀ a, Y a ≠ V := fun a => (hYS a).1
  have hYG : ∀ a r, G.colouring.ribbon r ≠ Y a := fun a r => (hYS a).2.2 r
  obtain ⟨G', hG', hE⟩ := hS Y
  let g : C → C := fun X => if X ∈ range Y then ρ else X
  have hg : ∀ X : C, (∀ a, X ≠ Y a) → g X = X := fun X hX =>
    if_neg fun ⟨a, ha⟩ => hX a ha.symm
  have hgY : ∀ a, g (Y a) = ρ := fun a => if_pos ⟨a, rfl⟩
  have hrest : ∀ s, ¬ g ((restGraph h R).1.strandColour s) = ρ := fun s => by
    obtain ⟨r, hr, hc⟩ := strandColour_restGraph_mem h R s
    rw [← hc, hg _ fun a => hYG a r]
    exact hρ r hr
  have hA : IsAdmissibleGraph (fun X => X = ρ) (isProjective C) (restGraph h R) :=
    isAdmissibleGraph_restGraph h R hρ he hP
  have hA' : IsAdmissibleGraph (fun X => g X = ρ) (isProjective C) (restGraph h R) :=
    isAdmissibleGraph_restGraph h R (fun r hr => by rw [hg _ fun a => hYG a r]; exact hρ r hr)
      he hP
  have hblue : ¬ g V = ρ := by
    rw [hg V fun a => (hYV a).symm]
    exact hρV.symm
  have hj := isRightDualCoend_toRightCoendLeg hF
  have key := graphValue_withLoops_eq_cut (red := fun X => g X = ρ) (I := isProjective C)
    (t := fun P f => t P f) (α := Λ) hj ht.2.1 ht.2.2.1 (θ := θ) (fun _ => rfl) h R hY hgY
      hrest hA' hepi
    hV hblue (trace_tensor_rightDual hθ ht hV) (hf Y) hG' hE
  refine key.symm.trans ?_
  rw [← graphValue_withLoops_recolour (red := fun X => X = ρ) hj ht.2.1 ht.2.2.1
    (isReversalFixed_of_unimodular hC h1 hθ hu hF hm hε hΛ) hA _ Y
    (g := g) (fun X hX => hg X fun a ha => hX (ha ▸ hgY a))
    (fun s => hg _ fun a ha => ?_) (disjoint_framedLink_restGraph h R)]
  · congr 2
    exact funext hgY
  · obtain ⟨r, -, hc⟩ := strandColour_restGraph_mem h R s
    exact hYG a r (hc.trans ha)

/-- **The renormalised Lyubashenko invariant is well defined.**

Route: presentations come from `CGP.exists_isSurgeryPresentation`. The independence of the cut and
of the projective edge is `graphValue_withLoops_eq_cut`, through the partial trace property
`trace_tensor_rightDual` and the isotopy invariance `graphValue_eq_of_isIsotopic`. Reversal of a
loop uses that an antipode fixes the integral, `exists_antipode_fixing`. Independence of the
presentation is `normalisedValue_eq_of_isPairDiffeomorphism` under the laws
`redLaws_of_unimodular`; departure: handle slides are not needed, as two presentations are
compared by the surgery formula on the sphere they present together, so that Kirby's theorem is
used for the sphere only, as isotopies and blow-downs of unit circles
(`Canon.SphereSurgery.induction_on_steps`). -/
theorem renormalized_invariant_proved
    (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C)) :
    (∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (hF : IsDualCoend (𝟭 C) F i)
        (m : F ⊗ F ⟶ F) (ε : F ⟶ 𝟙_ C) (θF : F ≅ F),
      IsDualCoendMul (𝟭 C) hF m ∧ IsCoendCounit (𝟭 C) F i ε ∧
        ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X) ∧
    ∀ {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i)
    {m : F ⊗ F ⟶ F} (_hm : IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C}
    (_hε : IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
    (_hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    {Λ : 𝟙_ C ⟶ F} (_hΛ : Λ ≠ 0) (_hΛi : IsTwoSidedIntegral m ε Λ) {dp dm : k}
    (_hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (_hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))
    (_hd : dp * dm ≠ 0) {D : k} (_hD : D ^ 2 = dp * dm)
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (_ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {o : Manifold.Orientation (𝓡 3) M} (T : RibbonGraphB.InManifold C o)
    (_hT : ∃ e ∈ T.strands, Projective e.2.2.2),
    (∀ e ∈ T.strands, Projective e.2.2.2 →
      ∃ z : k, IsRenormalizedValueAt k θ hF Λ t D (D / dm) T e.2.2.2 z) ∧
    ∀ (M' : Type u) [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
      [IsManifold (𝓡 3) ∞ M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
      (o' : Manifold.Orientation (𝓡 3) M') (T' : RibbonGraphB.InManifold C o')
      (f : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M'), IsPairDiffeomorphism f T T' →
      ∀ (V V' : C) (z z' : k), IsRenormalizedValueAt k θ hF Λ t D (D / dm) T V z →
        IsRenormalizedValueAt k θ hF Λ t D (D / dm) T' V' z' → z = z' := by
  refine ⟨exists_coendStructure hC h1 θ, ?_⟩
  intro F i hF m hm ε hε θF hθF Λ hΛ hΛi dp dm hdp hdm hd D hD t ht M _ _ _ _ _ _ o T hT
  refine ⟨fun e he hP => ?_, ?_⟩
  · obtain ⟨n, L, Tb, φ, G, κ, h⟩ := CGP.exists_isSurgeryPresentation T
    obtain ⟨r, hr, hcol⟩ := exists_ribbon_of_mem_strands h he
    obtain ⟨x, hx⟩ := exists_isCutValueAt k hθ hF Λ t h.2.1 (fun a => (h.2.2.1 a).1) hr
      (show isProjective C (G.colouring.ribbon r) from hcol.symm ▸ hP)
      ⟨hΛ, m, ε, hm, hε, hΛi⟩ ht
    rw [hcol] at hx
    exact ⟨_, ⟨dp, dm, ⟨ε, θF, hε, hθF, hdp, hdm, left_ne_zero_of_mul hd,
      right_ne_zero_of_mul hd⟩, hD, rfl⟩, n, L, Tb, φ, G, κ, x, h, hx, rfl⟩
  · rintro M' _ _ _ _ _ _ o' T' f hf V V' z z' ⟨-, n, L, Tb, φ, G, κ, x, h, hx, rfl⟩
      ⟨-, n', L', Tb', φ', G', κ', x', h', hx', rfl⟩
    obtain ⟨e, he, hP⟩ := hT
    obtain ⟨e', he', hP'⟩ : ∃ e' ∈ T'.strands, Projective e'.2.2.2 := by
      rw [show T'.strands = _ from hf.2.1]
      exact ⟨_, mem_image_of_mem _ he, hP⟩
    obtain ⟨R⟩ := h.rest.exists_realisation
    obtain ⟨R'⟩ := h'.rest.exists_realisation
    obtain ⟨ρ, hρ⟩ := exists_freshColour hC h1
      (S := insert V (insert V' (range G.colouring.ribbon ∪ range G'.colouring.ribbon)))
      ((((finite_range _).union (finite_range _)).insert V').insert V)
    simp only [mem_insert_iff, mem_union, mem_range, not_or, not_exists] at hρ
    obtain ⟨hρV, hρV', hρG, hρG'⟩ := hρ
    rw [cutValue_eq_graphValue hC h1 hθ hu hF hm hε hΛi ht h R he hP hx hρV fun r _ => hρG r,
      cutValue_eq_graphValue hC h1 hθ hu hF hm hε hΛi ht h' R' he' hP' hx' hρV' fun r _ => hρG' r]
    exact normalisedValue_eq_of_isPairDiffeomorphism
      (redLaws_of_unimodular hC h1 hθ hu hF hm hε hθF hΛi hdp hdm hd ht
        (red := fun X => X = ρ) (ρ := ρ) rfl) hD hf h h' R R'
      (isAdmissibleGraph_restGraph h R (fun r _ => hρG r) he hP)

end Lyubashenko
