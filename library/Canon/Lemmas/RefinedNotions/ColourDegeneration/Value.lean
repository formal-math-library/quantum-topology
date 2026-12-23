/-
The renormalised invariant of links in linked colours.
-/
import Canon.Lemmas.CGP.ReversedRibbons.Surgery
import Canon.Lemmas.FurtherTheory.SphereLinkCut
import Canon.Lemmas.RefinedNotions.ColourDegeneration.Linking
import Canon.Lemmas.RibbonDiagram.ZeroColour

/-!
# The renormalised invariant of links in linked colours

Let the weight modules of the unrolled quantum group of `sl(2)` be linked as in
`RefinedNotions.Linking`.  A link whose components are coloured by the first members of linked pairs
has the renormalised invariant of the link coloured by the second members, when one component is
coloured by a projective module that is linked to itself rigidly.

## Main definitions

* `RefinedNotions.ColourDegeneration.recolour`: a closed diagram with new colours.

## Main results

* `RefinedNotions.ColourDegeneration.isRenormalizedValue_reverseWith_iff`: the statement, for the link
  with all its components reversed.
-/

universe w v u v' u'

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB CGP CGP.ReversedRibbons

noncomputable section

namespace RefinedNotions.ColourDegeneration

section Recolour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [RightRigidCategory D]

/-- A colouring of a ribbon graph without coupons. -/
def linkColouring {Γ : RibbonGraphB} (h : Γ.coupons = 0) (p : Fin Γ.ribbons → C) :
    Γ.Colouring C where
  ribbon := p
  coupon k := (Fin.cast h k).elim0

/-- A colouring of a ribbon graph without coupons is determined by the colours of the ribbons. -/
theorem colouring_ext {Γ : RibbonGraphB} (h : Γ.coupons = 0) {K K' : Γ.Colouring C}
    (e : K.ribbon = K'.ribbon) : K = K' := by
  obtain ⟨p, f⟩ := K
  obtain ⟨p', f'⟩ := K'
  obtain rfl : p = p' := e
  congr
  exact funext fun k => (Fin.cast h k).elim0

/-- A closed ribbon diagram with new colours. -/
def recolour (T : Diagram (Boundary.empty : Boundary C) Boundary.empty) (K : T.graph.Colouring D) :
    Diagram (Boundary.empty : Boundary D) Boundary.empty where
  graph := T.graph
  colouring := K
  strand := T.strand
  framing := T.framing
  plaque := T.plaque
  boundary_covered top a ha := by
    cases top <;> exact absurd ha (notMem_empty a)
  plaque_upward := T.plaque_upward
  strand_contDiff := T.strand_contDiff
  framing_contDiff := T.framing_contDiff
  plaque_contDiff := T.plaque_contDiff
  framing_independent := T.framing_independent
  plaque_immersion := T.plaque_immersion
  annular_periodic := T.annular_periodic
  strand_injective := T.strand_injective
  plaque_injective := T.plaque_injective
  strand_plaque := T.strand_plaque
  legs_attached := T.legs_attached
  strand_mem_openCube r s hs _ := T.strand_mem_openCube r s hs fun _ he =>
    absurd he (not_isFree_of_closed T _)
  plaque_mem_openCube := T.plaque_mem_openCube
  free_end b hb := absurd hb (not_isFree_of_closed T b)

end Recolour

open QuantumGroup UnrolledSl2 WeightModuleB

variable {r : ℕ} [NeZero r]

/-- The renormalised invariant of a reversed graph, computed before reversing it. -/
theorem isRenormalizedValue_reverse_of_closure {P : Type u} [Category.{v} P] [MonoidalCategory P]
    [BraidedCategory P] [RightRigidCategory P] {θ : 𝟭 P ≅ 𝟭 P} (hθ : TensorCat.IsRibbon θ)
    (F : P ⥤ WeightModuleB r) [F.Braided]
    (hF : ∀ V, F.map (θ.hom.app V) = (WeightModuleB.twist r).hom.app (F.obj V))
    {c : P → WeightModuleB r} (ι : ∀ V, F.obj V ≅ (c V)ᘁ)
    {Λ : Diagram (Boundary.empty : Boundary P) Boundary.empty}
    {E : RibbonDiagramB P FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE : Λ.IsPresentedBy E) {V : P} (hV : isProjective (WeightModuleB r) (F.obj V))
    {T : RibbonDiagramB P (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true))}
    (hT : IsotopicB (closure T) E) (hr : 2 ≤ r)
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsModifiedTrace r t) :
    IsRenormalizedValue r (reverse (isRibbon_twist r) F ι Λ)
      (t ⟨F.obj V, hV⟩ (F.map (RibbonDiagramB.eval θ T))) := by
  obtain ⟨E', hE', hiso⟩ := exists_isPresentedBy_reverse (isRibbon_twist r) F ι hθ hE
  refine ⟨hr, t, ht, E', hE', ?_⟩
  have hV' : isProjective (WeightModuleB r) (c V)ᘁ := Projective.of_iso (ι V) hV
  obtain ⟨-, W, hW, S, hS, e⟩ := (Checks.RibbonDiagram.isRenormalizedValue_closure_row_iff ht.1
    (X := FreeMonoidalCategory.of (c V, false))
    (Checks.RibbonDiagram.mem_of_rightDual_mem ht.1.2.1 hV')
    (turnExpr (isRibbon_twist r) F ι T)
    (t ⟨F.obj V, hV⟩ (F.map (RibbonDiagramB.eval θ T)))).2
    (trace_conj ht hV hV' (ι V) (map_eval_comp_rowIso (isRibbon_twist r) F ι hF T)).symm
  exact ⟨ht.1, W, hW, S, hS.trans ((isotopicB_turnExpr (isRibbon_twist r) F ι hT).trans
    hiso.symm), e⟩

section Linking

variable {L : Linking.{w} (WeightModuleB.twist r)}

/-- The linked pair consists of two equal objects, and every related pair of endomorphisms consists
of two equal morphisms. -/
def IsRigidPair (X : L.Pair) : Prop :=
  ∃ h : X.left = X.right, ∀ f : X ⟶ X, f.left ≫ eqToHom h = eqToHom h ≫ f.right

/-- The modified traces of the two members of an endomorphism of a rigid pair. -/
theorem trace_eq_of_isRigidPair
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsModifiedTrace r t) {X : L.Pair} (hX : IsRigidPair X)
    (h1 : isProjective (WeightModuleB r) ((L.fst ⋙ cartan r).obj X))
    (h2 : isProjective (WeightModuleB r) ((L.snd ⋙ cartan r).obj X)) (f : X ⟶ X) :
    t ⟨_, h2⟩ ((L.snd ⋙ cartan r).map f) = t ⟨_, h1⟩ ((L.fst ⋙ cartan r).map f) := by
  obtain ⟨h, hf⟩ := hX
  refine trace_conj ht h1 h2 ((cartan r).mapIso (eqToIso h)) ?_
  change (cartan r).map f.left ≫ (cartan r).map (eqToHom h) =
    (cartan r).map (eqToHom h) ≫ (cartan r).map f.right
  rw [← Functor.map_comp, ← Functor.map_comp, hf]

/-- **The renormalised invariant of a reversed link in linked colours.**  The values are those of
the link in the other colours. -/
theorem isRenormalizedValue_reverseWith_iff {Λ : ClosedDiagram r} (h0 : Λ.graph.coupons = 0)
    (p : Fin Λ.graph.ribbons → L.Pair) {c₁ c₂ : L.Pair → WeightModuleB r}
    (ι₁ : ∀ X, (L.fst ⋙ cartan r).obj X ≅ (c₁ X)ᘁ) (ι₂ : ∀ X, (L.snd ⋙ cartan r).obj X ≅ (c₂ X)ᘁ)
    {K₁ K₂ : (reverseGraph Λ.graph).Colouring (WeightModuleB r)}
    (h1 : ∀ ρ, K₁.ribbon ρ = c₁ (p ρ)) (h2 : ∀ ρ, K₂.ribbon ρ = c₂ (p ρ))
    (hp : ∃ ρ, IsRigidPair (p ρ) ∧ Projective (p ρ).left) {x : ℂ} :
    IsRenormalizedValue r (reverseWith Λ K₁) x ↔ IsRenormalizedValue r (reverseWith Λ K₂) x := by
  let Λ' : Diagram (Boundary.empty : Boundary L.Pair) Boundary.empty :=
    recolour Λ (linkColouring h0 p)
  obtain ⟨E, D, hD, hdef⟩ := Diagram.exists_isDeformableTo_drawn
    (X := FreeMonoidalCategory.unit) (Y := FreeMonoidalCategory.unit) Λ'
  have hE : Λ'.IsPresentedBy E := ⟨D, hD, hdef.symm⟩
  obtain ⟨ρ, hρ⟩ := hp
  have hmem : p ρ ∈ strandColours E := colours_figure_subset_strandColours E
    ((congrArg Figure.colours hD).le (hdef.colours_eq.le
      ((Diagram.colours_figure_eq_range Λ').ge ⟨ρ, rfl⟩)))
  obtain ⟨X, ⟨hX, hX'⟩, T, hT⟩ := FurtherTheory.exists_closure_isotopic_of_mem_strandColours
    (I := fun X => IsRigidPair X ∧ Projective X.left) E hmem hρ
  have hV1 : isProjective (WeightModuleB r) ((L.fst ⋙ cartan r).obj X) := projective_cartan hX'
  have hV2 : isProjective (WeightModuleB r) ((L.snd ⋙ cartan r).obj X) :=
    projective_cartan ((congrArg (fun V : WeightModuleB r => Projective V) hX.choose).mp hX')
  have e1 : reverse (isRibbon_twist r) (L.fst ⋙ cartan r) ι₁ Λ' = reverseWith Λ K₁ :=
    congrArg (reverseWith Λ) (colouring_ext (Γ := reverseGraph Λ.graph) h0
      (funext fun ρ => (h1 ρ).symm))
  have e2 : reverse (isRibbon_twist r) (L.snd ⋙ cartan r) ι₂ Λ' = reverseWith Λ K₂ :=
    congrArg (reverseWith Λ) (colouring_ext (Γ := reverseGraph Λ.graph) h0
      (funext fun ρ => (h2 ρ).symm))
  have key : 2 ≤ r → ∀ t, IsModifiedTrace r t → ∃ y, IsRenormalizedValue r (reverseWith Λ K₁) y ∧
      IsRenormalizedValue r (reverseWith Λ K₂) y := fun hr t ht => by
    have hθ := L.isRibbon_pairTwist (isRibbon_twist r)
    have v1 := isRenormalizedValue_reverse_of_closure hθ (L.fst ⋙ cartan r)
      (fun _ => cartan_map_twist _) ι₁ hE hV1 hT hr ht
    have v2 := isRenormalizedValue_reverse_of_closure hθ (L.snd ⋙ cartan r)
      (fun _ => cartan_map_twist _) ι₂ hE hV2 hT hr ht
    exact ⟨_, e1 ▸ v1, (congrArg (CGP.IsRenormalizedValue r (reverseWith Λ K₂))
      (trace_eq_of_isRigidPair ht hX hV1 hV2 (RibbonDiagramB.eval L.pairTwist T))).mp (e2 ▸ v2)⟩
  constructor
  · intro h
    obtain ⟨hr, t, ht, -⟩ := id h
    obtain ⟨y, hy1, hy2⟩ := key hr t ht
    exact hy1.unique h ▸ hy2
  · intro h
    obtain ⟨hr, t, ht, -⟩ := id h
    obtain ⟨y, hy1, hy2⟩ := key hr t ht
    exact hy2.unique h ▸ hy1

end Linking

end RefinedNotions.ColourDegeneration
