/-
Tests for the renormalised Lyubashenko invariant of ribbon graphs in 3-manifolds.
-/
import Canon.CGP.SurgeryInvariant
import Canon.Lemmas.CGP.EmptyLink
import Canon.Lemmas.CGP.SphereGraphMap
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.FurtherTheory.Lyubashenko.RedCircle
import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.Inertia.Diagonal
import Canon.Lemmas.Lyubashenko.DegreeScalars
import Canon.Lemmas.Lyubashenko.PowLegs
import Canon.Lemmas.Lyubashenko.RationalLine
import Canon.Lemmas.Lyubashenko.RationalLineTrace
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Lemmas.ModifiedTrace.ProjectiveTrace
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.QuiverSeries.Bridge.PairClosure
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.Carries
import Canon.Lemmas.RibbonGraph.CarriesInverse
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.Diagrams
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Lemmas.RibbonGraph.InManifoldFigure
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Canon.Lemmas.RibbonGraph.SphereGraph
import Canon.Lemmas.SurgeredRibbon.Recolour
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.RibbonSpherical
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.GaussIntegrals
import Canon.Lemmas.TensorCat.VecG.GaussSum
import Canon.Lemmas.TensorCat.VecG.ModularIntegral
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.Lemmas.TensorCat.VecG.Tensor
import Canon.LinearAlgebra.Matrix.Inertia.Sanity
import Canon.Lyubashenko.RenormalizedInvariant
import Canon.TensorCat.FiniteTensorCategory
import Canon.TensorCat.ThreeModular
import Mathlib.CategoryTheory.Subobject.NoetherianObject

/-!
# Tests for the renormalised Lyubashenko invariant

* Cuts: a strand of colour `V` gives the trace of the identity and an expression `T` the trace of
  its value; the empty diagram has no value; a diagram of a strand and a circle to be opened gives
  the counit applied to the integral, twisted once `Δ±`; deformable graphs have the same values; the
  morphism of a cut is determined by the values of its diagrams, and in a finite tensor category by
  that of one of them, so the cuts of the other colourings may be chosen freely; in a category that
  is not semisimple a graph with `F = 0` has a value `F' ≠ 0`.
* Arcs: a circle that the little arcs close is flat, so it has the quantum dimension of its colour;
  in `ℤ/3`-graded vector spaces this is `1`, where a curl would give a root of unity.
* Graded vector spaces: `Δ±` are the Gauss sums, nonzero when modular, zero for super vector
  spaces; `ℤ/3` has `D = 1`, `δ = i`, a circle of framing `±1` gives the cut value `±i`, and such a
  component of the link leaves the invariant fixed.
* Rational lines: a cut of a graph without coupons with `n` components gives `c ^ n` at the
  integral of scalar `c` and nothing else, and a coupon of scalar `2` gives `2`.
* Manifolds: in the 3-sphere the value is `D⁻¹` times that of the cut, so `1 / 2` and not `1` for
  a strand of lines at `D = 2`; a knot of framing `f` gives `D⁻² δ^(-sign f)`, two components give
  `D⁻³` when their linking matrix is indefinite and `D⁻³ δ⁻²` when they have framing `2` and are
  linked once; the constants of a value are nonzero; Euclidean space has no value, and neither has any graph in super vector
  spaces; diffeomorphic pairs have the same values.
* Diffeomorphisms of pairs: identity, image, inverse, composite; not orientation reversing, not
  between an empty and a non-empty graph and not between unknots of two colours; they are the
  diffeomorphisms of triples with zero classes.
-/

noncomputable section

namespace Lyubashenko.RenormalizedTest

universe w v u u'

section Diagrams

open CategoryTheory MonoidalCategory RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- Coloured by `X` at the components `κ`, the graph `G` is cut to the diagram `S`: the closure of
the little arcs followed by `S` presents it. -/
def IsCutTo {n : ℕ} (G : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (κ : Fin n → Fin G.graph.ribbons) (X : Fin n → C) (V : C)
    (S : RibbonDiagramB C (bottomRow n X V) (.of (V, true))) : Prop :=
  ∃ G', G.IsRecolouring κ X G' ∧
    G'.IsPresentedBy (RibbonDiagramB.closure ((bottomArcs n X V).comp S))

/-- The closed diagram `L` beside the closure of the strand `T`. -/
def beside {V : C} (L : RibbonDiagramB C .unit .unit)
    (T : RibbonDiagramB C (.of (V, true)) (.of (V, true))) : RibbonDiagramB C .unit .unit :=
  RibbonDiagramB.closure ((RibbonDiagramB.id (.of (V, true))).comp
    ((RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of (V, true))).inv).comp
      ((L.tensor T).comp (RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of (V, true))).hom))))

end Diagrams

section Legs

open CategoryTheory MonoidalCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

/-- The legs of a bottom row are jointly epimorphic. -/
theorem bottomLegs_hom_ext (hF : IsDualCoend (𝟭 C) F i) : ∀ (n : ℕ) (W V : C) {Z : C}
    {f f' : W ⊗ (BraidRep.tensorPow F n ⊗ V) ⟶ Z},
    (∀ X : Fin n → C, (W ◁ bottomLegs i n X V) ≫ f = (W ◁ bottomLegs i n X V) ≫ f') → f = f'
  | 0, W, V, Z, f, f', h => by
    have h0 := h Fin.elim0
    change W ◁ (λ_ V).inv ≫ f = W ◁ (λ_ V).inv ≫ f' at h0
    exact (cancel_epi ((whiskerLeftIso W (λ_ V).symm).hom)).1 h0
  | n + 1, W, V, Z, (f : W ⊗ ((F ⊗ BraidRep.tensorPow F n) ⊗ V) ⟶ Z),
      (f' : W ⊗ ((F ⊗ BraidRep.tensorPow F n) ⊗ V) ⟶ Z), h => by
    suffices e : W ◁ (α_ F (BraidRep.tensorPow F n) V).inv ≫ f =
        W ◁ (α_ F (BraidRep.tensorPow F n) V).inv ≫ f' from
      (cancel_epi ((whiskerLeftIso W (α_ F (BraidRep.tensorPow F n) V).symm).hom)).1 e
    have hr : ∀ X : C, W ◁ (toRightCoendLeg i X ▷ (BraidRep.tensorPow F n ⊗ V)) ≫
        W ◁ (α_ F (BraidRep.tensorPow F n) V).inv ≫ f =
        W ◁ (toRightCoendLeg i X ▷ (BraidRep.tensorPow F n ⊗ V)) ≫
        W ◁ (α_ F (BraidRep.tensorPow F n) V).inv ≫ f' := fun X => by
      rw [← cancel_epi (α_ W ((Xᘁ : C) ⊗ X) _).hom]
      refine bottomLegs_hom_ext hF n _ V fun Y => ?_
      have h1 := h (Fin.cons X Y)
      change W ◁ ((toRightCoendLeg i X ⊗ₘ bottomLegs i n Y V) ≫
          (α_ F (BraidRep.tensorPow F n) V).inv) ≫ f =
        W ◁ ((toRightCoendLeg i X ⊗ₘ bottomLegs i n Y V) ≫
          (α_ F (BraidRep.tensorPow F n) V).inv) ≫ f' at h1
      rw [tensorHom_def'] at h1
      rw [← cancel_epi (α_ W ((Xᘁ : C) ⊗ X) _).inv]
      simpa using h1
    have hd : ∀ ⦃A B : C⦄ (g : A ⟶ B),
        W ◁ ((g ▷ (ᘁB : C)) ▷ (BraidRep.tensorPow F n ⊗ V)) ≫ W ◁ (i B ▷ _) ≫
            W ◁ (α_ F (BraidRep.tensorPow F n) V).inv ≫ f =
          W ◁ ((A ◁ (ᘁg)) ▷ (BraidRep.tensorPow F n ⊗ V)) ≫ W ◁ (i A ▷ _) ≫
            W ◁ (α_ F (BraidRep.tensorPow F n) V).inv ≫ f := by
      intro A B g
      have hi : (g ▷ (ᘁB : C)) ≫ i B = (A ◁ (ᘁg)) ≫ i A := hF.1 g
      simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc, hi]
    refine (existsUnique_whiskerLeft_whiskerRight_comp hF W _ _ hd).unique (fun L => rfl)
      fun L => ?_
    rw [← congrFun (toLeftCoendLeg_toRightCoendLeg hF.1) L, toLeftCoendLeg]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, hr]

/-- The cut chosen for a colouring is harmless beyond its Reshetikhin–Turaev value: two choices
of cuts with the same values have the same morphism on `F^{⊗n} ⊗ V`, so the same number. -/
theorem eq_of_bottomLegs_comp_eq [BraidedCategory C] (hF : IsDualCoend (𝟭 C) F i)
    (θ : 𝟭 C ≅ 𝟭 C) {n : ℕ} {V : C}
    {T T' : ∀ X : Fin n → C, RibbonDiagramB C (bottomRow n X V) (.of (V, true))}
    (hT : ∀ X, RibbonDiagramB.eval θ (T X) = RibbonDiagramB.eval θ (T' X))
    {f f' : BraidRep.tensorPow F n ⊗ V ⟶ V}
    (hf : ∀ X, bottomLegs i n X V ≫ f = RibbonDiagramB.eval θ (T X))
    (hf' : ∀ X, bottomLegs i n X V ≫ f' = RibbonDiagramB.eval θ (T' X)) : f = f' := by
  refine (cancel_epi (λ_ _).hom).1 (bottomLegs_hom_ext hF n (𝟙_ C) V fun X => ?_)
  simp only [id_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc, hf, hf', hT]

end Legs

section OneCut

open CategoryTheory MonoidalCategory Limits TensorCat RibbonGraphB

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

/-- One leg of the coend of a finite tensor category is an epimorphism. -/
theorem exists_epi_toRightCoendLeg (hC : IsFiniteTensorCategory k C)
    (hF : IsDualCoend (𝟭 C) F i) : ∃ Y : C, Epi (toRightCoendLeg i Y) := by
  obtain ⟨a, ha⟩ := hC.2.abelian
  subst ha
  have := hC.2
  have := ((hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject F).1
    (IsLocallyFinite.hasFiniteLength (k := k) F)).2
  have hj := isRightDualCoend_toRightCoendLeg hF
  have hretr : ∀ {X W : C} (s : X ⟶ W) (r : W ⟶ X), s ≫ r = 𝟙 X →
      imageSubobject (toRightCoendLeg i X) ≤ imageSubobject (toRightCoendLeg i W) := by
    intro X W s r h
    have e : toRightCoendLeg i X =
        ((Xᘁ : C) ◁ s ≫ (rᘁ : (Xᘁ : C) ⟶ Wᘁ) ▷ W) ≫ toRightCoendLeg i W := by
      rw [Category.assoc, hj.dinatural r, ← MonoidalCategory.whiskerLeft_comp_assoc, h,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [e]
    exact imageSubobject_comp_le _ _
  obtain ⟨_, ⟨Y, rfl⟩, hmax⟩ := wellFounded_gt.has_min
    (Set.range fun X : C => imageSubobject (toRightCoendLeg i X)) ⟨_, 𝟙_ C, rfl⟩
  refine ⟨Y, Preadditive.epi_of_cancel_zero _ fun {Z} g hg => ?_⟩
  refine (hj.universal (fun X => (0 : (Xᘁ : C) ⊗ X ⟶ Z)) (fun X Y f => by simp)).unique
    (fun X => ?_) fun X => comp_zero
  have hX : imageSubobject (toRightCoendLeg i X) ≤ imageSubobject (toRightCoendLeg i Y) :=
    (hretr biprod.inr biprod.snd biprod.inr_snd).trans_eq
      ((hretr (X := Y) (W := Y ⊞ X) biprod.inl biprod.fst biprod.inl_fst).eq_of_not_lt
        (hmax _ ⟨_, rfl⟩)).symm
  exact (kernelSubobject_factors_iff g _).1 (Subobject.factors_of_le _
    (hX.trans (imageSubobject_le _ (factorThruKernelSubobject g _ hg)
      (factorThruKernelSubobject_comp_arrow _ _ _)))
    ((Subobject.factors_iff _ _).2 ⟨factorThruImageSubobject _, imageSubobject_arrow_comp _⟩))

omit [Preadditive C] in
/-- At such a colour of every component the legs of a bottom row are one epimorphism. -/
theorem epi_bottomLegs {Y : C} (hY : Epi (toRightCoendLeg i Y)) (V : C) :
    ∀ n : ℕ, Epi (bottomLegs i n (fun _ => Y) V)
  | 0 => inferInstanceAs (Epi (λ_ V).inv)
  | n + 1 => by
    have := epi_bottomLegs hY V n
    have := (tensorRightAdjunction (RibbonDiagramB.obj (bottomRow n (fun _ => Y) V))
      (RibbonDiagramB.obj (bottomRow n (fun _ => Y) V))ᘁ).isLeftAdjoint
    have := (tensorLeftAdjunction (ᘁF : C) F).isLeftAdjoint
    have h1 : Epi (toRightCoendLeg i Y ▷ RibbonDiagramB.obj (bottomRow n (fun _ => Y) V)) :=
      (tensorRight _).map_epi _
    have h2 : Epi (F ◁ bottomLegs i n (fun _ => Y) V) := (tensorLeft F).map_epi _
    show Epi ((toRightCoendLeg i Y ⊗ₘ bottomLegs i n (fun _ => Y) V) ≫ (α_ _ _ _).inv)
    rw [MonoidalCategory.tensorHom_def]
    infer_instance

/-- **The choices of the cuts are harmless.** In a finite tensor category the value is the number
of one cut, that of the components coloured by a fixed object `Y`. A cutting presentation `S` that
starts from this cut gives the same number, however the cuts of the other colourings were chosen. -/
theorem exists_colour_isCutValueAt_eq [BraidedCategory C] (hC : IsFiniteTensorCategory k C)
    (hF : IsDualCoend (𝟭 C) F i) : ∃ Y : C, ∀ (θ : 𝟭 C ≅ 𝟭 C) (Λ : 𝟙_ C ⟶ F)
      (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
      (G : Diagram (Boundary.empty : Boundary C) Boundary.empty) {n : ℕ}
      (κ : Fin n → Fin G.graph.ribbons) (V : C) (x : k), IsCutValueAt k θ hF Λ t G κ V x →
      ∃ (hV : isProjective C V)
        (S₀ : RibbonDiagramB C (bottomRow n (fun _ => Y) V) (.of (V, true))),
        IsCutTo G κ (fun _ => Y) V S₀ ∧
        ∀ (S : ∀ X : Fin n → C, RibbonDiagramB C (bottomRow n X V) (.of (V, true)))
          (g : BraidRep.tensorPow F n ⊗ V ⟶ V), S (fun _ => Y) = S₀ →
          (∀ X, bottomLegs i n X V ≫ g = RibbonDiagramB.eval θ (S X)) →
          t ⟨V, hV⟩ ((λ_ V).inv ≫ (powPoint Λ n ▷ V) ≫ g) = x := by
  obtain ⟨Y, hY⟩ := exists_epi_toRightCoendLeg hC hF
  refine ⟨Y, fun θ Λ t G n κ V x ⟨_, _, hV, T, f, hT, hf, e⟩ =>
    ⟨hV, T fun _ => Y, hT _, fun S g hS hg => ?_⟩⟩
  have := epi_bottomLegs hY V n
  rw [← e, (cancel_epi (bottomLegs i n (fun _ => Y) V)).1 ((hg _).trans (hS ▸ (hf _).symm))]

end OneCut

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB
open scoped Manifold ContDiff

section Pairs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u'} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type u'} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}

/-- Real example: the identity of a manifold with a graph. -/
theorem isPairDiffeomorphism_refl (T : InManifold C o) :
    IsPairDiffeomorphism (Diffeomorph.refl I M ∞) T T :=
  ⟨fun p => Manifold.Orientation.preservesAt_id o p, T.carries_id⟩

/-- Real example: an orientation-preserving diffeomorphism onto the image of the graph. -/
theorem isPairDiffeomorphism_mapDiffeomorph (f : M ≃ₘ^∞⟮I, I'⟯ M') (hf : o.Preserves o' f)
    (T : InManifold C o) : IsPairDiffeomorphism f T (T.mapDiffeomorph f hf) :=
  ⟨hf, T.carries_mapDiffeomorph f hf⟩

/-- The target graph is the image of the source graph. -/
theorem eq_mapDiffeomorph_of_isPairDiffeomorphism {f : M ≃ₘ^∞⟮I, I'⟯ M'} {T : InManifold C o}
    {T' : InManifold C o'} (h : IsPairDiffeomorphism f T T') :
    T' = T.mapDiffeomorph f h.1 :=
  InManifold.ext_figure (Prod.ext (InManifold.carries_iff.1 h.2).1
    (InManifold.carries_iff.1 h.2).2)

/-- Failing example: the identity onto the opposite orientation. -/
theorem not_isPairDiffeomorphism_refl_neg [Nonempty M] (T : InManifold C o)
    (T' : InManifold C (-o)) : ¬ IsPairDiffeomorphism (Diffeomorph.refl I M ∞) T T' := by
  obtain ⟨p⟩ := ‹Nonempty M›
  exact fun h => (Manifold.Orientation.preservesAt_id o p).not_neg (h.1 p)

/-- Failing example: an empty graph and a graph with a point. -/
theorem not_isPairDiffeomorphism_of_support_eq_empty {f : M ≃ₘ^∞⟮I, I'⟯ M'}
    {T : InManifold C o} {T' : InManifold C o'} (hT : T.support = ∅)
    (hT' : T'.support.Nonempty) : ¬ IsPairDiffeomorphism f T T' :=
  fun h => hT'.ne_empty (by rw [← h.2.image_support, hT, image_empty])

/-- The inverse is one. -/
theorem isPairDiffeomorphism_symm {f : M ≃ₘ^∞⟮I, I'⟯ M'} {T : InManifold C o}
    {T' : InManifold C o'} (h : IsPairDiffeomorphism f T T') :
    IsPairDiffeomorphism f.symm T' T :=
  ⟨Manifold.Orientation.Preserves.diffeomorph_symm h.1, h.2.symm⟩

/-- The diffeomorphisms of pairs are those of triples with zero classes. -/
theorem isPairDiffeomorphism_iff_triple {G : Type*} [AddCommGroup G] (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (T : InManifold C o) (T' : InManifold C o') :
    IsPairDiffeomorphism f T T' ↔
      CGP.IsTripleDiffeomorphism (G := G) f T 0 T' 0 := by
  refine ⟨fun h => ⟨h.1, h.2, ?_, map_zero _⟩, fun h => ⟨h.1, h.2.1⟩⟩
  intro x hx hx'
  rw [← h.2.image_support] at hx'
  obtain ⟨y, hy, hxy⟩ := hx'
  exact hx (f.injective hxy ▸ hy)

/-- Failing example on the 3-sphere: the identity onto the opposite orientation. -/
theorem not_isPairDiffeomorphism_refl_neg_sphere :
    ¬ IsPairDiffeomorphism (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
      (InManifold.void (C := RationalLine.Line) (Manifold.sphereOrientation 3))
      (InManifold.void (-Manifold.sphereOrientation 3)) :=
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨Knot.stereoInv 0⟩
  not_isPairDiffeomorphism_refl_neg _ _

/-- Failing example on the 3-sphere: the empty graph and the round unknot. -/
theorem not_isPairDiffeomorphism_void_roundAnnulus :
    ¬ IsPairDiffeomorphism (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
      (InManifold.void (C := RationalLine.Line) (Manifold.sphereOrientation 3))
      (sphereGraph (Diagram.roundAnnulus (𝟙_ RationalLine.Line) true)) := by
  refine not_isPairDiffeomorphism_of_support_eq_empty (InManifold.void_support _) ?_
  rw [InManifold.support_eq_figure]
  exact ⟨_, Or.inl ⟨_, (sphereDrawing (Diagram.roundAnnulus (𝟙_ RationalLine.Line) true)
    ).mem_strands_graph_iff.2
      ⟨(0 : Fin 1), 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩⟩

/-- Failing example on the 3-sphere: the identity and the round unknot in two colours. -/
theorem not_isPairDiffeomorphism_roundAnnulus_of_ne {X Y : C} (h : X ≠ Y) :
    ¬ IsPairDiffeomorphism (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
      (sphereGraph (Diagram.roundAnnulus X true)) (sphereGraph (Diagram.roundAnnulus Y true)) := by
  rintro ⟨-, h1, -⟩
  obtain ⟨r, s, -, a, -, b, -, c, e⟩ := (sphereDrawing _).mem_strands_graph_iff.1 <| h1 ▸
    mem_image_of_mem _ ((sphereDrawing (Diagram.roundAnnulus X true)).mem_strands_graph_iff.2
      ⟨(0 : Fin 1), 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩)
  exact h (congrArg (fun z : Σ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C => z.2.2.2) e)

/-- The graph `T` in `M` comes from the graph `G` of the 3-sphere by surgery along its component
`κ`, a knot of framing `f`. -/
def IsKnotSurgery (G : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (κ : Fin 1 → Fin G.graph.ribbons) (f : ℤ) (T : InManifold C o) : Prop :=
  ∃ (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (Tb : Knot.Tube L)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
    CGP.IsSurgeryPresentation Tb φ G κ T ∧ (Tb.corePair 0).sphereLinkingNumber 0 1 = f

/-- The graph `T` in `M` comes from the graph `G` of the 3-sphere by surgery along its components
`κ`, a framed link with the linking matrix `A`. -/
def IsLinkSurgery (G : Diagram (Boundary.empty : Boundary C) Boundary.empty) {n : ℕ}
    (κ : Fin n → Fin G.graph.ribbons) (A : Matrix (Fin n) (Fin n) ℤ) (T : InManifold C o) : Prop :=
  ∃ (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (Tb : Knot.Tube L)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
    CGP.IsSurgeryPresentation Tb φ G κ T ∧
      (L.linkingMatrix fun j => (Tb.corePair j).sphereLinkingNumber 0 1) = A

end Pairs

section Circles

open RibbonDiagramB FurtherTheory.RedCircle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The circle of colour `X` with framing `0` beside the cut strand of colour `V`. -/
def splitCircle (X : Fin 1 → C) (V : C) :
    RibbonDiagramB C (bottomRow 1 X V) (.of (V, true)) :=
  ((RibbonDiagramB.cap (X 0)).tensor (RibbonDiagramB.id (.of (V, true)))).comp
    (RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of (V, true))).hom)

/-- The circle of colour `X` with one full twist, of either sense, beside the cut strand of
colour `V`. -/
def twistedCircle (X : Fin 1 → C) (V : C) :
    Bool → RibbonDiagramB C (bottomRow 1 X V) (.of (V, true))
  | true =>
    ((((RibbonDiagramB.twist (.of (X 0, false))).tensor (RibbonDiagramB.id _)).tensor
      (RibbonDiagramB.id (.of (V, true))))).comp (splitCircle X V)
  | false =>
    ((((RibbonDiagramB.twistInv (.of (X 0, false))).tensor (RibbonDiagramB.id _)).tensor
      (RibbonDiagramB.id (.of (V, true))))).comp (splitCircle X V)

/-- The circle with framing `0` or with one full twist. -/
def circle (b : Option Bool) (X : Fin 1 → C) (V : C) :
    RibbonDiagramB C (bottomRow 1 X V) (.of (V, true)) :=
  b.elim (splitCircle X V) (twistedCircle X V)

/-- The graph `T` in `M` comes by surgery along a split circle of framing `0` or `±1` beside the
strand of colour `V` in the 3-sphere. -/
def IsCircleSurgery {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u'} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} (b : Option Bool) (V : C)
    (T : InManifold C o) : Prop :=
  ∃ (G : Diagram (Boundary.empty : Boundary C) Boundary.empty) (κ : Fin 1 → Fin G.graph.ribbons),
    IsKnotSurgery G κ (b.elim 0 fun b => cond b 1 (-1)) T ∧ ∀ X, IsCutTo G κ X V (circle b X V)

/-- The drawing of the circle with framing `0`. -/
theorem figure_splitCircle (X : Fin 1 → C) (V : C) : (splitCircle X V).figure =
    ((arcFigure false 0 (1 / 2, 1 / 2) (1, 0) (-outward true) (X 0)).map
        (Block.tube fun _ => Block.lHalf) ⊔
      (point (V, true)).cylinder.map (Block.tube fun _ => Block.rHalf)).map (squeeze false) ⊔
    ((point (V, true)).tubeFigure ((Block.rHalf.comp Block.one).slide Block.one)).map
      (squeeze true) := by
  rw [← figure_leftUnitor_hom, ← arcsFigure_point (a := (X 0, true))]
  rfl

/-- The drawing of the circle with one full twist. -/
theorem figure_twistedCircle (X : Fin 1 → C) (V : C) (b : Bool) : (twistedCircle X V b).figure =
    ((((point (X 0, false)).tubeFigure fun t => Block.fullTurn (cond b t (1 - t))).map
            (Block.tube fun _ => Block.lHalf) ⊔
          (point (X 0, true)).cylinder.map (Block.tube fun _ => Block.rHalf)).map
        (Block.tube fun _ => Block.lHalf) ⊔
      (point (V, true)).cylinder.map (Block.tube fun _ => Block.rHalf)).map (squeeze false) ⊔
    (splitCircle X V).figure.map (squeeze true) := by
  cases b <;> rfl

/-- Beside the closed strand of `V` a circle of another colour is a ribbon of a diagram of the
cube, which may be recoloured. -/
theorem exists_isRecolouring_circle {V Y : C} (hY : Y ≠ V) (b : Option Bool) :
    ∃ (G : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (κ : Fin 1 → Fin G.graph.ribbons),
      G.figure = (RibbonDiagramB.closure
        ((bottomArcs 1 (fun _ => Y) V).comp (circle b (fun _ => Y) V))).figure ∧
      ∀ X, IsCutTo G κ X V (circle b X V) := by
  have h1 : ∀ b : Bool, ContDiff ℝ ∞ fun t => Block.fullTurn (cond b t (1 - t)) := by
    rintro (_ | _)
    exacts [Block.contDiff_fullTurn.comp (contDiff_const.sub contDiff_id), Block.contDiff_fullTurn]
  refine exists_isRecolouring_isPresentedBy hY (fun X => circle b X V)
    (isDrawn_of_couponsDrawn _ ?_) ?_ (fun R X X' hV hX => ?_) fun R => ?_
  · rcases b with _ | _ | _ <;>
      simp only [circle, Option.elim, twistedCircle, splitCircle, CouponsDrawn, and_self]
  · cases b <;> simp [circle, figure_twistedCircle, figure_splitCircle, Figure.map, arcFigure,
      Boundary.tubeFigure_snd, Boundary.cylinder]
  · cases b <;> simp only [circle, Option.elim, figure_twistedCircle, figure_splitCircle,
      relabel_sup, relabel_map, relabel_cylinder_point hV, relabel_cylinder_point hX,
      relabel_arcFigure hX, relabel_tubeFigure_point hV, relabel_tubeFigure_point hX]
  · cases b <;> simp only [circle, Option.elim, figure_twistedCircle, figure_splitCircle,
      relabel_sup, relabel_map, Figure.horizontal_sup, Figure.horizontal_map_squeeze,
      Figure.horizontal_map_tube_const, horizontal_relabel_cylinder,
      horizontal_relabel_tubeFigure R _ (Block.contDiff_slide _ _),
      horizontal_relabel_tubeFigure R _ (h1 _), image_empty, union_empty, empty_union,
      image_image]
    all_goals exact ⟨_, image_horizontal_relabel_arcFigure_subset R _ _ _⟩

end Circles

section Cuts

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  (k : Type w) [Field k] [Preadditive C] [Linear k C] [BraidedCategory C]
  (θ : 𝟭 C ≅ 𝟭 C) {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F)
  (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)

/-- A graph presented by the closure of `T`, with no component to open, has the trace of the value
of `T` as a value. -/
theorem isCutValueAt_of_isPresentedBy (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hΛ : IsNonzeroIntegral hF Λ) {V : C} (hV : isProjective C V)
    (T : RibbonDiagramB C (.of (V, true)) (.of (V, true)))
    (G : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (κ : Fin 0 → Fin G.graph.ribbons)
    (hG : G.IsPresentedBy (RibbonDiagramB.closure
      ((RibbonDiagramB.id (.of (V, true))).comp T))) :
    IsCutValueAt k θ hF Λ t G κ V (t ⟨V, hV⟩ (RibbonDiagramB.eval θ T)) := by
  refine ⟨ht, hΛ, hV, fun _ => T, (λ_ V).hom ≫ RibbonDiagramB.eval θ T, fun X =>
    ⟨G, (Diagram.isRecolouring_zero_iff G G κ X).2 rfl, hG⟩, fun X => ?_, ?_⟩
  · exact Iso.inv_hom_id_assoc (λ_ V) _
  · show t ⟨V, hV⟩ ((λ_ V).inv ≫ (𝟙 (𝟙_ C) ▷ V) ≫ (λ_ V).hom ≫ _) = _
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
    exact congrArg _ (Iso.inv_hom_id_assoc (λ_ V) _)

/-- Real example: a drawn expression `T` from `V` to `V` is the cut of a graph of the cube. -/
theorem exists_isCutValueAt (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hΛ : IsNonzeroIntegral hF Λ) {V : C} (hV : isProjective C V)
    {T : RibbonDiagramB C (.of (V, true)) (.of (V, true))} (hT : T.IsDrawn) :
    ∃ G : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      G.figure = (RibbonDiagramB.closure
        ((RibbonDiagramB.id (.of (V, true))).comp T)).figure ∧
      IsCutValueAt k θ hF Λ t G (fun i : Fin 0 => i.elim0) V
        (t ⟨V, hV⟩ (RibbonDiagramB.eval θ T)) := by
  obtain ⟨G, hG⟩ := ((RibbonDiagramB.isDrawn_id (.of (V, true))).comp hT).closure
  exact ⟨G, hG, isCutValueAt_of_isPresentedBy k θ hF Λ t ht hΛ hV T G _
    ⟨G, hG, Diagram.IsDeformableTo.refl G⟩⟩

/-- Real example: a strand of colour `V` gives the modified dimension `t_V(id)`. -/
theorem exists_isCutValueAt_strand (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hΛ : IsNonzeroIntegral hF Λ) {V : C} (hV : isProjective C V) :
    ∃ G : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      IsCutValueAt k θ hF Λ t G (fun i : Fin 0 => i.elim0) V (t ⟨V, hV⟩ (𝟙 V)) := by
  obtain ⟨G, -, h⟩ := exists_isCutValueAt k θ hF Λ t ht hΛ hV (RibbonDiagramB.isDrawn_id _)
  exact ⟨G, h⟩

/-- Failing example: a graph without a ribbon of colour `V`, with no component to open, has no
value at `V`. -/
theorem not_isCutValueAt_of_notMem_colours {V : C}
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty} (hG : V ∉ G.figure.colours)
    (κ : Fin 0 → Fin G.graph.ribbons) (x : k) : ¬ IsCutValueAt k θ hF Λ t G κ V x := by
  rintro ⟨-, -, -, T, f, hT, -, -⟩
  obtain ⟨G', hre, D, hD, hdef⟩ := hT (fun i => i.elim0)
  rw [← (Diagram.isRecolouring_zero_iff G G' κ _).1 hre] at hG
  exact hG (RibbonDiagramB.mem_colours_figure_of_deformable_closure
    (RibbonDiagramB.IsotopicB.refl _) hD hdef)

/-- Deformable graphs, with no component to open, have the same values. -/
theorem isCutValueAt_of_isDeformableTo {V : C} {x : k}
    {G G' : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin 0 → Fin G.graph.ribbons}
    (h : G.IsDeformableTo G') (hx : IsCutValueAt k θ hF Λ t G κ V x) :
    IsCutValueAt k θ hF Λ t G' (fun i : Fin 0 => i.elim0) V x := by
  obtain ⟨ht, hΛ, hV, T, f, hT, hf, e⟩ := hx
  refine ⟨ht, hΛ, hV, T, f, fun X => ?_, hf, e⟩
  obtain ⟨G₁, hre, D, hD, hdef⟩ := hT X
  exact ⟨G', (Diagram.isRecolouring_zero_iff G' G' _ X).2 rfl, D, hD,
    hdef.trans ((Diagram.isDeformableTo_of_figure_eq
      ((Diagram.isRecolouring_zero_iff G G₁ κ X).1 hre)).trans h)⟩

/-- The value is homogeneous of degree `n` in the integral. -/
theorem isCutValueAt_smul [MonoidalPreadditive C] [MonoidalLinear k C] {n : ℕ}
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin G.graph.ribbons}
    {V : C} {x : k} (h : IsCutValueAt k θ hF Λ t G κ V x) {a : k} (ha : a ≠ 0) :
    IsCutValueAt k θ hF (a • Λ) t G κ V (a ^ n * x) := by
  obtain ⟨ht, ⟨hΛ0, m, ε, hm, hε, hl, hr⟩, hV, T, f, hT, hf, rfl⟩ := h
  have hI : IsNonzeroIntegral hF (a • Λ) :=
    ⟨smul_ne_zero ha hΛ0, m, ε, hm, hε, by
      simp [MonoidalLinear.smul_whiskerRight, hl],
      by simp [MonoidalLinear.whiskerLeft_smul, hr]⟩
  have hp : ∀ m, powPoint (a • Λ) m = a ^ m • powPoint Λ m := by
    intro m
    induction m with
    | zero => simp [powPoint]; exact (one_smul k _).symm
    | succ m ih =>
      change (λ_ (𝟙_ C)).inv ≫ ((a • Λ) ⊗ₘ powPoint (a • Λ) m) =
        a ^ (m + 1) • ((λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ powPoint Λ m))
      rw [ih, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
      simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
        Linear.smul_comp, Linear.comp_smul, smul_smul, pow_succ]
  refine ⟨ht, hI, hV, T, f, hT, hf, ?_⟩
  simp [hp, MonoidalLinear.smul_whiskerRight]

/-- Real example: two coupons `a : V ⟶ 𝟙` and `b : 𝟙 ⟶ V` on a strand give `t_V (b ∘ a)`, where
the Reshetikhin–Turaev scalar of the closed graph is that of `a ∘ b`. -/
theorem exists_isCutValueAt_through_unit
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hΛ : IsNonzeroIntegral hF Λ) {V : C} (hV : isProjective C V) (a : V ⟶ 𝟙_ C) (b : 𝟙_ C ⟶ V) :
    ∃ G : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      IsCutValueAt k θ hF Λ t G (fun i : Fin 0 => i.elim0) V (t ⟨V, hV⟩ (a ≫ b)) := by
  obtain ⟨G, -, h⟩ := exists_isCutValueAt k θ hF Λ t ht hΛ hV
    ((RibbonDiagramB.isDrawn_coupon (.of (V, true)) .unit a).comp
      (RibbonDiagramB.isDrawn_coupon .unit (.of (V, true)) b))
  exact ⟨G, h⟩

/-- A closed graph of scalar `c` beside a cut multiplies its value by `c`: the product formula
`F'(T ⊗ T') = F(T) F'(T')`. -/
theorem exists_isCutValueAt_union [MonoidalPreadditive C] [MonoidalLinear k C]
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hΛ : IsNonzeroIntegral hF Λ) {V : C} (hV : isProjective C V)
    {L : RibbonDiagramB C .unit .unit} (hL : L.IsDrawn) {c : k}
    (hc : RibbonDiagramB.eval θ L = c • 𝟙 (𝟙_ C))
    {T : RibbonDiagramB C (.of (V, true)) (.of (V, true))} (hT : T.IsDrawn) :
    ∃ G : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      G.figure = (beside L T).figure ∧
      IsCutValueAt k θ hF Λ t G (fun i : Fin 0 => i.elim0) V
        (c * t ⟨V, hV⟩ (RibbonDiagramB.eval θ T)) := by
  obtain ⟨G, hG, h⟩ := exists_isCutValueAt k θ hF Λ t ht hΛ hV
    ((RibbonDiagramB.isDrawn_struct _).comp
      ((hL.tensor hT).comp (RibbonDiagramB.isDrawn_struct _)))
  refine ⟨G, hG, ?_⟩
  convert h using 1
  refine ((t ⟨V, hV⟩).map_smul c _).symm.trans (congrArg _ ?_)
  have key : ∀ f : V ⟶ V, c • f = (λ_ V).inv ≫ ((c • 𝟙 (𝟙_ C)) ⊗ₘ f) ≫ (λ_ V).hom := fun f => by
    simp [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight]
  rw [← hc] at key
  exact key _

omit [Preadditive C] in
/-- The little arcs are flat: a circle that they close beside the strand of colour `V` multiplies
the strand by the quantum dimension of the colour of the circle. -/
theorem eval_bottomArcs_cap {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) (X : Fin 1 → C) (V : C) :
    RibbonDiagramB.eval θ ((bottomArcs 1 X V).comp
      (((RibbonDiagramB.cap (X 0)).tensor (RibbonDiagramB.id (.of (V, true)))).comp
        (RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of (V, true))).hom))) =
      (λ_ V).inv ≫ (TensorCat.ribbonDim θ (X 0) ▷ V) ≫ (λ_ V).hom := by
  have hmon := TensorCat.monodromy_comp_evaluation_of_iso (X 0) (θ.app (X 0))
    (θ.app ((X 0)ᘁ : C))
    (hθ.1.whiskerRight_app_comp_monodromy_comp_evaluation (X 0) ((X 0)ᘁ : C))
    (hθ.whiskerRight_app_comp_evaluation (X 0) ((X 0)ᘁ : C))
  have hd : TensorCat.ribbonDim θ (X 0) = η_ (X 0) ((X 0)ᘁ : C) ≫
      (β_ ((X 0)ᘁ : C) (X 0)).inv ≫ (((X 0)ᘁ : C) ◁ (θ.inv.app (X 0) : X 0 ⟶ X 0)) ≫
        ε_ (X 0) ((X 0)ᘁ : C) := by
    rw [TensorCat.ribbonDim, TensorCat.ribbonTrace_eq_braiding_comp_evaluation, Category.id_comp,
      ← cancel_epi (𝟙 (𝟙_ C))]
    congr 2
    rw [← cancel_epi (β_ ((X 0)ᘁ : C) (X 0)).hom, Iso.hom_inv_id_assoc,
      ← BraidedCategory.braiding_naturality_right_assoc]
    erw [hmon]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc]
    congr 2
    exact Iso.hom_inv_id_app_assoc θ (X 0) _
  rw [hd]
  change ((λ_ V).inv ≫ (((η_ (X 0) ((X 0)ᘁ : C) ≫ (β_ ((X 0)ᘁ : C) (X 0)).inv) ≫
    (𝟙 ((X 0)ᘁ : C) ⊗ₘ (θ.inv.app (X 0) : X 0 ⟶ X 0))) ⊗ₘ 𝟙 V)) ≫
      (ε_ (X 0) ((X 0)ᘁ : C) ⊗ₘ 𝟙 V) ≫ (λ_ V).hom = _
  simp only [Category.assoc, id_tensorHom, tensorHom_id, comp_whiskerRight]

/-- A split circle with framing `0` multiplies the value by the counit of the integral. -/
theorem isCutValueAt_splitCircle [MonoidalPreadditive C] [MonoidalLinear k C]
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hΛ : IsNonzeroIntegral hF Λ) {ε : F ⟶ 𝟙_ C}
    (hε : TensorCat.IsCoendCounit (𝟭 C) F i ε) {c : k} (hc : Λ ≫ ε = c • 𝟙 (𝟙_ C))
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {κ : Fin 1 → Fin G.graph.ribbons} {V : C} (hV : isProjective C V)
    (hG : ∀ X : Fin 1 → C, IsCutTo G κ X V (splitCircle X V)) :
    IsCutValueAt k θ hF Λ t G κ V (c * t ⟨V, hV⟩ (𝟙 V)) := by
  have key : ∀ X : C, TensorCat.toRightCoendLeg i X ≫ ε = ε_ X (Xᘁ : C) := by
    intro X
    have h := hε.2 (Xᘁ : C)
    simp only [Functor.id_map] at h
    rw [TensorCat.toRightCoendLeg, Category.assoc, h,
      ← TensorCat.whiskerLeft_leftDualOfRightDualIso_hom_comp_evaluation]
    simp
  refine ⟨ht, hΛ, hV, fun X => splitCircle X V,
    (((ρ_ F).hom ≫ ε) ▷ V) ≫ (λ_ V).hom, hG, fun X => ?_, ?_⟩
  · show ((TensorCat.toRightCoendLeg i (X 0) ⊗ₘ (λ_ V).inv) ≫ (α_ F (𝟙_ C) V).inv) ≫
      (((ρ_ F).hom ≫ ε) ▷ V) ≫ (λ_ V).hom =
      (ε_ (X 0) ((X 0)ᘁ : C) ⊗ₘ 𝟙 V) ≫ (λ_ V).hom
    rw [← key (X 0)]
    simp [MonoidalCategory.tensorHom_def]
  · show t ⟨V, hV⟩ ((λ_ V).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ 𝟙 (𝟙_ C))) ▷ V) ≫
      (((ρ_ F).hom ≫ ε) ▷ V) ≫ (λ_ V).hom) = c * t ⟨V, hV⟩ (𝟙 V)
    rw [← smul_eq_mul, ← map_smul]
    refine congrArg _ ?_
    rw [← comp_whiskerRight_assoc]
    simp [MonoidalCategory.tensorHom_def, unitors_inv_equal, hc, MonoidalLinear.smul_whiskerRight]

/-- Real example with a component to open: the diagram of a strand of colour `V` and a circle with
framing `0` has the value `ε(Λ) t_V(id)`. -/
theorem exists_isCutValueAt_splitCircle [MonoidalPreadditive C] [MonoidalLinear k C]
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hΛ : IsNonzeroIntegral hF Λ) {ε : F ⟶ 𝟙_ C}
    (hε : TensorCat.IsCoendCounit (𝟭 C) F i ε) {c : k} (hc : Λ ≫ ε = c • 𝟙 (𝟙_ C))
    {V Y : C} (hV : isProjective C V) (hY : Y ≠ V) :
    ∃ (G : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (κ : Fin 1 → Fin G.graph.ribbons),
      G.figure = (RibbonDiagramB.closure
        ((bottomArcs 1 (fun _ => Y) V).comp (splitCircle (fun _ => Y) V))).figure ∧
      IsCutValueAt k θ hF Λ t G κ V (c * t ⟨V, hV⟩ (𝟙 V)) := by
  obtain ⟨G, κ, h, hG⟩ := exists_isRecolouring_circle hY none
  exact ⟨G, κ, h, isCutValueAt_splitCircle k θ hF Λ t ht hΛ hε hc hV hG⟩

/-- A split circle with framing `±1` multiplies the value by `Δ±`: the stabilization. -/
theorem isCutValueAt_twistedCircle [MonoidalPreadditive C] [MonoidalLinear k C]
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hΛ : IsNonzeroIntegral hF Λ) {dp dm : k} (hs : IsStabilizationPair k θ i Λ dp dm) (b : Bool)
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {κ : Fin 1 → Fin G.graph.ribbons} {V : C} (hV : isProjective C V)
    (hG : ∀ X : Fin 1 → C, IsCutTo G κ X V (twistedCircle X V b)) :
    IsCutValueAt k θ hF Λ t G κ V (cond b dp dm * t ⟨V, hV⟩ (𝟙 V)) := by
  obtain ⟨ε, θF, hε, hθ, hp, hm, -, -⟩ := hs
  have hθ' : ∀ X : C, i X ≫ θF.inv = ((θ.inv.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X := fun X => by
    rw [Iso.comp_inv_eq, Category.assoc, hθ X, ← comp_whiskerRight_assoc]
    erw [Iso.inv_hom_id_app]
    simp
  let φ : F ≅ F := cond b θF θF.symm
  let ψ : 𝟭 C ≅ 𝟭 C := cond b θ θ.symm
  have hφ : ∀ X : C, i X ≫ φ.hom = ((ψ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X := fun X => by
    cases b
    exacts [hθ' X, hθ X]
  have hc : Λ ≫ φ.hom ≫ ε = cond b dp dm • 𝟙 (𝟙_ C) := by
    cases b
    exacts [hm, hp]
  have hT : ∀ X : Fin 1 → C, RibbonDiagramB.eval θ (twistedCircle X V b) =
      ((((ψ.hom.app ((X 0)ᘁ : C) : ((X 0)ᘁ : C) ⟶ ((X 0)ᘁ : C)) ▷ X 0) ≫ ε_ (X 0) ((X 0)ᘁ : C))
        ⊗ₘ 𝟙 V) ≫ (λ_ V).hom := fun X => by
    cases b
    all_goals
      change ((_ ⊗ₘ 𝟙 (X 0)) ⊗ₘ 𝟙 V) ≫ (ε_ (X 0) ((X 0)ᘁ : C) ⊗ₘ 𝟙 V) ≫ (λ_ V).hom = _
      rw [← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id,
        ← tensorHom_id (ψ.hom.app ((X 0)ᘁ : C)) (X 0)]
      rfl
  have key : ∀ X : C, TensorCat.toRightCoendLeg i X ≫ φ.hom ≫ ε =
      ((ψ.hom.app (Xᘁ : C) : (Xᘁ : C) ⟶ (Xᘁ : C)) ▷ X) ≫ ε_ X (Xᘁ : C) := fun X => by
    have h := hε.2 (Xᘁ : C)
    simp only [Functor.id_map] at h
    rw [TensorCat.toRightCoendLeg, Category.assoc, reassoc_of% (hφ (Xᘁ : C)), h,
      whisker_exchange_assoc,
      ← TensorCat.whiskerLeft_leftDualOfRightDualIso_hom_comp_evaluation]
    simp
  refine ⟨ht, hΛ, hV, fun X => twistedCircle X V b,
    (((ρ_ F).hom ≫ φ.hom ≫ ε) ▷ V) ≫ (λ_ V).hom, hG, fun X => ?_, ?_⟩
  · rw [hT X, ← key (X 0)]
    show ((TensorCat.toRightCoendLeg i (X 0) ⊗ₘ (λ_ V).inv) ≫ (α_ F (𝟙_ C) V).inv) ≫
      (((ρ_ F).hom ≫ φ.hom ≫ ε) ▷ V) ≫ (λ_ V).hom = _
    simp [MonoidalCategory.tensorHom_def]
  · show t ⟨V, hV⟩ ((λ_ V).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ 𝟙 (𝟙_ C))) ▷ V) ≫
      (((ρ_ F).hom ≫ φ.hom ≫ ε) ▷ V) ≫ (λ_ V).hom) = cond b dp dm * t ⟨V, hV⟩ (𝟙 V)
    rw [← smul_eq_mul, ← map_smul]
    refine congrArg _ ?_
    rw [← comp_whiskerRight_assoc]
    simp [MonoidalCategory.tensorHom_def, unitors_inv_equal, hc, MonoidalLinear.smul_whiskerRight]

/-- Real example with a component to open: the diagram of a strand of colour `V` and a circle with
framing `±1` has the value `Δ± t_V(id)`. -/
theorem exists_isCutValueAt_twistedCircle [MonoidalPreadditive C] [MonoidalLinear k C]
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hΛ : IsNonzeroIntegral hF Λ) {dp dm : k} (hs : IsStabilizationPair k θ i Λ dp dm) (b : Bool)
    {V Y : C} (hV : isProjective C V) (hY : Y ≠ V) :
    ∃ (G : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (κ : Fin 1 → Fin G.graph.ribbons),
      G.figure = (RibbonDiagramB.closure
        ((bottomArcs 1 (fun _ => Y) V).comp (twistedCircle (fun _ => Y) V b))).figure ∧
      IsCutValueAt k θ hF Λ t G κ V (cond b dp dm * t ⟨V, hV⟩ (𝟙 V)) := by
  obtain ⟨G, κ, h, hG⟩ := exists_isRecolouring_circle hY (some b)
  exact ⟨G, κ, h, isCutValueAt_twistedCircle k θ hF Λ t ht hΛ hs b hV hG⟩

end Cuts

section Vanishing

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [Simple (𝟙_ C)] [IsFiniteTensorCategory k C]

/-- The source's point: in a unimodular category whose unit is not projective a closed graph
with `F(T) = 0` has a value `F'(T) ≠ 0`, so the modified trace is not the trace of `C`. -/
theorem exists_isCutValueAt_ne_zero_of_eval_eq_zero
    {θ : 𝟭 C ≅ 𝟭 C} (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C))
    (hns : ¬ Projective (𝟙_ C)) {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    (hF : TensorCat.IsDualCoend (𝟭 C) F i) {Λ : 𝟙_ C ⟶ F} (hΛ : IsNonzeroIntegral hF Λ)
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (ht0 : t ≠ 0) :
    ∃ (V : C) (T : RibbonDiagramB C (.of (V, true)) (.of (V, true)))
      (G : Diagram (Boundary.empty : Boundary C) Boundary.empty) (x : k),
      RibbonDiagramB.eval θ T.closure = 0 ∧
        IsCutValueAt k θ hF Λ t G (fun j : Fin 0 => j.elim0) V x ∧ x ≠ 0 := by
  obtain ⟨P₀, p, hp, j, hj, hfac, -⟩ := hu
  have := hp.projective
  have := hp.epi
  have hjp : j ≫ p = 0 := by
    by_contra h
    have := isIso_of_hom_simple h
    exact hns (Retract.mk (i := inv (j ≫ p) ≫ j) (r := p) (by simp)).projective
  let Q : (isProjective C).FullSubcategory := ⟨P₀, hp.projective⟩
  have hne : t Q (p ≫ j) ≠ 0 := by
    intro h0
    refine ht0 (funext fun P => LinearMap.ext fun f => ?_)
    have : Epi ((p ▷ P.obj) ≫ (λ_ P.obj).hom) := by
      have := (IsFiniteTensorCategory.mono_epi_whiskerRight k p P.obj).2 inferInstance
      infer_instance
    have : Projective P.obj := P.property
    let s : P.obj ⟶ P₀ ⊗ P.obj := Projective.factorThru (𝟙 P.obj) ((p ▷ P.obj) ≫ (λ_ P.obj).hom)
    have hs : s ≫ (p ▷ P.obj) ≫ (λ_ P.obj).hom = 𝟙 P.obj := Projective.factorThru_comp _ _
    let R : (isProjective C).FullSubcategory :=
      ⟨P₀ ⊗ P.obj, (ht.2.1.2 P₀ P.obj hp.projective).1⟩
    obtain ⟨c, hc⟩ : ∃ c : k,
        ModifiedTrace.rightPartialTrace θ P.obj ((λ_ P.obj).hom ≫ f ≫ s) = c • j := by
      generalize ModifiedTrace.rightPartialTrace θ P.obj ((λ_ P.obj).hom ≫ f ≫ s) = g
      by_cases hg : g = 0
      · exact ⟨0, by rw [hg, zero_smul]⟩
      obtain ⟨e, he⟩ := hfac (𝟙_ C) g inferInstance (mono_of_nonzero_from_simple hg)
      have : Module.Finite k (𝟙_ C ⟶ 𝟙_ C) :=
        IsFiniteAbelian.finiteDimensional_hom (k := k) (𝟙_ C) (𝟙_ C)
      obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k e
      exact ⟨c, by rw [← he, ← hc, Linear.smul_comp, Category.id_comp]⟩
    calc t P f = t P ((f ≫ s) ≫ (p ▷ P.obj) ≫ (λ_ P.obj).hom) := by
          rw [Category.assoc, hs, Category.comp_id]
      _ = t R (((p ▷ P.obj) ≫ (λ_ P.obj).hom) ≫ f ≫ s) := ht.2.2.1 P R (f ≫ s) _
      _ = t Q (ModifiedTrace.rightPartialTrace θ P.obj
            ((p ▷ P.obj) ≫ (λ_ P.obj).hom ≫ f ≫ s)) := by
          rw [Category.assoc]
          exact ht.2.2.2 Q P.obj R.property _
      _ = t Q (p ≫ (c • j)) := by
          rw [ModifiedTrace.rightPartialTrace_whiskerRight_comp, hc]
      _ = 0 := by
          rw [Linear.comp_smul, map_smul, h0, smul_zero]
  let T : RibbonDiagramB C (.of (P₀, true)) (.of (P₀, true)) :=
    (RibbonDiagramB.coupon (.of (P₀, true)) .unit p).comp
      (RibbonDiagramB.coupon .unit (.of (P₀, true)) j)
  obtain ⟨G, -, h⟩ := exists_isCutValueAt k θ hF Λ t ht hΛ (V := P₀) hp.projective (T := T)
    ((RibbonDiagramB.isDrawn_coupon (.of (P₀, true)) .unit p).comp
      (RibbonDiagramB.isDrawn_coupon .unit (.of (P₀, true)) j))
  refine ⟨P₀, T, G, _, ?_, h, hne⟩
  rw [RibbonDiagramB.eval_closure_eq_ribbonTrace]
  change TensorCat.ribbonTrace θ (p ≫ j) = 0
  rw [TensorCat.ribbonTrace_comm, hjp]
  simp [TensorCat.ribbonTrace_eq_braiding_comp_evaluation]

end Vanishing

section Line

open RationalLine CategoryTheory.SphericalStructureSanity

/-- The identity of the unit is a nonzero integral. -/
theorem isNonzeroIntegral_line_id :
    IsNonzeroIntegral RationalLine.isDualCoend (𝟙 (𝟙_ Line)) :=
  ⟨fun h => by simpa using congrArg v h, RationalLine.exists_integral _⟩

/-- The scalar `2` times the identity is a nonzero integral. -/
theorem isNonzeroIntegral_line_two :
    IsNonzeroIntegral RationalLine.isDualCoend ((2 : ℚ) • 𝟙 (𝟙_ Line)) :=
  ⟨fun h => by simpa using congrArg v h, RationalLine.exists_integral _⟩

/-- The legs of the bottom row have the scalar `1`. -/
theorem v_bottomLegs : ∀ (n : ℕ) (X : Fin n → Line) (V : Line),
    v (bottomLegs RationalLine.legs n X V) = 1
  | 0, _, V => v_leftUnitor_inv V
  | n + 1, X, V => by
    show v ((TensorCat.toRightCoendLeg RationalLine.legs (X 0) ⊗ₘ
      bottomLegs RationalLine.legs n _ V) ≫ _) = 1
    erw [v_comp, v_tensorHom, v_bottomLegs n]
    simp [TensorCat.toRightCoendLeg, RationalLine.legs]

/-- Value: a cut of a graph without coupons whose link has `n` components gives `c ^ n` at the
integral of scalar `c` and nothing else. -/
theorem eq_pow_of_isCutValueAt_line {Λ : 𝟙_ Line ⟶ 𝟙_ Line}
    {G : Diagram (Boundary.empty : Boundary Line) Boundary.empty}
    (hG : G.figure.2 = ∅) {n : ℕ} {κ : Fin n → Fin G.graph.ribbons} {V : Line} {x : ℚ}
    (h : IsCutValueAt ℚ (Iso.refl (𝟭 Line)) RationalLine.isDualCoend Λ scalarForm G κ V x) :
    x = v Λ ^ n := by
  obtain ⟨-, -, hV, T, f, hG', hf, rfl⟩ := h
  let X : Fin n → Line := fun _ => 𝟙_ Line
  obtain ⟨G', ⟨hG₂, -⟩, D, hD, hdef⟩ := hG' X
  have hc : (RibbonDiagramB.closure ((bottomArcs n X V).comp (T X))).figure.couponColours = ∅ := by
    rw [← hD, Figure.couponColours, hdef.couponColours_eq, hG₂, hG, image_empty]
  simp only [RibbonDiagramB.closure, RibbonDiagramB.figure, Figure.couponColours_sup,
    Figure.couponColours_map, union_empty_iff] at hc
  have hT : (T X).figure.couponColours = ∅ := by simp only [hc]
  have he := congrArg v (hf X)
  erw [v_comp, v_bottomLegs, one_mul, RationalLine.v_eval (T X) hT] at he
  rw [scalarForm_apply]
  simp [he, v_powPoint]

/-- Value: a strand of lines has the value `1`. -/
theorem exists_isCutValueAt_strand_line :
    ∃ G : Diagram (Boundary.empty : Boundary Line) Boundary.empty, G.figure.2 = ∅ ∧
      ∀ x : ℚ, IsCutValueAt ℚ (Iso.refl (𝟭 Line)) RationalLine.isDualCoend (𝟙 _) scalarForm G
        (fun i : Fin 0 => i.elim0) (𝟙_ Line) x ↔ x = 1 := by
  obtain ⟨G, hG, h⟩ := exists_isCutValueAt ℚ (Iso.refl (𝟭 Line)) RationalLine.isDualCoend (𝟙 _)
    scalarForm RationalLine.isRightTrace isNonzeroIntegral_line_id
    (RationalLine.projective (𝟙_ Line)) (RibbonDiagramB.isDrawn_id _)
  have h2 : G.figure.2 = ∅ := by
    rw [hG, RibbonDiagramB.figure_closure]
    simp [RibbonDiagramB.figure, Figure.map, Boundary.tubeFigure_snd, Boundary.cylinder,
      Boundary.braidFigure, arcFigure]
  refine ⟨G, h2, fun x => ⟨fun hx => by simpa using eq_pow_of_isCutValueAt_line h2 hx, ?_⟩⟩
  rintro rfl
  exact h

/-- Value: the closure of a coupon of scalar `2` has the value `2`. -/
theorem exists_isCutValueAt_coupon_line :
    ∃ G : Diagram (Boundary.empty : Boundary Line) Boundary.empty,
      IsCutValueAt ℚ (Iso.refl (𝟭 Line)) RationalLine.isDualCoend (𝟙 _) scalarForm G
        (fun i : Fin 0 => i.elim0) (𝟙_ Line) 2 := by
  obtain ⟨G, -, h⟩ := exists_isCutValueAt ℚ (Iso.refl (𝟭 Line)) RationalLine.isDualCoend (𝟙 _)
    scalarForm RationalLine.isRightTrace isNonzeroIntegral_line_id
    (RationalLine.projective (𝟙_ Line))
    (RibbonDiagramB.isDrawn_coupon (.of (𝟙_ Line, true)) (.of (𝟙_ Line, true))
      ((2 : ℚ) • 𝟙 (𝟙_ Line)))
  refine ⟨G, ?_⟩
  convert h
  rw [scalarForm_apply]
  show (2 : ℚ) = v ((2 : ℚ) • 𝟙 (𝟙_ Line))
  simp

/-- Failing example: the empty diagram has no value, whatever the link. -/
theorem not_isCutValueAt_void_line (n : ℕ)
    (κ : Fin n → Fin (Diagram.void (C := Line) (A := Boundary.empty) (B := Boundary.empty)
      rfl rfl).graph.ribbons) (V : Line) (x : ℚ) :
    ¬ IsCutValueAt ℚ (Iso.refl (𝟭 Line)) RationalLine.isDualCoend (𝟙 _) scalarForm
      (Diagram.void rfl rfl) κ V x := by
  cases n with
  | succ m => exact (κ 0).elim0
  | zero =>
    refine not_isCutValueAt_of_notMem_colours _ _ _ _ _ ?_ κ x
    rintro ⟨z, ⟨ρ, -⟩, -⟩
    exact ρ.elim0

end Line

section Manifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  (k : Type w) [Field k] [Preadditive C] [Linear k C] [BraidedCategory C]
  (θ : 𝟭 C ≅ 𝟭 C) {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F)
  (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) (D δ : k)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u'} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type u'} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}

/-- Value in the 3-sphere: the cut without a surgery link, divided by `D`. -/
theorem isRenormalizedValueAt_sphereGraph (hN : IsRenormalizationPair k θ i Λ D δ)
    (G : Diagram (Boundary.empty : Boundary C) Boundary.empty) {V : C} {x : k}
    (h : IsCutValueAt k θ hF Λ t G (fun i : Fin 0 => i.elim0) V x) :
    IsRenormalizedValueAt k θ hF Λ t D δ (sphereGraph G) V (D⁻¹ * x) := by
  refine ⟨hN, 0, CGP.emptyLink, CGP.emptyTube, id, G, _, x,
    CGP.isSurgeryPresentation_sphereGraph G _, h, ?_⟩
  simp [Matrix.signature, Matrix.posInertia_of_isEmpty, Matrix.negInertia_of_isEmpty]

/-- Value: a knot of framing `f` contributes `D⁻² δ^(-sign f)`. -/
theorem isRenormalizedValueAt_knot (hN : IsRenormalizationPair k θ i Λ D δ)
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {κ : Fin 1 → Fin G.graph.ribbons} {f : ℤ} {T : InManifold C o} (hP : IsKnotSurgery G κ f T)
    {V : C} {x : k} (h : IsCutValueAt k θ hF Λ t G κ V x) :
    IsRenormalizedValueAt k θ hF Λ t D δ T V (D ^ (-2 : ℤ) * δ ^ (-f.sign) * x) := by
  obtain ⟨L, Tb, φ, hP, rfl⟩ := hP
  refine ⟨hN, 1, L, Tb, φ, G, κ, x, hP, h, ?_⟩
  rw [Matrix.signature_map_intCast_of_subsingleton _ 0]
  simp [Knot.Link.linkingMatrix]

/-- Value: two components with framings `a` and `b` and a linking number `l` with `a b < l²`
contribute `D⁻³` and no power of `δ`, whatever the signs of the framings: the linking matrix has one
positive and one negative eigenvalue. -/
theorem isRenormalizedValueAt_linked (hN : IsRenormalizationPair k θ i Λ D δ)
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {κ : Fin 2 → Fin G.graph.ribbons} {a b l : ℤ} (hl : a * b < l * l) {T : InManifold C o}
    (hP : IsLinkSurgery G κ !![a, l; l, b] T) {V : C} {x : k}
    (h : IsCutValueAt k θ hF Λ t G κ V x) :
    IsRenormalizedValueAt k θ hF Λ t D δ T V (D ^ (-3 : ℤ) * x) := by
  obtain ⟨L, Tb, φ, hP, hA⟩ := hP
  refine ⟨hN, 2, L, Tb, φ, G, κ, x, hP, h, ?_⟩
  have hH : (!![a, l; l, b].map (Int.cast : ℤ → ℝ)).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hd : (!![a, l; l, b].map (Int.cast : ℤ → ℝ)).det < 0 := by
    rw [Matrix.det_fin_two]
    simpa using (by exact_mod_cast hl : (a : ℝ) * b < l * l)
  obtain ⟨h1, h2⟩ := Matrix.posInertia_negInertia_of_card_two_of_det_neg hH (by simp) hd
  rw [hA, Matrix.signature, h1, h2]
  norm_num

/-- Value: two components of framing `2` linked once contribute `D⁻³ δ⁻²`: the linking matrix is
positive definite. -/
theorem isRenormalizedValueAt_definite (hN : IsRenormalizationPair k θ i Λ D δ)
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {κ : Fin 2 → Fin G.graph.ribbons} {T : InManifold C o}
    (hP : IsLinkSurgery G κ !![2, 1; 1, 2] T) {V : C} {x : k}
    (h : IsCutValueAt k θ hF Λ t G κ V x) :
    IsRenormalizedValueAt k θ hF Λ t D δ T V (D ^ (-3 : ℤ) * δ ^ (-2 : ℤ) * x) := by
  obtain ⟨L, Tb, φ, hP, hA⟩ := hP
  refine ⟨hN, 2, L, Tb, φ, G, κ, x, hP, h, ?_⟩
  have e : (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) =
      !![(2 : ℝ), 1; 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hA, e, Matrix.InertiaSanity.signature_two_one_one_two]
  norm_num

/-- Diffeomorphic pairs have the same values. -/
theorem isRenormalizedValueAt_iff_of_isPairDiffeomorphism {f : M ≃ₘ^∞⟮I, I'⟯ M'}
    {T : InManifold C o} {T' : InManifold C o'} (hf : IsPairDiffeomorphism f T T') (V : C)
    (z : k) :
    IsRenormalizedValueAt k θ hF Λ t D δ T V z ↔
      IsRenormalizedValueAt k θ hF Λ t D δ T' V z := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hN, n, L, Tb, φ, G, κ, x, hP, h⟩
    rw [eq_mapDiffeomorph_of_isPairDiffeomorphism hf]
    exact ⟨hN, n, L, Tb, _, G, κ, x, hP.comp_diffeomorph f hf.1, h⟩
  · rintro ⟨hN, n, L, Tb, φ, G, κ, x, hP, h⟩
    have hs := isPairDiffeomorphism_symm hf
    rw [eq_mapDiffeomorph_of_isPairDiffeomorphism hs]
    exact ⟨hN, n, L, Tb, _, G, κ, x, hP.comp_diffeomorph f.symm hs.1, h⟩

variable {k θ hF Λ t D δ} in
/-- The constants of a value are invertible, as the coefficients `Δ±` are: no value is made from
`0⁻¹`. -/
theorem ne_zero_of_isRenormalizedValueAt {T : InManifold C o} {V : C} {z : k}
    (h : IsRenormalizedValueAt k θ hF Λ t D δ T V z) : D ≠ 0 ∧ δ ≠ 0 := by
  obtain ⟨⟨dp, dm, ⟨_, _, -, -, -, -, hp, hm⟩, hD, rfl⟩, -⟩ := h
  have hD0 : D ≠ 0 := fun e => mul_ne_zero hp hm (by rw [← hD, e]; ring)
  exact ⟨hD0, div_ne_zero hD0 hm⟩

/-- A pair with a value has a compact manifold. -/
theorem compactSpace_of_isRenormalizedValueAt {M : Type u'} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {T : InManifold C o} {V : C} {z : k}
    (h : IsRenormalizedValueAt k θ hF Λ t D δ T V z) : CompactSpace M := by
  obtain ⟨-, n, L, Tb, φ, G, κ, x, hP, -⟩ := h
  obtain ⟨hN, -, h, r', s, he, hes, heo, hhs, hho, hcov, hdet, hglue, -⟩ := hP.1
  exact Manifold3.SurgeryData.compactSpace he.isEmbedding hhs
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue

/-- The source's stabilization: a split unknot of framing `±1` leaves the value of the strand in
the 3-sphere, `D⁻¹ t_V(id)`, unchanged, as `δ^(-σ) Δ± = D`. -/
theorem isRenormalizedValueAt_stabilization [MonoidalPreadditive C] [MonoidalLinear k C]
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (hΛ : IsNonzeroIntegral hF Λ)
    (hN : IsRenormalizationPair k θ i Λ D δ)
    {V : C} (hV : isProjective C V) {T : InManifold C o} (b : Bool)
    (hT : IsCircleSurgery (some b) V T) :
    IsRenormalizedValueAt k θ hF Λ t D δ T V (D⁻¹ * t ⟨V, hV⟩ (𝟙 V)) := by
  obtain ⟨G, κ, hP, hG⟩ := hT
  obtain ⟨dp, dm, hpm, hD, hδ⟩ := hN
  have hδD : δ * D = dp := by
    obtain ⟨_, _, -, -, -, -, -, hm⟩ := hpm
    rw [hδ]; field_simp; linear_combination hD
  have hz : dp ≠ 0 ∧ dm ≠ 0 := by
    obtain ⟨_, _, -, -, -, -, hp⟩ := hpm
    exact hp
  have hD0 : D ≠ 0 := fun e => mul_ne_zero hz.1 hz.2 (by rw [← hD, e]; ring)
  convert isRenormalizedValueAt_knot k θ hF Λ t D δ ⟨dp, dm, hpm, hD, hδ⟩ hP
    (isCutValueAt_twistedCircle k θ hF Λ t ht hΛ hpm b hV hG) using 1
  rw [← mul_assoc]
  congr 1
  cases b
  · simp only [Option.elim_some, cond_false, Int.sign_neg, Int.sign_one, neg_neg, zpow_one,
      zpow_neg, hδ]
    field_simp [hz.2, hD0]
  · have hδ0 : δ ≠ 0 := fun e => hz.1 (by rw [← hδD, e, zero_mul])
    simp only [Option.elim_some, cond_true, Int.sign_one, zpow_neg, zpow_one, ← hδD]
    field_simp

/-- A split unknot of framing `0`, whose surgery gives the product of the 2-sphere and the
circle, multiplies the value of the 3-sphere by `ε Λ / D`. -/
theorem isRenormalizedValueAt_unknot_zero [MonoidalPreadditive C] [MonoidalLinear k C]
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (hΛ : IsNonzeroIntegral hF Λ)
    (hN : IsRenormalizationPair k θ i Λ D δ)
    {ε : F ⟶ 𝟙_ C} (hε : TensorCat.IsCoendCounit (𝟭 C) F i ε) {c : k} (hc : Λ ≫ ε = c • 𝟙 (𝟙_ C))
    {V : C} (hV : isProjective C V) {T : InManifold C o} (hT : IsCircleSurgery none V T) :
    IsRenormalizedValueAt k θ hF Λ t D δ T V (D ^ (-2 : ℤ) * (c * t ⟨V, hV⟩ (𝟙 V))) := by
  obtain ⟨G, κ, hP, hG⟩ := hT
  simpa using isRenormalizedValueAt_knot k θ hF Λ t D δ hN hP
    (isCutValueAt_splitCircle k θ hF Λ t ht hΛ hε hc hV hG)

/-- A closed graph of scalar `c` beside a cut in the 3-sphere, its connected sum with a sphere
that holds it, multiplies the value `D⁻¹ t_V(T)` by `c = D (D⁻¹ c)`: the formula
`L'(M # M') = D L(M) L'(M')` for spheres. -/
theorem exists_isRenormalizedValueAt_union [MonoidalPreadditive C] [MonoidalLinear k C]
    (hN : IsRenormalizationPair k θ i Λ D δ) (hD : D ≠ 0)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (hΛ : IsNonzeroIntegral hF Λ)
    {V : C} (hV : isProjective C V)
    {L : RibbonDiagramB C .unit .unit} (hL : L.IsDrawn) {c : k}
    (hc : RibbonDiagramB.eval θ L = c • 𝟙 (𝟙_ C))
    {T : RibbonDiagramB C (.of (V, true)) (.of (V, true))} (hT : T.IsDrawn) :
    ∃ G : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      G.figure = (beside L T).figure ∧
      IsRenormalizedValueAt k θ hF Λ t D δ (sphereGraph G) V
        (D * (D⁻¹ * c) * (D⁻¹ * t ⟨V, hV⟩ (RibbonDiagramB.eval θ T))) := by
  obtain ⟨G, hG, h⟩ := exists_isCutValueAt_union k θ hF Λ t ht hΛ hV hL hc hT
  refine ⟨G, hG, ?_⟩
  convert isRenormalizedValueAt_sphereGraph k θ hF Λ t D δ hN G h using 1
  field_simp

end Manifolds

section LineManifold

open RationalLine CategoryTheory.SphericalStructureSanity

/-- The constants `D = 2`, `δ = 1` belong to the integral of scalar `2`. -/
theorem isRenormalizationPair_line :
    IsRenormalizationPair ℚ (Iso.refl (𝟭 Line)) RationalLine.legs ((2 : ℚ) • 𝟙 (𝟙_ Line)) 2 1 :=
  ⟨2, 2, ⟨_, Iso.refl _, RationalLine.isCoendCounit, fun X => hom_ext (by simp),
    hom_ext (by simp), hom_ext (by simp), two_ne_zero, two_ne_zero⟩, by norm_num, by norm_num⟩

/-- Failing example: Euclidean space has no value. -/
theorem not_isRenormalizedValueAt_euclideanSpace
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (T : InManifold Line o)
    (V : Line) (z : ℚ) :
    ¬ IsRenormalizedValueAt ℚ (Iso.refl (𝟭 Line)) RationalLine.isDualCoend
      ((2 : ℚ) • 𝟙 (𝟙_ Line)) scalarForm 2 1 T V
      z := by
  intro h
  have := compactSpace_of_isRenormalizedValueAt ℚ _ _ _ _ _ _ h
  exact noncompact_univ (EuclideanSpace ℝ (Fin 3)) isCompact_univ

/-- Value: a strand of lines in the 3-sphere gives `1 / 2` at the integral of scalar `2`, so
`D = 2` and `δ = 1`, and not `1`. -/
theorem exists_isRenormalizedValueAt_line :
    ∃ G : Diagram (Boundary.empty : Boundary Line) Boundary.empty, G.figure.2 = ∅ ∧
      IsRenormalizedValueAt ℚ (Iso.refl (𝟭 Line)) RationalLine.isDualCoend
        ((2 : ℚ) • 𝟙 (𝟙_ Line)) scalarForm 2 1 (sphereGraph G) (𝟙_ Line) (1 / 2) := by
  obtain ⟨G, hG, h⟩ := exists_isCutValueAt_strand_line
  refine ⟨G, hG, ?_⟩
  have h' := isRenormalizedValueAt_sphereGraph ℚ (Iso.refl (𝟭 Line)) RationalLine.isDualCoend
    ((2 : ℚ) • 𝟙 (𝟙_ Line)) scalarForm 2 1 isRenormalizationPair_line G
    (isCutValueAt_smul ℚ _ RationalLine.isDualCoend _ _ ((h 1).2 rfl) two_ne_zero)
  simpa using h'

/-- Failing example: a graph without coupons in the 3-sphere never has the value `1` at `D = 2`. -/
theorem not_isRenormalizedValueAt_one_line
    (G : Diagram (Boundary.empty : Boundary Line) Boundary.empty) (hG : G.figure.2 = ∅) :
    ¬ IsRenormalizedValueAt ℚ (Iso.refl (𝟭 Line)) RationalLine.isDualCoend
        ((2 : ℚ) • 𝟙 (𝟙_ Line)) scalarForm 2 1 (sphereGraph G) (𝟙_ Line) 1 := by
  rintro ⟨-, n, L, Tb, φ, G', κ, x, ⟨-, -, -, hfig⟩, hx, e⟩
  have hG' : G'.figure.2 = ∅ := by
    refine eq_empty_of_forall_notMem fun w hw => ?_
    have h1 : (φ ∘ CGP.sphereChart ∘ w.1, w.2) ∈ (sphereGraph G).figure.2 := by
      rw [hfig]
      exact ⟨w, hw, rfl, IsSameCoupon.refl _⟩
    obtain ⟨w₀, hw₀, -⟩ := h1
    change w₀ ∈ G.figure.2 at hw₀
    rw [hG] at hw₀
    exact hw₀
  have hx' : x = 2 ^ n := by simpa using eq_pow_of_isCutValueAt_line hG' hx
  rw [hx', one_zpow, mul_one, zpow_sub₀ (two_ne_zero' ℚ)] at e
  simp [zpow_natCast] at e

/-- The source's setting gives its invariant back: for the integral of scalar `2`, so
`Δ₊ = Δ₋ = 2`, `D = 2` and `δ = D / Δ₋`, a graph of lines without coupons in any manifold has no
other value than `1 / 2`, whatever the surgery presentation and the cut. -/
theorem eq_half_of_isRenormalizedValueAt_line {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {T : InManifold Line o} (hT : T.figure.2 = ∅) {V : Line}
    {z : ℚ} (h : IsRenormalizedValueAt ℚ (Iso.refl (𝟭 Line)) RationalLine.isDualCoend
      ((2 : ℚ) • 𝟙 (𝟙_ Line)) scalarForm 2 ((2 : ℚ) / 2) T V z) : z = 1 / 2 := by
  obtain ⟨-, n, L, Tb, φ, G', κ, x, ⟨-, -, -, hfig⟩, hx, rfl⟩ := h
  have hG' : G'.figure.2 = ∅ := by
    refine eq_empty_of_forall_notMem fun w hw => ?_
    have h1 : (φ ∘ CGP.sphereChart ∘ w.1, w.2) ∈ T.figure.2 := by
      rw [hfig]
      exact ⟨w, hw, rfl, IsSameCoupon.refl _⟩
    rw [hT] at h1
    exact h1
  have hx' : x = 2 ^ n := by simpa using eq_pow_of_isCutValueAt_line hG' hx
  rw [hx', div_self (two_ne_zero' ℚ), one_zpow, mul_one, zpow_sub₀ (two_ne_zero' ℚ)]
  simp [zpow_natCast]

end LineManifold

section Constants

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  (k : Type w) [Field k] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {Λ : 𝟙_ C ⟶ F}

/-- The stabilization coefficients are unique. -/
theorem isStabilizationPair_unique (h1 : 𝟙 (𝟙_ C) ≠ 0) {dp dm dp' dm' : k}
    (h : IsStabilizationPair k θ i Λ dp dm) (h' : IsStabilizationPair k θ i Λ dp' dm') :
    dp = dp' ∧ dm = dm' := by
  obtain ⟨ε, θF, ⟨hF, hε⟩, hθ, hp, hm, -, -⟩ := h
  obtain ⟨ε', θF', ⟨-, hε'⟩, hθ', hp', hm', -, -⟩ := h'
  have hom_ext : ∀ {Z : C} (a b : F ⟶ Z), (∀ X, i X ≫ a = i X ≫ b) → a = b := fun a b hab => by
    obtain ⟨c, -, huniq⟩ := hF.2 (fun X => CategoryStruct.comp (i X) b) fun _ _ f => by
      simpa using congrArg (fun q => CategoryStruct.comp q b) (hF.1 f)
    exact (huniq a fun X => by simpa using hab X).trans (huniq b fun X => by simp).symm
  obtain rfl : ε = ε' := hom_ext _ _ fun X => (hε X).trans (hε' X).symm
  obtain rfl : θF = θF' := Iso.ext (hom_ext _ _ fun X => (hθ X).trans (hθ' X).symm)
  exact ⟨smul_left_injective k h1 (hp.symm.trans hp'), smul_left_injective k h1 (hm.symm.trans hm')⟩

/-- Failing example: the zero morphism has no stabilization coefficients. -/
theorem not_isStabilizationPair_zero (h1 : 𝟙 (𝟙_ C) ≠ 0) (dp dm : k) :
    ¬ IsStabilizationPair k θ i (0 : 𝟙_ C ⟶ F) dp dm := by
  rintro ⟨ε, θF, -, -, hp, -, h0, -⟩
  rw [Limits.zero_comp] at hp
  exact (smul_ne_zero h0 h1) hp.symm

/-- The other formula of the constant: `δ D = Δ₊`. -/
theorem delta_mul_of_isRenormalizationPair (h1 : 𝟙 (𝟙_ C) ≠ 0) {D δ dp dm : k}
    (h : IsRenormalizationPair k θ i Λ D δ) (hs : IsStabilizationPair k θ i Λ dp dm) :
    δ * D = dp := by
  obtain ⟨p, m, hpm, hD, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := isStabilizationPair_unique k h1 hpm hs
  obtain ⟨_, _, -, -, -, -, -, hm⟩ := hs
  field_simp
  linear_combination hD

end Constants

section LineConstants

open RationalLine CategoryTheory.SphericalStructureSanity

/-- Value: at the identity twist both coefficients are the scalar of the integral, nonzero. -/
theorem isStabilizationPair_line_iff (Λ : 𝟙_ Line ⟶ 𝟙_ Line) (dp dm : ℚ) :
    IsStabilizationPair ℚ (Iso.refl (𝟭 Line)) RationalLine.legs Λ dp dm ↔
      dp = v Λ ∧ dm = v Λ ∧ v Λ ≠ 0 := by
  constructor
  · rintro ⟨ε, θF, hε, hθ, hp, hm, h0, -⟩
    have a : v ε = 1 := by simpa [RationalLine.legs] using congrArg v (hε.2 (𝟙_ Line))
    have b : v θF.hom = 1 := by simpa [RationalLine.legs] using congrArg v (hθ (𝟙_ Line))
    have c : v θF.inv = 1 := by
      have e := congrArg v θF.hom_inv_id
      rwa [v_comp, v_id, b, one_mul] at e
    have p : v Λ = dp := by simpa [a, b] using congrArg v hp
    exact ⟨p.symm, (by simpa [a, c] using congrArg v hm : v Λ = dm).symm, p ▸ h0⟩
  · rintro ⟨rfl, rfl, h⟩
    exact ⟨_, Iso.refl _, isCoendCounit, fun X => hom_ext (by simp), hom_ext (by simp),
      hom_ext (by simp), h, h⟩

/-- Failing example: the zero morphism of lines has no stabilization coefficients. -/
theorem not_isStabilizationPair_zero_line (dp dm : ℚ) :
    ¬ IsStabilizationPair ℚ (Iso.refl (𝟭 Line)) RationalLine.legs 0 dp dm :=
  fun h => not_isStabilizationPair_zero ℚ (fun e => by simpa using congrArg v e) dp dm h

/-- Value: at the automorphism of scalar `2` the coefficients are `2` and `1 / 2`, so the sign of
the exponent of `θ_F` counts. -/
theorem isStabilizationPair_twoTwist_iff (dp dm : ℚ) :
    IsStabilizationPair ℚ twoTwist RationalLine.legs (𝟙 _) dp dm ↔ dp = 2 ∧ dm = 1 / 2 := by
  constructor
  · rintro ⟨ε, θF, hε, hθ, hp, hm, -, -⟩
    have a : v ε = 1 := by simpa [RationalLine.legs] using congrArg v (hε.2 (𝟙_ Line))
    have b : v θF.hom = 2 := by simpa [RationalLine.legs, twoTwist] using congrArg v (hθ (𝟙_ Line))
    have c : v θF.inv = 1 / 2 := by
      have e := congrArg v θF.hom_inv_id
      rw [v_comp, v_id, b] at e
      linarith
    exact ⟨(by simpa [a, b] using congrArg v hp : (2 : ℚ) = dp).symm,
      (by simpa [a, c] using congrArg v hm : (2 : ℚ)⁻¹ = dm).symm.trans (by norm_num)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, twoTwist.app _, isCoendCounit,
      fun X => hom_ext (by simp [twoTwist, RationalLine.legs]),
      hom_ext (by simp [twoTwist]), hom_ext (by simp [twoTwist]), two_ne_zero, by norm_num⟩

/-- Value: at the automorphism of scalar `2` the constants are `±1` and `±2`. -/
theorem isRenormalizationPair_twoTwist_iff (D δ : ℚ) :
    IsRenormalizationPair ℚ twoTwist RationalLine.legs (𝟙 _) D δ ↔
      D ^ 2 = 1 ∧ δ = 2 * D := by
  constructor
  · rintro ⟨p, m, h, hD, rfl⟩
    obtain ⟨rfl, rfl⟩ := (isStabilizationPair_twoTwist_iff p m).1 h
    exact ⟨by rw [hD]; norm_num, by ring⟩
  · rintro ⟨h, rfl⟩
    exact ⟨2, 1 / 2, (isStabilizationPair_twoTwist_iff _ _).2 ⟨rfl, rfl⟩,
      by rw [h]; norm_num, by ring⟩

/-- Failing example: `D = 3` is no constant of the integral of scalar `2`, so gives no value. -/
theorem not_isRenormalizedValueAt_wrong_root_line {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (T : InManifold Line o) (V : Line) (z δ : ℚ) :
    ¬ IsRenormalizedValueAt ℚ (Iso.refl (𝟭 Line)) RationalLine.isDualCoend
      ((2 : ℚ) • 𝟙 (𝟙_ Line)) scalarForm 3 δ T V z := by
  rintro ⟨⟨p, m, h, hD, -⟩, -⟩
  obtain ⟨hp, hm, -⟩ := (isStabilizationPair_line_iff _ p m).1 h
  simp [hp, hm] at hD
  norm_num at hD

/-- Failing example: the scalar `2` is no ribbon twist, so no cut has a value at it. -/
theorem not_isCutValueAt_twoTwist_line {n : ℕ}
    (G : Diagram (Boundary.empty : Boundary Line) Boundary.empty)
    (κ : Fin n → Fin G.graph.ribbons) (V : Line) (x : ℚ) :
    ¬ IsCutValueAt ℚ twoTwist RationalLine.isDualCoend (𝟙 _) scalarForm G κ V x :=
  fun h => not_isRibbon_twoTwist h.1.1

/-- Failing example: the zero morphism is no integral to insert. -/
theorem not_isCutValueAt_zero_line {n : ℕ}
    (G : Diagram (Boundary.empty : Boundary Line) Boundary.empty)
    (κ : Fin n → Fin G.graph.ribbons) (V : Line) (x : ℚ) :
    ¬ IsCutValueAt ℚ (Iso.refl (𝟭 Line)) RationalLine.isDualCoend 0 scalarForm G κ V x :=
  fun h => h.2.1.1 rfl

/-- In the source's setting on lines the value of a graph without coupons depends neither on the
cut nor on the edge that is cut. -/
theorem isCutValueAt_line_unique {Λ : 𝟙_ Line ⟶ 𝟙_ Line}
    {G : Diagram (Boundary.empty : Boundary Line) Boundary.empty} (hG : G.figure.2 = ∅) {n : ℕ}
    {κ κ' : Fin n → Fin G.graph.ribbons} {V V' : Line} {x x' : ℚ}
    (h : IsCutValueAt ℚ (Iso.refl (𝟭 Line)) RationalLine.isDualCoend Λ scalarForm G κ V x)
    (h' : IsCutValueAt ℚ (Iso.refl (𝟭 Line)) RationalLine.isDualCoend Λ scalarForm G κ' V' x') :
    x = x' :=
  (eq_pow_of_isCutValueAt_line hG h).trans (eq_pow_of_isCutValueAt_line hG h').symm

end LineConstants

section Graded

open TensorCat TensorCat.VecG groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  (ζ : mulAbelianCocycles₃ G kˣ)

/-- The ribbon trace of graded vector spaces, as linear forms on the projectives. -/
def gradedTrace (P : (isProjective (VecG k (toCocycle ζ))).FullSubcategory) :
    (P.obj ⟶ P.obj) →ₗ[k] k where
  toFun f := mat (ribbonTrace (twist ζ) f) PUnit.unit PUnit.unit
  map_add' f g := by rw [ribbonTrace_add]; rfl
  map_smul' a f := by rw [ribbonTrace_smul]; rfl

omit [Fintype G] [DecidableEq G] in
/-- Real example: the ribbon trace is a modified trace. -/
theorem isRightTrace_gradedTrace :
    ModifiedTrace.IsRightTrace (twist ζ) (isProjective (VecG k (toCocycle ζ))) (gradedTrace ζ) :=
  ⟨isRibbon_twist ζ, ModifiedTrace.isIdeal_isProjective,
    fun _ _ f g => congrArg (fun u => mat u PUnit.unit PUnit.unit) (ribbonTrace_comm _ f g),
    fun _ _ _ f => congrArg (fun u => mat u PUnit.unit PUnit.unit)
      (ribbonTrace_eq_ribbonTrace_rightPartialTrace (isRibbon_twist ζ).1 f)⟩

omit [DecidableEq G] in
/-- Every object of graded vector spaces is projective. -/
theorem isProjective_graded (V : VecG k (toCocycle ζ)) :
    isProjective (VecG k (toCocycle ζ)) V :=
  projective_of_isSemisimple_of_isLocallyFinite k V

omit [DecidableEq G] in
/-- The dimension of the unit is `1`. -/
theorem gradedTrace_id_unit :
    gradedTrace ζ ⟨𝟙_ _, isProjective_graded ζ _⟩ (𝟙 _) = 1 := by
  show mat (ribbonTrace (twist ζ) (𝟙 (𝟙_ (VecG k (toCocycle ζ))))) PUnit.unit PUnit.unit = 1
  rw [QuiverSeries.ribbonTrace_unit (isRibbon_twist ζ)]
  exact mat_id_apply_self _ _

variable (h1 : ∀ a b c, (toCocycle ζ).1 a b c = 1)

include h1

/-- Real example: in graded vector spaces `c ∑ e_g` with `c ≠ 0` is a nonzero integral. -/
theorem isNonzeroIntegral_graded {c : k} (hc : c ≠ 0) :
    IsNonzeroIntegral (isDualCoend_coendObj (k := k)) (coendUniform ζ c) :=
  ⟨fun h => hc (congrArg (fun f => mat f PUnit.unit (1 : G)) h), coendMul k ζ, coendCounit k ζ,
    isDualCoendMul_coendMul ζ h1 _,
    ⟨isDualCoend_coendObj, fun L => by simpa using coendι_comp_coendCounit ζ h1 L⟩,
    isTwoSidedIntegral_coendUniform ζ h1 c⟩

/-- The nonzero integrals of graded vector spaces are the `c ∑ e_g` with `c ≠ 0` and no others. -/
theorem isNonzeroIntegral_graded_iff (Λ : 𝟙_ (VecG k (toCocycle ζ)) ⟶ coendObj k (toCocycle ζ)) :
    IsNonzeroIntegral (isDualCoend_coendObj (k := k)) Λ ↔
      ∃ c : k, c ≠ 0 ∧ Λ = coendUniform ζ c := by
  constructor
  · rintro ⟨h0, m, ε, hm, hε, hl, -⟩
    obtain rfl : ε = coendCounit k ζ := isDualCoend_coendObj.hom_ext fun L =>
      (hε.2 L).trans (by simpa using (coendι_comp_coendCounit ζ h1 L).symm)
    have e := eq_map_coendMul (𝟭 _) h1 hm
    rw [e] at hl
    obtain ⟨c, rfl⟩ := exists_eq_map_coendUniform_of_left (𝟭 _) h1 (hl.trans (by simp))
    refine ⟨c, ?_, by simp⟩
    rintro rfl
    exact h0 (hom_ext fun u g => by simp [mat_coendUniform])
  · rintro ⟨c, hc, rfl⟩
    exact isNonzeroIntegral_graded ζ h1 hc

/-- Value at the automorphism with the scalar `s g` in degree `g`, a twist or not: at `c ∑ e_g` the
coefficients are `c` times the sums of the scalars and of their inverses. -/
theorem isStabilizationPair_degreeAut_iff (s : G → kˣ) (c dp dm : k) :
    IsStabilizationPair k (degreeAut _ s) coendι (coendUniform ζ c) dp dm ↔
      dp = c * ∑ g, (s g : k) ∧ dm = c * ∑ g, ((s g)⁻¹ : kˣ).val ∧ dp ≠ 0 ∧ dm ≠ 0 := by
  have hε : IsCoendCounit (𝟭 _) (coendObj k (toCocycle ζ)) coendι (coendCounit k ζ) :=
    ⟨isDualCoend_coendObj, fun L => by simpa using coendι_comp_coendCounit ζ h1 L⟩
  have val : ∀ a b : k, a • 𝟙 (𝟙_ (VecG k (toCocycle ζ))) = b • 𝟙 _ → a = b := fun a b h => by
    simpa [mat_smul_apply, mat_id_apply] using congrArg (fun f => mat f PUnit.unit PUnit.unit) h
  constructor
  · rintro ⟨ε, θF, hε', hθ, hp, hm, h0, h0'⟩
    obtain rfl : ε = coendCounit k ζ :=
      isDualCoend_coendObj.hom_ext fun L => (hε'.2 L).trans (hε.2 L).symm
    obtain rfl : θF = coendDegreeIso ζ s := Iso.ext (isDualCoend_coendObj.hom_ext fun L =>
      (hθ L).trans (coendι_comp_coendDegreeIso ζ s L).symm)
    exact ⟨(val _ _ ((coendUniform_comp_degree ζ s c).symm.trans hp)).symm,
      (val _ _ ((coendUniform_comp_degree_inv ζ s c).symm.trans hm)).symm, h0, h0'⟩
  · rintro ⟨rfl, rfl, h0, h0'⟩
    exact ⟨coendCounit k ζ, coendDegreeIso ζ s, hε, coendι_comp_coendDegreeIso ζ s,
      coendUniform_comp_degree ζ s c, coendUniform_comp_degree_inv ζ s c, h0, h0'⟩

/-- The automorphism acts on `X` and not on `ᘁX`: with the scalar `s g` in degree `g` it is `s g` on
the summand of degree `g`, not `s g⁻¹`. So at a morphism with the entries `Λ g` the coefficients are
the sums of the `Λ g * s g` and of the `Λ g * (s g)⁻¹`. -/
theorem isStabilizationPair_degreeAut_entries_iff (s : G → kˣ)
    (Λ : 𝟙_ (VecG k (toCocycle ζ)) ⟶ coendObj k (toCocycle ζ)) (dp dm : k) :
    IsStabilizationPair k (degreeAut _ s) coendι Λ dp dm ↔
      dp = ∑ g : G, mat Λ PUnit.unit g * (s g : k) ∧
        dm = ∑ g : G, mat Λ PUnit.unit g * ((s g)⁻¹ : kˣ).val ∧ dp ≠ 0 ∧ dm ≠ 0 := by
  have hε : IsCoendCounit (𝟭 _) (coendObj k (toCocycle ζ)) coendι (coendCounit k ζ) :=
    ⟨isDualCoend_coendObj, fun L => by simpa using coendι_comp_coendCounit ζ h1 L⟩
  have val : ∀ {f : 𝟙_ (VecG k (toCocycle ζ)) ⟶ 𝟙_ _} {a : k},
      f = a • 𝟙 (𝟙_ (VecG k (toCocycle ζ))) ↔ mat f PUnit.unit PUnit.unit = a := fun {f a} =>
    ⟨fun h => by simp [h, mat_smul_apply, mat_id_apply], fun h => hom_ext fun u v => by
      cases u
      cases v
      rw [mat_smul_apply, mat_id_apply, if_pos rfl, mul_one, h]⟩
  have hp : mat (Λ ≫ (coendDegreeIso ζ s).hom ≫ coendCounit k ζ) PUnit.unit PUnit.unit =
      ∑ g : G, mat Λ PUnit.unit g * (s g : k) := by
    rw [← Category.assoc, mat_comp_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [coendDegreeIso, monoIso_hom, mat_comp_mono, mat_coendSum]
    simp
  have hm : mat (Λ ≫ (coendDegreeIso ζ s).inv ≫ coendCounit k ζ) PUnit.unit PUnit.unit =
      ∑ g : G, mat Λ PUnit.unit g * ((s g)⁻¹ : kˣ).val := by
    rw [← Category.assoc, mat_comp_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [coendDegreeIso, monoIso_inv, mat_comp_mono, mat_coendSum]
    simp
  constructor
  · rintro ⟨ε, θF, hε', hθ, h2, h3, h0, h0'⟩
    obtain rfl : ε = coendCounit k ζ :=
      isDualCoend_coendObj.hom_ext fun L => (hε'.2 L).trans (hε.2 L).symm
    obtain rfl : θF = coendDegreeIso ζ s := Iso.ext (isDualCoend_coendObj.hom_ext fun L =>
      (hθ L).trans (coendι_comp_coendDegreeIso ζ s L).symm)
    exact ⟨(val.1 h2).symm.trans hp, (val.1 h3).symm.trans hm, h0, h0'⟩
  · rintro ⟨rfl, rfl, h0, h0'⟩
    exact ⟨coendCounit k ζ, coendDegreeIso ζ s, hε, coendι_comp_coendDegreeIso ζ s, val.2 hp,
      val.2 hm, h0, h0'⟩

/-- Value, the semisimple formula with one simple for each element of the group: at `c ∑ e_g`
the coefficients are `c` times the Gauss sums `∑ θ^{±1} dim²`. -/
theorem isStabilizationPair_graded_iff (c dp dm : k) :
    IsStabilizationPair k (twist ζ) coendι (coendUniform ζ c) dp dm ↔
      dp = c * gaussSum k (twist ζ) 1 ∧ dm = c * gaussSum k (twist ζ) (-1) ∧ dp ≠ 0 ∧ dm ≠ 0 := by
  have h := isStabilizationPair_degreeAut_iff ζ h1 (fun g => ζ.1.2 g g) c dp dm
  simp only [Units.val_inv_eq_inv_val] at h
  simp only [gaussSum_twist, Units.val_neg, Units.val_one, zpow_neg, zpow_one]
  exact h

/-- Modular graded vector spaces are twist non-degenerate: every nonzero `c ∑ e_g` has
stabilization coefficients. -/
theorem exists_isStabilizationPair_of_isModular [IsAlgClosed k] (h : IsModular k (twist ζ))
    {c : k} (hc : c ≠ 0) :
    ∃ dp dm, IsStabilizationPair k (twist ζ) coendι (coendUniform ζ c) dp dm ∧
      dp * dm = c ^ 2 * premodularDim k (twist ζ) := by
  have e := h.gaussSum_mul_gaussSum
  have hd := h.premodularDim_ne_zero k
  rw [← e] at hd
  refine ⟨_, _, (isStabilizationPair_graded_iff ζ h1 c _ _).2 ⟨rfl, rfl,
    mul_ne_zero hc (left_ne_zero_of_mul hd), mul_ne_zero hc (right_ne_zero_of_mul hd)⟩, ?_⟩
  rw [← e]
  ring

omit h1

/-- Failing example: super vector spaces are ribbon and their integrals are nonzero, but
`Δ± = c (1 - 1) = 0`, so they are twist degenerate. -/
theorem not_isStabilizationPair_super (k : Type) [Field k] (c dp dm : k) :
    ¬ IsStabilizationPair k (twist (sVecCocycle k)) coendι (coendUniform (sVecCocycle k) c)
      dp dm := fun h => by
  obtain ⟨rfl, -, h0, -⟩ :=
    (isStabilizationPair_graded_iff (sVecCocycle k) (fun _ _ _ => rfl) c dp dm).1 h
  exact h0 (by rw [gaussSum_twist_sVec, mul_zero])

/-- Failing example: on `ℤ/3`-graded vector spaces the automorphism with the scalars `1`, `1` and
`-1 / 2` has `Δ₊ = 3 / 2` but `Δ₋ = 0`, so no stabilization coefficients. -/
theorem not_isStabilizationPair_halfScalars (dp dm : ℚ) :
    ¬ IsStabilizationPair ℚ (degreeAut _ halfScalars) coendι
      (coendUniform (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 3)) ℚˣ) 1) dp dm := fun h => by
  obtain ⟨-, rfl, -, h0⟩ :=
    (isStabilizationPair_degreeAut_iff 1 (fun _ _ _ => rfl) halfScalars 1 dp dm).1 h
  exact h0 (by rw [sum_halfScalars_inv, mul_zero])

/-- Failing example: in super vector spaces no graph in any manifold has a value, whatever the
integral, the trace and the constants, since they are twist degenerate. -/
theorem not_isRenormalizedValueAt_super (k : Type) [Field k]
    (Λ : 𝟙_ (VecG k (toCocycle (sVecCocycle k))) ⟶ coendObj k (toCocycle (sVecCocycle k)))
    (t : ∀ P : (isProjective (VecG k (toCocycle (sVecCocycle k)))).FullSubcategory,
      (P.obj ⟶ P.obj) →ₗ[k] k) (D δ : k) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (T : InManifold (VecG k (toCocycle (sVecCocycle k))) o)
    (V : VecG k (toCocycle (sVecCocycle k))) (z : k) :
    ¬ IsRenormalizedValueAt k (twist (sVecCocycle k)) isDualCoend_coendObj Λ t D δ T V z := by
  rintro ⟨⟨dp, dm, h, -⟩, n, L, Tb, φ, G, κ, x, -, ⟨-, hΛ, -⟩, -⟩
  obtain ⟨c, -, rfl⟩ := (isNonzeroIntegral_graded_iff (sVecCocycle k) (fun _ _ _ => rfl) Λ).1 hΛ
  exact not_isStabilizationPair_super k c dp dm h

/-- The Gauss sum of `ℤ/3` is `1 + 2 ω`. -/
theorem gaussSum_three :
    gaussSum ℂ (twist cyclicThreeComplex) 1 = 1 + 2 * (cubeRootUnit : ℂ) ∧
      gaussSum ℂ (twist cyclicThreeComplex) (-1) = 1 + 2 * (cubeRootUnit : ℂ) ^ 2 := by
  have hu : (Finset.univ : Finset (Multiplicative (ZMod 3))) =
      {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2} := by decide
  have h4 : (cubeRootUnit : ℂ) ^ 4 = (cubeRootUnit : ℂ) := by
    rw [← Units.val_pow_eq_pow_val, pow_succ, cubeRootUnit_pow_three, one_mul]
  have hi : ((cubeRootUnit : ℂ))⁻¹ = (cubeRootUnit : ℂ) ^ 2 := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', ← Units.val_pow_eq_pow_val, cubeRootUnit_pow_three, Units.val_one]
  constructor <;>
    rw [gaussSum_twist, hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] <;>
    simp [cyclicThreeComplex_braid, ZMod.val_one, show (2 : ZMod 3).val = 2 from rfl, h4, hi] <;>
    ring

/-- Value with three simples and a ribbon twist: `ℤ/3` with `θ = ω^(x²)` has
`Δ± = c (1 + 2 ω^{±1}) = ± i`. -/
theorem isStabilizationPair_three_iff (dp dm : ℂ) :
    IsStabilizationPair ℂ (twist cyclicThreeComplex) coendι
        (coendUniform cyclicThreeComplex cyclicThreeScalar) dp dm ↔
      dp = Complex.I ∧ dm = -Complex.I := by
  rw [isStabilizationPair_graded_iff _ cyclicThreeComplex_assoc, gaussSum_three.1,
    gaussSum_three.2, cyclicThreeScalar_mul, cyclicThreeScalar_mul_sq]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨a, b⟩ => ⟨a, b, a ▸ Complex.I_ne_zero,
    b ▸ neg_ne_zero.2 Complex.I_ne_zero⟩⟩

/-- Value: for `ℤ/3` the constants are `D = ±1` and `δ = i D`, which differs from `δ⁻¹`. -/
theorem isRenormalizationPair_three_iff (D δ : ℂ) :
    IsRenormalizationPair ℂ (twist cyclicThreeComplex) coendι
        (coendUniform cyclicThreeComplex cyclicThreeScalar) D δ ↔
      D ^ 2 = 1 ∧ δ = Complex.I * D := by
  have e : D / -Complex.I = Complex.I * D := by
    rw [div_eq_iff (neg_ne_zero.2 Complex.I_ne_zero)]
    linear_combination D * Complex.I_mul_I
  constructor
  · rintro ⟨p, m, h, hD, rfl⟩
    obtain ⟨rfl, rfl⟩ := (isStabilizationPair_three_iff p m).1 h
    exact ⟨by rw [hD, mul_neg, Complex.I_mul_I, neg_neg], e⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, _, (isStabilizationPair_three_iff _ _).2 ⟨rfl, rfl⟩,
      by rw [h, mul_neg, Complex.I_mul_I, neg_neg], e.symm⟩

/-- Value: in `ℤ/3`-graded vector spaces a circle of degree one that the little arcs close has the
value `1`, where a curl would give a primitive third root of unity. -/
theorem eval_bottomArcs_cap_three : RibbonDiagramB.eval (twist cyclicThreeComplex)
    ((bottomArcs 1 (fun _ => single ℂ (toCocycle cyclicThreeComplex) (Multiplicative.ofAdd 1))
      (𝟙_ _)).comp (((RibbonDiagramB.cap
        (single ℂ (toCocycle cyclicThreeComplex) (Multiplicative.ofAdd 1))).tensor
      (RibbonDiagramB.id (.of (𝟙_ _, true)))).comp
        (RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of (𝟙_ _, true))).hom))) =
      𝟙 (𝟙_ _) := by
  refine (eval_bottomArcs_cap (isRibbon_twist _) (fun _ => single ℂ (toCocycle cyclicThreeComplex)
    (Multiplicative.ofAdd 1)) (𝟙_ _)).trans ?_
  rw [ribbonDim_twist, show Fintype.card (single ℂ (toCocycle cyclicThreeComplex)
    (Multiplicative.ofAdd 1)).ι = 1 from Fintype.card_unique, Nat.cast_one, one_smul,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- The constants `D = 1`, `δ = i` of `ℤ/3`. -/
theorem isRenormalizationPair_three :
    IsRenormalizationPair ℂ (twist cyclicThreeComplex) coendι
      (coendUniform cyclicThreeComplex cyclicThreeScalar) 1 Complex.I :=
  (isRenormalizationPair_three_iff _ _).2 ⟨one_pow 2, (mul_one _).symm⟩

/-- The line of degree `1` is not the unit. -/
theorem single_ne_unit_three : single ℂ (toCocycle cyclicThreeComplex) (.ofAdd 1) ≠ 𝟙_ _ := by
  intro e
  obtain ⟨i, hi⟩ : ∃ i, (𝟙_ (VecG ℂ (toCocycle cyclicThreeComplex))).deg i =
    Multiplicative.ofAdd (1 : ZMod 3) := e ▸ ⟨PUnit.unit, rfl⟩
  exact (by decide : (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 1) hi

/-- Failing example with two simples: the round unknot coloured by two lines. -/
theorem not_isPairDiffeomorphism_roundAnnulus_three :
    ¬ IsPairDiffeomorphism (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
      (sphereGraph (Diagram.roundAnnulus
        (single ℂ (toCocycle cyclicThreeComplex) (Multiplicative.ofAdd 1)) true))
      (sphereGraph (Diagram.roundAnnulus (𝟙_ (VecG ℂ (toCocycle cyclicThreeComplex))) true)) :=
  not_isPairDiffeomorphism_roundAnnulus_of_ne single_ne_unit_three

/-- Value with three simples and a component to open: the diagram of a strand and a circle with
framing `±1` has the value `± i`. -/
theorem exists_isCutValueAt_three (b : Bool) :
    ∃ (G : Diagram (Boundary.empty : Boundary (VecG ℂ (toCocycle cyclicThreeComplex)))
        Boundary.empty) (κ : Fin 1 → Fin G.graph.ribbons),
      IsCutValueAt ℂ (twist cyclicThreeComplex) (isDualCoend_coendObj (k := ℂ))
        (coendUniform cyclicThreeComplex cyclicThreeScalar) (gradedTrace cyclicThreeComplex)
        G κ (𝟙_ _) (cond b Complex.I (-Complex.I)) := by
  obtain ⟨G, κ, -, h⟩ := exists_isCutValueAt_twistedCircle ℂ (twist cyclicThreeComplex)
    (isDualCoend_coendObj (k := ℂ)) (coendUniform cyclicThreeComplex cyclicThreeScalar)
    (gradedTrace cyclicThreeComplex) (isRightTrace_gradedTrace _)
    (isNonzeroIntegral_graded _ cyclicThreeComplex_assoc fun e => by
      have := cyclicThreeScalar_mul; rw [e, zero_mul] at this; exact Complex.I_ne_zero this.symm)
    ((isStabilizationPair_three_iff _ _).2 ⟨rfl, rfl⟩) b (isProjective_graded _ (𝟙_ _))
    single_ne_unit_three
  rw [gradedTrace_id_unit, mul_one] at h
  exact ⟨G, κ, h⟩

/-- Value with three simples and `δ = i`: a strand in the 3-sphere has `D⁻¹ dim 𝟙 = 1`, as the
Reshetikhin–Turaev invariant. -/
theorem exists_isRenormalizedValueAt_three :
    ∃ G : Diagram (Boundary.empty : Boundary (VecG ℂ (toCocycle cyclicThreeComplex)))
        Boundary.empty,
      IsRenormalizedValueAt ℂ (twist cyclicThreeComplex) (isDualCoend_coendObj (k := ℂ))
        (coendUniform cyclicThreeComplex cyclicThreeScalar) (gradedTrace cyclicThreeComplex)
        1 Complex.I (sphereGraph G) (𝟙_ _) 1 := by
  obtain ⟨G, h⟩ := exists_isCutValueAt_strand ℂ (twist cyclicThreeComplex)
    (isDualCoend_coendObj (k := ℂ)) (coendUniform cyclicThreeComplex cyclicThreeScalar)
    (gradedTrace cyclicThreeComplex) (isRightTrace_gradedTrace _)
    (isNonzeroIntegral_graded _ cyclicThreeComplex_assoc fun e => by
      have := cyclicThreeScalar_mul; rw [e, zero_mul] at this; exact Complex.I_ne_zero this.symm)
    (isProjective_graded cyclicThreeComplex (𝟙_ _))
  rw [gradedTrace_id_unit] at h
  have h' := isRenormalizedValueAt_sphereGraph ℂ (twist cyclicThreeComplex)
    (isDualCoend_coendObj (k := ℂ)) (coendUniform cyclicThreeComplex cyclicThreeScalar)
    (gradedTrace cyclicThreeComplex) 1 Complex.I isRenormalizationPair_three G h
  exact ⟨G, by simpa using h'⟩

/-- Value with `δ = i` and signature `±1`: a split unknot of framing `±1` beside the strand
gives `1` again, `i^(∓1) (± i)`, whereas the other sign of the exponent gives `-1`. -/
theorem isRenormalizedValueAt_three_framed {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    {T : InManifold (VecG ℂ (toCocycle cyclicThreeComplex)) o} (b : Bool)
    (hT : IsCircleSurgery (some b) (𝟙_ _) T) :
    IsRenormalizedValueAt ℂ (twist cyclicThreeComplex) (isDualCoend_coendObj (k := ℂ))
        (coendUniform cyclicThreeComplex cyclicThreeScalar) (gradedTrace cyclicThreeComplex)
        1 Complex.I T (𝟙_ _) 1 ∧
      Complex.I ^ (cond b 1 (-1) : ℤ) * cond b Complex.I (-Complex.I) = -1 := by
  refine ⟨?_, by cases b <;> simp⟩
  have h := isRenormalizedValueAt_stabilization ℂ (twist cyclicThreeComplex)
    (isDualCoend_coendObj (k := ℂ)) (coendUniform cyclicThreeComplex cyclicThreeScalar)
    (gradedTrace cyclicThreeComplex) 1 Complex.I (isRightTrace_gradedTrace _)
    (isNonzeroIntegral_graded _ cyclicThreeComplex_assoc fun e => by
      have := cyclicThreeScalar_mul; rw [e, zero_mul] at this; exact Complex.I_ne_zero this.symm)
    isRenormalizationPair_three (isProjective_graded cyclicThreeComplex (𝟙_ _)) b hT
  rw [gradedTrace_id_unit, inv_one, one_mul] at h
  exact h

end Graded


end Lyubashenko.RenormalizedTest

end
