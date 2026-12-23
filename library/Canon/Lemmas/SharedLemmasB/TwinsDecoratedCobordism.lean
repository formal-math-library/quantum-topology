/-
Decorated cobordisms of the unrolled theory as decorated cobordisms coloured by a category.
-/
import Canon.Lemmas.CGP.GluingExists.Join
import Canon.Lemmas.CGP.MappingCylinder
import Canon.Lemmas.CGP.Union.Exists
import Canon.Lemmas.Checks.DecoratedCobordismCat.ColouredGraph
import Canon.Lemmas.DGGPR.LawsHold

/-!
# Two notions of decorated cobordisms

The decorated cobordisms of Blanchet, Costantino, Geer and Patureau-Mirand carry a cohomology class
and base points, those of De Renzi, Gainutdinov, Geer, Patureau-Mirand and Runkel do not.
Forgetting both, with the framings reversed, turns the first into the second, coloured by weight
modules.  Diffeomorphisms, gluings, disjoint unions and mapping cylinders stay what they are.  Up to
diffeomorphism every gluing, disjoint union and mapping cylinder of what was forgotten arises in
this way.

## Main definitions

* `SharedLemmasB.DecoratedCobordisms.cobordism`, between surfaces `Checks.Cob.colouredSurface`.

## Main results

* `SharedLemmasB.DecoratedCobordisms.isDisjointUnion_iff`.
* `SharedLemmasB.DecoratedCobordisms.isGluing`, `exists_isGluing`.
* `SharedLemmasB.DecoratedCobordisms.isMappingCylinder`, `exists_isMappingCylinder`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory Checks.Cob MonoidalCategory
open QuantumGroup.UnrolledSl2 Set

noncomputable section

namespace SharedLemmasB.DecoratedCobordisms

variable {r : ℕ}

/-- A decorated surface without its base points and its class, and with the points `m`, those of the
surface with the opposite framings. -/
def surfaceWith (S : CGP.DecoratedSurface r)
    (m : Set (DGGPR.MarkedPoint (WeightModuleB r) S.surface)) (hm : m = colouredPoint '' S.marks) :
    DGGPR.DecoratedSurface (WeightModuleB r) where
  toExtendedSurface := S.toExtendedSurface
  marks := m
  finite_marks := hm ▸ S.finite_marks.image _
  injOn_pt := by
    subst hm
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [S.injOn_pt hp hq h]

variable [NeZero r] {S S' S'' S₁ S₁' S₂ S₂' : CGP.DecoratedSurface r}

/-- A decorated cobordism without its class, between surfaces with the given points. -/
def cobordismWith (M : CGP.DecoratedCobordism S S')
    {m : Set (DGGPR.MarkedPoint (WeightModuleB r) S.surface)} (hm : m = colouredPoint '' S.marks)
    {m' : Set (DGGPR.MarkedPoint (WeightModuleB r) S'.surface)}
    (hm' : m' = colouredPoint '' S'.marks) :
    DGGPR.DecoratedCobordism (surfaceWith S m hm) (surfaceWith S' m' hm') where
  toBordismB := M.toBordismB
  graph :=
    { bottom := M.graph.bottom
      top := M.graph.top
      diagram := M.graph.diagram
      nhd := M.graph.nhd
      chart := M.graph.chart
      isOpen_nhd := M.graph.isOpen_nhd
      support_subset_nhd := M.graph.support_subset_nhd
      contMDiffOn_chart := M.graph.contMDiffOn_chart
      injOn_chart := M.graph.injOn_chart
      preservesAt_chart := M.graph.preservesAt_chart
      bottom_end := fun a ha => by
        obtain ⟨p, hp, h, he⟩ := M.graph.bottom_end a ha
        exact ⟨colouredPoint p, hm.symm.subset ⟨p, hp, rfl⟩, h, he⟩
      marks_bottom := fun q hq => by
        obtain ⟨p, hp, rfl⟩ := hm.subset hq
        obtain ⟨a, ha, h, he⟩ := M.graph.marks_bottom p hp
        exact ⟨a, ha, h, he⟩
      top_end := fun a ha => by
        obtain ⟨p, hp, h, he⟩ := M.graph.top_end a ha
        exact ⟨colouredPoint p, hm'.symm.subset ⟨p, hp, rfl⟩, h, he⟩
      marks_top := fun q hq => by
        obtain ⟨p, hp, rfl⟩ := hm'.subset hq
        obtain ⟨a, ha, h, he⟩ := M.graph.marks_top p hp
        exact ⟨a, ha, h, he⟩ }
  weight := M.weight

/-- A decorated cobordism without its class. -/
abbrev cobordism (M : CGP.DecoratedCobordism S S') :
    DGGPR.DecoratedCobordism (colouredSurface S) (colouredSurface S') :=
  cobordismWith M rfl rfl

omit [NeZero r] in
/-- The points of a disjoint union with the opposite framings. -/
theorem image_colouredPoint_sum (S S' : CGP.DecoratedSurface r) :
    DGGPR.MarkedPoint.inl '' (colouredPoint '' S.marks) ∪
      DGGPR.MarkedPoint.inr '' (colouredPoint '' S'.marks) =
        colouredPoint '' (S.sum S').marks := by
  refine Subset.antisymm ?_ ?_
  · rintro _ (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
    · exact ⟨p.inl, Or.inl ⟨p, hp, rfl⟩, rfl⟩
    · exact ⟨p.inr, Or.inr ⟨p, hp, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, rfl⟩
    · exact Or.inl ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨p, hp, rfl⟩, rfl⟩

/-- A decorated cobordism between disjoint unions, without its class. -/
def sumCobordism (X : CGP.DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')) :
    DGGPR.DecoratedCobordism ((colouredSurface S₁).sum (colouredSurface S₂))
      ((colouredSurface S₁').sum (colouredSurface S₂')) :=
  cobordismWith X (image_colouredPoint_sum S₁ S₂) (image_colouredPoint_sum S₁' S₂')

/-- The coloured squares which are the same coupon as one of the given ones. -/
def coupons {X : Type*} (A : Set ((RibbonGraphB.unitSquare → X) × Arrow (WeightModuleB r))) :
    Set ((RibbonGraphB.unitSquare → X) × Arrow (WeightModuleB r)) :=
  {w | ∃ w₀ ∈ A, w.2 = w₀.2 ∧ RibbonGraphB.IsSameCoupon w₀.1 w.1}

section Figure

variable (M : CGP.DecoratedCobordism S S')
  {m : Set (DGGPR.MarkedPoint (WeightModuleB r) S.surface)} (hm : m = colouredPoint '' S.marks)
  {m' : Set (DGGPR.MarkedPoint (WeightModuleB r) S'.surface)} (hm' : m' = colouredPoint '' S'.marks)

/-- The ribbons do not change. -/
theorem fst_figure : (cobordismWith M hm hm').graph.figure.1 = M.graph.figure.1 := by
  show (⨆ h, RibbonGraphB.Figure.image (𝓡∂ (2 + 1)) (M.graph.chart h) _).1 =
    (⨆ h, CGP.ManifoldFigure.ofChart (M.graph.chart h) _).1
  rw [Prod.fst_iSup, Prod.fst_iSup]
  rfl

/-- The points of the graph do not change. -/
theorem support_cobordismWith :
    (cobordismWith M hm hm').graph.support = M.graph.support := by
  have e : ∀ {F : ClosedOrientedManifold 2} {A : Set (CGP.MarkedPoint r F)}
      {B : Set (DGGPR.MarkedPoint (WeightModuleB r) F)}, B = colouredPoint '' A →
        DGGPR.MarkedPoint.pt '' B = CGP.MarkedPoint.pt '' A := fun h => by
    rw [h, image_image]
    rfl
  exact congrArg₂ (· ∪ ·) (congrArg (_ ∪ ·) (congrArg (image _) (e hm)))
    (congrArg (image _) (e hm'))

/-- The coupons are those of the given cobordism, with all their parametrisations. -/
theorem snd_figure : (cobordismWith M hm hm').graph.figure.2 = coupons M.graph.figure.2 := by
  have h₁ : (cobordismWith M hm hm').graph.figure.2 = ⋃ h : M.graph.nhd.Nonempty,
      {w | ∃ w₀ ∈ M.graph.diagram.figure.2, w.2 = w₀.2 ∧
        RibbonGraphB.IsSameCoupon (M.graph.chart h ∘ w₀.1) w.1} := by
    show (⨆ h, RibbonGraphB.Figure.image (𝓡∂ (2 + 1)) (M.graph.chart h) _).2 = _
    rw [Prod.snd_iSup]
    rfl
  have h₂ : M.graph.figure.2 = ⋃ h : M.graph.nhd.Nonempty,
      (fun w => (M.graph.chart h ∘ w.1, w.2)) '' M.graph.diagram.figure.2 := by
    show (⨆ h, CGP.ManifoldFigure.ofChart (M.graph.chart h) _).2 = _
    rw [Prod.snd_iSup]
    rfl
  rw [h₁, h₂]
  ext w
  constructor
  · intro hw
    obtain ⟨h, w₀, hw₀, e, hs⟩ := mem_iUnion.1 hw
    exact ⟨_, mem_iUnion.2 ⟨h, w₀, hw₀, rfl⟩, e, hs⟩
  · rintro ⟨w₁, hw₁, e, hs⟩
    obtain ⟨h, w₀, hw₀, rfl⟩ := mem_iUnion.1 hw₁
    exact mem_iUnion.2 ⟨h, w₀, hw₀, e, hs⟩

end Figure

omit [NeZero r] in
/-- The coupons that are the same as one of a union are those of the two parts together. -/
theorem coupons_union {X : Type*}
    (A B : Set ((RibbonGraphB.unitSquare → X) × Arrow (WeightModuleB r))) :
    coupons (A ∪ B) = coupons A ∪ coupons B := by
  refine Set.ext fun w => ⟨?_, ?_⟩
  · rintro ⟨w₀, hw₀ | hw₀, e⟩
    · exact Or.inl ⟨w₀, hw₀, e⟩
    · exact Or.inr ⟨w₀, hw₀, e⟩
  · rintro (⟨w₀, hw₀, e⟩ | ⟨w₀, hw₀, e⟩)
    · exact ⟨w₀, Or.inl hw₀, e⟩
    · exact ⟨w₀, Or.inr hw₀, e⟩

omit [NeZero r] in
/-- Taking all coupons that are the same as given ones commutes with a map of the space. -/
theorem coupons_image {X Y : Type*} (j : X → Y)
    (A : Set ((RibbonGraphB.unitSquare → X) × Arrow (WeightModuleB r))) :
    coupons (Prod.map (j ∘ ·) id '' A) = Prod.map (j ∘ ·) id '' coupons A := by
  refine Set.ext fun w => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, e, ρ, hρ, h⟩
    exact ⟨(w₀.1 ∘ ρ, w.2), ⟨w₀, hw₀, e, ρ, fun _ => rfl, h⟩,
      Prod.ext (funext fun q => (hρ q).symm) rfl⟩
  · rintro ⟨w, ⟨w₀, hw₀, e, ρ, hρ, h⟩, rfl⟩
    exact ⟨_, ⟨w₀, hw₀, rfl⟩, e, ρ, fun q => congrArg j (hρ q), h⟩

/-- **Diffeomorphic cobordisms stay diffeomorphic** when the classes are forgotten. -/
theorem isDiffeomorphic {M M' : CGP.DecoratedCobordism S S'} (h : M.IsDiffeomorphic M') :
    (cobordism M).IsDiffeomorphic (cobordism M') := by
  obtain ⟨ψ, hψ, ⟨h₁, h₂, h₃⟩, -, hw⟩ := h
  refine ⟨ψ, hψ, Prod.ext ?_ ?_, hw⟩
  · exact (congrArg (image _) (fst_figure M rfl rfl)).trans (h₁.trans (fst_figure M' rfl rfl).symm)
  · refine (congrArg (image _) (snd_figure M rfl rfl)).trans
      (((coupons_image ψ _).symm.trans ?_).trans (snd_figure M' rfl rfl).symm)
    refine Set.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨w₀, hw₀, e, hs⟩
      obtain ⟨w₁, hw₁, e', hs'⟩ := h₂ w₀ hw₀
      exact ⟨w₁, hw₁, e.trans e'.symm, hs'.symm.trans hs⟩
    · rintro ⟨w₀, hw₀, e, hs⟩
      obtain ⟨w₁, hw₁, e', hs'⟩ := h₃ w₀ hw₀
      exact ⟨w₁, hw₁, e.trans e', hs'.trans hs⟩

/-- **Disjoint unions stay disjoint unions** when the classes are forgotten. -/
theorem isDisjointUnion {M₁ : CGP.DecoratedCobordism S₁ S₁'} {M₂ : CGP.DecoratedCobordism S₂ S₂'}
    {X : CGP.DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')} (h : M₁.IsDisjointUnion M₂ X) :
    (cobordism M₁).IsDisjointUnion (cobordism M₂) (sumCobordism X) := by
  obtain ⟨ψ, hψ, h₁, h₂, -, -, hw⟩ := h
  refine ⟨ψ, hψ, ?_, ?_, hw⟩
  · refine (fst_figure X _ _).trans (h₁.trans (congrArg₂ (· ∪ ·) ?_ ?_))
    · exact congrArg (image _) (fst_figure M₁ rfl rfl).symm
    · exact congrArg (image _) (fst_figure M₂ rfl rfl).symm
  · refine (snd_figure X _ _).trans ((congrArg coupons h₂).trans ((coupons_union _ _).trans
      (congrArg₂ (· ∪ ·) ?_ ?_)))
    · exact (coupons_image (ψ ∘ Sum.inl) _).trans
        (congrArg (image _) (snd_figure M₁ rfl rfl).symm)
    · exact (coupons_image (ψ ∘ Sum.inr) _).trans
        (congrArg (image _) (snd_figure M₂ rfl rfl).symm)

/-- **Gluings stay gluings** when the classes are forgotten. -/
theorem isGluing {M₁ : CGP.DecoratedCobordism S S'} {M₂ : CGP.DecoratedCobordism S' S''}
    {X : CGP.DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X) :
    (cobordism M₁).IsGluing (cobordism M₂) (cobordism X) := by
  obtain ⟨j₁, j₂, hj, hs, h₁, h₂, -, hw⟩ := h
  refine ⟨j₁, j₂, hj, ?_, ?_, ?_, hw⟩
  · exact (support_cobordismWith X rfl rfl).trans (hs.trans (congrArg₂ (· ∪ ·)
      (congrArg (image _) (support_cobordismWith M₁ rfl rfl).symm)
      (congrArg (image _) (support_cobordismWith M₂ rfl rfl).symm)))
  · exact (congrArg (fun A => {z ∈ A | z.1 ∉ range (j₁ ∘ M₁.toBordismB.outEnd)})
      (fst_figure X rfl rfl)).trans (h₁.trans (congrArg₂ (· ∪ ·)
        (congrArg (image _) (fst_figure M₁ rfl rfl).symm)
        (congrArg (image _) (fst_figure M₂ rfl rfl).symm)))
  · exact (snd_figure X _ _).trans ((congrArg coupons h₂).trans ((coupons_union _ _).trans
      (congrArg₂ (· ∪ ·) ((coupons_image j₁ _).trans
        (congrArg (image _) (snd_figure M₁ rfl rfl).symm)) ((coupons_image j₂ _).trans
        (congrArg (image _) (snd_figure M₂ rfl rfl).symm)))))

/-- **The gluings are the same**: up to diffeomorphism every gluing of two cobordisms without their
classes comes from a gluing with classes. -/
theorem exists_isGluing {M₁ : CGP.DecoratedCobordism S S'} {M₂ : CGP.DecoratedCobordism S' S''}
    {N : DGGPR.DecoratedCobordism (colouredSurface S) (colouredSurface S'')}
    (h : (cobordism M₁).IsGluing (cobordism M₂) N) :
    ∃ X, M₁.IsGluing M₂ X ∧ (cobordism X).IsDiffeomorphic N := by
  obtain ⟨X, hX⟩ := M₁.exists_isGluing M₂
  exact ⟨X, hX, (isGluing hX).isDiffeomorphic_congr
    (DGGPR.DecoratedCobordism.isDiffeomorphic_refl _)
    (DGGPR.DecoratedCobordism.isDiffeomorphic_refl _) h⟩

/-- **Mapping cylinders stay mapping cylinders** when the classes are forgotten. -/
theorem isMappingCylinder {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    {M : CGP.DecoratedCobordism S S'} (h : M.IsMappingCylinder f) :
    (cobordism M).IsMappingCylinder f := by
  obtain ⟨ψ, hψ, hf, -, hw⟩ := h
  refine ⟨ψ, hψ, Prod.ext ?_ ?_, hw⟩
  · refine (fst_figure M rfl rfl).trans ((congrArg Prod.fst hf).trans ?_)
    ext z
    constructor
    · rintro ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
      exact ⟨_, ⟨p, hp, rfl⟩, t, ht, a, ha, b, hb, c, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, t, ht, a, ha, b, hb, c, rfl⟩
      exact ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
  · refine (snd_figure M rfl rfl).trans (eq_empty_of_forall_notMem ?_)
    rintro w ⟨w₀, hw₀, -⟩
    exact (congrArg Prod.snd hf).subset hw₀

/-- **The disjoint unions are the same**: up to diffeomorphism every disjoint union of two
cobordisms without their classes comes from a disjoint union with classes. -/
theorem isDisjointUnion_iff (M₁ : CGP.DecoratedCobordism S₁ S₁')
    (M₂ : CGP.DecoratedCobordism S₂ S₂')
    (N : DGGPR.DecoratedCobordism ((colouredSurface S₁).sum (colouredSurface S₂))
      ((colouredSurface S₁').sum (colouredSurface S₂'))) :
    (cobordism M₁).IsDisjointUnion (cobordism M₂) N ↔
      ∃ X, M₁.IsDisjointUnion M₂ X ∧ (sumCobordism X).IsDiffeomorphic N := by
  constructor
  · intro h
    obtain ⟨X, hX⟩ := M₁.exists_isDisjointUnion M₂
    exact ⟨X, hX, (isDisjointUnion hX).isDiffeomorphic_congr
      (DGGPR.DecoratedCobordism.isDiffeomorphic_refl _)
      (DGGPR.DecoratedCobordism.isDiffeomorphic_refl _) h⟩
  · rintro ⟨X, hX, θ, hθ, hf, hw'⟩
    obtain ⟨ψ, hψ, h₁, h₂, hw⟩ := isDisjointUnion hX
    have e := hf.symm.trans (DGGPR.DecoratedCobordism.map_figure_of_union h₁ h₂ θ
      (θ.mdifferentiable (by simp)))
    exact ⟨ψ.trans θ, hψ.trans hθ, congrArg Prod.fst e, congrArg Prod.snd e, hw'.symm.trans hw⟩

/-- **The mapping cylinders are the same**: for an isomorphism of decorated surfaces every mapping
cylinder without class comes, up to diffeomorphism, from a mapping cylinder with a class. -/
theorem exists_isMappingCylinder {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    (hbase : ∀ i, f (S.base i) ∈ range S'.base)
    (hmarks : CGP.MarkedPoint.map f '' S.marks = S'.marks)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S'.cohomologyClass)
    {N : DGGPR.DecoratedCobordism (colouredSurface S) (colouredSurface S')}
    (h : N.IsMappingCylinder f) :
    ∃ M : CGP.DecoratedCobordism S S',
      M.IsMappingCylinder f ∧ (cobordism M).IsDiffeomorphic N := by
  obtain ⟨M, hM⟩ := CGP.DecoratedCobordism.exists_isMappingCylinder f h.choose_spec.1.preserves
    hbase hmarks hclass
  exact ⟨M, hM, (isMappingCylinder hM).isDiffeomorphic h⟩

end SharedLemmasB.DecoratedCobordisms

end
