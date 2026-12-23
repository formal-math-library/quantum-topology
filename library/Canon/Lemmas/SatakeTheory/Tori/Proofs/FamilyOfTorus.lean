import Canon.Lemmas.InfinityCat.ModuleUnit.FibreTransformations
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap
import Canon.Lemmas.SatakeTheory.Tori.Proofs.OfFamilyMap
import Canon.Lemmas.SatakeTheory.Tori.Proofs.PlainInstances

/-!
# The map of families of a torus

The family over the sources of a Satake map and the spectral family are compared by their maps to
the sections of colours.  On the module without labels this gives the functor from half-twisted
crystals on the bundles to sheaves on the local systems.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4 and 1.5.

## Main results

* `SatakeTheory.Tori.exists_familyMap_of_orbits`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory HopfAlgebra

namespace SatakeTheory

/-! ### The fibres of the part without scalars -/

section Module

variable {A B N : SSet.{u}} {QA : A ⟶ nerve HeckeActionOperad.{u}}
  {QB : B ⟶ nerve HeckeActionOperad.{u}} {s : (nerve PlainOperator.{u}) _⦋0⦌}
  {t : (nerve HeckeActionOperad.{u}) _⦋0⦌}

/-- The fibre of the part without scalars over an object is that of the family. -/
theorem exists_plainFibre_iso (h : (nerveMap PlainOperator.toHecke).app _ s = t) :
    ∃ i : (fibre (plainProj QA) s : SSet.{u}) ≅ (fibre QA t : SSet.{u}),
      i.hom ≫ (fibre QA t).ι = (fibre (plainProj QA) s).ι ≫ pullback.fst _ _ :=
  exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback QA (nerveMap PlainOperator.toHecke)) h

/-- A map of families on objects of a fibre and that of the parts without scalars. -/
theorem areNaturallyEquivalent_of_plain (hB : IsCoCartesianFibration QB)
    {Φ : plainPart QA ⟶ plainPart QB} {Ψ : A ⟶ B} (hΨ : Ψ ≫ QB = QA)
    {i : N ⟶ fibre (plainProj QA) s}
    (h : AreNaturallyEquivalentOver QB ((i ≫ (fibre (plainProj QA) s).ι) ≫ pullback.fst _ _ ≫ Ψ)
      ((i ≫ (fibre (plainProj QA) s).ι) ≫ Φ ≫ pullback.fst _ _))
    {e : N ⟶ fibre QA t} {f : N ⟶ fibre QB t}
    (he : e ≫ (fibre QA t).ι = i ≫ (fibre (plainProj QA) s).ι ≫ pullback.fst _ _)
    (hf : f ≫ (fibre QB t).ι = i ≫ (fibre (plainProj QA) s).ι ≫ Φ ≫ pullback.fst _ _) :
    AreNaturallyEquivalent (e ≫ InfinityCat.fibreMap Ψ hΨ t) f := by
  have := hB.1
  obtain ⟨H, h₀, h₁, hH, hi⟩ := h.exists_invertibleTransformation
  have e₁ : (e ≫ InfinityCat.fibreMap Ψ hΨ t) ≫ (fibre QB t).ι =
      (i ≫ (fibre (plainProj QA) s).ι) ≫ pullback.fst _ _ ≫ Ψ := by
    have : InfinityCat.fibreMap Ψ hΨ t ≫ (fibre QB t).ι = (fibre QA t).ι ≫ Ψ :=
      Subcomplex.lift_ι _ _
    rw [Category.assoc, this, reassoc_of% he, Category.assoc]
  have e₂ : f ≫ (fibre QB t).ι = (i ≫ (fibre (plainProj QA) s).ι) ≫ Φ ≫ pullback.fst _ _ := by
    rw [hf, Category.assoc]
  refine areNaturallyEquivalent_fibre H (h₀.trans e₁.symm) (h₁.trans e₂.symm) ?_ hi
  rw [hH, ← e₁, Category.assoc, fibre_ι_comp, comp_const, comp_const]

end Module

namespace Tori

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- The module without labels is one with scalars. -/
theorem moduleVertex_eq : (nerveMap PlainOperator.toHecke).app (op ⦋0⦌)
    (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0)) = moduleVertex :=
  ComposableArrows.ext₀ rfl

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Half-twisted crystals on the bundles as colours of the module without labels. -/
theorem exists_fromBunSheaves_plain
    (hS : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG) :
    ∃ i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
        (nerveEquiv.symm (PlainOperator.moduleObject 0)),
      i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
        globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι := by
  obtain ⟨a, ha⟩ := exists_plainFibre_iso (QA := satakeFamily.proj hχ S) moduleVertex_eq
  obtain ⟨e, he⟩ := exists_lift_of_isIso_fibreMap rfl (isIso_fibreMap_moduleVertex (hχ := hχ) hS)
    (globalAutomorphicFamily.fromBunSheaves χ hχ)
  refine ⟨e ≫ a.inv, ?_⟩
  rw [Category.assoc, ← reassoc_of% ha, Iso.inv_hom_id_assoc]
  exact he

/-- **The map of families** from their embeddings in the sections of colours.  The functor `c` that
it underlies on half-twisted crystals on the bundles has each property `Q` that follows from the
compatibility with the embeddings. -/
theorem exists_familyMap_of_orbits (hG : HopfAlgebra.IsReductive k H) (hS : IsSatakeMap P Pd η S)
    -- the embeddings in the sections of colours
    (YA : ColourEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S))
    (YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X BG))
    (hYA : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
      IsCoCartesianEdge (SectionFamily.proj _ _) (YA.map.app _ e))
    (hYB : ∀ e, IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) e →
      IsCoCartesianEdge (SectionFamily.proj _ _) (YB.map.app _ e))
    (hff : ∀ s, InfinityCat.IsFullyFaithful (InfinityCat.fibreMap YB.map YB.map_proj s))
    (him : ∀ x, YA.map.app _ x ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map)
    (hcolim : ∀ (Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG))
      (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S)),
      (∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
        IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e)) →
        AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ YB.map) YA.map →
          ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s))
    -- crystals on the bundles
    {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
    -- scalars as colours
    (ε : 𝟭 PlainOperator.{u + 1} ⟶ PlainOperator.toHecke ⋙ scalarsAsColours)
    {σ : withScalarColours (representationFamily.proj X BG) ⟶ scalarFamily k}
    (hσ : σ ≫ scalarFamily.proj k = pullback.snd _ _ ≫ nerveMap HeckeActionOperad.scalarPart)
    {τ : withScalarColours (representationFamily.proj X BG) ⟶ representationFamily X BG}
    (hτ : τ ≫ representationFamily.proj X BG =
      pullback.snd _ _ ≫ nerveMap HeckeActionOperad.algebraPart)
    (hα : ∃ (α : satakeFamily hχ S ⟶ plainPart (satakeFamily.proj hχ S))
      (h : α ≫ plainProj (satakeFamily.proj hχ S) =
        satakeFamily.proj hχ S ≫ nerveMap scalarsAsColours)
      (u : satakeFamily hχ S ⟶ withScalarColours (representationFamily.proj X BG)),
      (∀ e, IsCoCartesianEdge (satakeFamily.proj hχ S) e →
        IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) (α.app _ e)) ∧
      (∀ s, SSet.PreservesSmallColimits.{u} (fibreMapOver (nerveMap scalarsAsColours) α h s)) ∧
      IsTransportOf (plainProj (satakeFamily.proj hχ S)) ε
        ((i ≫ (fibre _ _).ι) ≫ plainProj (satakeFamily.proj hχ S)) (i ≫ (fibre _ _).ι)
        ((i ≫ (fibre _ _).ι) ≫ pullback.fst _ _ ≫ α) ∧
      u ≫ pullback.fst _ _ = α ≫ pullback.fst _ _ ≫ pullback.snd _ S ∧
      u ≫ pullback.snd _ _ = satakeFamily.proj hχ S ∧
      AreNaturallyEquivalentOver (scalarFamily.proj k) (u ≫ σ)
        (pullback.fst _ S ≫ globalAutomorphicFamily.keepScalars χ hχ) ∧
      AreNaturallyEquivalentOver (representationFamily.proj X BG) (u ≫ τ) (pullback.snd _ S))
    (hβ : ∃ (β : pullback (plainProj (spectralFamily.proj X BG)) (nerveMap scalarsAsColours) ⟶
        spectralFamily X BG) (h : β ≫ spectralFamily.proj X BG = pullback.snd _ _)
      (u : pullback (plainProj (spectralFamily.proj X BG)) (nerveMap scalarsAsColours) ⟶
        withScalarColours (representationFamily.proj X BG)),
      (∀ e, IsCoCartesianEdge (pullback.snd _ _) e →
        IsCoCartesianEdge (spectralFamily.proj X BG) (β.app _ e)) ∧
      (∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap β h s)) ∧
      (∃ T : plainPart (spectralFamily.proj X BG) ⟶
          pullback (plainProj (spectralFamily.proj X BG)) (nerveMap scalarsAsColours),
        T ≫ pullback.snd _ _ =
          plainProj (spectralFamily.proj X BG) ≫ nerveMap PlainOperator.toHecke ∧
        IsTransportOf (plainProj (spectralFamily.proj X BG)) ε
          (plainProj (spectralFamily.proj X BG)) (𝟙 _) (T ≫ pullback.fst _ _) ∧
        AreNaturallyEquivalentOver (spectralFamily.proj X BG) (T ≫ β) (pullback.fst _ _)) ∧
      u ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ ≫
        spectralFamily.keepColours X BG ∧
      u ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      AreNaturallyEquivalentOver (scalarFamily.proj k) (β ≫ spectralFamily.keepScalars X BG)
        (u ≫ σ) ∧
      AreNaturallyEquivalentOver (representationFamily.proj X BG)
        (β ≫ spectralFamily.keepColours X BG) (u ≫ τ))
    -- sheaves on the local systems
    {j : (Prestack.QCoh (localSystems X BG) : SSet.{u + 1}) ⟶
      fibre (plainProj (spectralFamily.proj X BG))
        (nerveEquiv.symm (PlainOperator.moduleObject 0))} (hje : InfinityCat.IsEquivalence j)
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
    {Q : ((halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)) → Prop}
    (hc : ∀ (Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG))
      (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S)),
      AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ YB.map) YA.map →
      (∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
        IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e)) →
      (∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s)) →
      ∀ c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG),
        AreNaturallyEquivalent (i ≫ InfinityCat.fibreMap Φ hΦ _) (c ≫ j) → Q c) :
    ∃ (Φ : satakeFamily hχ S ⟶ spectralFamily X BG)
      (hq : Φ ≫ spectralFamily.proj X BG = satakeFamily.proj hχ S),
      PreservesLocallyCoCartesianEdges (satakeFamily.proj hχ S) (spectralFamily.proj X BG) Φ ∧
      (∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hq s)) ∧
      AreNaturallyEquivalentOver (scalarFamily.proj k) (Φ ≫ spectralFamily.keepScalars X BG)
        (pullback.fst _ S ≫ globalAutomorphicFamily.keepScalars χ hχ) ∧
      AreNaturallyEquivalentOver (representationFamily.proj X BG)
        (Φ ≫ spectralFamily.keepColours X BG) (pullback.snd _ S) ∧
      ∀ e : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (satakeFamily.proj hχ S) moduleVertex,
        e ≫ (fibre (satakeFamily.proj hχ S) moduleVertex).ι ≫ pullback.fst _ S =
          globalAutomorphicFamily.fromBunSheaves χ hχ ≫
            (fibre (globalAutomorphicFamily.proj χ hχ) moduleVertex).ι →
        ∃ c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG),
          AreNaturallyEquivalent (e ≫ InfinityCat.fibreMap Φ hq moduleVertex)
            (c ≫ spectralFamily.fromSheaves X BG) ∧ Q c := by
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hG
  have hA := isCoCartesianFibration_satakeFamily hχ hS.1 (hglobal L χ hχ) hlocal
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ)
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hr := isCoCartesianFibration_representationFamily X BG
  have := hB.1
  have := hr.1
  have := innerFibration_scalarFamily_proj k
  have := quasicategory_of_innerFibration (scalarFamily.proj k)
  have := quasicategory_of_innerFibration (representationFamily.proj X BG)
  obtain ⟨Φ, hΦ, Ψ, hΨ, hΦY, hΦc, hΦl, hΨΦ, hΨc, hΨl, hΨs, hΨr⟩ :=
    exists_map_of_orbits.{u} hr hA hB (satakeFamily_colours_proj hχ hS.1)
      (spectralFamily.keepColours_proj X BG)
      (isCoCartesianEdge_satakeFamily_colours hχ hS.1 (hglobal L χ hχ) hlocal
        (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ))
      (isCoCartesianEdge_spectralFamily_keepColours X BG) YA YB hYA hYB hff him hcolim ε hσ hτ hα hβ
  refine ⟨Ψ, hΨ, fun a ha => (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hB _).1
    (hΨc a ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge hA _).2 ha)), hΨl, hΨs, hΨr,
    fun e he => ?_⟩
  obtain ⟨a, ha⟩ := exists_plainFibre_iso (QA := satakeFamily.proj hχ S) moduleVertex_eq
  obtain ⟨b, hb⟩ := exists_plainFibre_iso (QA := spectralFamily.proj X BG) moduleVertex_eq
  have hei : e = i ≫ a.hom := by
    have := isIso_fibreMap_moduleVertex (hχ := hχ) hS.1.choose
    rw [← cancel_mono (InfinityCat.fibreMap (p := satakeFamily.proj hχ S)
      (q := globalAutomorphicFamily.proj χ hχ) (pullback.fst _ S) rfl moduleVertex),
      ← cancel_mono (fibre (globalAutomorphicFamily.proj χ hχ) moduleVertex).ι]
    have h₀ : InfinityCat.fibreMap (p := satakeFamily.proj hχ S)
        (q := globalAutomorphicFamily.proj χ hχ) (pullback.fst _ S) rfl moduleVertex ≫
        (fibre (globalAutomorphicFamily.proj χ hχ) moduleVertex).ι =
        (fibre (satakeFamily.proj hχ S) moduleVertex).ι ≫ pullback.fst _ S :=
      Subcomplex.lift_ι _ _
    rw [Category.assoc, Category.assoc, h₀, he, Category.assoc, reassoc_of% ha]
    exact hi.symm
  have hjb : j ≫ b.hom = spectralFamily.fromSheaves X BG :=
    (cancel_mono (fibre (spectralFamily.proj X BG) moduleVertex).ι).1
      ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hb).trans hj))
  obtain ⟨hq₁, hq₂, g, -, hg⟩ := hje
  have hc₀ := (hg.comp_left (i ≫ InfinityCat.fibreMap Φ hΦ _)).symm
  rw [Category.comp_id, ← Category.assoc] at hc₀
  have h₃ : AreNaturallyEquivalent (e ≫ InfinityCat.fibreMap Ψ hΨ moduleVertex)
      ((i ≫ InfinityCat.fibreMap Φ hΦ _) ≫ b.hom) := by
    refine areNaturallyEquivalent_of_plain hB hΨ hΨΦ (i := i) ?_ ?_
    · rw [hei, Category.assoc, ha]
    · have : InfinityCat.fibreMap Φ hΦ (nerveEquiv.symm (PlainOperator.moduleObject 0)) ≫
          (fibre _ _).ι = (fibre _ _).ι ≫ Φ := Subcomplex.lift_ι _ _
      rw [Category.assoc, hb, Category.assoc, reassoc_of% this]
  have h₄ := hc₀.comp_right b.hom
  rw [Category.assoc _ j, hjb] at h₄
  exact ⟨_, h₃.trans h₄, hc Φ hΦ hΦY hΦc hΦl _ hc₀⟩

end Tori

end SatakeTheory
