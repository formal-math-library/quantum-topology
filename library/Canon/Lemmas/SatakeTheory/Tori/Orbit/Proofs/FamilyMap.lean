import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.Comparison
import Canon.Lemmas.SatakeTheory.Tori.Scalars.BaseColours
import Canon.Lemmas.SatakeTheory.Tori.Scalars.MapOfPlain

/-!
# The map of two families from the orbits of objects

Two families over the operators of Hecke actions have the same colours and scalars.  Their parts
without scalars are compared by the orbits of objects over the module without labels, and scalars
are treated as colours on the curve.  This gives a map of the families that keeps colimits, colours
and scalars.  It is the comparison on the objects without scalars that are given by transport to a
new label when scalars become colours.

## Main results

* `SatakeTheory.exists_map_of_orbits`
-/

universe v w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
  LanglandsStatement

namespace SatakeTheory

variable {A B R K T : SSet.{w}}

/-- The part of a family without scalars. -/
noncomputable abbrev plainPart (Q : A ⟶ nerve HeckeActionOperad.{w}) : SSet.{w} :=
  pullback Q (nerveMap PlainOperator.toHecke)

/-- It lies over the operators without scalars. -/
noncomputable abbrev plainProj (Q : A ⟶ nerve HeckeActionOperad.{w}) :
    plainPart Q ⟶ nerve PlainOperator.{w} :=
  pullback.snd _ _

/-- The colours when the scalars are colours. -/
noncomputable abbrev withScalarColours (r : R ⟶ nerve FactorisationOperad.{w}) : SSet.{w} :=
  pullback r (nerveMap (scalarsAsColours ⋙ PlainOperator.colours))

variable {QA : A ⟶ nerve HeckeActionOperad.{w}} {QB : B ⟶ nerve HeckeActionOperad.{w}}
  {r : R ⟶ nerve FactorisationOperad.{w}} {p : K ⟶ T} {cA : A ⟶ R} {cB : B ⟶ R} {kA : A ⟶ K}
  {kB : B ⟶ K}

/-- The colours of the part without scalars lie over those of the operators. -/
theorem plainPart_colours (hcA : cA ≫ r = QA ≫ nerveMap HeckeActionOperad.algebraPart) :
    (pullback.fst QA (nerveMap PlainOperator.toHecke) ≫ cA) ≫ r =
      plainProj QA ≫ nerveMap PlainOperator.colours := by
  rw [Category.assoc, hcA, pullback.condition_assoc]
  rfl

/-- The colours of the part without scalars keep coCartesian edges. -/
theorem isCoCartesianEdge_plainPart_colours (hA : IsCoCartesianFibration QA)
    (hccA : ∀ e, IsCoCartesianEdge QA e → IsCoCartesianEdge r (cA.app _ e)) (e) :
    IsCoCartesianEdge (plainProj QA) e → IsCoCartesianEdge r
      ((pullback.fst QA (nerveMap PlainOperator.toHecke) ≫ cA).app _ e) := fun he =>
  hccA _ (hA.isCoCartesianEdge_app_of_isPullback (IsPullback.of_hasPullback _ _) he)

/-- **The map of two families from the orbits of objects.** -/
theorem exists_map_of_orbits [Quasicategory K] [InnerFibration p] [Quasicategory R]
    (hr : IsCoCartesianFibration r) (hA : IsCoCartesianFibration QA)
    (hB : IsCoCartesianFibration QB) (hcA : cA ≫ r = QA ≫ nerveMap HeckeActionOperad.algebraPart)
    (hcB : cB ≫ r = QB ≫ nerveMap HeckeActionOperad.algebraPart)
    (hccA : ∀ e, IsCoCartesianEdge QA e → IsCoCartesianEdge r (cA.app _ e))
    (hccB : ∀ e, IsCoCartesianEdge QB e → IsCoCartesianEdge r (cB.app _ e))
    -- the embeddings by orbits
    (YA : ColourEmbedding (plainProj QA) r (pullback.fst _ _ ≫ cA))
    (YB : ColourEmbedding (plainProj QB) r (pullback.fst _ _ ≫ cB))
    (hYA : ∀ e, IsCoCartesianEdge (plainProj QA) e →
      IsCoCartesianEdge (SectionFamily.proj _ _) (YA.map.app _ e))
    (hYB : ∀ e, IsCoCartesianEdge (plainProj QB) e →
      IsCoCartesianEdge (SectionFamily.proj _ _) (YB.map.app _ e))
    (hff : ∀ s, InfinityCat.IsFullyFaithful (fibreMap YB.map YB.map_proj s))
    (him : ∀ x, YA.map.app _ x ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map)
    (hcolim : ∀ (Φ : plainPart QA ⟶ plainPart QB) (hΦ : Φ ≫ plainProj QB = plainProj QA),
      (∀ e, IsCoCartesianEdge (plainProj QA) e → IsCoCartesianEdge (plainProj QB) (Φ.app _ e)) →
        AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ YB.map) YA.map →
          ∀ s, SSet.PreservesSmallColimits.{v} (fibreMap Φ hΦ s))
    -- scalars as colours
    (ε : 𝟭 PlainOperator.{w} ⟶ PlainOperator.toHecke ⋙ scalarsAsColours)
    {m : nerve HeckeActionOperad.{w} ⟶ T} {σ : withScalarColours r ⟶ K}
    (hσ : σ ≫ p = pullback.snd _ _ ≫ m) {τ : withScalarColours r ⟶ R}
    (hτ : τ ≫ r = pullback.snd _ _ ≫ nerveMap HeckeActionOperad.algebraPart)
    {N : SSet.{w}} {i : N ⟶ plainPart QA}
    (hα : ∃ (α : A ⟶ plainPart QA) (h : α ≫ plainProj QA = QA ≫ nerveMap scalarsAsColours)
      (u : A ⟶ withScalarColours r),
      (∀ e, IsCoCartesianEdge QA e → IsCoCartesianEdge (plainProj QA) (α.app _ e)) ∧
      (∀ s, SSet.PreservesSmallColimits.{v} (fibreMapOver (nerveMap scalarsAsColours) α h s)) ∧
      IsTransportOf (plainProj QA) ε (i ≫ plainProj QA) i (i ≫ pullback.fst _ _ ≫ α) ∧
      u ≫ pullback.fst _ _ = α ≫ pullback.fst _ _ ≫ cA ∧ u ≫ pullback.snd _ _ = QA ∧
      AreNaturallyEquivalentOver p (u ≫ σ) kA ∧ AreNaturallyEquivalentOver r (u ≫ τ) cA)
    (hβ : ∃ (β : pullback (plainProj QB) (nerveMap scalarsAsColours) ⟶ B)
      (h : β ≫ QB = pullback.snd _ _)
      (u : pullback (plainProj QB) (nerveMap scalarsAsColours) ⟶ withScalarColours r),
      (∀ e, IsCoCartesianEdge (pullback.snd _ _) e → IsCoCartesianEdge QB (β.app _ e)) ∧
      (∀ s, SSet.PreservesSmallColimits.{v} (fibreMap β h s)) ∧
      (∃ T : plainPart QB ⟶ pullback (plainProj QB) (nerveMap scalarsAsColours),
        T ≫ pullback.snd _ _ = plainProj QB ≫ nerveMap PlainOperator.toHecke ∧
        IsTransportOf (plainProj QB) ε (plainProj QB) (𝟙 _) (T ≫ pullback.fst _ _) ∧
        AreNaturallyEquivalentOver QB (T ≫ β) (pullback.fst _ _)) ∧
      u ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ ≫ cB ∧
      u ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      AreNaturallyEquivalentOver p (β ≫ kB) (u ≫ σ) ∧
      AreNaturallyEquivalentOver r (β ≫ cB) (u ≫ τ)) :
    ∃ (Φ : plainPart QA ⟶ plainPart QB) (hΦ : Φ ≫ plainProj QB = plainProj QA) (Ψ : A ⟶ B)
      (hΨ : Ψ ≫ QB = QA),
      AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ YB.map) YA.map ∧
      (∀ e, IsCoCartesianEdge (plainProj QA) e → IsCoCartesianEdge (plainProj QB) (Φ.app _ e)) ∧
      (∀ s, SSet.PreservesSmallColimits.{v} (fibreMap Φ hΦ s)) ∧
      AreNaturallyEquivalentOver QB (i ≫ pullback.fst _ _ ≫ Ψ) (i ≫ Φ ≫ pullback.fst _ _) ∧
      (∀ e, IsCoCartesianEdge QA e → IsCoCartesianEdge QB (Ψ.app _ e)) ∧
      (∀ s, SSet.PreservesSmallColimits.{v} (fibreMap Ψ hΨ s)) ∧
      AreNaturallyEquivalentOver p (Ψ ≫ kB) kA ∧ AreNaturallyEquivalentOver r (Ψ ≫ cB) cA := by
  have sA := IsPullback.of_hasPullback QA (nerveMap PlainOperator.toHecke)
  have sB := IsPullback.of_hasPullback QB (nerveMap PlainOperator.toHecke)
  have hA' : IsCoCartesianFibration (plainProj QA) := .of_isPullback sA hA
  have hB' : IsCoCartesianFibration (plainProj QB) := .of_isPullback sB hB
  have := hA'.1
  have := hB'.1
  have := hr.1
  obtain ⟨Φ, hΦ, hΦY, h⟩ := YA.exists_comparison YB hr hB' hYB hff him
  have hΦc := fun e he => h e (hYA e he)
  have hΦl := hcolim Φ hΦ hΦc hΦY
  have hcol := ColourEmbedding.areNaturallyEquivalentOver_colours hr
    (plainPart_colours hcA) (plainPart_colours hcB) (isCoCartesianEdge_plainPart_colours hA hccA)
    (isCoCartesianEdge_plainPart_colours hB hccB) YA YB hΦY
  obtain ⟨α, hα, u, hαc, hαl, hαε, hu₁, hu₂, huσ, huτ⟩ := hα
  obtain ⟨β, hβ, u', hβc, hβl, hβε, hu₁', hu₂', huσ', huτ'⟩ := hβ
  have s₁ := IsPullback.of_hasPullback (plainProj QB) (nerveMap scalarsAsColours)
  have sR := IsPullback.of_hasPullback r (nerveMap (scalarsAsColours ⋙ PlainOperator.colours))
  obtain ⟨Ψ, hΨ, hΨβ, hΨc, hΨε⟩ := exists_map_of_plain hB sA sB s₁ ε hα hαc hαε hβ hβc hβε hΦ hΦc
  have hΨ' : Ψ ≫ pullback.snd _ _ = QA := by rw [← hβ, ← Category.assoc, hΨβ]
  refine ⟨Φ, hΦ, Ψ ≫ β, hΨβ, hΦY, hΦc, hΦl, hΨε, hΨc, fun s =>
    preservesSmallColimits_of_plain s₁ hα hβ hΦ hΨ hΨβ s (hαl s) (hΦl _) (hβl s), ?_, ?_⟩
  · exact areNaturallyEquivalentOver_of_plain hr sR hσ hu₁ hu₂ huσ hu₁' hu₂' huσ' hcol hΨ hΨ'
  · exact areNaturallyEquivalentOver_of_plain hr sR hτ hu₁ hu₂ huτ hu₁' hu₂' huτ' hcol hΨ hΨ'

end SatakeTheory
