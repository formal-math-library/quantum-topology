import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.DatumBaseChange
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FreeAtlas
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.SupportedFunctions
import Canon.Lemmas.MainEquivalence.Push.InducedPush
import Canon.Lemmas.MainEquivalence.Push.OtherSections
import Canon.Lemmas.MainEquivalence.Reducible.UniversalScaling

/-!
# Constant coefficients

Let a cocharacter contract the group `B`. The coefficients of a crystal along the bundles for `B`
whose type is a push depend on a line and a section of it. If all bundles of this type in the
support of the crystal come from the centraliser of the cocharacter, the coefficients do not depend
on the section, naturally in the crystal.

## Main results

* `MainEquivalence.TypePush.exists_section_zero`: the section may be replaced by zero.
* `MainEquivalence.TypePush.nonempty_coefficient_iso_zero`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement DerivedGeometry
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open SatakeTheory.CoarseFunctor.Joint (derivedPullback)

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X B B' T G : Over (Spec (CommRingCat.of k))} [GrpObj B] [GrpObj B'] [GrpObj T] [GrpObj G]
  {π : B ⟶ T} [IsMonHom π] [IsAffineHom T.hom] [Flat T.hom] [LocallyOfFinitePresentation T.hom]
  {j : B ⟶ G} [IsMonHom j] [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  [IsAffineHom B.hom] [Flat B.hom] [LocallyOfFinitePresentation B.hom]
  {L : StackLine (bunStack X G)} {r : BunPoint X B ⥤ (squareRootGerbe L).obj}
  (i : r ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j) {V V₀ : BunPoint X T}
  {ψ : ∀ E : BundlesOfType X π V, E.right.algebra}
  (hψ : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
  {U : ObjectProperty (bunStack X G).obj} (hU : (bunStack X G).IsOpenPart U)
  {s : B' ⟶ B} [IsMonHom s] {c : Contraction B} {c₀ : Contraction B'} {c' : Contraction T}
  (hc' : c'.act = snd _ _) (hc : c.IsCompatible c' π) (hc₀ : c₀.act = snd _ _)
  (hcs : c₀.IsCompatible c s) (t : TypePush c' V V₀)
  {ψ₀ : ∀ E : BundlesOfType X π V₀, E.right.algebra}
  (hψ₀ : ∀ {E E' : BundlesOfType X π V₀} (m : E ⟶ E'), m.right.map (ψ₀ E) = ψ₀ E')

include hU hc' hc hc₀ hcs hψ₀

/-- **The section may be replaced by zero** in the coefficients of crystals if the bundles of type
`V` in their support come from the centraliser of the cocharacter. -/
theorem TypePush.exists_section_zero (h : t.IsPullbackFunction c ψ ψ₀)
    (hE : ∀ E : BundlesOfType X π V, Function.Bijective (algebraMap k E.right.algebra) →
      ¬ U ((inducedFunctor X j).obj E.right) →
        ∃ W : BunPoint X B', Nonempty (E.right ≅ (inducedFunctor X s).obj W)) :
    ∃ (p : PushMap c' (t.sec.smul (v := ⟨V.algebra, t.line⟩) 0) V.torsor
        (X ◁ (algSpec (.of k)).map t.base.op) V₀.torsor)
      (ψ' : ∀ E : BundlesOfType X π V, E.right.algebra)
      (hψ' : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ' E) = ψ' E'),
      p.hom = t.map.hom ∧ (TypePush.mk t.line _ t.base p).IsPullbackFunction c ψ' ψ₀ ∧
      ∀ [Algebra.Smooth k V.algebra] {b : BundlesOfType X π V}
        [Algebra.Smooth k ((squareRootGerbe L).p.obj
          ((CoefficientDatum.ofRoots i V ψ hψ).point.obj b))]
        [Algebra.Smooth k ((squareRootGerbe L).p.obj
          ((CoefficientDatum.ofRoots i V ψ' hψ').point.obj b))],
        Nonempty
          ((vanishingHalfTwisted L U).ι ⋙ (CoefficientDatum.ofRoots i V ψ hψ).coefficient b ≅
            (vanishingHalfTwisted L U).ι ⋙
              (CoefficientDatum.ofRoots i V ψ' hψ').coefficient b) := by
  obtain ⟨p, hp⟩ := PushMap.exists_hom_eq hc' t.map (t.sec.smul (v := ⟨V.algebra, t.line⟩) 0)
  obtain ⟨ψ', hψ', h'⟩ := (TypePush.mk t.line _ t.base p).exists_function hc hψ₀
  exact ⟨p, ψ', hψ', hp, h', CoefficientDatum.nonempty_coefficient_iso_of_support i hψ hψ' hU
    fun E hE₁ hE₂ => by
      obtain ⟨W, ⟨e⟩⟩ := hE E hE₁ hE₂
      exact h.apply_eq_of_iso hcs hc hc₀ hp hψ hψ' h' e⟩

/-- **Constant coefficients**: the coefficients of crystals do not depend on the section of the line
if the bundles of type `V` in their support come from the centraliser of the cocharacter. -/
theorem TypePush.nonempty_coefficient_iso_zero (h : t.IsPullbackFunction c ψ ψ₀)
    [Algebra.Smooth k V.algebra] {b : BundlesOfType X π V}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj
      ((CoefficientDatum.ofRoots i V ψ hψ).point.obj b))]
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π V) b) (hs : b.hom.map.hom.toRingHom.Smooth)
    {ℓ : BunPoint X (lineUnits k)} [Algebra.Smooth k ℓ.algebra]
    {m : ℓ ⟶ ⟨V.algebra, t.line⟩} {f₀ : V₀.algebra ⟶ ℓ.algebra} (hf₀ : f₀ ≫ m.map = t.base)
    {z : (⟨V.algebra, t.line⟩ : BunPoint X (lineUnits k)) ⟶ ℓ} (hmz : m ≫ z = 𝟙 ℓ)
    (hE : ∀ E : BundlesOfType X π V, Function.Bijective (algebraMap k E.right.algebra) →
      ¬ U ((inducedFunctor X j).obj E.right) →
        ∃ W : BunPoint X B', Nonempty (E.right ≅ (inducedFunctor X s).obj W)) :
    Nonempty ((vanishingHalfTwisted L U).ι ⋙ (CoefficientDatum.ofRoots i V ψ hψ).coefficient b ≅
      (vanishingHalfTwisted L U).ι ⋙ (CoefficientDatum.ofRoots i V ψ hψ).coefficient b ⋙
        derivedPullback z.map.hom ⋙ derivedPullback m.map.hom) := by
  obtain ⟨p, ψ', hψ', -, h', H⟩ := t.exists_section_zero i hψ hU hc' hc hc₀ hcs hψ₀ h hE
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj
    ((CoefficientDatum.ofRoots i V ψ' hψ').point.obj b)) := ‹_›
  obtain ⟨e₁⟩ := H (b := b)
  let t' : TypePush c' V V₀ := ⟨t.line, _, t.base, p⟩
  have hx : t'.sec.toFun = t.line.proj ≫ snd _ _ ≫ lineFunction 0 := lineFunction_zero_mul _ _
  -- the section zero is constant
  have hz : m.map ≫ z.map = 𝟙 _ := congrArg BunPoint.Hom.map hmz
  obtain ⟨μ, hμ, H'⟩ := t'.exists_hom hc' hc t' (f := z.map ≫ m.map)
    (by rw [show t'.base = f₀ ≫ m.map from hf₀.symm, Category.assoc, reassoc_of% hz])
    (z ≫ m).torsor (by
      rw [hx, ← Category.assoc, (z ≫ m).torsor.isPullback.w,
        Category.assoc, whiskerLeft_snd_assoc, map_comp_lineFunction, map_zero])
  obtain ⟨b', _, hb', -, ⟨e₂⟩⟩ := (CoefficientDatum.ofRootsHom i hψ' hψ' μ
    (H' ψ₀ ψ' ψ' h' h')).exists_coefficient_iso hb hs
  obtain ⟨e₃⟩ := CoefficientDatum.nonempty_coefficient_iso
    (D := CoefficientDatum.ofRoots i V ψ' hψ') hb hb'
  have e₄ : (CoefficientDatum.ofRoots i V ψ' hψ').coefficient b' ≅
      (CoefficientDatum.ofRoots i V ψ' hψ').coefficient b ⋙ derivedPullback (z.map ≫ m.map).hom :=
    hμ ▸ e₂
  exact ⟨e₁ ≪≫ Functor.isoWhiskerLeft _ (e₃ ≪≫ e₄ ≪≫ Functor.isoWhiskerLeft _
    (Joint.derivedPullbackComp z.map.hom m.map.hom).symm) ≪≫
      Functor.isoWhiskerRight e₁.symm (derivedPullback z.map.hom ⋙ derivedPullback m.map.hom)⟩

end MainEquivalence

end
