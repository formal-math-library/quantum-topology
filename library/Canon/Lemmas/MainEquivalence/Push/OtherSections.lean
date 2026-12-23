import Canon.Lemmas.MainEquivalence.Push.TypeMaps

/-!
# Pushes along other sections of a line

If a contraction does not move a group, the pushes of its torsors along a section of a line depend
on the line only.

## Main results

* `MainEquivalence.PushMap.exists_hom_eq`: the push along another section.
* `MainEquivalence.TypePush.IsPullbackFunction.of_section`: functions that are inverse images along
  a push are so along the others.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X B T : Over (Spec (CommRingCat.of k))} [GrpObj B] [GrpObj T]

/-- A push is one along every section of the line if the contraction is trivial. -/
theorem PushMap.exists_hom_eq {c : Contraction B} (hc : c.act = snd _ _)
    {Y Y₀ : Over (Spec (CommRingCat.of k))} {L : SchemeTorsor (lineUnits k) Y} {x : SectionOfLine L}
    {E : SchemeTorsor B Y} {q : Y ⟶ Y₀} {F : SchemeTorsor B Y₀} (p : PushMap c x E q F)
    (y : SectionOfLine L) : ∃ p' : PushMap c y E q F, p'.hom = p.hom := by
  obtain ⟨f, h, hf⟩ := p
  exact ⟨⟨f, h, hf.trans (congrArg (fun κ => lift (fst _ _ ≫ f) κ ≫ F.act)
    ((pushCocycle_eq_centralMul hc _ _).trans (pushCocycle_eq_centralMul hc _ _).symm))⟩,
      Eq.refl f⟩

variable {π : B ⟶ T} [IsMonHom π] [IsAffineHom T.hom] [Flat T.hom]
  [LocallyOfFinitePresentation T.hom] {V V₀ : BunPoint X T} {c : Contraction B}
  {c' : Contraction T}

/-- **Functions that are inverse images along a push** are so along the push for another section. -/
theorem TypePush.IsPullbackFunction.of_section {t : TypePush c' V V₀}
    {ψ : ∀ E : BundlesOfType X π V, E.right.algebra}
    {ψ₀ : ∀ E : BundlesOfType X π V₀, E.right.algebra} (h : t.IsPullbackFunction c ψ ψ₀)
    (hc : c.act = snd _ _) {x : SectionOfLine t.line}
    {m : PushMap c' x V.torsor (X ◁ (algSpec (.of k)).map t.base.op) V₀.torsor}
    (hm : m.hom = t.map.hom) : (TypePush.mk t.line x t.base m).IsPullbackFunction c ψ ψ₀ := by
  intro E E₀ p
  obtain ⟨r, hr⟩ := PushMap.exists_hom_eq hc p.map
    (t.sec.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op))
  exact h E E₀ ⟨p.base, p.map_comp_base, r, (congrArg (· ≫ E₀.toType) hr).trans
    (p.hom_toType.trans (congrArg (t.pairMap E ≫ ·) hm))⟩

end MainEquivalence
