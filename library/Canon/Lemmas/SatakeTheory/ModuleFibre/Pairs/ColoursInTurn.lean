import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.TwoColours
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Actions

/-!
# Two colours acting in turn at one label

Two Hecke colours with one label each that act in turn at the label of a module act as their
convolution.  If this is trivial the second action undoes the first.

## Main results

* `SatakeTheory.ModuleFibre.IsAction.convolve`: the convolution acts as its two colours in turn.
* `SatakeTheory.ModuleFibre.IsAction.cancel`: colours with trivial convolution are inverse.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat Limits
  AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsTheory LanglandsSpectral
open LanglandsTheory.UnitAssociative (steps stepsMap all surjective_all stepInert)

namespace SatakeTheory.ModuleFibre

/-- Where no colour acts before the colours are forgotten, the module part is kept. -/
theorem comp_forgetColours_of_act_eq_none {P Q : FactorisationOperad.{u + 1}}
    (f : withModule P 0 ⟶ withModule Q 0) (hf : ∀ a, f.act a = none) :
    f ≫ forgetColours Q 0 = forgetColours P 0 ≫ 𝟙 _ := by
  have h : ∀ a, (f ≫ forgetColours Q 0).act a = none := fun a => by
    refine Option.not_isSome_iff_eq_none.1 fun ha => ?_
    rcases (isSome_compAct f (forgetColours Q 0) a).1 ha with h | ⟨b, -, h⟩
    · exact nomatch (congrArg Option.isSome (hf a)).symm.trans h
    · exact nomatch h
  rw [Category.comp_id]
  exact hom_moduleObject_ext rfl (fun a => (h a).trans rfl) (funext fun i => Fin.elim0 i)
    fun a _ ha => nomatch (congrArg Option.isSome (h a)).symm.trans ha

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {K : SSet.{u + 1}}
  {m₀ : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (moduleObject 0)) : SSet)}
  {m a a' a'' : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
    (nerveEquiv.symm (moduleObject 1)) : SSet)}

include hG hL hA

/-- **A convolution at one label acts as its two colours in turn.** -/
theorem IsAction.convolve
    {d : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (steps 2)) : SSet)}
    {c c' c'' : K ⟶ (fibre (automorphicFamily.proj k H X)
      (nerveEquiv.symm (heckeObject 0).points) : SSet)}
    (hc : Carries (automorphicFamily.proj k H X) (stepInert (p := 1) 0) d c)
    (hc' : Carries (automorphicFamily.proj k H X) (stepInert (p := 1) 1) d c')
    (hc'' : Carries (automorphicFamily.proj k H X) (stepsMap (all 2) (surjective_all 1)) d c'')
    (hm : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ Fin.elim0) m₀ m)
    (h : IsAction χ hχ id c m a) (h' : IsAction χ hχ id c' a a')
    (h'' : IsAction χ hχ id c'' m a'') : AreNaturallyEquivalent a'' a' := by
  have := hA.1
  have hR := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  have hk := isCoCartesianEdge_keepColours (χ := χ) (hχ := hχ) hL hA
  have hf := identifiesFibre_forgetColours (χ := χ) (hχ := hχ) hG hL hA
  obtain ⟨b, hb⟩ := exists_isColoured hG hL hA (P := steps 2) d m₀
  obtain ⟨g, hg⟩ := exists_isColoured hG hL hA c m₀
  obtain ⟨g'', hg''⟩ := exists_isColoured hG hL hA c'' m₀
  obtain ⟨g', hg', h'⟩ := h'
  -- the first colour acts
  have h₁ : Carries _ (TwoColours.inert 0) b g :=
    IsPair.carries hA hR hk (hf _ 0) (comp_forgetColours_of_act_eq_none _ fun _ => rfl) hb hg hc
      (.id m₀)
  have h₂ := h₁.comp (h.carries_heckeMap hG hL hA hg hm)
  rw [← TwoColours.actFirst_comp_forgetKept] at h₂
  obtain ⟨b', hb'⟩ := exists_carries hA TwoColours.actFirst b
  have h₃ := hb'.of_target ((hb'.isPair hA hR hk (ψ := forgetColours _ 1) hc' hb.1 h₂).unique hA
    hR.1 (hf _ 1) hg')
  -- the convolution acts
  have h₄ : Carries _ TwoColours.join b g'' :=
    IsPair.carries hA hR hk (hf _ 0) (comp_forgetColours_of_act_eq_none _ fun _ => rfl) hb hg'' hc''
      (.id m₀)
  have h₅ := h₄.comp (h''.carries_heckeMap hG hL hA hg'' hm)
  rw [← TwoColours.actFirst_comp_actKept] at h₅
  exact h₅.unique hA (h₃.comp h')

/-- **The action of an inverse colour undoes that of the colour**: two colours whose convolution is
trivial act in turn as the identity. -/
theorem IsAction.cancel {BG : Prestack k}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S) {U : ℕ → (representationFamily X BG) _⦋0⦌ → Prop}
    (hU : IsUnitalAt (satakeFamily.proj hχ S)
      (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) U)
    {w : (fibre (representationFamily.proj X BG) (nerveEquiv.symm (steps 2)) : SSet.{u + 1}) _⦋0⦌}
    {v v' v'' : (fibre (representationFamily.proj X BG)
      (nerveEquiv.symm (heckeObject 0).points) : SSet.{u + 1}) _⦋0⦌}
    (hv : Carries (K := Δ[0]) (representationFamily.proj X BG) (stepInert (p := 1) 0)
      (SSet.const w) (SSet.const v))
    (hv' : Carries (K := Δ[0]) (representationFamily.proj X BG) (stepInert (p := 1) 1)
      (SSet.const w) (SSet.const v'))
    (hv'' : Carries (K := Δ[0]) (representationFamily.proj X BG)
      (stepsMap (all 2) (surjective_all 1)) (SSet.const w) (SSet.const v'')) (hu : U 0 v''.1)
    {c c' : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject 0).points) :
      SSet.{u + 1}) _⦋0⦌} (hc : c.1 = S.app _ v.1) (hc' : c'.1 = S.app _ v'.1)
    (hm : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ Fin.elim0) m₀ m)
    (h : IsAction χ hχ id (SSet.const c) m a) (h' : IsAction χ hχ id (SSet.const c') a a') :
    AreNaturallyEquivalent a' m := by
  have hR := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  have := hA.1
  have : Quasicategory (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (moduleObject.{u + 1} 1)) : SSet.{u + 1}) := quasicategory_fibre _ _
  have hSe (e) (he : IsCoCartesianEdge (representationFamily.proj X BG) e) :
      IsCoCartesianEdge (automorphicFamily.proj k H X) (S.app _ e) :=
    (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hR _).2
      (hS.choose_spec.1 e ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge
        (isCoCartesianFibration_representationFamily X BG) _).1 he))
  have key {P : FactorisationOperad.{u + 1}} {f : steps 2 ⟶ P}
      {v : (fibre (representationFamily.proj X BG) (nerveEquiv.symm P) : SSet.{u + 1}) _⦋0⦌}
      {c : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm P) : SSet.{u + 1}) _⦋0⦌}
      (hv : Carries (K := Δ[0]) (representationFamily.proj X BG) f (SSet.const w) (SSet.const v))
      (hc : c.1 = S.app _ v.1) : Carries (K := K) (automorphicFamily.proj k H X) f
        (SSet.const ((fibreMap S hS.choose _).app _ w)) (SSet.const c) := by
    obtain rfl : c = (fibreMap S hS.choose _).app _ v := Subtype.ext hc
    simpa only [SSet.const_comp, SSet.comp_const] using
      (hv.map hS.choose hSe).precomp (stdSimplex.isTerminalObj₀.from K)
  obtain ⟨a'', h''⟩ := exists_isAction hG hL hA id
    (SSet.const ((fibreMap S hS.choose _).app _ v'')) m
  exact (h.convolve hG hL hA (key hv hc) (key hv' hc') (key hv'' rfl) hm h' h'').symm.trans
    (h''.unit hG hL hA hS hU hu rfl hm)

end SatakeTheory.ModuleFibre
