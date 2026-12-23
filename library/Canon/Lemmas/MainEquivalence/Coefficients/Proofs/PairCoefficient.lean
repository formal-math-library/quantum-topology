import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.DatumBaseChange
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FreeAtlas
import Canon.Lemmas.MainEquivalence.Push.TypeMaps

/-!
# Coefficients along pairs of a line and a section

A bundle for the Levi subgroup and a function on the bundles of its type are pushed along a line
with a section. The coefficients of the push depend on the line and its section alone: over a base
along which two inverse images of the pair are isomorphic, so are those of the coefficients.

## Main results

* `MainEquivalence.TypePush.nonempty_coefficient_iso`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement DerivedGeometry
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open SatakeTheory.CoarseFunctor.Joint (derivedPullback)
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X P M G : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M] [GrpObj G] {π : P ⟶ M}
  [IsMonHom π] [IsAffineHom P.hom] [Flat P.hom] [LocallyOfFinitePresentation P.hom]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {j : P ⟶ G} [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {L : StackLine (bunStack X G)} {r : BunPoint X P ⥤ (squareRootGerbe L).obj}
  (i : r ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)
  {c : Contraction P} {c' : Contraction M} (hc' : c'.act = snd _ _) (hc : c.IsCompatible c' π)
  {V V₀ : BunPoint X M} (t : TypePush c' V V₀)
  {ψ₀ : ∀ E : BundlesOfType X π V₀, E.right.algebra}
  (hψ₀ : ∀ {E E' : BundlesOfType X π V₀} (m : E ⟶ E'), m.right.map (ψ₀ E) = ψ₀ E')
  {ψ : ∀ E : BundlesOfType X π V, E.right.algebra}
  (hψ : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')

include hc' hc hψ₀ in
/-- **The coefficients depend on the line and the section alone.** -/
theorem TypePush.nonempty_coefficient_iso (h : t.IsPullbackFunction c ψ ψ₀)
    [Algebra.Smooth k V.algebra] {b : BundlesOfType X π V}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj
      ((CoefficientDatum.ofRoots i V ψ hψ).point.obj b))]
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π V) b) (hs : b.hom.map.hom.toRingHom.Smooth)
    {A : CommAlgCat.{u} k} [Algebra.Smooth k A] {f g : V.algebra ⟶ A}
    (hfg : t.base ≫ f = t.base ≫ g)
    (θ : t.line.pullback (X ◁ (algSpec (.of k)).map f.op) ≅
      t.line.pullback (X ◁ (algSpec (.of k)).map g.op))
    (hθ : θ.hom.hom ≫ (t.sec.pullback _).toFun = (t.sec.pullback _).toFun) :
    Nonempty ((CoefficientDatum.ofRoots i V ψ hψ).coefficient b ⋙ derivedPullback f.hom ≅
      (CoefficientDatum.ofRoots i V ψ hψ).coefficient b ⋙ derivedPullback g.hom) := by
  obtain ⟨T, _, hT⟩ := exists_typePush hc' (t.base ≫ g)
    (t.line.pullback (X ◁ (algSpec (.of k)).map g.op))
  obtain ⟨p, -⟩ := hT (t.sec.pullback _)
  let V₂ : BunPoint X M := ⟨A, T⟩
  let t₂ : TypePush c' V₂ V₀ := ⟨_, _, t.base ≫ g, p⟩
  obtain ⟨ψ₂, hψ₂, h₂⟩ := t₂.exists_function hc hψ₀
  have key {e : V.algebra ⟶ A} (he : t.base ≫ e = t.base ≫ g)
      (θ : MapOver (X ◁ (algSpec (.of k)).map e.op) t₂.line t.line)
      (hθ : θ.hom ≫ t.sec.toFun = t₂.sec.toFun) :
      ∃ (b' : BundlesOfType X π V₂) (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj
        ((CoefficientDatum.ofRoots i V₂ ψ₂ hψ₂).point.obj b'))),
        IsFreeAtlas (BundlesOfType.toAlgebra X π V₂) b' ∧
          Nonempty ((CoefficientDatum.ofRoots i V₂ ψ₂ hψ₂).coefficient b' ≅
            (CoefficientDatum.ofRoots i V ψ hψ).coefficient b ⋙ derivedPullback e.hom) := by
    obtain ⟨m, rfl, hm⟩ := t.exists_hom hc' hc t₂ he θ hθ
    obtain ⟨b', hb', hf, -, hi⟩ := (CoefficientDatum.ofRootsHom i hψ hψ₂ m
      (hm ψ₀ ψ ψ₂ h h₂)).exists_coefficient_iso hb hs
    exact ⟨b', hb', hf, hi⟩
  obtain ⟨b₁, _, h₁, ⟨e₁⟩⟩ := key hfg ((MapOver.ofIso θ.symm).compOver (MapOver.ofPullback t.line _)
    (Category.id_comp _)) (by
      refine (Category.assoc _ _ _).trans ((congrArg (θ.inv.hom ≫ ·) hθ.symm).trans ?_)
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun e => e.hom ≫ _) θ.inv_hom_id).trans (Category.id_comp _)))
  obtain ⟨b₂, _, h₂, ⟨e₂⟩⟩ := key rfl (MapOver.ofPullback t.line _) rfl
  obtain ⟨e⟩ := CoefficientDatum.nonempty_coefficient_iso
    (D := CoefficientDatum.ofRoots i V₂ ψ₂ hψ₂) h₁ h₂
  exact ⟨e₁.symm ≪≫ e ≪≫ e₂⟩

end MainEquivalence
