import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.OfType
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.RadicalTwists
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.SupportedCoefficient
import Canon.Lemmas.MainEquivalence.Contraction.GerbeParts
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.VanishingCrystals
import Canon.Lemmas.MainEquivalence.Truncation.OpenParts
import Canon.MainEquivalence.LinePush

/-!
# Coefficients and functions on the support

The coefficient of a crystal along the bundles of a given type is its integral against the
exponential of a function on these bundles. It depends only on the values of the function at the
points over the ground field of the support of the crystal, naturally in the crystal.

## Main results

* `MainEquivalence.CoefficientDatum.nonempty_coefficient_iso_of_support`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry
open LanglandsTheory.BunPicard LanglandsStatement
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open SatakeTheory.CoarseFunctor.Joint (chartComplex directImage exponentialTwist exponentialTwistAdd)

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X B T G : Over (Spec (CommRingCat.of k))} [GrpObj B] [GrpObj T] [GrpObj G]
  {π : B ⟶ T} [IsMonHom π] [IsAffineHom T.hom] [Flat T.hom] [LocallyOfFinitePresentation T.hom]
  {j : B ⟶ G} [IsMonHom j] [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {L : StackLine (bunStack X G)} {r : BunPoint X B ⥤ (squareRootGerbe L).obj}
  (i : r ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j) {V : BunPoint X T}
  {ψ ψ' : ∀ E : BundlesOfType X π V, E.right.algebra}
  (hψ : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
  (hψ' : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ' E) = ψ' E')
  {U : ObjectProperty (bunStack X G).obj} (hU : (bunStack X G).IsOpenPart U)

include hU

/-- **Coefficients depend only on the function at the points of the support.** -/
theorem CoefficientDatum.nonempty_coefficient_iso_of_support
    (hE : ∀ E : BundlesOfType X π V, Function.Bijective (algebraMap k E.right.algebra) →
      ¬ U ((inducedFunctor X j).obj E.right) → ψ E = ψ' E)
    [Algebra.Smooth k V.algebra] {b : BundlesOfType X π V}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj
      ((CoefficientDatum.ofRoots i V ψ hψ).point.obj b))]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj
      ((CoefficientDatum.ofRoots i V ψ' hψ').point.obj b))] :
    Nonempty ((vanishingHalfTwisted L U).ι ⋙ (CoefficientDatum.ofRoots i V ψ hψ).coefficient b ≅
      (vanishingHalfTwisted L U).ι ⋙ (CoefficientDatum.ofRoots i V ψ' hψ').coefficient b) := by
  let w := r.obj b.right
  let A := (squareRootGerbe L).p.obj w
  let τ : b.right.algebra →ₐ[k] A := (i.inv.app b.right).map.hom
  have : Algebra.Smooth k A := ‹_›
  have : Algebra.FiniteType k A := inferInstance
  obtain ⟨I, hI⟩ := (hU.squareRootGerbe L).exists_ideal w
  have hδ : τ (ψ b) - τ (ψ' b) ∈ I.radical := by
    refine FurtherNotions.WeightFiltration.exists_pow_mem_of_forall_point (K := k) fun q hq ↦ ?_
    obtain ⟨y, g, hy, hg⟩ := ClassicalPrestack.exists_point (X := bunStack X B) b.right (q.comp τ)
    let E : BundlesOfType X π V := StructuredArrow.mk (b.hom ≫ (inducedFunctor X π).map g)
    let m : b ⟶ E := StructuredArrow.homMk g rfl
    have h : ψ E = ψ' E := by
      refine hE E hy fun hUE ↦ ?_
      have h₁ := (hI (r.obj y) (r.map g)).1 (hU.of_hom (i.inv.app y) hUE)
      have h₂ : I.map ((squareRootGerbe L).p.map (r.map g)).hom = ⊥ := by
        refine (Ideal.map_eq_bot_iff_le_ker _).2 fun t ht ↦ ?_
        let s : b.right.algebra := (i.hom.app b.right).map.hom t
        have hs : τ s = t := ConcreteCategory.congr_hom
          (congrArg BunPoint.Hom.map (i.hom_inv_id_app b.right)) t
        have h₃ : ((squareRootGerbe L).p.map (r.map g)).hom (τ s) =
            (i.inv.app y).map.hom (g.map.hom s) := ConcreteCategory.congr_hom
          (congrArg BunPoint.Hom.map (i.inv.naturality g).symm) s
        have h₄ : g.map.hom s = 0 :=
          (hg s).trans ((congrArg _ ((congrArg q hs).trans (hq t ht))).trans (map_zero _))
        exact (congrArg _ hs.symm).trans (h₃.trans ((congrArg _ h₄).trans (map_zero _)))
      have : Nontrivial ((inducedFunctor X j).obj y).algebra := hy.1.nontrivial
      have : Nontrivial ((squareRootGerbe L).p.obj (r.obj y)) :=
        RingHom.domain_nontrivial (i.hom.app y).map.hom.toRingHom
      exact bot_ne_top (h₂.symm.trans h₁)
    rw [← hψ m, ← hψ' m] at h
    exact (map_sub q _ _).trans (sub_eq_zero.2 (hy.1 ((hg _).symm.trans (h.trans (hg _)))))
  obtain ⟨e⟩ := nonempty_exponentialTwist_iso_of_mem_radical (k := k) hδ
  let P := (vanishingHalfTwisted L U).ι ⋙ ofHalfTwisted L ⋙ chartComplex w
  let K := (supportedComplexes (k := k) I).lift P fun F ↦
    supportedComplexes_chartComplex (fun v g h ↦ (hI v g).2 h) F.property
  let e' : P ⋙ exponentialTwist (τ (ψ b)) ≅ P ⋙ exponentialTwist (τ (ψ' b)) :=
    Functor.isoWhiskerLeft P (eqToIso (congrArg exponentialTwist
      (sub_add_cancel (τ (ψ b)) (τ (ψ' b))).symm) ≪≫ (exponentialTwistAdd _ _).symm) ≪≫
        Functor.isoWhiskerRight (Functor.isoWhiskerLeft K e) (exponentialTwist (τ (ψ' b)))
  exact ⟨Functor.isoWhiskerRight e' (directImage _)⟩

end MainEquivalence

end
