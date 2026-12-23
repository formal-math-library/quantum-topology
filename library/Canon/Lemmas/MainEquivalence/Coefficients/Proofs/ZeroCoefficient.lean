import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.CoefficientMaps
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.DatumBaseChange
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.ZeroSectionCoefficient
import Canon.Lemmas.MainEquivalence.Punctured.Proofs.SmoothCovers
import Canon.Lemmas.MainEquivalence.Push.LocalTypes

/-!
# Coefficients that vanish at the section zero

Let `μ` be a dominant cocharacter, `P` its parabolic subgroup and `M` its Levi subgroup. The
coefficient of a crystal on the bundles for `G` at a section zero is a coefficient for `M` of its
constant term along `P`. So it vanishes where the constant terms do.

## Main results

* `MainEquivalence.CoefficientDatum.Hom.isZero_derivedPullback`: vanishing and base change.
* `MainEquivalence.TypePush.isZero_coefficient_zero`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open LanglandsTheory.BunPicard LanglandsStatement HopfAlgebra SatakeTheory.Parabolic TensorProduct
open DerivedGeometry SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open SatakeTheory.CoarseFunctor.Joint (derivedPullback directImage exponentialTwist)
open HopfAlgebra.BorelTorus PositiveGradedBialgebra

namespace MainEquivalence

section Complexes

theorem isZero_obj_of_iso {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {A : C ⥤ D} {B : C ⥤ E} {R : E ⥤ D} (e : A ≅ B ⋙ R)
    (hR : ∀ {M : E}, Limits.IsZero M → Limits.IsZero (R.obj M)) {F : C}
    (hF : Limits.IsZero (B.obj F)) : Limits.IsZero (A.obj F) :=
  (hR hF).of_iso (e.app F)

variable {k : Type u} [Field k] [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {A B C : CommAlgCat.{u} k}
  [Algebra.Smooth k A]

theorem isZero_derivedPullback_comp [Algebra.Smooth k B] [Algebra.Smooth k C]
    {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (hfg : f ≫ g = h)
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    (hK : Limits.IsZero ((derivedPullback h.hom).obj K)) :
    Limits.IsZero ((derivedPullback g.hom).obj ((derivedPullback f.hom).obj K)) := by
  subst hfg
  exact hK.of_iso ((Joint.derivedPullbackComp f.hom g.hom).app K)

theorem isZero_twisted_directImage [CharZero k] {A B : Type u} [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] [CommRing B] [Algebra k B] (f : A →ₐ[k] B) (ψ : B)
    {M : DerivedCategory (ModuleCat.{u} (differentialOperators k B))} (hM : Limits.IsZero M) :
    Limits.IsZero ((exponentialTwist (k := k) ψ ⋙ directImage f).obj M) := by
  have : (exponentialTwist (k := k) ψ).PreservesZeroMorphisms := inferInstance
  exact (directImage f).map_isZero ((exponentialTwist ψ).map_isZero hM)

end Complexes

section BaseChange

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X P M G : Over (Spec (.of k))} [GrpObj P] [GrpObj M] [GrpObj G] {π : P ⟶ M} [IsMonHom π]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {j : P ⟶ G} [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {L : StackLine (bunStack X G)} {D D' : CoefficientDatum π j L} [Algebra.Smooth k D.type.algebra]
  [Algebra.Smooth k D'.type.algebra]

/-- The inverse image of a coefficient along a base change of the data vanishes if the coefficients
of the base change do. -/
theorem CoefficientDatum.Hom.isZero_derivedPullback (m : D.Hom D') {b : BundlesOfType X π D.type}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj b))]
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π D.type) b) (hs : b.hom.map.hom.toRingHom.Smooth)
    {F : StableHomotopy (isStableCategory_halfTwisted L)}
    (h : ∀ (b' : BundlesOfType X π D'.type)
      [Algebra.Smooth k ((squareRootGerbe L).p.obj (D'.point.obj b'))],
      IsFreeAtlas (BundlesOfType.toAlgebra X π D'.type) b' →
        Limits.IsZero ((D'.coefficient b').obj F)) :
    Limits.IsZero ((derivedPullback m.type.map.hom).obj ((D.coefficient b).obj F)) := by
  obtain ⟨b', _, hb', -, ⟨e⟩⟩ := m.exists_coefficient_iso hb hs
  exact (h b' hb').of_iso (e.symm.app F)

end BaseChange

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

/-- **At the section zero** the coefficient vanishes where the constant terms do. -/
theorem TypePush.isZero_coefficient_of_isFreeAtlas {k H Λ : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    (hH : IsReductive k H) {P : BorelTorus k H Λ} {μ : Λ →+ ℤ} (hμ : P.IsDominant μ)
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {r' : AddMonoidAlgebra k Λ →ₐc[k] _ ⧸ (leviBorelTorus hH P μ).borel}
    (hr' : ∀ f, (leviBorelTorus hH P μ).productHom (r' f) = f ⊗ₜ[k] 1)
    {c : Contraction P.borelGroup} {c' : Contraction P.torusGroup}
    (hc : c.IsCompatible c' (groupMap r)) (hcμ : c.cocharacter =
      groupMap ((AddMonoidAlgebra.mapDomainBialgHom k μ).comp P.torusRestriction))
    {L : StackLine (bunStack X P.ambientGroup)}
    {rt : BunPoint X P.borelGroup ⥤ (squareRootGerbe L).obj}
    (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.borelInclusion)
    {V V₀ : BunPoint X P.torusGroup} [Algebra.Smooth k V.algebra] {t : TypePush c' V V₀}
    {ψ₀ : ∀ E : BundlesOfType X (groupMap r) V₀, E.right.algebra}
    {ψ : ∀ E : BundlesOfType X (groupMap r) V, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X (groupMap r) V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
    (h : t.IsPullbackFunction c ψ ψ₀) {b : BundlesOfType X (groupMap r) V}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj
      ((CoefficientDatum.ofRoots i V ψ hψ).point.obj b))]
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) V) b)
    (hψ₀ : ∀ {E E' : BundlesOfType X (groupMap r) V₀} (m : E ⟶ E'), m.right.map (ψ₀ E) = ψ₀ E')
    (ht : (t.sec.smul (v := ⟨V.algebra, t.line⟩) 0).toFun = t.sec.toFun)
    {e : BundlesOfType X (groupMap r') V} [Algebra.Smooth k e.right.algebra]
    (he : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r') V) e)
    {F : StableHomotopy (isStableCategory_halfTwisted L)}
    (hF : ∀ (p : BundlesOfType X (parabolicToLevi (innerAction P.torus) μ)
        ((inducedFunctor X (leviBorelTorus hH P μ).borelInclusion).obj e.right) ⥤
          (squareRootGerbe L).obj)
      (κ : p ⋙ (squareRootGerbeProj L).toFunctor ≅ StructuredArrow.proj _ _ ⋙
        inducedFunctor X (parabolicInclusion (innerAction P.torus) μ))
      (E : BundlesOfType X (parabolicToLevi (innerAction P.torus) μ) _)
      [Algebra.Smooth k (CoefficientDatum.untwisted _ p κ).type.algebra]
      [Algebra.Smooth k ((squareRootGerbe L).p.obj
        ((CoefficientDatum.untwisted _ p κ).point.obj E))],
      IsFreeAtlas (BundlesOfType.toAlgebra X (parabolicToLevi (innerAction P.torus) μ) _) E →
        E.hom.map.hom.toRingHom.Smooth →
          Limits.IsZero (((CoefficientDatum.untwisted _ p κ).coefficient E).obj F)) :
    Limits.IsZero (((CoefficientDatum.ofRoots i V ψ hψ).coefficient b).obj F) := by
  have h₁ := exists_leviSection hH hr hμ hr' hc hcμ
  obtain ⟨s, c₀, hs₀, h', hcs, hc₀'⟩ := h₁
  have h₁ := exists_towerFunction h' hψ₀
  obtain ⟨ψ₀', hψ₀', hstep⟩ := h₁
  have h₁ := t.exists_function hc₀' hψ₀'
  obtain ⟨ψ', -, h₂⟩ := h₁
  have h₁ := TypePush.exists_coefficient_iso_of_zero hH hμ hr hr' hcμ i hψ h hb hs₀ h' hc₀' hcs ht
    hstep h₂ he
  obtain ⟨p, κ, E, _, _, hE, ⟨e₂⟩⟩ := h₁
  have h₁ := hF p κ E hE (hE.smooth_levi (φ := P.torus) (l := μ))
  refine isZero_obj_of_iso e₂ ?_ h₁
  intro M hM
  exact isZero_twisted_directImage (B := (CoefficientDatum.untwisted _ p κ).type.algebra) _ _ hM

/-- **The coefficients at the section zero vanish** where the constant terms do. -/
theorem TypePush.isZero_coefficient_zero {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    (hH : IsReductive k H) {P : BorelTorus k H Λ} {μ : Λ →+ ℤ} (hμ : P.IsDominant μ)
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {r' : AddMonoidAlgebra k Λ →ₐc[k] _ ⧸ (leviBorelTorus hH P μ).borel}
    (hr' : ∀ f, (leviBorelTorus hH P μ).productHom (r' f) = f ⊗ₜ[k] 1)
    {c : Contraction P.borelGroup} {c' : Contraction P.torusGroup}
    (hc : c.IsCompatible c' (groupMap r)) (hcμ : c.cocharacter =
      groupMap ((AddMonoidAlgebra.mapDomainBialgHom k μ).comp P.torusRestriction))
    {L : StackLine (bunStack X P.ambientGroup)}
    {rt : BunPoint X P.borelGroup ⥤ (squareRootGerbe L).obj}
    (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.borelInclusion)
    {V V₀ : BunPoint X P.torusGroup} [Algebra.Smooth k V.algebra] {t : TypePush c' V V₀}
    {ψ₀ : ∀ E : BundlesOfType X (groupMap r) V₀, E.right.algebra}
    {ψ : ∀ E : BundlesOfType X (groupMap r) V, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X (groupMap r) V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
    (h : t.IsPullbackFunction c ψ ψ₀) {b : BundlesOfType X (groupMap r) V}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj
      ((CoefficientDatum.ofRoots i V ψ hψ).point.obj b))]
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) V) b)
    (hs : b.hom.map.hom.toRingHom.Smooth)
    (hψ₀ : ∀ {E E' : BundlesOfType X (groupMap r) V₀} (m : E ⟶ E'), m.right.map (ψ₀ E) = ψ₀ E')
    {ℓ : BunPoint X (lineUnits k)} [Algebra.Smooth k ℓ.algebra]
    {z : (⟨V.algebra, t.line⟩ : BunPoint X (lineUnits k)) ⟶ ℓ} {s₀ : SectionOfLine ℓ.torsor}
    (hz : z.torsor.hom ≫ t.sec.toFun = (s₀.smul 0).toFun)
    {F : StableHomotopy (isStableCategory_halfTwisted L)}
    (hF : ∀ {V' : BunPoint X P.torusGroup} [Algebra.Smooth k V'.algebra] (n : V ⟶ V')
      {g : ℓ.algebra ⟶ V'.algebra} (_ : z.map ≫ g = n.map) (e : BundlesOfType X (groupMap r') V')
      [Algebra.Smooth k e.right.algebra]
      (p : BundlesOfType X (parabolicToLevi (innerAction P.torus) μ)
        ((inducedFunctor X (leviBorelTorus hH P μ).borelInclusion).obj e.right) ⥤
          (squareRootGerbe L).obj)
      (κ : p ⋙ (squareRootGerbeProj L).toFunctor ≅ StructuredArrow.proj _ _ ⋙
        inducedFunctor X (parabolicInclusion (innerAction P.torus) μ))
      (E : BundlesOfType X (parabolicToLevi (innerAction P.torus) μ) _)
      [Algebra.Smooth k (CoefficientDatum.untwisted _ p κ).type.algebra]
      [Algebra.Smooth k ((squareRootGerbe L).p.obj
        ((CoefficientDatum.untwisted _ p κ).point.obj E))],
      IsFreeAtlas (BundlesOfType.toAlgebra X (parabolicToLevi (innerAction P.torus) μ) _) E →
        E.hom.map.hom.toRingHom.Smooth →
          Limits.IsZero (((CoefficientDatum.untwisted _ p κ).coefficient E).obj F)) :
    Limits.IsZero ((derivedPullback z.map.hom).obj
      (((CoefficientDatum.ofRoots i V ψ hψ).coefficient b).obj F)) := by
  refine isZero_of_forall_derivedPullback fun p => ?_
  have h₁ := exists_baseChange_isFreeAtlas (isReductive_levi hH P μ) (P := leviBorelTorus hH P μ)
    hr' V z.map p
  obtain ⟨V', hV', n, g, e, he, hn, hg, hp, hb'⟩ := h₁
  have h₁ := exists_pullback_zero z hz g hn
  obtain ⟨L', y, s', hy, hs'⟩ := h₁
  refine ⟨V'.algebra, hV', g, hg, hp, ?_⟩
  have h₁ := h.exists_baseChange hψ n y hy
  obtain ⟨ψ', hψ', hn', h'⟩ := h₁
  have h₁ := (CoefficientDatum.ofRootsHom (M := P.torusGroup) i hψ hψ' n hn').isZero_derivedPullback
    (F := F) hb hs fun b' _ hb₁ => TypePush.isZero_coefficient_of_isFreeAtlas hH hμ hr hr' hc hcμ i
      hψ' h' hb₁ hψ₀ hs' hb' fun p κ E _ _ => hF n hn e p κ E
  exact isZero_derivedPullback_comp hn h₁

end MainEquivalence

end
