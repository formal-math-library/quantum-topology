import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FramedCoefficients
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CentralRoots
import Canon.Lemmas.MainEquivalence.LeviTwist.Proofs.HalfTwistedCoefficients
import Canon.Lemmas.MainEquivalence.Push.CentralPushes
import Canon.Lemmas.MainEquivalence.Push.PushedGlueings

/-!
# Hecke functors of central coweights move the type of a coefficient

Let `κ` be a coweight that is orthogonal to the roots, `x` a point of the curve and `T'` the bundle
for the maximal torus that is the push of `T` by `κ` along the section of a line whose only zero is
`x`. The Hecke functor at `x` of the representation of weight `κ` of the dual group takes the
coefficients of type `T` to those of type `T'`, and the one of weight `-κ` takes them back.

## Main results

* `MainEquivalence.TypePush.exists_regluedCoefficients`: both coefficients are those at bundles that
  a loop makes of each other.
* `SatakeTheory.MainEquivalence.nonempty_actionAtPoint_coefficient_iso`
* `SatakeTheory.MainEquivalence.nonempty_actionAtPoint_coefficient_iso_of_neg`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement CartesianMonoidalCategory
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke MonoidalCategory
  LanglandsSatake LanglandsTheory.BunPicard Opposite HopfAlgebra.BorelTorus
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.Prestack (QCoh)
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence MainEquivalence
open SatakeTheory.PointFibre (ratPoint)
open scoped TensorProduct

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

namespace MainEquivalence

open scoped MonObj in
/-- **Coefficients of a type and of its push** along a central coweight and a point are those at a
bundle and at the bundle that a loop makes of it. -/
theorem TypePush.exists_regluedCoefficients {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] (hH : IsReductive k H)
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {y : testScheme (CommAlgCat.of k k) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint y))} (ht : IsUniformizerAt (ratPoint y) t)
    {κ : Λ →+ ℤ} {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {c : Contraction P.borelGroup} (hc₀ : c.act = snd _ _) (hc : c.cocharacter =
      groupMap ((AddMonoidAlgebra.mapDomainBialgHom k κ).comp P.torusRestriction))
    {c' : Contraction P.torusGroup} (hc' : c'.act = snd _ _) (hcc : c.IsCompatible c' (groupMap r))
    {T T' : SchemeTorsor P.torusGroup (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    (p : TypePush c' ⟨.of k k, T⟩ ⟨.of k k, T'⟩) (hp : p.sec.HasZeros fun _ : Fin 1 => y)
    {L : StackLine (bunStack X P.ambientGroup)}
    {rt : BunPoint X P.borelGroup ⥤ (squareRootGerbe L).obj}
    (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.borelInclusion)
    {ψ : ∀ E : BundlesOfType X (groupMap r) ⟨.of k k, T⟩, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X (groupMap r) ⟨.of k k, T⟩} (m : E ⟶ E'),
      m.right.map (ψ E) = ψ E')
    {ψ' : ∀ E : BundlesOfType X (groupMap r) ⟨.of k k, T'⟩, E.right.algebra}
    (hψ' : ∀ {E E' : BundlesOfType X (groupMap r) ⟨.of k k, T'⟩} (m : E ⟶ E'),
      m.right.map (ψ' E) = ψ' E')
    (h : p.IsPullbackFunction c ψ ψ')
    {b : BundlesOfType X (groupMap r) ⟨.of k k, T⟩} [Algebra.Smooth k
      ((squareRootGerbe L).p.obj ((CoefficientDatum.ofRoots i ⟨.of k k, T⟩ ψ hψ).point.obj b))]
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) ⟨.of k k, T⟩) b)
    {b' : BundlesOfType X (groupMap r) ⟨.of k k, T'⟩} [Algebra.Smooth k
      ((squareRootGerbe L).p.obj ((CoefficientDatum.ofRoots i ⟨.of k k, T'⟩ ψ' hψ').point.obj b'))]
    (hb' : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) ⟨.of k k, T'⟩) b') :
    ∃ (E : OffPoint (hopfGroup k H) (pointCover ht)) (_ : Algebra.Smooth k E.algebra)
      (_ : RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra 1)) (φ : E.algebra),
      (∀ (z : RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra 1))
        [Algebra.Smooth k ((squareRootGerbe L).p.obj z.point)], Nonempty
          ((CoefficientDatum.ofRoots i ⟨.of k k, T⟩ ψ hψ).coefficient b ≅ z.coefficient φ ⋙
            Joint.exponentialTwist 0 ⋙ Joint.directImage (Algebra.ofId k E.algebra))) ∧
      ∀ (z : RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra
          (constantLoop k H E.algebra (P.loopPoint κ)⁻¹)))
        [Algebra.Smooth k ((squareRootGerbe L).p.obj z.point)], Nonempty
          ((CoefficientDatum.ofRoots i ⟨.of k k, T'⟩ ψ' hψ').coefficient b' ≅ z.coefficient φ ⋙
            Joint.exponentialTwist 0 ⋙ Joint.directImage (Algebra.ofId k E.algebra)) := by
  have : IsIso p.base := by
    rw [show p.base = 𝟙 (CommAlgCat.of k k) from CommAlgCat.hom_ext (Subsingleton.elim _ _)]
    infer_instance
  -- a free atlas of type `T'` over a polynomial algebra is the push of one of type `T`
  have hV : Function.Bijective (algebraMap k (CommAlgCat.of k k)) := Function.bijective_id
  have h₁ := exists_isFreeAtlas_borel_constant hH P hr
    (V := (⟨.of k k, T'⟩ : BunPoint X P.torusGroup)) hV
  obtain ⟨u', n, x, hx, hu'⟩ := h₁
  have h₂ := exists_iso_mvPolynomial_of_bijective hx hV
  have h₃ := p.exists_push_of_central hc₀ hc' hcc u'
  obtain ⟨σ'⟩ := h₂
  obtain ⟨u, q, hq⟩ := h₃
  have hu := q.isFreeAtlas_of_central hc₀ hc' hcc hu'
  let σ : u.right.algebra ≅ CommAlgCat.of k (MvPolynomial (Fin n) k) := (asIso q.base).symm ≪≫ σ'
  -- the induced bundles have frames, and a loop makes one of the other
  have h₄ := q.exists_offPoint_hom ht hH hr hc hp
  rw [pow_one] at h₄
  obtain ⟨d, d', m', hm'⟩ := h₄
  have h₅ := d.offPoint.exists_hom_move_one (loopSection_one (H := H) u.right.algebra)
  obtain ⟨m, hm⟩ := h₅
  let e (b : BunPoint X P.borelGroup) := (bunStack X P.ambientGroup).p.mapIso (i.app b)
  have : Algebra.Smooth k (CommAlgCat.of k (MvPolynomial (Fin n) k)) :=
    (isMonomialBasis_mvPolynomial (Fin n) k).smooth
  have hE : Algebra.Smooth k d.offPoint.algebra := .of_equiv (CommAlgCat.algEquivOfIso σ.symm)
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj
      ((CoefficientDatum.ofRoots i ⟨.of k k, T⟩ ψ hψ).point.obj u)) :=
    .of_equiv (CommAlgCat.algEquivOfIso (e u.right ≪≫ σ).symm)
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj
      ((CoefficientDatum.ofRoots i ⟨.of k k, T'⟩ ψ' hψ').point.obj u')) :=
    .of_equiv (CommAlgCat.algEquivOfIso (e u'.right ≪≫ σ').symm)
  have i₁ := CoefficientDatum.nonempty_coefficient_iso
    (D := .ofRoots i ⟨.of k k, T⟩ ψ hψ) hb hu
  have i₂ := CoefficientDatum.nonempty_coefficient_iso
    (D := .ofRoots i ⟨.of k k, T'⟩ ψ' hψ') hb' hu'
  refine ⟨d.offPoint, hE, ?_, ψ u, fun z hz => ?_, fun z hz => ?_⟩
  · exact
      { point := rt.obj u.right
        glueing := .ofHom (𝟙 d.offPoint) ((Glueing.ofFrame (C := pointCover ht)
          ((inducedFunctor X P.borelInclusion).obj u.right) d.hom d.hom_proj).reframe 1
            (by rw [MonObj.comp_one, loopSection_one]; rfl))
        hom := i.inv.app u.right
        isIso := (e u.right).isIso_inv }
  · have i₃ := z.nonempty_coefficient_iso_ofRoots i hψ σ m (hm ▸ IsIso.id d.offPoint.algebra)
      (congrArg (fun φ => φ (ψ u)) hm)
    exact i₁.elim fun i₁ => i₃.elim fun i₃ => ⟨i₁ ≪≫ i₃⟩
  · have i₃ := z.nonempty_coefficient_iso_ofRoots i hψ' σ' m' (hm' ▸ hq)
      ((congrArg (fun φ => φ (ψ' u')) hm').trans (h u u' q).symm)
    exact i₂.elim fun i₂ => i₃.elim fun i₃ => ⟨i₂ ≪≫ i₃⟩

end MainEquivalence

namespace SatakeTheory.MainEquivalence

/-- **The Hecke functor of a central coweight moves the type of a coefficient**: let `κ` be a
coweight that is orthogonal to the roots and `T'` the push of `T` by `κ` at a point. The Hecke
functor at this point of the representation of weight `κ` takes the coefficient of type `T` to that
of type `T'`. -/
theorem nonempty_actionAtPoint_coefficient_iso {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] (hH : IsReductive k H)
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hHd : IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)] {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {L : StackLine (bunStack X P.toBorelTorus.ambientGroup)} {χ : RatioFamily.{u, u + 1} L}
    {hχ : IsDetRatio χ} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (ha : IsColourValue hS.1 hG a) {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
    (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (O : RepresentationSheaf X η) {κ : Λ →+ ℤ}
    (hw : ∀ hM, IsSimpleOfWeightAt P.toBorelTorus ((S ≫ (automorphicFamily k H X).ι).app _
      ((fromSpreadSheaves X BG 0).app _ O.1).1) hM (x ⟨0⟩) κ)
    (hκ : ∀ α ∈ P.positiveRoots, κ α = 0)
    -- the push along `κ`
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {c : Contraction P.toBorelTorus.borelGroup} (hc₀ : c.act = snd _ _) (hc : c.cocharacter =
      groupMap ((AddMonoidAlgebra.mapDomainBialgHom k κ).comp P.toBorelTorus.torusRestriction))
    {c' : Contraction P.toBorelTorus.torusGroup} (hc' : c'.act = snd _ _)
    (hcc : c.IsCompatible c' (groupMap r))
    {T T' : SchemeTorsor P.toBorelTorus.torusGroup (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    (p : TypePush c' ⟨.of k k, T⟩ ⟨.of k k, T'⟩) (hp : p.sec.HasZeros fun _ : Fin 1 => x ⟨0⟩)
    -- the coefficients
    {rt : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj}
    (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.toBorelTorus.borelInclusion)
    {ψ : ∀ E : BundlesOfType X (groupMap r) ⟨.of k k, T⟩, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X (groupMap r) ⟨.of k k, T⟩} (m : E ⟶ E'),
      m.right.map (ψ E) = ψ E')
    {ψ' : ∀ E : BundlesOfType X (groupMap r) ⟨.of k k, T'⟩, E.right.algebra}
    (hψ' : ∀ {E E' : BundlesOfType X (groupMap r) ⟨.of k k, T'⟩} (m : E ⟶ E'),
      m.right.map (ψ' E) = ψ' E')
    (h : p.IsPullbackFunction c ψ ψ')
    {b : BundlesOfType X (groupMap r) ⟨.of k k, T⟩} [Algebra.Smooth k
      ((squareRootGerbe L).p.obj ((CoefficientDatum.ofRoots i ⟨.of k k, T⟩ ψ hψ).point.obj b))]
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) ⟨.of k k, T⟩) b)
    {b' : BundlesOfType X (groupMap r) ⟨.of k k, T'⟩} [Algebra.Smooth k
      ((squareRootGerbe L).p.obj ((CoefficientDatum.ofRoots i ⟨.of k k, T'⟩ ψ' hψ').point.obj b'))]
    (hb' : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) ⟨.of k k, T'⟩) b') :
    Nonempty (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
        (actionAtPoint a x O.1) ⋙ (CoefficientDatum.ofRoots i ⟨.of k k, T⟩ ψ hψ).coefficient b ≅
      (CoefficientDatum.ofRoots i ⟨.of k k, T'⟩ ψ' hψ').coefficient b') := by
  have h₀ := LanglandsTheory.LoopFamilies.exists_uniformizer (ratPoint (x ⟨0⟩))
  obtain ⟨t, ht⟩ := h₀
  have h₁ := p.exists_regluedCoefficients hH ht hr hc₀ hc hc' hcc hp i hψ hψ' h hb hb'
  obtain ⟨E, hE, c₀, φ, H₁, H₂⟩ := h₁
  have h₂ := exists_regluedRoots_of_central hH hHd hdual hη hS ha ht 𝒜 F hL O hw hκ c₀ (𝟙 E.algebra)
    (mul_one _)
  obtain ⟨z, _, z', _, e⟩ := h₂
  exact (H₁ z).elim fun e₁ => (H₂ z').elim fun e₂ => (e φ).elim fun e =>
    ⟨Functor.isoWhiskerLeft _ e₁ ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e _ ≪≫ e₂.symm⟩

/-- **The Hecke functor of a central coweight moves the type of a coefficient back**: that of the
representation of weight `-κ` takes the coefficient of type `T'` to that of type `T`. -/
theorem nonempty_actionAtPoint_coefficient_iso_of_neg {k H : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] (hH : IsReductive k H)
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hHd : IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)] {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {L : StackLine (bunStack X P.toBorelTorus.ambientGroup)} {χ : RatioFamily.{u, u + 1} L}
    {hχ : IsDetRatio χ} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (ha : IsColourValue hS.1 hG a) {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
    (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (O : RepresentationSheaf X η) {κ : Λ →+ ℤ}
    (hw : ∀ hM, IsSimpleOfWeightAt P.toBorelTorus ((S ≫ (automorphicFamily k H X).ι).app _
      ((fromSpreadSheaves X BG 0).app _ O.1).1) hM (x ⟨0⟩) (-κ))
    (hκ : ∀ α ∈ P.positiveRoots, κ α = 0)
    -- the push along `κ`
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {c : Contraction P.toBorelTorus.borelGroup} (hc₀ : c.act = snd _ _) (hc : c.cocharacter =
      groupMap ((AddMonoidAlgebra.mapDomainBialgHom k κ).comp P.toBorelTorus.torusRestriction))
    {c' : Contraction P.toBorelTorus.torusGroup} (hc' : c'.act = snd _ _)
    (hcc : c.IsCompatible c' (groupMap r))
    {T T' : SchemeTorsor P.toBorelTorus.torusGroup (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    (p : TypePush c' ⟨.of k k, T⟩ ⟨.of k k, T'⟩) (hp : p.sec.HasZeros fun _ : Fin 1 => x ⟨0⟩)
    -- the coefficients
    {rt : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj}
    (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.toBorelTorus.borelInclusion)
    {ψ : ∀ E : BundlesOfType X (groupMap r) ⟨.of k k, T⟩, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X (groupMap r) ⟨.of k k, T⟩} (m : E ⟶ E'),
      m.right.map (ψ E) = ψ E')
    {ψ' : ∀ E : BundlesOfType X (groupMap r) ⟨.of k k, T'⟩, E.right.algebra}
    (hψ' : ∀ {E E' : BundlesOfType X (groupMap r) ⟨.of k k, T'⟩} (m : E ⟶ E'),
      m.right.map (ψ' E) = ψ' E')
    (h : p.IsPullbackFunction c ψ ψ')
    {b : BundlesOfType X (groupMap r) ⟨.of k k, T⟩} [Algebra.Smooth k
      ((squareRootGerbe L).p.obj ((CoefficientDatum.ofRoots i ⟨.of k k, T⟩ ψ hψ).point.obj b))]
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) ⟨.of k k, T⟩) b)
    {b' : BundlesOfType X (groupMap r) ⟨.of k k, T'⟩} [Algebra.Smooth k
      ((squareRootGerbe L).p.obj ((CoefficientDatum.ofRoots i ⟨.of k k, T'⟩ ψ' hψ').point.obj b'))]
    (hb' : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) ⟨.of k k, T'⟩) b') :
    Nonempty (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
        (actionAtPoint a x O.1) ⋙ (CoefficientDatum.ofRoots i ⟨.of k k, T'⟩ ψ' hψ').coefficient b' ≅
      (CoefficientDatum.ofRoots i ⟨.of k k, T⟩ ψ hψ).coefficient b) := by
  have hl : (P.loopPoint (-κ))⁻¹ * (P.loopPoint κ)⁻¹ = 1 := by
    rw [← mul_inv_rev, ← P.loopPoint_add, add_neg_cancel, loopPoint_zero_eq_one, inv_one]
  have h₀ := LanglandsTheory.LoopFamilies.exists_uniformizer (ratPoint (x ⟨0⟩))
  obtain ⟨t, ht⟩ := h₀
  have h₁ := p.exists_regluedCoefficients hH ht hr hc₀ hc hc' hcc hp i hψ hψ' h hb hb'
  obtain ⟨E, hE, c₀, φ, H₁, H₂⟩ := h₁
  have h₂ := exists_regluedRoots_of_central hH hHd hdual hη hS ha ht 𝒜 F hL O hw
    (fun α hα => neg_eq_zero.2 (hκ α hα)) c₀ (𝟙 E.algebra)
    (g := constantLoop k H E.algebra (P.loopPoint κ)⁻¹) (g' := 1)
    ((map_mul ((loopGroupPresheaf k H).map _).hom _ _).symm.trans ((congrArg (constantLoop k H _)
      hl).trans (map_one ((loopGroupPresheaf k H).map _).hom)))
  obtain ⟨z, _, z', _, e⟩ := h₂
  exact (H₂ z).elim fun e₁ => (H₁ z').elim fun e₂ => (e φ).elim fun e =>
    ⟨Functor.isoWhiskerLeft _ e₁ ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e _ ≪≫ e₂.symm⟩

end SatakeTheory.MainEquivalence

end
