import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.NoConstantTerm
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.ZeroCoefficient
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.FiniteOrderBounds
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.UntwistedArrows
import Canon.Lemmas.MainEquivalence.Push.BorelDegree
import Canon.Lemmas.MainEquivalence.Push.UniversalSectionData
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PuncturedCoefficients
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PuncturedImages
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.ClassesOfLines
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.CoefficientAtZeros
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.IntegralBounds

/-!
# Bounds near the lines of high degree

A crystal on the stack of line bundles is the universal target of invariant arrows from sheaves on
tuples of points. If one of these sheaves gives, at the ordered zeros of sections, the coefficients
of a half-twisted crystal that has no constant terms, the crystal is bounded above near the lines
whose degree is the number of points. If the coefficients are multiplied with a product of lines at
the zeros, this holds after a twist by the corresponding class on the stack of lines.

## Main results

* `MainEquivalence.isLE_restrictToLine`: the bound at a line with a universal section.
* `MainEquivalence.exists_forall_isLENearDegree`: the bound near the lines of a degree.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open LanglandsTheory.BunPicard LanglandsStatement HopfAlgebra SatakeTheory.Parabolic TensorProduct
open DerivedGeometry LanglandsSpectral SatakeTheory SatakeTheory.CoarseFunctor
open SatakeTheory.MainEquivalence
open SatakeTheory.Tori (entryPoint)
open DerivedGeometry.Prestack (schemeDeRham isStableCategory_qcoh SheafClasses pullbackClass)
open SatakeTheory.CoarseFunctor.Joint (derivedPullback moduleCrystal isLE_inv_hoTensor)
open HopfAlgebra.BorelTorus PositiveGradedBialgebra

namespace MainEquivalence

section Line

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X P M G : Over (Spec (.of k))} [GrpObj P] [GrpObj M] [GrpObj G] {π : P ⟶ M} [IsMonHom π]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {j : P ⟶ G} [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {L : StackLine (bunStack X G)} {r : BunPoint X P ⥤ (squareRootGerbe L).obj}
  (i : r ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)
  {c : Contraction P} {c' c₁ : Contraction M} {V V₀ : BunPoint X M}
  {ψ₀ : ∀ E : BundlesOfType X π V₀, E.right.algebra}
  {F : StableHomotopy (isStableCategory_halfTwisted L)} {q : ℤ}
  {l₀ : SheafClasses ((schemeDeRham k).obj X)} [IsDomain V.algebra] [Algebra.Smooth k V.algebra]
  {t : TypePush c' V V₀} (ht : t.HasUniversalPush π c₁) {n : ℕ} {x : Fin n → V.algebra}
  {e : Fin n} (he : x e ≠ 0) {ψ : ∀ E : BundlesOfType X π V, E.right.algebra}
  (hψ : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
  (h : t.IsPullbackFunction c ψ ψ₀) {b : BundlesOfType X π V} [Algebra.Smooth k
    ((squareRootGerbe L).p.obj ((CoefficientDatum.ofRoots i V ψ hψ).point.obj b))]
  (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π V) b) {r' : ℕ} {y : Fin r' → b.right.algebra}
  (hy : BunUnipotent.IsFreeExtension b.hom.map y)

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {I : Type*} {ι : I → Type u}
  [∀ j, Fintype (ι j)] {N : ∀ j, TupleSheaf X (ι j)}
  {Q : sheafColours (bunStack X (lineUnits k)).deRham}
  {τ : ∀ j, (N j).obj ⟶ (colourPullback (divisorOfTuple X (ι j))).obj Q}
  (hτ : IsUniversalInvariant (fun j => (N j).onArrows fun σ =>
    colourPullback_of_comp (tuplesDiagonal_divisorOfTuple σ)) τ)
  {Q' : StableHomotopy (isStableCategory_qcoh (bunStack X (lineUnits k)).deRham)}
  (β : (toSheafColours _).obj Q' ≅ Q) {ℓ : BunPoint X (lineUnits k)} [Algebra.Smooth k ℓ.algebra]
  (hℓ : (bunStack X (lineUnits k)).HasInfinitesimalLifting ℓ) {l : I}
  (hl : ∀ l', Fintype.card (ι l') = Fintype.card (ι l) → l' = l)
  (hd : HasFibreDegree (S := (algSpec (.of k)).obj (op ℓ.algebra))
    (ℓ.torsor.associatedBundle (FDComod.character k (1 : ℤ))) (Fintype.card (ι l)))
  (hN : IsZerosCoefficient i c c' c₁ ψ₀ (N l) F q l₀) {m : ℓ ⟶ ⟨V.algebra, t.line⟩}
  (hm : IsUniversalSection m t.sec) (hx : IsSectionCoordinates m t.sec x)
  {E : (SheafClasses (bunStack X (lineUnits k)).deRham)ˣ}
  (hE : pullbackClass (divisorOfTuple X (ι l)) E.val = ∏ i, pullbackClass (entryPoint X i) l₀)

include ht he h hb hy hτ β hℓ hl hd hN hm hx hE

/-- **Bounds at a line** from the coefficient of the universal section, if it vanishes at the
section zero. -/
theorem isLE_restrictToLine [IsDomain ℓ.algebra] [IsAffineHom P.hom] [Flat P.hom]
    [LocallyOfFinitePresentation P.hom] (hn : 2 ≤ n) (hc' : c'.act = snd _ _)
    (hc : c.IsCompatible c' π)
    (hψ₀ : ∀ {E E' : BundlesOfType X π V₀} (m : E ⟶ E'), m.right.map (ψ₀ E) = ψ₀ E')
    {f₀ : V₀.algebra ⟶ ℓ.algebra} (hf₀ : f₀ ≫ m.map = t.base)
    {z : (⟨V.algebra, t.line⟩ : BunPoint X (lineUnits k)) ⟶ ℓ} (hmz : m ≫ z = 𝟙 ℓ)
    {s₀ : SectionOfLine ℓ.torsor} (hz : z.torsor.hom ≫ t.sec.toFun = (s₀.smul 0).toFun)
    {a : ℤ} (ha : (((CoefficientDatum.ofRoots i V ψ hψ).coefficient b).obj F).IsLE a)
    (h₀ : Limits.IsZero ((derivedPullback z.map.hom).obj
      (((CoefficientDatum.ofRoots i V ψ hψ).coefficient b).obj F))) :
    ((moduleCrystal k ℓ.algebra).inv.obj ((restrictToLine ℓ).obj
      ((hoTensor (E⁻¹).val).obj Q'))).IsLE (a - q + 1 - n) := by
  have : IsDomain (UnimodularCover x) := UnimodularCover.isDomain he
  have : Algebra.Smooth k (UnimodularCover x) := Algebra.Smooth.comp k V.algebra (UnimodularCover x)
  have h₁ := exists_isUniversalArrowTo_coefficient i ht he hψ h hb hy hτ β hℓ hl hd hN hm hx
  obtain ⟨T, p, y', a', o, -, w, -, u, hT, hw, -, hu, -⟩ := h₁
  obtain ⟨r₀, hr₀, hw⟩ := hw
  obtain ⟨w₀, ⟨m₀, hm₀, h₂⟩, h₃⟩ := hx.exists_inverseClass_eq m hE hn o hr₀ hw
  have h₄ := exists_untwistedArrow ((schemeDeRham k).map _) w₀ h₃ hu
  obtain ⟨θ, hθ⟩ := h₄
  have h₅ := isLE_inv_of_isUniversalArrowTo_shift hx.isFreeExtension
    (t.bijective_map_zero i hc' hc hψ₀ hψ h hb hy.smooth hm hf₀ hmz hz F) h₀ ha q hθ
  have h₆ := nonempty_twist_iso (pointSchemeMap (bunStack X (lineUnits k)) ℓ) (E⁻¹).val w₀ Q'
  obtain ⟨ε⟩ := h₆
  have h₇ := isLE_inv_hoTensor hm₀ h₂ h₅
  exact ⟨(DerivedCategory.TStructure.t.le _).prop_of_iso
    ((moduleCrystal k ℓ.algebra).inv.mapIso ε) h₇.le⟩

end Line

section Degree

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {P : BorelTorus k H Λ} {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  {c : Contraction P.borelGroup} {c' : Contraction P.torusGroup}
  {L : StackLine (bunStack X P.ambientGroup)}
  {rt : BunPoint X P.borelGroup ⥤ (squareRootGerbe L).obj}
  (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.borelInclusion)

/-- **Bounds near the lines of a degree.** The coefficients of `F` for bundles whose type is a push
of the fixed one along a section of a line are `N j` at the ordered zeros. If `F` has no constant
terms in the degrees of these types, the crystal on the lines that the `N j` generate is bounded
above, and the bound is linear in the degree. -/
theorem exists_forall_isLENearDegree (hH : IsReductive k H)
    (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) (hc' : c'.act = snd _ _)
    (hc : c.IsCompatible c' (groupMap r)) {μ : Λ →+ ℤ} (hμ : P.IsDominant μ)
    (hcμ : c.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k μ).comp
      P.torusRestriction))
    {θ : X.left.Modules} {F₀ : SchemeTorsor P.torusGroup X} (hF₀ : IsRhoTorsor P θ F₀) {g : ℤ}
    (hθ : θ.HasLineDegree X.hom g)
    {ψ₀ : ∀ E : BundlesOfType X (groupMap r) (constantType F₀), E.right.algebra}
    (hψ₀ : ∀ {E E' : BundlesOfType X (groupMap r) (constantType F₀)} (m : E ⟶ E'),
      m.right.map (ψ₀ E) = ψ₀ E') :
    ∃ N₀ : ℕ, ∀ {ν : Λ →+ ℤ} (_ : ∀ α ∈ P.positiveRoots, μ α + N₀ ≤ ν α)
      {c₁ : Contraction P.torusGroup} (_ : c₁.act = snd _ _)
      (_ : c₁.cocharacter = groupMap (AddMonoidAlgebra.mapDomainBialgHom k ν))
      {F : StableHomotopy (isStableCategory_halfTwisted L)} {a q : ℤ},
      (halfTwistedTStructure hH L).le a F → ∀ {I : Type*} {ι : I → Type u} [∀ j, Fintype (ι j)]
      {N : ∀ j, TupleSheaf X (ι j)} {Q : sheafColours (bunStack X (lineUnits k)).deRham}
      {τ : ∀ j, (N j).obj ⟶ (colourPullback (divisorOfTuple X (ι j))).obj Q},
      IsUniversalInvariant (fun j => (N j).onArrows fun σ =>
        colourPullback_of_comp (tuplesDiagonal_divisorOfTuple σ)) τ →
      ∀ {Q' : StableHomotopy (isStableCategory_qcoh (bunStack X (lineUnits k)).deRham)}
        (_ : (toSheafColours _).obj Q' ≅ Q) {j : I},
        (∀ j', Fintype.card (ι j') = Fintype.card (ι j) → j' = j) →
        2 * curveGenus X < Fintype.card (ι j) →
        ∀ {l₀ : SheafClasses ((schemeDeRham k).obj X)}
          (_ : IsZerosCoefficient i c c' c₁ ψ₀ (N j) F q l₀)
          {E : (SheafClasses (bunStack X (lineUnits k)).deRham)ˣ}
          (_ : pullbackClass (divisorOfTuple X (ι j)) E.val =
            ∏ i, pullbackClass (entryPoint X i) l₀),
        (∀ (M : BunPoint X (leviGroup (innerAction P.torus) μ)) [Algebra.Smooth k M.algebra],
          HasBorelDegree (leviBorelTorus hH P μ) M
            (g • ∑ᶠ l ∈ P.positiveCoroots, (l : Λ →+ ℤ) - Fintype.card (ι j) • μ) →
              HasNoConstantTerm P.torus μ F M) →
          IsLENearDegree ((hoTensor (E⁻¹).val).obj Q') (Fintype.card (ι j))
            (a + (μ P.twoRho - 1) * Fintype.card (ι j) + N₀ + curveGenus X - q) := by
  classical
  obtain ⟨N₀, H₀⟩ := exists_forall_universalSectionData hH hr hc' hc hμ hcμ F₀ hψ₀
  refine ⟨N₀, fun {ν} hν {c₁} hc₁ hcν {F a q} hF {I ι _ N Q τ} hτ {Q'} β {j} hj hg {l₀} hN {E} hE
    hCT => isLENearDegree_of_integral fun {ℓ T} p hT => ?_⟩
  obtain ⟨f, hf, h, n, hh, hn, H₁⟩ := H₀ hν hc₁ hcν p (by omega) hT (by omega)
  refine ⟨f, hf, fun {ℓ'} _ _ g' hℓ hd hu => ?_⟩
  obtain ⟨V, t, m, x, z, s₀, ψ, b, y, hm, hx, hmz, hz, hψ, ht, hy, hb, ht₁⟩ := H₁ g' hu
  have : Algebra.Smooth k V.algebra := hx.isFreeExtension.smooth_of_smooth
  have : Algebra.Smooth k b.right.algebra := hy.smooth_of_smooth
  have : IsDomain V.algebra := hx.isFreeExtension.isDomain
  let D := CoefficientDatum.ofRoots i V ψ hψ
  have h₁ : IsIso (D.toPoint b) :=
    inferInstanceAs (IsIso ((bunStack X P.ambientGroup).p.map (D.iso.inv.app b)))
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj b)) :=
    .of_equiv (CommAlgCat.algEquivOfIso (asIso (D.toPoint b)))
  have ha := isLE_coefficient hH D hy hF
  have hd₁ : HasFibreDegree t.line.characterLine (Fintype.card (ι j)) :=
    hasFibreDegree_of_mapOver m.torsor hd
  have h₀ : Limits.IsZero ((derivedPullback z.map.hom).obj ((D.coefficient b).obj F)) := by
    have hL := isReductive_levi hH P μ
    have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) μ) :=
      .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
    let Q₁ := leviBorelTorus hH P μ
    obtain ⟨_, hA, -⟩ := Q₁.exists_isPositiveGrading_radical hL
    obtain ⟨r', hr'⟩ :=
      Q₁.exists_torusRetraction (Q₁.productHom_injective (Q₁.injective_torus_radical hL)) hA
    refine TypePush.isZero_coefficient_zero hH hμ hr hr' hc hcμ i hψ ht hb hy.smooth hψ₀ hz ?_
    intro V' _ n' g₁ _ e _ p' κ E _ _ hE hE'
    exact hCT _ (TypePush.hasBorelDegree hF₀ hθ hc' (hc.cocharacter_eq hr hcμ) t hd₁ n' hL hr' e)
      p' κ E hE hE'
  have h₂ := isLE_restrictToLine i ht₁ (hx.isFreeExtension.ne_zero ⟨0, by omega⟩) hψ ht hb hy hτ β
    hℓ hj hd hN hm hx hE (by omega) hc' hc hψ₀ (f₀ := CommAlgCat.ofHom (Algebra.ofId k _))
    (CommAlgCat.hom_ext (Subsingleton.elim _ _)) hmz hz ha h₀
  refine DerivedCategory.TStructure.t.isLE_of_le _ (a + n - q + 1 - h) _ ?_
  have : (h : ℤ) = Fintype.card (ι j) + 1 - curveGenus X := by omega
  linarith

end Degree

end MainEquivalence

end
