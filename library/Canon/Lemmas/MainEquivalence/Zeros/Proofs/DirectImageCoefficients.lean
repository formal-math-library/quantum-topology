import Canon.Lemmas.MainEquivalence.DeepBundles.ConstantAtlas
import Canon.Lemmas.MainEquivalence.DeepBundles.RationalReductions
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.VacuumSections
import Canon.Lemmas.MainEquivalence.LeviTwist.Proofs.BorelRoot
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ActedCoefficients
import Canon.Lemmas.MainEquivalence.Push.SectionData
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.HeckeImages
import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.ConstantTypeArrow
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.CoincidingLabels

/-!
# Direct images of functions of a degree are coefficients at the zeros of sections

Let `T` be a half-twisted crystal on the stack of `G`-bundles on a curve. Multiply the functions of
a degree on the cone of highest weight vectors of the dual group, over its local systems with tuples
of points, with the value of the Langlands functor at `T`. At the ordered zeros of sections of lines
the direct image on tuples of points is a coefficient of `T`.

## Main result

* `SatakeTheory.MainEquivalence.exists_isZerosCoefficient_directImage`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral ClassicalLanglands HopfAlgebra
  SatakeTheory.DerivedFoundations SatakeTheory.Parabolic SatakeTheory.CoarseFunctor _root_.MainEquivalence
open LanglandsTheory.BunPicard (bunStackMap inducedFunctor)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {l : Module.Dual ℤ Λ →+ ℤ} {μ : Module.Dual ℤ Λ} {d : Hd}
  {g : GroupLike k (ParabolicFunctions Pd.torus l)}
  (hl : Pd.toBorelTorus.IsDominant l) (hd : IsCellFunction Pd.torus l d g)
  (hdμ : Pd.torus d = AddMonoidAlgebra.single μ 1)
  {BL : Prestack k} {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}
  (hηL : IsClassifyingStack k _ ηL)

variable {Z : Prestack k} {ζ' : (ClassicalPrestack.quotient (affineAction (invariantCoaction
    (graphHom (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction Pd.torus) l))
      g)))).animatedPoints ⟶ Z.obj} {f : Z ⟶ prod BG BL}
  (hf : IsAffineQuotient (productClassifyingMap η ηL) (invariantCoaction (graphHom
    (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction Pd.torus) l)) g)) ζ' f)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

include hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' hl hd hdμ hηL hf

/-- **Direct images of functions of a degree**, times the value of the Langlands functor at a
half-twisted crystal, are coefficients of this crystal at the zeros of sections of lines. -/
theorem exists_isZerosCoefficient_directImage {c₀ : (SheafClasses BL)ˣ}
    (hc₀ : IsRepresentationClass ηL (degreeZero (characterComodule
      (AddMonoidAlgebra.single (-1 : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _)))
        (c₀ : SheafClasses BL))
    {b : qcohHo.obj (op (ranSpread X (prod BG BL)))}
    {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X Z)}
    (D : FunctionDegrees c₀ β) (π : point k ⟶ BL) :
    ∃ (M : (QCoh (schemeDeRham X) : SSet.{u + 1}) _⦋0⦌)
      (r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.toBorelTorus.borel)
      (c₁ : Contraction P.toBorelTorus.borelGroup) (c₂ : Contraction P.toBorelTorus.torusGroup)
      (rt : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj)
      (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.toBorelTorus.borelInclusion)
      (F₀ : SchemeTorsor P.toBorelTorus.torusGroup X)
      (ψ₀ : ∀ E : BundlesOfType X (groupMap r) (constantType F₀), E.right.algebra) (q₀ : ℤ),
      IsLineBundle (schemeDeRham X) M ∧
      (∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1) ∧
      c₂.act = CartesianMonoidalCategory.snd _ _ ∧ c₁.IsCompatible c₂ (groupMap r) ∧
      c₁.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k μ.toAddMonoidHom).comp
        P.toBorelTorus.torusRestriction) ∧ IsRhoTorsor P.toBorelTorus θ F₀ ∧
      (∀ {E E' : BundlesOfType X (groupMap r) (constantType F₀)} (m : E ⟶ E'),
        m.right.map (ψ₀ E) = ψ₀ E') ∧
      ∀ N₀ : ℕ, ∃ (ν : Λ →+ ℤ) (c₃ : Contraction P.toBorelTorus.torusGroup),
        (∀ β ∈ P.toBorelTorus.positiveRoots, μ β + N₀ ≤ ν β) ∧
        c₃.act = CartesianMonoidalCategory.snd _ _ ∧
        c₃.cocharacter = groupMap (AddMonoidAlgebra.mapDomainBialgHom k ν) ∧
        ∀ (T : StableHomotopy (isStableCategory_halfTwisted L)) (m : ℕ), 2 * curveGenus X < m →
          ∀ (N : TupleSheaf X (ULift.{u} (Fin m)))
            {α : (colourPullback (prod.snd (localSystems X BG) _)).obj N.obj ⟶
              (D.timesAtPoint π ((toSheafColours _).obj (hoObj (c.app _ T.as.as))) m).obj},
            IsDirectImage _ α →
            (∀ σ : Equiv.Perm (ULift.{u} (Fin m)),
              (colourPullback (prod.snd (localSystems X BG) _)).map (N.move σ).hom ≫
                pullImage (Prestack.prod.map_snd (𝟙 _) (tuplesDiagonal X σ)) α =
                  α ≫ ((D.timesAtPoint π _ m).move σ).hom) →
            IsZerosCoefficient i c₁ c₂ c₃ ψ₀ N T (μ P.toBorelTorus.twoRho * m + q₀)
              (sheafClass M) := by
  by_contra hE₀
  obtain ⟨hΓ, _⟩ := isReductive_tensorProduct hGd (isReductive_addMonoidAlgebra k ℤ)
  have := hGd.1
  have := hΓ.1
  have : Algebra.FiniteType k (Hd ⊗[k] AddMonoidAlgebra k ℤ) := .trans (S := Hd) ‹_› inferInstance
  have hη₂ := isClassifyingStack_productClassifyingMap hη hηL
  have hQ (m : ℕ) {r : ℕ} (q : ULift.{u} (Fin (m + 1)) → ULift.{u} (Fin (r + 1)))
      (σ : Equiv.Perm (ULift.{u} (Fin (m + 1)))) (hσ : ∀ i, q (σ i) = q i) :=
    D.map_nearPoint_move hη₂ hΓ (isPerfectArtinStack_localSystems hΓ hη₂) hη hGd
      (isPerfectArtinStack_localSystems hGd hη) hηL.2.1
      (isPerfectArtinStack_of_isClassifyingStack hηL) hf.leftFibrations_points
      (hf.isAffineMorphism hη₂) (hasWeights_of_isRepresentationClass hηL hc₀) m π hσ
  obtain ⟨V₁, _, -, -, -, hV₁⟩ := hd.exists_simple_isHighestWeight hGd Pd.toBorelTorus hl hdμ 1
  have hμ : P.toBorelTorus.IsDominant μ.toAddMonoidHom :=
    isDominant_of_isHighestWeight hG hGd hdual (one_nsmul μ ▸ hV₁)
  have := isRightAdjoint_map_of_hasLanglandsLaws hG hGd hη hS
    (isCompactlyCorepresented_of_isVacuumCoefficient hG hcoeff) hc' hc
  let adj := Adjunction.ofIsRightAdjoint (StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  obtain ⟨ι, _, Δ, b, R, hΔ, hroot, -, _, hev, hlpos, -, -, hb, hpos⟩ :=
    P.toBorelTorus.exists_cellDatum hG
  classical
  obtain ⟨deg, hdeg, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hdeg
  have hfix (ν : Λ →+ ℤ) : fixedIdeal (innerAction (P.torusRestriction.comp r)) ν = ⊥ :=
    eq_bot_iff.2 fun a ha => (BorelTorus.torusRestriction_retraction hr a).symm.trans
      (apply_eq_zero_of_mem_fixedIdeal (P.torusRestriction.comp r) ν ha)
  have hcon {ν : Λ →+ ℤ} (hν : P.toBorelTorus.IsDominant ν) :=
    _root_.MainEquivalence.exists_contraction P.torusRestriction
      (attractorIdeal_torusRestriction hG P.toBorelTorus hν) r (hfix _)
  obtain ⟨c₁, c₂, hcμ, hc₂, hc₁⟩ := hcon hμ
  obtain ⟨R', ⟨j⟩⟩ := exists_borelRoot hG P.toBorelTorus hθ hθω hL
  obtain ⟨F₀, v, E, δ, V, _, i₀, hF₀, hv, hE, -, hvac⟩ := id hcoeff
  obtain ⟨b₀, n, x₀, hx₀, hb₀⟩ := exists_isFreeAtlas_borel_constant (X := X) hG P.toBorelTorus hr
    (V := constantType F₀) Function.bijective_id
  let rt : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj :=
    (LanglandsStatement.rootSection (bunStackMap X P.toBorelTorus.borelInclusion) j).toFunctor
  let i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅
    inducedFunctor X P.toBorelTorus.borelInclusion := Iso.refl _
  have : Algebra.Smooth k (constantType F₀).algebra := inferInstanceAs (Algebra.Smooth k k)
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj (rt.obj b₀.right)) :=
    hx₀.smooth_of_smooth
  obtain ⟨E₀, _, w, hw⟩ := exists_vacuumArrow hGd hη hc hc' adj hG i₀ hE hvac hinj hr i hb₀ hx₀
  obtain ⟨M, hM, H⟩ := exists_isZerosCoefficient_of_isActedValue (δ := 2 * δ) hG hGd hdual hθ hθω
    hη hηL hS hl hd hdμ hf R hΔ hb hroot hev hpos hlpos hμ hc₀ D π hinj hr hc₂ hc₁ hcμ i hF₀
    hv.isRootCharacter hE hb₀ hx₀ w hw
  refine hE₀ ⟨M, r, c₁, c₂, rt, i, F₀,
    fun E => lineValue v ((constantTypeFunctor hinj hr F₀).obj E), 2 * δ, hM, hr, hc₂, hc₁, hcμ,
    hF₀, fun m => map_lineValue v ((constantTypeFunctor hinj hr F₀).map m), fun N₀ => ?_⟩
  let _ := Fintype.ofFinite ι
  have hν (j : ι) : ((N₀ + 1) • Δ.level b) (Δ.P.root j) = (2 * (N₀ + 1) : ℕ) * b.height j := by
    rw [AddMonoidHom.smul_apply, Δ.level_root, nsmul_eq_mul]
    push_cast
    ring
  have hN : ∀ α ∈ P.toBorelTorus.positiveRoots, N₀ + 1 ≤ ((N₀ + 1) • Δ.level b) α := by
    rintro α hα
    obtain ⟨j, hj, rfl⟩ := hpos.le hα
    rw [hν]
    have hj : 0 < b.height j := hj
    push_cast
    nlinarith
  obtain ⟨c₃, c₃', h₃, h₃', h₃c⟩ := hcon fun α hα =>
    (by positivity : (0 : ℤ) ≤ N₀ + 1).trans (hN α hα)
  obtain ⟨c₄, c₄', h₄, h₄', h₄c⟩ := hcon (ν := μ.toAddMonoidHom + (N₀ + 1) • Δ.level b)
    fun α hα => add_nonneg (hμ α hα) ((by positivity : (0 : ℤ) ≤ N₀ + 1).trans (hN α hα))
  refine ⟨_, c₄', fun α hα => add_le_add_right ((Int.le_add_one le_rfl).trans (hN α hα)) _, h₄',
    h₄c.cocharacter_eq hr h₄, fun T m hm N => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m' : ℕ, m = m' + 1 := ⟨m - 1, by omega⟩
  have key := fun α => exists_isActedValue (α := α) hG hS hL
    (isPerfectArtinStack_localSystems hGd hη) hc ‹_› adj
    (map_tuplesDiagonal_restrictToTuple X BG ·) (D.nearPoint π m) (hQ m) T N
  rw [valueTimesSheaf, ← D.atPoint_eq π m] at key
  intro α hα hα'
  obtain ⟨χ, hχ, hL', W, eW, v₀, hv₀, T₀, hT₀, hT₀', s, hs, N₁, N', eN, hvp, hvt, ε, hε, hε',
    hN₁⟩ := key α hα hα'
  rw [mul_comm (μ _)]
  exact H (by positivity) (fun j => (hev _ _).trans (hν j)) h₃' h₃c h₃ h₄' h₄c h₄ eW hL' hv₀ hT₀
    hT₀' hN₁ eN hvp hvt N hε hε'

end SatakeTheory.MainEquivalence

end
