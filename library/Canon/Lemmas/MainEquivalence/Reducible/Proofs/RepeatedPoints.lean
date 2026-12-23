import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.CoefficientBound
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.PointOrder
import Canon.Lemmas.MainEquivalence.Lines.Proofs.PointedCharts
import Canon.Lemmas.MainEquivalence.Push.BorelDegree
import Canon.Lemmas.MainEquivalence.Push.LeviContraction
import Canon.Lemmas.MainEquivalence.Push.UniversalSectionData
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ConstantCoefficients
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ConstantTuples
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.ClassesOfLines
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.CoefficientAtZeros
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.IntegralBounds

/-!
# Sections at repeated points

A crystal on the stack of line bundles is the universal target of invariant arrows from sheaves on
tuples of points, and one of these sheaves gives, at the ordered zeros of sections, the coefficients
of a half-twisted crystal. Let the bundles in the support of this crystal that have the degrees of
the tuple come from the Levi subgroup. If the number of points is large, the arrow is bijective on
the sections at a point that is repeated, provided that the permutations act trivially there.

## Main results

* `MainEquivalence.bijective_comp_of_constant`: at a line with a universal section.
* `MainEquivalence.exists_forall_bijective_comp`: tuples of many points.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open LanglandsTheory.BunPicard LanglandsStatement HopfAlgebra SatakeTheory.Parabolic TensorProduct
open HopfAlgebra.BorelTorus PositiveGradedBialgebra
open DerivedGeometry SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open LanglandsSpectral
open SatakeTheory.Tori (entryPoint)
open DerivedGeometry.Prestack (schemeDeRham isStableCategory_qcoh SheafClasses pullbackClass)
open SatakeTheory.CoarseFunctor.Joint (derivedPullback moduleCrystal)

namespace MainEquivalence

/-- Products up to finite order, under maps that are trivial on the factors. -/
private theorem map_pow_eq_one {M N ι : Type*} [CommMonoid M] [CommMonoid N] [Fintype ι]
    (f : M →* N) {w : M} {v : ι → M} {r : ℕ} (hw : w ^ r = (∏ i, v i) ^ r)
    (hv : ∀ i, f (v i) = 1) : f w ^ r = 1 := by
  rw [← map_pow, hw, map_pow, map_prod, Finset.prod_eq_one fun i _ => hv i, one_pow]

/-- Classes that are products over points up to finite order, at a point. -/
private theorem inverseClass_comp_eq_one {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {X T Y : Over (Spec (CommRingCat.of k))} (z : (algSpec (.of k)).obj (op (.of k k)) ⟶ T)
    {p : T ⟶ Y} {ι : Type*} [Fintype ι] {y : ι → (T ⟶ X)}
    {w : SheafClasses (LanglandsStatement.schemeDeRham Y)}
    {l : SheafClasses (LanglandsStatement.schemeDeRham X)} {r : ℕ} (hr : r ≠ 0)
    (hw : inverseClass p w ^ r = (∏ i, inverseClass (y i) l) ^ r)
    (hz : ∀ i, inverseClass (z ≫ y i) l = 1) : inverseClass (z ≫ p) w = 1 :=
  Joint.eq_one_of_pow_eq_one_point hr ((congrArg (· ^ r) (inverseClass_comp z p w)).trans
    (map_pow_eq_one (inverseClass z) hw fun i => (inverseClass_comp z (y i) l).symm.trans (hz i)))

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
  (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π V) b) {d : ℕ} {z : Fin d → b.right.algebra}
  (hz : BunUnipotent.IsFreeExtension b.hom.map z)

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

include ht he h hb hz hτ β hℓ hl hd hN hm hx hE

/-- **Sections at a repeated point**, if the coefficient at the universal section comes from the
line. -/
theorem bijective_comp_of_constant [IsDomain ℓ.algebra] (hn : 2 ≤ n)
    {W : DerivedCategory (ModuleCat.{u} (differentialOperators k ℓ.algebra))}
    (κ : ((CoefficientDatum.ofRoots i V ψ hψ).coefficient b).obj F ≅
      (derivedPullback m.map.hom).obj W) {a : ℤ} (ha : W.IsLE a) (haq : a - q + 2 < n)
    {T : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))} (f : ℓ ⟶ ⟨_, T⟩)
    {s₀ : SectionOfLine T} {x₀ : (algSpec (.of k)).obj (op (.of k k)) ⟶ X}
    (hs₀ : s₀.HasZeros fun _ : ι l => x₀) (hl₀ : inverseClass x₀ l₀ = 1)
    (hN₀ : ∀ w, ∃ h, (colourPullback (tupleMap fun _ => x₀)).map ((N l).move w).hom = eqToHom h) :
    Function.Bijective fun g : 𝟙_ _ ⟶ (colourPullback (tupleMap fun _ => x₀)).obj (N l).obj =>
      g ≫ (colourPullback (tupleMap fun _ => x₀)).map (τ l) := by
  have h₁ := exists_isUniversalArrowTo_coefficient i ht he hψ h hb hz hτ β hℓ hl hd hN hm hx
  obtain ⟨T', p, y, v, o, β', w, e', u, hT, hw, h₁, h₂, h₃⟩ := h₁
  obtain ⟨r₀, hr₀, hw⟩ := hw
  obtain ⟨w₀, -, hw₀⟩ := hx.exists_inverseClass_eq m hE hn o hr₀ hw
  have h₄ := nonempty_schemeInverse_moduleCrystal_iso (B := V.algebra) m.map κ q (unimodularMap x)
  obtain ⟨κ'⟩ := h₄
  have κ₂ : (hoTensor w.val).obj ((schemeInverse (unimodularMap x)).obj
      ((moduleCrystal k V.algebra).obj
        ((((CoefficientDatum.ofRoots i V ψ hψ).coefficient b).obj F)⟦q⟧))) ≅
      (hoTensor (inverseClass (unimodularMap x ≫ (algSpec (.of k)).map m.map.op) w₀.val)).obj
        ((schemeInverse (unimodularMap x ≫ (algSpec (.of k)).map m.map.op)).obj
          ((moduleCrystal k ℓ.algebra).obj (W⟦q⟧))) :=
    (hoTensor w.val).mapIso κ' ≪≫ eqToIso (congrArg (fun d => (hoTensor d).obj _) hw₀)
  have h₅ := isLE_inv_moduleCrystal ha q
  have h₆ (z) (hz : ∀ i, z ≫ y i = x₀) : inverseClass (z ≫ p)
      (inverseClass (unimodularMap x ≫ (algSpec (.of k)).map m.map.op) w₀.val) = 1 := by
    rw [← hw₀]
    exact inverseClass_comp_eq_one z hr₀ hw fun i => (hz i).symm ▸ hl₀
  exact o.bijective_comp hm hx h₅ haq h₆ κ₂ h₁ h₂ h₃ f hs₀ hN₀

end Line

section Final

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {P : BorelTorus k H Λ} {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  {c : Contraction P.borelGroup} {c' : Contraction P.torusGroup}
  {L : StackLine (bunStack X P.ambientGroup)}
  {rt : BunPoint X P.borelGroup ⥤ (squareRootGerbe L).obj}
  (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.borelInclusion)

/-- **Sections at a repeated point**: the bundles of type `V` in the support of the crystal come
from the Levi subgroup. -/
theorem exists_forall_bijective_comp (hH : IsReductive k H)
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
            ∏ i, pullbackClass (entryPoint X i) l₀)
          {U : ObjectProperty (bunStack X P.ambientGroup).obj},
          (bunStack X P.ambientGroup).IsOpenPart U → vanishingHalfTwisted L U F →
        (∀ {V : BunPoint X P.torusGroup}, (∀ χ, HasFibreDegree
            (V.torsor.associatedBundle (FDComod.character k χ))
              ((g • ∑ᶠ l ∈ P.positiveCoroots, (l : Λ →+ ℤ) - Fintype.card (ι j) • μ) χ)) →
          ∀ E : BundlesOfType X (groupMap r) V, Function.Bijective (algebraMap k E.right.algebra) →
            ¬ U ((inducedFunctor X P.borelInclusion).obj E.right) →
              ∃ W : BunPoint X (leviBorelTorus hH P μ).borelGroup, Nonempty
                (E.right ≅ (inducedFunctor X (groupMap (leviBorelInclusion P hH μ))).obj W)) →
          a + (μ P.twoRho - 1) * Fintype.card (ι j) + N₀ + curveGenus X + 1 < q →
        ∀ {x₀ : (algSpec (.of k)).obj (op (.of k k)) ⟶ X}, inverseClass x₀ l₀ = 1 →
          (∀ w, ∃ h, (colourPullback (tupleMap fun _ => x₀)).map ((N j).move w).hom = eqToHom h) →
          Function.Bijective fun f : 𝟙_ _ ⟶ (colourPullback (tupleMap fun _ => x₀)).obj (N j).obj =>
            f ≫ (colourPullback (tupleMap fun _ => x₀)).map (τ j) := by
  classical
  obtain ⟨N₀, H₀⟩ := exists_forall_universalSectionData hH hr hc' hc hμ hcμ F₀ hψ₀
  refine ⟨N₀, fun {ν} hν {c₁} hc₁ hcν {F a q} hF {I ι _ N Q τ} hτ {Q'} β {j} hj hg {l₀} hN {E} hE
    {U} hU hFU hEU hq {x₀} hl₀ hx₀ => ?_⟩
  -- a chart with a point at the line of the tuple
  obtain ⟨ℓ₀, _, hℓ₀, ⟨p₀⟩⟩ := exists_smooth_chart_hom (divisorLine fun _ : ι j => x₀)
  have hT := hasLineDegree_divisorLine fun _ : ι j => x₀
  obtain ⟨f₁, hf₁, h, n, hh, hn, H₁⟩ := H₀ hν hc₁ hcν p₀ (by omega) hT (by omega)
  obtain ⟨f, hf, ℓ', g₁, _, hg₁, hu, hd, hf'⟩ := exists_integral_chart p₀ hT hf₁
  obtain ⟨p⟩ := hf' p₀ (isUnit_iff_ne_zero (G₀ := k).2 hf)
  have : Algebra.Smooth k ((bunStack X (lineUnits k)).p.obj ℓ₀) := ‹Algebra.Smooth k ℓ₀.algebra›
  have : Algebra.Smooth k ℓ'.algebra := SatakeTheory.CoarseFunctor.smooth_of_hom
    (V := bunStack X (lineUnits k)) g₁ hg₁
  have hℓ := SatakeTheory.CoarseFunctor.hasInfinitesimalLifting_of_smooth hℓ₀ g₁ hg₁
  -- the data of the universal section
  obtain ⟨V, t, m, x, z, s₀, ψ, b, y, hm, hx, hmz, hz, hψ, ht, hy, hb, ht₁⟩ := H₁ g₁ hu
  have : Algebra.Smooth k V.algebra := hx.isFreeExtension.smooth_of_smooth
  have : Algebra.Smooth k b.right.algebra := hy.smooth_of_smooth
  obtain ⟨ε, hε⟩ := hx.isFreeExtension.exists_iso_mvPolynomial
  have : IsDomain V.algebra :=
    (CommAlgCat.algEquivOfIso ε).symm.toMulEquiv.isDomain (MvPolynomial (Fin h) ℓ'.algebra)
  let D := CoefficientDatum.ofRoots i V ψ hψ
  have h₁ : IsIso (D.toPoint b) :=
    inferInstanceAs (IsIso ((bunStack X P.ambientGroup).p.map (D.iso.inv.app b)))
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj b)) :=
    .of_equiv (CommAlgCat.algEquivOfIso (asIso (D.toPoint b)))
  have ha := isLE_derivedPullback z.map.hom (isLE_coefficient hH D hy hF)
  have hd₁ : HasFibreDegree t.line.characterLine (Fintype.card (ι j)) :=
    hasFibreDegree_of_mapOver m.torsor hd
  have hV (χ : Λ) : HasFibreDegree (V.torsor.associatedBundle (FDComod.character k χ))
      ((g • ∑ᶠ l ∈ P.positiveCoroots, (l : Λ →+ ℤ) - Fintype.card (ι j) • μ) χ) := by
    have h := hasFibreDegree_of_pushMap hc' (hc.cocharacter_eq hr hcμ) t.map
      (hF₀.hasFibreDegree hθ _ χ) hd₁
    rwa [AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul, mul_comm]
  have hc₀ : (leviContraction hH P μ).act = snd _ _ :=
    contractionAct_eq_snd (fixedIdeal_leviBorelTorus P hH)
  have hf₀ : CommAlgCat.ofHom (Algebra.ofId k _) ≫ m.map = t.base :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  have key := t.nonempty_coefficient_iso_zero i hψ hU hc' hc hc₀
    (isCompatible_leviContraction hH hμ hcμ) hψ₀ ht hb hy.smooth hf₀ hmz (hEU hV)
  obtain ⟨κ⟩ := key
  have hx₁ (j : Fin h) : x j ≠ 0 := fun h₀ => by
    obtain ⟨w, ⟨-, hw⟩, -⟩ := hx.isFreeExtension ℓ'.algebra (𝟙 _) 1
    exact zero_ne_one ((map_zero w.hom).symm.trans ((congrArg w.hom h₀).symm.trans (hw j)))
  have hr₀ : a + n - q + 2 < h := by
    have : (h : ℤ) = Fintype.card (ι j) + 1 - curveGenus X := by omega
    linarith
  exact bijective_comp_of_constant i ht₁ (hx₁ ⟨0, by omega⟩) hψ ht hb hy hτ β hℓ hj hd hN hm
    hx hE (by omega) (κ.app ⟨F, hFU⟩) ha hr₀ p (hasZeros_divisorSection _) hl₀ hx₀

end Final

end MainEquivalence

end
