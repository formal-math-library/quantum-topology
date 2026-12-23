import Canon.Lemmas.MainEquivalence.Centre.Proofs.PinnedCentre
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.CentralInvariance
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.KeptSections
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.LiftedSections
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.TorusProducts
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.SwapStacks
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.InvertibleUnit
import Canon.Lemmas.MainEquivalence.Groups.CentralTorus
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.FixedSections
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.TorusFixedValues

/-!
# Invertible units along isogenies from products with a torus

Let `G × S ⟶ M` be an isogeny of reductive groups, `S` a torus that contains the kernel `F`, and let
the left adjoints of the Langlands functors of `G × S` be fully faithful.  We show this for `M`.

By comparison with `G × S`, the maps from the vacuum object to the values at sheaves that come from
the local systems of the dual of `G` come from sections.  The dual of `M` is a torsor over that of
`G` under a central torus, whose local systems do not change the values.  So all maps from the
vacuum object come from sections.  At a local system over the ground field one of these is not
killed: otherwise there would be no values at the inverse image of the sheaf of its image in the
dual of `G × S`, but the kernel `F` fixes the values there.

## Main results

* `SatakeTheory.MainEquivalence.exists_surjective_map_of_torus`: maps from the vacuum object.
* `SatakeTheory.MainEquivalence.HasInvertibleUnits.of_isIsogeny_torus`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite SSet DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsTheory LanglandsSpectral Limits DerivedGeometry.Prestack HopfAlgebra
  _root_.MainEquivalence LanglandsTheory.BunPicard SatakeTheory.CoarseFunctor MonoidalCategory
  TensorProduct
open InfinityCat (AreNaturallyEquivalentOver)

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  [ConnectedSpace (PrimeSpectrum H')]
  {Λ' : Type u} [AddCommGroup Λ'] [Module.Free ℤ Λ'] [Module.Finite ℤ Λ']
  {Hd' : Type u} [CommRing Hd'] [HopfAlgebra k Hd'] [Algebra.FiniteType k Hd']
  [ConnectedSpace (PrimeSpectrum Hd')]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {P' : Pinning k H' Λ'} {Pd' : Pinning k Hd' (Module.Dual ℤ Λ')}
  {T : Pinning k (AddMonoidAlgebra k Z) Z}
  {Td : Pinning k (AddMonoidAlgebra k (Module.Dual ℤ Z)) (Module.Dual ℤ Z)}
  {Q : Pinning k (H ⊗[k] AddMonoidAlgebra k Z) (Λ × Z)}
  {Qd : Pinning k (Hd ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z)) (Module.Dual ℤ (Λ × Z))}
  {φ : H' →ₐc[k] H ⊗[k] AddMonoidAlgebra k Z} {c : Λ' →+ Λ × Z}
  [Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k Z)]
  [Algebra.FiniteType k (Hd ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z))]

variable (hG : IsReductive k H) (hGd : IsReductive k Hd) (hdual : P.IsDual Pd)
  (hG' : IsReductive k H') (hGd' : IsReductive k Hd') (hdual' : P'.IsDual Pd')
  (hT : Function.Injective T.torus) (hTd : Function.Injective Td.torus)
  (hQ : _root_.MainEquivalence.IsProduct P T Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))
  (hQd : _root_.MainEquivalence.IsProduct Pd Td Qd (LinearMap.fst ℤ Λ Z).dualMap.toAddMonoidHom
    (LinearMap.snd ℤ Λ Z).dualMap.toAddMonoidHom) (hφ : IsIsogeny Q P' φ c)
  (hker : ∀ x, ∃ y, (x, y) ∈ c.range)

include hG hGd hdual hG' hGd' hdual' hT hTd hQ hQd hφ hker

/-- **All maps from the vacuum object of `M` come from sections**, if the left adjoint of the
Langlands functor of `G × S` is fully faithful. -/
theorem exists_surjective_map_of_torus
    [ConnectedSpace (PrimeSpectrum (H ⊗[k] AddMonoidAlgebra k Z))]
    [ConnectedSpace (PrimeSpectrum (Hd ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z)))]
    (hQG : IsReductive k (H ⊗[k] AddMonoidAlgebra k Z))
    (hQGd : IsReductive k (Hd ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z)))
    {φd : Hd ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z) →ₐc[k] Hd'}
    (hφd : IsIsogeny Pd' Qd φd c.toIntLinearMap.dualMap.toAddMonoidHom)
    {D₁ : LanglandsDatum X Q Qd} [IsIso D₁.adj.unit] {D₂ : LanglandsDatum X P' Pd'}
    (hθ : D₁.θ = D₂.θ) {r : D₂.BG ⟶ D₁.BG} (hr : IsInducedClassifyingMap φd D₂.η D₁.η r)
    (hS : AreNaturallyEquivalentOver (automorphicFamily.proj k _ X) D₁.S
      (representationRestriction X r ≫ D₂.S ≫ isogenyPullback (hφ.detTransfer hQG hG') X))
    (hj : SchemeTorsor.IsCentralPoint (kernelInclusion Q c)) :
    (∀ W, Function.Surjective fun g : D₂.unit ⟶ W => D₂.e.map g) ∧
      ∃ b : SheafClasses D₂.LS, Nonempty (D₂.e ⋙ D₂.functor ≅ Tori.tensorClass b) ∧
        pullbackClass (fibreProduct.fst (localSystemsMap X r) (localSystemsMap X r)) b =
          pullbackClass (fibreProduct.snd (localSystemsMap X r) (localSystemsMap X r)) b := by
  obtain ⟨_, v, t, hv, -, ht⟩ :=
    exists_isogenyComparison hQG hG' hQGd hGd' hdual' hφ hφd D₁ D₂ hθ hr hS hj
  -- the dual of `G`
  obtain ⟨BA, ηA, -, hBA, -⟩ := exists_classifyingStack_point k Hd (isEquivalence_toAnimated k)
  let l := FDComod.includeLeftBialgHom k Hd (AddMonoidAlgebra k (Module.Dual ℤ Z))
  obtain ⟨q, hq⟩ := exists_inducedMap D₁.isClassifyingStack hBA l
  obtain ⟨i, g, -, hφ', htor, hcen, -⟩ := hφd.exists_centralTorus hGd' hQGd hQd hTd
    (ψ := φd.comp l) (fun a => rfl)
    (ψ' := φd.comp (FDComod.includeRightBialgHom k Hd (AddMonoidAlgebra k (Module.Dual ℤ Z))))
    (fun a => rfl)
  obtain ⟨_, _⟩ := free_quotient_range_dualMap (f := (LinearMap.fst ℤ Λ Z) ∘ₗ c.toIntLinearMap)
    (fun x => (hker x).elim fun y h => h.elim fun z hz => ⟨z, congrArg Prod.fst hz⟩)
    (g := c.toIntLinearMap.dualMap.toAddMonoidHom.comp
      (LinearMap.fst ℤ Λ Z).dualMap.toAddMonoidHom) fun _ => rfl
  have hrq := Tori.isInducedClassifyingMap_comp hr hq
  obtain ⟨b, ⟨τ⟩, hb⟩ := D₂.exists_tensorClass_iso_forall_pullbackClass_eq hG' hGd' hdual' hφ' htor
    hcen hBA hrq
  have : Algebra.Smooth k Hd := hGd.1
  have : Algebra.Smooth k Hd' := hGd'.1
  have h := InfinityCat.areNaturallyEquivalentOver_comp_overHom (localSystems X BA).property
    (localSystemsMap X q).hom
    (fibreProduct.areNaturallyEquivalentOver (localSystemsMap X r) (localSystemsMap X r))
  refine ⟨?_, b, ⟨τ⟩, hb (by rwa [localSystemsMap_comp])⟩
  refine surjective_map_of_pullbackClass (isPerfectArtinStack_localSystems (X := X) hGd'
    D₂.isClassifyingStack) D₂.adj τ (isPerfectArtinStack_localSystems (X := X) hGd hBA)
    (p := localSystemsMap X (r ≫ q)) (hb (fibreProduct.areNaturallyEquivalentOver _ _)) fun N => ?_
  have key := surjective_map_hoPull D₂ D₁ hv (E := (hoPull (localSystemsMap X q)).obj N)
    fun w => ht _ _ (fun ξ hξ e' g _ => (cancel_epi ((shiftFunctorZero D₁.Crystals ℤ).hom.app _)).1
      ((eq_zero_of_translation_torus hG hGd hdual hT hTd hQ hQd hker D₁ hBA hq hj hξ e' N
        _).trans comp_zero.symm)) w
  rwa [show (hoPull (localSystemsMap X r)).obj ((hoPull (localSystemsMap X q)).obj N) =
    (hoPull (localSystemsMap X (r ≫ q))).obj N from
      Functor.congr_obj (hoPull_localSystemsMap_comp r q).symm N] at key

open scoped MonObj in
/-- **Invertible units go along isogenies** `G × S ⟶ M` with a torus `S` that contains the kernel,
for a semisimple group `G`.  For a cover `G₁` of `G` we suppose that the characters which live at a
local system are powers of its type. -/
theorem HasInvertibleUnits.of_isIsogeny_torus
    {H₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
    [ConnectedSpace (PrimeSpectrum H₁)]
    {Λ₁ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁]
    {Hd₁ : Type u} [CommRing Hd₁] [HopfAlgebra k Hd₁] [Algebra.FiniteType k Hd₁]
    [ConnectedSpace (PrimeSpectrum Hd₁)] {P₁ : Pinning k H₁ Λ₁}
    {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)} (h₁ : IsReductive k H₁) (hd₁ : IsReductive k Hd₁)
    (hdual₁ : P₁.IsDual Pd₁) {φ₁ : H →ₐc[k] H₁} {f₁ : Λ →+ Λ₁} (hφ₁ : IsIsogeny P₁ P φ₁ f₁)
    [Finite (CentrePoints P₁)]
    (hlive : ∀ (D₁ : LanglandsDatum X P₁ Pd₁)
      {g₁ : Over.mk (nerveMap (localSystemAlgebras X Hd₁) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
        D₁.LS.obj}, IsLocalSystemDictionary D₁.η g₁ → ∀ {J : Type u} [Finite J]
      {C : CellDatum k Hd₁ J (Module.Dual ℤ Λ₁) (Module.Dual ℤ Λ₁ →+ ℤ)} {b : C.P.Base},
      IsCellDatumOf Pd₁.toBorelTorus C b →
      ∀ {A : LocalSystemPoint X ((Spec (.of Hd₁)).asOver (Spec (.of k)))}, IsClosedPoint A →
      ∀ {x : Λ₁}, HasType b A x → ∀ {χ : CentrePoints P₁ →* kˣ},
        ¬ D₁.IsKilledAt g₁ (D₁.projector (isCentralPoint_centreHom h₁ P₁) χ) A →
          ∃ n : ℤ, χ = centreCharacter P₁ x ^ n)
    (h : HasInvertibleUnits X Q Qd) : HasInvertibleUnits X P' Pd' := by
  intro θ BG ηM L S coeff κ hθ hθω hη hL hS hcoeff hc hc' e adj
  let D₂ : LanglandsDatum X P' Pd' :=
    ⟨θ, BG, ηM, L, S, coeff, κ, e, hθ, hθω, hη, hL, hS, hcoeff, hc, hc', adj⟩
  have := connectedSpace_addMonoidAlgebra k Z
  have := connectedSpace_addMonoidAlgebra k (Module.Dual ℤ Z)
  have hZ := isReductive_addMonoidAlgebra k Z
  have hZd := isReductive_addMonoidAlgebra k (Module.Dual ℤ Z)
  obtain ⟨hQG, _⟩ := isReductive_tensorProduct hG hZ
  obtain ⟨hQGd, _⟩ := isReductive_tensorProduct hGd hZd
  obtain ⟨φd, hφd⟩ := hφ.exists_dual hQG hG' (hQ.isDual hG hZ hGd hZd hdual
    (isDual_of_injective hT hTd) hQd) hdual' hQGd hGd'
  have hj := isCentralPoint_kernelInclusion hQG hφ
  obtain ⟨D₁, r, hθ', hr, hS'⟩ := exists_langlandsDatum_isogeny hQG hG' hQGd hGd' hdual' hφ hφd D₂
  have : IsIso D₁.adj.unit := h _ _ _ _ _ _ _ D₁.isLocallyFreeOfRank D₁.nonempty_iso
    D₁.isClassifyingStack D₁.isDetLine D₁.isSatakeMap D₁.isVacuumCoefficient
    D₁.preservesSmallColimits D₁.hasLanglandsLaws _ D₁.adj
  obtain ⟨hU, b, ⟨t⟩, hb⟩ := exists_surjective_map_of_torus hG hGd hdual hG' hGd' hdual' hT hTd hQ
    hQd hφ hker hQG hQGd hφd hθ' hr hS' hj
  obtain ⟨g₁, hg₁⟩ := exists_isLocalSystemDictionary (X := X) hQGd D₁.isClassifyingStack
  obtain ⟨g₂, hg₂⟩ := exists_isLocalSystemDictionary (X := X) hGd' hη
  -- the kernel fixes the values of `G × S`
  obtain ⟨D₀, q, l, i, hq, hi⟩ := exists_exteriorVacuum hG hGd hdual hT hTd hQ hQd D₁
  obtain ⟨g₀, hg₀⟩ := exists_isLocalSystemDictionary (X := X) hGd D₀.isClassifyingStack
  obtain ⟨φd₁, hφd₁⟩ := hφ₁.exists_dual h₁ hG hdual₁ hdual hd₁ hGd
  have := hφ.finite_quotient
  have := finite_points (k := k) ((Λ × Z) ⧸ c.range)
  have hfix {a : Reduction φd X} (ha : IsClosedPoint a.small) {N : D₁.Sheaves}
      (hN : IsPointSheaf D₁.LS (localSystemPoint g₁ a.bundle).pt N) :
      D₁.fixedValues hj N 0 = ⊤ :=
    fixedValues_eq_top_of_torus hGd hGd' hTd hQd hφd hG hQ hφ hq i hj
      (isCentralPoint_centreHom hG P) (fun _ _ => hi hj _) hg₀ (fun hC _ _ _ hA hx hz _ hN v =>
        centreAction_app_comp_map h₁ hG hd₁ hGd hdual hφ₁ hφd₁ (isCentralPoint_centreHom h₁ P₁)
          hlive D₀ hg₀ (isCentralPoint_centreHom hG P) hC hA hx hz hN v) hg₁ ha hN 0
  -- local systems over the ground field suffice
  refine isIso_unit_of_localSystemPoints hG' hGd' hη hL hS hc hc' adj hg₂
    fun A hA => ?_
  obtain ⟨C, _, ⟨m⟩⟩ := LocalSystemPoint.exists_finiteType_hom hGd' A hA
  refine hasUnitAt_of_surjective D₂ hGd' hU (fun B hB _ => ?_) hA m
  obtain ⟨E, d, w, hw⟩ := exists_inducedBundle φd B.toBunPoint.torsor B.connection
  obtain ⟨W, hW⟩ := exists_isPointSheaf hGd' D₂ (f := g₂) B
  obtain ⟨v, hv⟩ := exists_map_ne_zero hQG hG' hQGd hGd' hdual' hφ hφd hθ' hr hS' hj hU t hb hg₁ hg₂
    (a := ⟨⟨⟨B.toBunPoint.algebra, E⟩, d⟩, B.toBunPoint.torsor, B.connection, w, hw⟩) hB
      (fun hN => hfix hB hN) hW
  exact hasUnitAt_of_map_ne_zero D₂ hGd' hU hG' hB hW hv

end SatakeTheory.MainEquivalence
