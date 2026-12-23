import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.PowerStack
import Canon.Lemmas.MainEquivalence.Groups.CentralTorus
import Canon.Lemmas.MainEquivalence.Groups.DualQuotients
import Canon.Lemmas.MainEquivalence.Groups.Product
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.TorsorValues

/-!
# Maps from the vacuum object to the sheaf at a local system, over a covering by a product

Let `G × T ⟶ M` be an isogeny of groups, `T` a torus, and let `p` be a local system of the dual of
`M` that is trivial in the dual of `T`.  A map from the vacuum object of `G × T` to the image of the
sheaf at the local system under `p` is zero over `M` as soon as it is zero at `p`.

## Main result

* `SatakeTheory.MainEquivalence.comp_app_eq_zero_of_pointSheaf`
-/

noncomputable section

universe u

open CategoryTheory Limits SSet AlgebraicGeometry DerivedGeometry LanglandsStatement TensorProduct
  SatakeTheory.CoarseFunctor DerivedGeometry.Prestack ClassicalLanglands
  HopfAlgebra _root_.MainEquivalence LanglandsSpectral LanglandsTheory

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  [ConnectedSpace (PrimeSpectrum H')]
  {Λ' : Type u} [AddCommGroup Λ'] [Module.Free ℤ Λ'] [Module.Finite ℤ Λ']
  {Hd' : Type u} [CommRing Hd'] [HopfAlgebra k Hd'] [Algebra.FiniteType k Hd']
  [ConnectedSpace (PrimeSpectrum Hd')]
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {P' : Pinning k H' Λ'} {Pd' : Pinning k Hd' (Module.Dual ℤ Λ')}
  {Td : Pinning k (AddMonoidAlgebra k (Module.Dual ℤ Z)) (Module.Dual ℤ Z)}
  {Q : Pinning k (H ⊗[k] AddMonoidAlgebra k Z) (Λ × Z)}
  {Qd : Pinning k (Hd ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z)) (Module.Dual ℤ (Λ × Z))}
  {c : Λ' →+ Λ × Z}
  {φd : Hd ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z) →ₐc[k] Hd'}
  {ψ : AddMonoidAlgebra k (Module.Dual ℤ Z) →ₐc[k] Hd'}
  [Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k Z)]

/-- **Maps from the vacuum object to the sheaf at a local system.**  Let `G × T ⟶ M` be an isogeny,
`T` a torus, with kernel embedded in `T`, and let `N` be the direct image of a local system `p` of
`M` that is trivial in the dual of `T`.  A map `x` from the vacuum object to `N` that is zero at `p`
is zero over `M`. -/
theorem comp_app_eq_zero_of_pointSheaf (hG : IsReductive k H) (hGd : IsReductive k Hd)
    (hG' : IsReductive k H') (hGd' : IsReductive k Hd') (hdual : Q.IsDual Qd)
    (hdual' : P'.IsDual Pd') (hTd : Function.Injective Td.torus)
    (hQd : _root_.MainEquivalence.IsProduct Pd Td Qd (LinearMap.fst ℤ Λ Z).dualMap.toAddMonoidHom
      (LinearMap.snd ℤ Λ Z).dualMap.toAddMonoidHom)
    (hφd : IsIsogeny Pd' Qd φd c.toIntLinearMap.dualMap.toAddMonoidHom)
    (hker : ∀ x, ∃ y, (x, y) ∈ c.range) (hψ : ∀ a, ψ a = φd (1 ⊗ₜ a))
    (D : LanglandsDatum X Q Qd) (D' : LanglandsDatum X P' Pd') {r : D'.BG ⟶ D.BG}
    (hr : IsInducedClassifyingMap φd D'.η D.η r) {f₂ : D'.Crystals ⥤ D.Crystals}
    (s : D.e ⟶ inverseImage (localSystemsMap X r) ⋙ D'.e ⋙ f₂)
    (hs : ∀ E, f₂.IsUniversalArrowTo (s.app E))
    {BT : Prestack k} {ηT : classifyingPoints k (AddMonoidAlgebra k (Module.Dual ℤ Z)) ⟶ BT.obj}
    (hBT : IsClassifyingStack k _ ηT) {κ κ₀ : D'.BG ⟶ BT}
    (hκ : IsInducedClassifyingMap ψ D'.η ηT κ)
    (hκ₀ : IsInducedClassifyingMap
      ((Bialgebra.unitBialgHom k Hd').comp (Bialgebra.counitBialgHom k _)) D'.η ηT κ₀)
    {p : point k ⟶ D'.LS} (hp : InfinityCat.AreNaturallyEquivalentOver (localSystems X BT).proj
      (p ≫ localSystemsMap X κ).hom.left (p ≫ localSystemsMap X κ₀).hom.left)
    {W : D'.Sheaves} {w : (inverseImage p).obj W ⟶ hoObj (structureSheaf (point k))}
    (hW : ∀ V, Function.Bijective fun a : V ⟶ W => (inverseImage p).map a ≫ w)
    {N : D.Sheaves} {v : (inverseImage (localSystemsMap X r)).obj N ⟶ W}
    (hN : ∀ V, Function.Bijective fun a : V ⟶ N => (inverseImage (localSystemsMap X r)).map a ≫ v)
    {j : ℤ} (x : D.vacuum⟦j⟧ ⟶ D.e.obj N) (hx : x ≫ s.app N ≫ f₂.map (D'.e.map v) = 0) :
    x ≫ s.app N = 0 := by
  -- reductive groups
  have := connectedSpace_addMonoidAlgebra k Z
  have := connectedSpace_addMonoidAlgebra k (Module.Dual ℤ Z)
  obtain ⟨hGT, _⟩ := isReductive_tensorProduct hG (isReductive_addMonoidAlgebra k Z)
  obtain ⟨hGdT, _⟩ := isReductive_tensorProduct hGd
    (isReductive_addMonoidAlgebra k (Module.Dual ℤ Z))
  have : Algebra.Smooth k (Hd ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z)) := hGdT.1
  -- the central tori
  let l := FDComod.includeLeftBialgHom k Hd (AddMonoidAlgebra k (Module.Dual ℤ Z))
  let l' := FDComod.includeRightBialgHom k Hd (AddMonoidAlgebra k (Module.Dual ℤ Z))
  obtain rfl : ψ = φd.comp l' := DFunLike.ext _ _ hψ
  obtain ⟨i, g, -, hφ, htor, hcen, -, hfin, hig⟩ := hφd.exists_centralTorus hGd' hGdT hQd hTd
    (ψ := φd.comp l) (fun a => rfl) (ψ' := φd.comp l') (fun a => rfl)
  obtain ⟨i₀, g₀, -, hφ₀, htor₀, hcen₀, -⟩ := (IsIsogeny.refl Qd).exists_centralTorus hGdT hGdT
    hQd hTd (ψ := l) (fun a => rfl) (ψ' := l') (fun a => rfl)
  obtain ⟨_, _⟩ := free_quotient_range_dualMap (f := (LinearMap.fst ℤ Λ Z) ∘ₗ c.toIntLinearMap)
    (fun x => (hker x).elim fun y h => h.elim fun z hz => ⟨z, congrArg Prod.fst hz⟩)
    (g := c.toIntLinearMap.dualMap.toAddMonoidHom.comp
      (LinearMap.fst ℤ Λ Z).dualMap.toAddMonoidHom) fun _ => rfl
  obtain ⟨_, _⟩ := free_quotient_range_dualMap
    (LinearMap.fst_surjective (R := ℤ) (M := Λ) (M₂ := Z))
    (g := (AddMonoidHom.id _).comp (LinearMap.fst ℤ Λ Z).dualMap.toAddMonoidHom) fun _ => rfl
  exact comp_app_eq_zero_of_torsor hGT hGdT hdual hG' hGd' hdual' D D' hr hGd
    (bijective_pointsPair_tensor _) hφ₀ htor₀ hcen₀ hφ htor hcen hfin hig s hs hBT hκ hκ₀
    hp hW hN x hx

end SatakeTheory.MainEquivalence
