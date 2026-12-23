import Canon.Lemmas.LanglandsTheory.Tori.Proofs.LocalSystemsProduct
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.IsogenyDatum
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.PointMaps
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.SimplyConnectedFactors
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.ImageSheaves
import Canon.Lemmas.MainEquivalence.Isogeny.KernelScheme
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.IsogenyValues
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PointValues
import Canon.Lemmas.MainEquivalence.Torus.DualPinning
import Canon.Lemmas.MainEquivalence.Torus.Proofs.TrivialCentre
import Canon.Lemmas.MainEquivalence.Torus.Reductive

/-!
# Values of a quotient by a subgroup of a torus

Let `G × T ⟶ M` be an isogeny of reductive groups, where `T` is a torus and the kernel embeds in
`T`.  Let `σ` be a local system for the dual group of `M` that is trivial in the dual torus of `T`.
If the kernel fixes the values of `G` at the image of `σ`, these are values of `M` at `σ`.

## Main results

* `SatakeTheory.MainEquivalence.exists_quotientValues`: the injective map of values.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite DerivedGeometry LanglandsStatement
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack HopfAlgebra _root_.MainEquivalence
  SatakeTheory.CoarseFunctor TensorProduct
open InfinityCat (IsStronglyInitial AreNaturallyEquivalentOver)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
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
  {φd : Hd ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z) →ₐc[k] Hd'}

/-- **Values of a quotient by a subgroup of a torus.**  The values of `G` at the image of a local
system `p` for the dual group of `M` are values of `M` at `p`. -/
theorem exists_quotientValues (hG : IsReductive k H) (hGd : IsReductive k Hd) (hdual : P.IsDual Pd)
    (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤) (hG' : IsReductive k H')
    (hGd' : IsReductive k Hd') (hdual' : P'.IsDual Pd') (hT : Function.Injective T.torus)
    (hTd : Function.Injective Td.torus)
    (hQ : _root_.MainEquivalence.IsProduct P T Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))
    (hQd : _root_.MainEquivalence.IsProduct Pd Td Qd (LinearMap.fst ℤ Λ Z).dualMap.toAddMonoidHom
      (LinearMap.snd ℤ Λ Z).dualMap.toAddMonoidHom)
    (hφ : IsIsogeny Q P' φ c) (hφd : IsIsogeny Pd' Qd φd c.toIntLinearMap.dualMap.toAddMonoidHom)
    (hker : ∀ x, ∃ y, (x, y) ∈ c.range) (D : LanglandsDatum X P Pd) (D' : LanglandsDatum X P' Pd')
    (hθ : D.θ = D'.θ) {s : D'.BG ⟶ D.BG}
    (hs : IsInducedClassifyingMap (φd.comp (FDComod.includeLeftBialgHom k Hd _)) D'.η D.η s)
    {BT : Prestack k} {ηT : classifyingPoints k (AddMonoidAlgebra k (Module.Dual ℤ Z)) ⟶ BT.obj}
    (hBT : IsClassifyingStack k _ ηT) {κ κ₀ : D'.BG ⟶ BT}
    (hκ : IsInducedClassifyingMap (φd.comp (FDComod.includeRightBialgHom k Hd _)) D'.η ηT κ)
    (hκ₀ : IsInducedClassifyingMap
      ((Bialgebra.unitBialgHom k Hd').comp (Bialgebra.counitBialgHom k _)) D'.η ηT κ₀)
    {p : point k ⟶ D'.LS} (hp : AreNaturallyEquivalentOver (localSystems X BT).proj
      (Hom.points (p ≫ localSystemsMap X κ)) (Hom.points (p ≫ localSystemsMap X κ₀)))
    {z : (point k).points _⦋0⦌} (hz : IsStronglyInitial z) {W : D'.Sheaves}
    (hW : IsPointSheaf D'.LS ((Hom.points p).app _ z) W) {N : D.Sheaves}
    (hN : IsPointSheaf D.LS ((Hom.points (p ≫ localSystemsMap X s)).app _ z) N)
    (hj : SchemeTorsor.IsCentralPoint
      (kernelInclusion Q c ≫ isogenyHom (FDComod.includeLeftBialgHom k H _)))
    (hfix : ∀ m, D.fixedValues hj N m = ⊤) :
    ∃ ρ : ∀ m, D.Value N m →ₗ[k] D'.Value W m, (∀ m, Function.Injective (ρ m)) ∧
      ∀ {Y : Prestack k} (q : D.LS ⟶ Y) m a, LanglandsDatum.ComesFrom q a ↔
        LanglandsDatum.ComesFrom (localSystemsMap X s ≫ q) (ρ m a) := by
  have := connectedSpace_addMonoidAlgebra k Z
  have := connectedSpace_addMonoidAlgebra k (Module.Dual ℤ Z)
  have := finiteType_addMonoidAlgebra k Z
  have := finiteType_addMonoidAlgebra k (Module.Dual ℤ Z)
  have hTG := isReductive_addMonoidAlgebra k Z
  have hTGd := isReductive_addMonoidAlgebra k (Module.Dual ℤ Z)
  obtain ⟨hQG, _⟩ := isReductive_tensorProduct hG hTG
  obtain ⟨hQGd, _⟩ := isReductive_tensorProduct hGd hTGd
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k Z) :=
    .trans (S := H) inferInstance inferInstance
  have : Algebra.FiniteType k (Hd ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z)) :=
    .trans (S := Hd) inferInstance inferInstance
  have hQQ := hQ.isDual hG hTG hGd hTGd hdual (isDual_of_injective hT hTd) hQd
  have hTT := isDual_of_injective hT hTd
  -- a Langlands functor of `G × T`
  obtain ⟨D₁, r, hθ₁, hr, hS⟩ := exists_langlandsDatum_isogeny hQG hG' hQGd hGd' hdual' hφ hφd D'
  obtain ⟨D₂, E, E', e₁, e₂, hE, hE', hT'⟩ := exists_torusFactor hG hGd hdual hTG hTGd hTT hQ hQd hP
    hT D₁ D (hθ.trans hθ₁.symm)
  have hrq : AreNaturallyEquivalentOver D.LS.proj
      (Hom.points (localSystemsMap X r ≫ localSystemsMap X E.q₁))
      (Hom.points (localSystemsMap X s)) := by
    rw [← localSystemsMap_comp]
    exact areNaturallyEquivalentOver_localSystemsMap X (Tori.areNaturallyEquivalentOver_of_induced
      D'.isClassifyingStack D.isClassifyingStack
      (Tori.isInducedClassifyingMap_comp hr E.isInduced₁) hs)
  -- the sheaves of the images of the point
  have : Algebra.Smooth k (Hd ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z)) := hQGd.1
  have : Algebra.Smooth k (AddMonoidAlgebra k (Module.Dual ℤ Z)) := hTGd.1
  obtain ⟨N₁, hN₁⟩ := (isPerfectArtinStack_localSystems hQGd
    D₁.isClassifyingStack).exists_isPointSheaf ((Hom.points (p ≫ localSystemsMap X r)).app _ z)
  obtain ⟨N₂, hN₂⟩ := (isPerfectArtinStack_localSystems hTGd
    D₂.isClassifyingStack).exists_isPointSheaf ((Hom.points (localSystemsMap X E.q₂)).app _
      ((Hom.points (p ≫ localSystemsMap X r)).app _ z))
  have hN' : IsPointSheaf D.LS ((Hom.points (localSystemsMap X E.q₁)).app _
      ((Hom.points (p ≫ localSystemsMap X r)).app _ z)) N :=
    IsPointSheaf.of_homotopy (T := D'.LS) (y := (Hom.points p).app _ z)
      (InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm
        (SSet.leftFibrations.isCoCartesianFibration D.LS.property) hrq) hN
  have hy : IsStronglyInitial (D₁.LS.proj.app _ ((Hom.points (p ≫ localSystemsMap X r)).app _ z)) :=
    (congrArg IsStronglyInitial (congrArg (fun g => g.app (op ⦋0⦌) z)
      (Hom.points_proj (p ≫ localSystemsMap X r)))).mpr hz
  -- the values of `G × T`
  have := D₂.isIso_unit_of_injective hTG hTGd hTT hT
  obtain ⟨φ', hφ', hφq⟩ := E.exists_values_of_isIso hQG hQGd hG hGd hTG hTGd
    (bijective_pointsPair_tensor _) hy hN₁ hN' hN₂
  have := hφ.finite_quotient
  have := finite_points (k := k) ((Λ × Z) ⧸ c.range)
  have hjK := isCentralPoint_kernelInclusion hQG hφ
  have hfix₁ (m : ℤ) : D₁.fixedValues hjK N₁ m = ⊤ := eq_top_iff.2 fun a _ w => by
    refine (LanglandsDatum.pointAction_comp_eq_mul_smul hE hE' e₂ e₁ hQG hQGd hG hGd hTG hTGd
      (bijective_pointsPair_tensor _) hy hN₁ hN' hN₂ hjK hj (isCentralPoint_comp_includeRight hjK)
      (c₁ := 1) (c₂ := 1) (fun m a => ?_) (fun m b => ?_) a).trans (by rw [one_mul, one_smul])
    · exact ((hfix m).ge (Submodule.mem_top (x := a)) w).trans (one_smul k a).symm
    · rw [D₂.pointAction_app_vacuum hTG hTGd hTT hT, one_smul]
      exact Category.id_comp b
  -- the values of `M`
  obtain ⟨w, hw⟩ := IsPointSheaf.exists_forall_bijective (p := p) hW hz
  obtain ⟨n, hn⟩ := IsPointSheaf.exists_forall_bijective (p := p ≫ localSystemsMap X r) hN₁ hz
  obtain ⟨v, hv⟩ := exists_forall_bijective_comp (F := hoPull (localSystemsMap X r))
    (eqToIso (CoarseFunctor.hoPull_comp rfl)) hw hn
  obtain ⟨ρ, hρ, hρq⟩ := exists_isogenyValues hQG hG' hQGd hGd' hdual' hφ hφd D₁ D' hθ₁ hr hS hjK hv
    (fun s hs j x => comp_app_eq_zero_of_pointSheaf hG hGd hG' hGd' hQQ hdual' hTd hQd hφd hker
      (ψ := φd.comp (FDComod.includeRightBialgHom k Hd _)) (fun _ => rfl) D₁ D' hr s hs hBT hκ hκ₀
      hp hw hv x) hfix₁
  refine ⟨fun m => ρ m ∘ₗ φ' m, fun m => (hρ m).comp (hφ' m), fun {Y} q m a => ?_⟩
  have hY := SSet.leftFibrations.isCoCartesianFibration Y.property
  have := hY.1
  have e := InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_right (Hom.points q)
    (Hom.points_proj q) hrq
  refine (hφq q m a).trans ⟨fun h => ((hρq _).1 m _ h).of_homotopy e, fun h => (hρq _).2 ?_ m _
    (h.of_homotopy (InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm hY e))⟩
  intro ξ hξ e' N j g
  have hN : (hoPull (localSystemsMap X E.q₁ ≫ q)).obj N =
    (hoPull (localSystemsMap X E.q₁)).obj ((hoPull q).obj N) :=
      (Functor.congr_obj (CoarseFunctor.hoPull_comp rfl) N).symm
  revert g
  rw [hN]
  exact E.eq_zero_of_translation hT' hQG hT hQ D.isClassifyingStack E.isInduced₁ hker hjK hξ e' _

end SatakeTheory.MainEquivalence

end
