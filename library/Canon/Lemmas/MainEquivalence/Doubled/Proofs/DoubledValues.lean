import Canon.Lemmas.MainEquivalence.Doubled.Proofs.ConstantValues
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.DoubledMaps
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.KernelValues
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.PairedValues
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.QuotientValues
import Canon.Lemmas.MainEquivalence.Groups.ProductPositiveRoots

/-!
# Values of a doubled group

Let `M` be a doubled group of `G`, and `σ` a local system for the dual group of `G`.  If the centre
of `G` acts by one character on the values at `σ`, products of two values at `σ` are values of `M`
at the diagonal of `σ`.  Namely, the products are values of `G × G`, and the kernel of the isogeny
`G × G × Z ⟶ M` fixes these.

## Main results

* `SatakeTheory.MainEquivalence.exists_doubledValues`: the products of values.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite DerivedGeometry LanglandsStatement
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack HopfAlgebra _root_.MainEquivalence
  MonoidalCategory TensorProduct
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
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  [ConnectedSpace (PrimeSpectrum H')]
  {Λ' : Type u} [AddCommGroup Λ'] [Module.Free ℤ Λ'] [Module.Finite ℤ Λ']
  {Hd' : Type u} [CommRing Hd'] [HopfAlgebra k Hd'] [Algebra.FiniteType k Hd']
  [ConnectedSpace (PrimeSpectrum Hd')]
  {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {P' : Pinning k H' Λ'}
  {Pd' : Pinning k Hd' (Module.Dual ℤ Λ')}

/-- **Products of values are values of a doubled group**, if the centre acts on the values by one
character. -/
theorem exists_doubledValues (hG : IsReductive k H) (hGd : IsReductive k Hd) (hdual : P.IsDual Pd)
    (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤) (D : LanglandsDatum X P Pd)
    (hZ : SchemeTorsor.IsCentralPoint (centreMap P))
    {α : (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ centre P) →* kˣ} {y : D.LS.points _⦋0⦌}
    (hy : IsStronglyInitial (D.LS.proj.app _ y)) {N : D.Sheaves} (hN : IsPointSheaf D.LS y N)
    (hα : ∀ (i : ℤ) (a : D.Value N i) z, (D.centreAction hZ z).app D.vacuum ≫ a = (α z : k) • a)
    (hG' : IsReductive k H') (hGd' : IsReductive k Hd') (hdual' : P'.IsDual Pd')
    (M : DoubledGroup Z P Pd P' Pd') (D' : LanglandsDatum X P' Pd') (hθ : D'.θ = D.θ)
    {q₁ q₂ : D'.BG ⟶ D.BG} {d : D.BG ⟶ D'.BG} (h₁ : IsInducedClassifyingMap M.fst D'.η D.η q₁)
    (h₂ : IsInducedClassifyingMap M.snd D'.η D.η q₂)
    (hd : IsInducedClassifyingMap M.diagonal D.η D'.η d) :
    ∃ W, IsPointSheaf D'.LS ((Hom.points (localSystemsMap X d)).app _ y) W ∧
      Nonempty (PairedValues (D.constants N) W (localSystemsMap X q₁) (localSystemsMap X q₂)) := by
  obtain ⟨PP, T, Q, hPP, hT, hQ, hφ⟩ := M.exists_isIsogeny
  obtain ⟨PPd, Td, Qd, hPPd, hTd, hQd, hφd⟩ := M.exists_isIsogeny_dual
  -- the group `G × G`
  obtain ⟨hGG, _⟩ := isReductive_tensorProduct hG hG
  obtain ⟨hGGd, _⟩ := isReductive_tensorProduct hGd hGd
  have : Algebra.FiniteType k (H ⊗[k] H) := .trans (S := H) inferInstance inferInstance
  have : Algebra.FiniteType k (Hd ⊗[k] Hd) := .trans (S := Hd) inferInstance inferInstance
  have hdual₂ := hPP.isDual hG hG hGd hGd hdual hdual hPPd
  obtain ⟨D₂, hθ₂⟩ := exists_langlandsDatum (P := PP) hGG hGGd hdual₂ D.isLocallyFreeOfRank
    D.nonempty_iso
  obtain ⟨s, p₁, p₂, hs, hp₁, hp₂, hs₁, hs₂, hd₁, hd₂⟩ := exists_doubledMaps (X := X) M
    D.isClassifyingStack D'.isClassifyingStack D₂.isClassifyingStack h₁ h₂ hd
  obtain ⟨BT, cT, -, hBT, -⟩ := exists_classifyingStack_point k
    (AddMonoidAlgebra k (Module.Dual ℤ Z)) (isEquivalence_toAnimated k)
  obtain ⟨κ, hκ⟩ := exists_inducedMap D'.isClassifyingStack hBT
    (M.dualHom.comp (FDComod.includeRightBialgHom k (Hd ⊗[k] Hd) _))
  obtain ⟨κ₀, hκ₀⟩ := exists_inducedMap D'.isClassifyingStack hBT
    ((Bialgebra.unitBialgHom k Hd').comp (Bialgebra.counitBialgHom k _))
  -- the images of the point
  obtain ⟨p, z, hz, rfl⟩ := exists_point_hom hy
  have : Algebra.Smooth k Hd' := hGd'.1
  have : Algebra.Smooth k (Hd ⊗[k] Hd) := hGGd.1
  obtain ⟨W, hW⟩ := (isPerfectArtinStack_localSystems hGd'
    D'.isClassifyingStack).exists_isPointSheaf ((Hom.points (p ≫ localSystemsMap X d)).app _ z)
  obtain ⟨N₂, hN₂⟩ := (isPerfectArtinStack_localSystems hGGd
    D₂.isClassifyingStack).exists_isPointSheaf
      ((Hom.points ((p ≫ localSystemsMap X d) ≫ localSystemsMap X s)).app _ z)
  have hy₂ : IsStronglyInitial (D₂.LS.proj.app _
      ((Hom.points ((p ≫ localSystemsMap X d) ≫ localSystemsMap X s)).app _ z)) := by
    have h := congrArg (fun g => g.app (op ⦋0⦌) z)
      (Hom.points_proj ((p ≫ localSystemsMap X d) ≫ localSystemsMap X s))
    exact (congrArg IsStronglyInitial h).mpr hz
  obtain ⟨E, E', rfl, rfl, e₂, e₁, hE, hE'⟩ := exists_pairFactors hG hGd hdual hG hGd hdual hPP hPPd
    hP hP D₂ D D hθ₂.symm hθ₂.symm hp₁ hp₂
  -- the kernel fixes the values of `G × G`
  have := connectedSpace_addMonoidAlgebra k Z
  have := finiteType_addMonoidAlgebra k Z
  obtain ⟨hQG, _⟩ := isReductive_tensorProduct hGG (isReductive_addMonoidAlgebra k Z)
  have hj := isCentralPoint_comp_includeLeft (isCentralPoint_kernelInclusion hQG hφ)
  have := hφ.finite_quotient
  have := finite_points (k := k) (((Λ × Λ) × Z) ⧸ M.characters.range)
  have hfix (m : ℤ) : D₂.fixedValues hj N₂ m = ⊤ := eq_top_iff.2 fun x _ w => by
    obtain ⟨c₁, c₂, hc, hc₁, hc₂⟩ := exists_inverse_scalars M hPP hQ hφ D hZ hα
      (isCentralPoint_comp_includeLeft hj) (isCentralPoint_comp_includeRight hj) w
    exact (LanglandsDatum.pointAction_comp_eq_mul_smul hE hE' e₁ e₂ hGG hGGd hG hGd hG hGd
      (bijective_pointsPair_tensor _) hy₂ hN₂ (hN.of_homotopy hd₁) (hN.of_homotopy hd₂) hj _ _ hc₁
      hc₂ x).trans (by rw [hc, one_smul])
  -- the values of `M`
  obtain ⟨ρ, hρ, hρq⟩ := exists_quotientValues hGG hGGd hdual₂ (hPP.closure_positiveCoroots hP hP)
    hG' hGd' hdual' hT hTd hQ hQd hφ hφd M.exists_mem_range D₂ D' (hθ₂.trans hθ.symm) hs hBT hκ hκ₀
    (p := p ≫ localSystemsMap X d)
    (InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_left (Hom.points p)
      (areNaturallyEquivalentOver_diagonal M D.isClassifyingStack hd hBT hκ hκ₀))
    hz hW hN₂ hj hfix
  obtain ⟨σ, hσ, hσ₁, hσ₂⟩ := E.exists_values hGG hGGd hG hGd hG hGd (bijective_pointsPair_tensor _)
    hy₂ hN₂ (hN.of_homotopy hd₁) (hN.of_homotopy hd₂)
  exact ⟨W, hW, ⟨.ofInjective σ hσ ρ hρ hs₁ (InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm
    (SSet.leftFibrations.isCoCartesianFibration D.LS.property) hs₂) hσ₁ hσ₂ fun p => hρq p⟩⟩

end SatakeTheory.MainEquivalence

end
