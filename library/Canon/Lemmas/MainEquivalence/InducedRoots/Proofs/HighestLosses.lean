import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.UnipotentCharacters
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.KernelLosses
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.HighestPoles

/-!
# Kernels of irreducible representations on the chains of a Levi subgroup

Let `M` be a Levi subgroup of a reductive group `G`, with the sum `2ρ_P` of the roots of the
unipotent part. The kernel for `G` of an exterior product of irreducible representations with the
highest weights `μ j` vanishes at the chains of bundles of `M` that lose more than the sum of the
`μ j (2ρ_P)`. The one for `M` vanishes at all chains that do not lose this sum.

## Main results

* `MainEquivalence.IsHighestKernel.vanishesAt_inducedFibre`: the kernel for `G`.
* `MainEquivalence.IsHighestKernel.losesDegree_sum`,
  `MainEquivalence.IsHighestKernel.vanishesAt_of_ne`: the kernel for `M`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra DerivedGeometry ClassicalLanglands
  LanglandsStatement SSet SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.Tori
open DerivedGeometry.Prestack (SheafClasses)
open SatakeTheory.Parabolic (fixedIdeal innerAction)
open scoped TensorProduct

namespace MainEquivalence

variable {k H H' Λ A A' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CommRing A] [HopfAlgebra k A]
  [ConnectedSpace (PrimeSpectrum A)] [CommRing A'] [HopfAlgebra k A']
  [ConnectedSpace (PrimeSpectrum A')] (hH : IsReductive k H) (hH' : IsReductive k H')
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  -- the Levi subgroup
  {P : Pinning k H Λ} {P' : Pinning k H' Λ} {l : Λ →+ ℤ}
  -- the dual groups
  (hA : IsReductive k A) (hA' : IsReductive k A') {Pd : Pinning k A (Module.Dual ℤ Λ)}
  {Pd' : Pinning k A' (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) (hdual' : P'.IsDual Pd')
  {BG BM : Prestack k} {η : classifyingPoints k A ⟶ BG.obj} {η' : classifyingPoints k A' ⟶ BM.obj}
  (hη : IsClassifyingStack k A η) (hη' : IsClassifyingStack k A' η')
  -- the character of the roots of the unipotent part
  {W : FDComod.{u, u} k H'} (hW : Module.finrank k W = 1)
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  {χ : RatioFamily.{u, u + 1} L} {χ' : RatioFamily.{u, u + 1} L'} {hχ : IsDetRatio χ}
  {hχ' : IsDetRatio χ'} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))} {n s : ℕ} {e : Fin (n + 1) → Fin s}
  {μ : Fin (n + 1) → Module.Dual ℤ Λ} {z : (labelsActionFibre L' e).obj}
  (hz : IsField ((labelsActionFibre L' e).p.obj z)) {d : ℤ} (hd : losesDegree L' e W d z)

section Source

variable {ψ : Λ} (hW' : FDComod.weightSpace P'.torus W ψ = ⊤)
  {S : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hS : IsSatakeMap P'.toBorelTorus Pd'.toBorelTorus η' S)
  {f : SheafClasses (labelsActionFibre L' e).deRham}
  (h : IsHighestKernel Pd'.toBorelTorus η' S hG' e μ f)

include hH' hA' hdual' hη' hW hW' hS hz h

/-- **The kernel for `M`** does not vanish only at chains that lose the sum of the values of the
weights at that of the character. -/
theorem IsHighestKernel.losesDegree_sum (hf : ¬ VanishesAt f z) :
    losesDegree L' e W (∑ j, μ j ψ) z := by
  have : Algebra.Smooth k A' := hA'.1
  obtain ⟨x, hx, hxW⟩ := exists_coact_eq_of_finrank_eq_one hW
  let g : GroupLike k H' := ⟨x, hx⟩
  have hg : P'.torus (g : H') = .single ψ 1 := torus_eq_single hW hW' hxW
  have hg' : P'.torus ((g⁻¹ : GroupLike k H') : H') = .single (-ψ) 1 := by
    refine left_inv_eq_right_inv (a := P'.torus (g : H')) ?_ ?_
    · exact (map_mul _ _ _).symm.trans
        ((congrArg (fun y : GroupLike k H' ↦ P'.torus (y : H')) (inv_mul_cancel g)).trans
          (map_one _))
    · rw [hg, AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul, AddMonoidAlgebra.one_def]
  have key (y : GroupLike k H') {φ : Λ} (hy : P'.torus (y : H') = .single φ 1) :
      HasKernelPoles (fun j ↦ ∑ i with e i = j, μ i φ) (fun _ _ : Fin 1 ↦ (y : H')) f :=
    have := simple_characterComodule y.isGroupLikeElem_val
    have hy₁ : (y : H') = FDComod.coeffMap (characterComodule (y : H') y.isGroupLikeElem_val)
        LinearMap.id (1 : k) := (one_smul k (y : H')).symm
    h.hasKernelPoles hH' hA' hdual' hη' hS
      (isHighestWeight_characterComodule y.isGroupLikeElem_val hy) (isComatrix_groupLike y)
      fun _ _ ↦ ⟨LinearMap.id, (1 : k), hy₁⟩
  have hn : (fun j ↦ ∑ i with e i = j, μ i (-ψ)) = -fun j ↦ ∑ i with e i = j, μ i ψ :=
    funext fun _ ↦ by simp
  exact HasKernelPoles.losesDegree_sum (ν := fun i ↦ μ i ψ) (fun _ ↦ rfl) hW (g := g) hxW
    (key g hg) (hn ▸ key g⁻¹ hg') hz hf

include hd in
/-- **The kernel for `M`** vanishes at the chains over fields that do not lose the sum of the values
of the weights at that of the character. -/
theorem IsHighestKernel.vanishesAt_of_ne (hne : d ≠ ∑ j, μ j ψ) : VanishesAt f z :=
  by_contra fun hf ↦ hne (eq_of_losesDegree hW hz hd (h.losesDegree_sum hH' hA' hdual' hη' hW hz
    hW' hS hf))

end Source

include hH hH' hA hdual hη hW hz hd in
/-- **The kernel for `G`** vanishes at the chains of `M` over fields that lose more than the sum of
the values of the weights at the sum of the roots of the unipotent part. -/
theorem IsHighestKernel.vanishesAt_inducedFibre (hl : P.IsDominant l) {π : H →ₐc[k] H'}
    (hπ : Function.Surjective π) (hker : RingHom.ker π = fixedIdeal (innerAction P.torus) l)
    (hP : P'.torus.comp π = P.torus) (hpos : P'.positiveRoots = {α ∈ P.positiveRoots | l α = 0})
    (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
    (hW' : FDComod.weightSpace P'.torus W (P.twoRho - P'.twoRho) = ⊤)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {f : SheafClasses (labelsActionFibre L e).deRham}
    (h : IsHighestKernel Pd.toBorelTorus η S hG e μ f)
    (hlt : ∑ j, μ j (P.twoRho - P'.twoRho) < d) : VanishesAt f ((inducedFibre i _).obj z) := by
  have : Algebra.Smooth k A := hA.1
  obtain ⟨V, v, ξ, _, hV, -, -, -, -, hWc⟩ :=
    exists_simple_coact_eq hH hH' hl hπ hker hP hpos hW hW'
  obtain ⟨w, hw, -⟩ := finrank_eq_one_iff'.1 hW
  let b := Module.finBasis k V
  have hg := Submodule.mem_map_of_mem (f := (π : H →ₗ[k] H'))
    (FDComod.coeffSpan_eq_span_of_basis V b _ (FDComod.coact_basis V b) ▸
      FDComod.coeffMap_mem_coeffSpan V ξ v)
  rw [Submodule.map_span, ← Set.range_comp] at hg
  exact HasKernelPoles.vanishesAt_inducedFibre (ν := fun i ↦ μ i (P.twoRho - P'.twoRho))
    (fun _ ↦ rfl) hW (g := ⟨_, isGroupLikeElem_of_coact_eq hw (hWc w)⟩) hWc hz hd i
    (FDComod.isComatrix_coeff V b) hg (h.hasKernelPoles hH hA hdual hη hS hV
      (FDComod.isComatrix_coeff V b) fun a c ↦ ⟨b.coord a, b c, rfl⟩) hlt

end MainEquivalence
