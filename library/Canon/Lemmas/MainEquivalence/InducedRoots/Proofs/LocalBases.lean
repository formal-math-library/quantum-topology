import Canon.Lemmas.MainEquivalence.InducedRoots.DeepQuotients
import Canon.Lemmas.MainEquivalence.InducedRoots.FrameBases
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedRootMap

/-!
# Bases of the isotropic part of adjoint sections exist locally

## Main results

* `MainEquivalence.LieSplitting.exists_isBasisModulo_locally`: the sections of a bundle have bases
  modulo multiples of the sections of another one, after one parameter is inverted.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral LanglandsTheory.LoopFamilies SatakeTheory QuadraticMap
open LanglandsStatement.FactorisationOperation (colour Label)
open LanglandsTheory.Hecke (topNode le_topNode)

set_option linter.unusedSectionVars false -- slow on relative determinants

namespace MainEquivalence.LieSplitting

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {F₁ : AdjointForm k H₁} {F : AdjointForm k H₂} (S : LieSplitting φ F₁ F)
  {X : Over (Spec (CommRingCat.of k))} [CharZero k] [IsAlgClosed k]
  [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)] (hH : IsReductive k H₂)
  [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X} {A B : ChainPoint.{u, w} X (hopfGroup k H₁)}
  (T : InducedBundles φ A) (U : InducedBundles φ B) {i j : 𝒜.Chart}
  {hA : (colour A.operation).isHecke = true} {hB : (colour B.operation).isHecke = true}
  [Subsingleton (Label A.operation)] [Subsingleton (Label B.operation)]

include hH in
/-- **Frames** of the sections of a bundle modulo multiples. -/
theorem exists_isFrameModulo (hT : IsSpinorChart 𝒜 F T.chain i) (n m : ChainNode A.operation) :
    ∃ e₀, ∀ e, e₀ ≤ e → ∃ (p : ℕ) (v w : Fin p → OuterSections T.chain hA), IsFrameModulo
      (inducedForm F 𝒜 T hA i) (LinearMap.range (nodePart T (topNode hA) S.inr))
        ((deepRange S.pos hA m e).map (nodePart T (topNode hA) S.inl)) (S.posRange T hA n) v w := by
  refine (S.exists_finite_projective hH T hA n m).imp fun _ h e he => ?_
  obtain ⟨h₁, h₂, h₃⟩ := h e he
  have hL := hT.isLagrangian hH n
  let ρ := bundleRestrict (A := A) (W := S.pos) (n := n.around Set.univ) (le_topNode hA n ∅)
  have hc : ((deepRange S.pos hA m e).map (nodePart T (topNode hA) S.inl)).comap
      (nodePart T (topNode hA) S.inl ∘ₗ ρ) = (deepRange S.pos hA m e).comap ρ := by
    rw [Submodule.comap_comp, Submodule.comap_map_eq_of_injective (S.injective_nodePart T _)]
  rw [← hc] at h₂ h₃
  exact (S.isHyperbolicSum 𝒜 T hA i).exists_isFrameModulo (M := outerRange hA n)
    ((S.outerRange_chain 𝒜 T hA i n hL) ▸ hL) LinearMap.map_le_range (Submodule.map_mono h₁)
    ((S.exists_finset_mem_deepRange hH T hT hT.card_points n m e))
    (j := nodePart T (topNode hA) S.inl ∘ₗ ρ) (LinearMap.range_comp _ _)

include hH in
/-- **Bases exist locally.** -/
theorem exists_isBasisModulo_locally (hT : IsSpinorChart 𝒜 F T.chain i)
    (n m : ChainNode A.operation) (p : Ideal A.algebra) [p.IsPrime] :
    ∃ e₀, ∀ e, e₀ ≤ e → ∃ g ∉ p, ∃ q : ℕ,
      ∀ (B : ChainPoint.{u, w} X (hopfGroup k H₁)) (f : ChainPoint.Hom A B) (U : InducedBundles φ B)
        {j : 𝒜.Chart} (hB : (colour B.operation).isHecke = true) (_ : IsSpinorChart 𝒜 F U.chain j),
        IsUnit (f.map.hom g) → ∀ {n' m' : ChainNode B.operation},
          n.around Set.univ ≤ (n'.around Set.univ).lift f.operation →
          m.around Set.univ ≤ (m'.around Set.univ).lift f.operation →
            ∃ v : Fin q → OuterBundle B S.pos hB,
              IsBasisModulo (deepRange S.pos hB m' e) (bundleRange S.pos hB n') v := by
  refine (S.exists_isFrameModulo hH T (hA := hT.isHecke) hT n m).imp fun _ h e he => ?_
  obtain ⟨r, v, w, hvw⟩ := h e he
  obtain ⟨g, hg, q, a, b, hab, hba⟩ :=
    Matrix.exists_mul_eq_smul_of_isIdempotentElem hvw.isIdempotentElem p
  refine ⟨g, hg, q, fun B f U j hB hU hu n' m' hn hm => ?_⟩
  have : Subsingleton (Label B.operation) := hU.subsingleton
  have h' := S.isFrameModulo_inducedPush hH T U hT hU f (hB := hB)
    (topNode_le_lift_of_subsingleton f.operation) hn hm hvw
  obtain ⟨v', w', hd⟩ := h'.exists_isDualModulo (σ := f.map.hom.toRingHom)
    (Matrix.ext fun _ _ => polar_inducedPush T U hT hU f _ _ _) hu hab hba
  choose x hx hx' using hd.isBasis.mem
  obtain rfl : nodePart U (topNode hB) S.inl ∘ x = v' := funext hx'
  exact ⟨x, (isBasisModulo_map_iff (S.injective_nodePart U _)).1 hd.isBasis⟩

end MainEquivalence.LieSplitting
