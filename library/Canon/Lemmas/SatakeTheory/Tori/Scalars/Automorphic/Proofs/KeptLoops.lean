import Canon.Lemmas.LanglandsTheory.Family.LiftsAlongParts
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.SignKept
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.TwistTransport
import Canon.Lemmas.LanglandsTheory.Sections.OperationTransport

/-!
# Loops changing signs along paths of operations

When points lift backwards along a map of operations, going back along it and forth along another
one keeps the loops that change the signs of the roots, as long as the outputs are the module.

## Main results

* `SatakeTheory.keepsNegationLoops_of_paths`
-/

universe w u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsTheory.Sections LanglandsStatement.HeckeActionOperad
open LanglandsSpectral (operationPoints)

noncomputable section

namespace SatakeTheory

/-- Backward lifts along a class of arrows give those of each of its members. -/
theorem hasBackwardLifts_of_liftsBackwardsAlong {O : Type w} [Category.{0} O]
    {π : O ⥤ FinPtd.{w}} {B W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
    {P : Arrow (Operation π) → Prop} (hl : LiftsBackwardsAlong ω β P) {a b : Operation π}
    {f : a ⟶ b} (h₁ : P (Arrow.mk (𝟙 a))) (hf : P (Arrow.mk f)) : HasBackwardLifts ω β f := by
  refine fun C u A v hv hA => hl (u ≫ toArrow f) (fun c => ?_) A v hv hA
  obtain ⟨i, hi⟩ : ∃ i, u.app _ c = SSet.stdSimplex.obj₀Equiv.symm i :=
    ⟨_, (SSet.stdSimplex.obj₀Equiv.symm_apply_apply _).symm⟩
  change P (nerveEquiv ((toArrow f).app _ (u.app _ c)))
  have h₀ : nerveEquiv ((toArrow f).app _ (stdSimplex.obj₀Equiv.symm 0)) = Arrow.mk (𝟙 a) :=
    (congrArg nerveEquiv (yonedaEquiv_symm_app_zero _)).trans rfl
  have h₁' : nerveEquiv ((toArrow f).app _ (stdSimplex.obj₀Equiv.symm 1)) = Arrow.mk f :=
    (congrArg nerveEquiv (yonedaEquiv_symm_app_one _)).trans rfl
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> rw [hi]
  · exact h₀.symm ▸ h₁
  · exact h₁'.symm ▸ hf

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

include hG in
/-- **Back and forth along maps of operations** the loops changing signs are kept. -/
theorem keepsNegationLoops_of_paths {P : Arrow HeckeOperation.{u} → Prop}
    (hl : LiftsBackwardsAlong (globalOperations χ hχ) (globalAlgebras χ hχ) P)
    {ρ ρ' ρ'' : HeckeOperation.{u}} {f : ρ' ⟶ ρ} {f' : ρ' ⟶ ρ''} (h₁ : P (Arrow.mk (𝟙 ρ')))
    (hf : P (Arrow.mk f)) (hρ : ρ.root = ModuleOperation.modulePosition ρ.tgt)
    (hρ' : ρ'.root = ModuleOperation.modulePosition ρ'.tgt)
    (hρ'' : ρ''.root = ModuleOperation.modulePosition ρ''.tgt)
    {y : operationPoints (globalOperations χ hχ) ρ ⟶ operationPoints (globalOperations χ hχ) ρ'}
    (hy : y ≫ operationPoints.base (globalOperations χ hχ) (globalAlgebras χ hχ) ρ' =
      operationPoints.base (globalOperations χ hχ) (globalAlgebras χ hχ) ρ)
    {Hy : operationPoints (globalOperations χ hχ) ρ ⊗ Δ[1] ⟶
      dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)}
    (hyω : Hy ≫ globalOperations χ hχ = snd _ _ ≫ operationEdge f)
    (hyβ : Hy ≫ globalAlgebras χ hχ =
      fst _ _ ≫ operationPoints.base (globalOperations χ hχ) (globalAlgebras χ hχ) ρ)
    (hy₀ : ι₀ ≫ Hy = y ≫ pullback.snd _ _) (hy₁ : ι₁ ≫ Hy = pullback.snd _ _)
    {a : operationPoints (globalOperations χ hχ) ρ ⟶ operationPoints (globalOperations χ hχ) ρ''}
    {Ha : operationPoints (globalOperations χ hχ) ρ ⊗ Δ[1] ⟶
      dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)}
    (haω : Ha ≫ globalOperations χ hχ = snd _ _ ≫ operationEdge f')
    (haβ : Ha ≫ globalAlgebras χ hχ =
      fst _ _ ≫ operationPoints.base (globalOperations χ hχ) (globalAlgebras χ hχ) ρ)
    (ha₀ : ι₀ ≫ Ha = y ≫ pullback.snd _ _) (ha₁ : ι₁ ≫ Ha = a ≫ pullback.snd _ _) :
    KeepsNegationLoops χ hχ a := by
  have hW := LanglandsSpectral.leftFibrations_globalOperations χ hχ hG
  have := quasicategory_dgAlgebra k
  obtain ⟨T, P₀, hPω, hPβ, hP₀, hP₁⟩ := exists_arrowPushforward f hW
  obtain ⟨hTβ, S, hS, hi, hj⟩ := isEquivalenceOver_pushforward hW
    (hasBackwardLifts_of_liftsBackwardsAlong hl h₁ hf) hPω hPβ hP₀ hP₁
  have hT : KeepsNegationLoops χ hχ T := keepsNegationLoops_of_arrowPushforward hG hρ hPβ hP₀ hP₁
  have hSk : KeepsNegationLoops χ hχ S := hT.of_inverse hG hρ' hi hj
  -- the map back is homotopic to the inverse
  obtain ⟨r, hr₀, hr₁, hr⟩ := exists_homotopy_ends
    (operationPoints.base _ (globalAlgebras χ hχ) ρ) f hW
    (y ▷ Δ[1] ≫ P₀) Hy (by rw [Category.assoc, hPω, whiskerRight_snd_assoc]; rfl) hyω
    (by rw [Category.assoc, hPβ, whiskerRight_fst_assoc, hy]) hyβ
    (by rw [ι₀_comp_assoc, hP₀, hy₀]) (y ≫ T) (𝟙 _)
    (by rw [ι₁_comp_assoc, hP₁, Category.assoc]) (by rw [hy₁, Category.id_comp])
  have hyk : KeepsNegationLoops χ hχ y := by
    obtain ⟨-, J, hJ₀, hJ₁, hJβ, -⟩ := hi
    have h := keepsNegationLoops_iff_of_homotopy hG (y ▷ Δ[1] ≫ J)
      (by rw [Category.assoc, hJβ, whiskerRight_fst_assoc])
    have h' := keepsNegationLoops_iff_of_homotopy hG (r ≫ S) (by rw [Category.assoc, hS, hr])
    rw [ι₀_comp_assoc, ι₁_comp_assoc, hJ₀, hJ₁, Category.comp_id] at h
    rw [reassoc_of% hr₀, reassoc_of% hr₁] at h'
    exact h.2 (h'.2 hSk)
  -- and forth
  obtain ⟨T', P', hPω', hPβ', hP₀', hP₁'⟩ := exists_arrowPushforward f' hW
  have hT' : KeepsNegationLoops χ hχ T' :=
    keepsNegationLoops_of_arrowPushforward hG hρ'' hPβ' hP₀' hP₁'
  obtain ⟨s, hs₀, hs₁, hs⟩ := exists_homotopy_ends
    (operationPoints.base _ (globalAlgebras χ hχ) ρ) f' hW
    (y ▷ Δ[1] ≫ P') Ha (by rw [Category.assoc, hPω', whiskerRight_snd_assoc]; rfl) haω
    (by rw [Category.assoc, hPβ', whiskerRight_fst_assoc, hy]) haβ
    (by rw [ι₀_comp_assoc, hP₀', ha₀]) (y ≫ T') a
    (by rw [ι₁_comp_assoc, hP₁', Category.assoc]) ha₁
  have h := keepsNegationLoops_iff_of_homotopy hG s hs
  rw [hs₀, hs₁] at h
  exact h.1 (hyk.comp hT')

end SatakeTheory

end
