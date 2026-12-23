import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyDiagrams
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.AlgebraValues

/-!
# Equivalent diagrams and algebras

Every diagram that is equivalent to that of a composite algebra is the diagram of an equivalent one.

## Main results

* `Supplements.exists_edge_of_diagram`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat ComparisonTheorems.TCPresentation

noncomputable section

namespace Supplements

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {n : ℕ} {I : Fin n → SimplexCategory}

/-- A diagram that is equivalent to that of an algebra is the diagram of an equivalent algebra. -/
theorem exists_edge_of_diagram (hq : IsCoCartesianFibration q)
    (hp : IsDeltaMonoidal n (deltaPower.proj q n (1 : ℕ)))
    (x : (predAlg (deltaPower.proj q n (1 : ℕ))
      (DeltaAlg.IsComposite (deltaPower.proj q n (1 : ℕ))) I : SSet.{u}) _⦋0⦌)
    {X : NDelta.over.{u} I ⟶ V}
    (h : AreNaturallyEquivalentOver q ((homVertexEquiv _ _).symm x.1 ≫ powerValue q n) X) :
    ∃ (y : (predAlg (deltaPower.proj q n (1 : ℕ))
      (DeltaAlg.IsComposite (deltaPower.proj q n (1 : ℕ))) I : SSet.{u}) _⦋0⦌)
      (e : Edge x y), IsInvertibleEdge e ∧ (homVertexEquiv _ _).symm y.1 ≫ powerValue q n = X := by
  have := hq.1
  have := hp.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨H, hH₀, hH₁, hHq, hHi⟩ := areNaturallyEquivalentOver_iff.1 h
  have sq := IsPullback.of_hasPullback q (NDelta.cut.{u} n)
  obtain ⟨ε, hε, hεt, hr⟩ := exists_evaluation_deltaPower_one (n := n) hq sq
  have hεt' : ε ≫ pullback.fst q (NDelta.cut.{u} n) = powerValue q n := hεt
  let x' := (homVertexEquiv _ _).symm x.1
  have hx' : x' ≫ deltaPower.proj q n (1 : ℕ) = NDelta.overProj.{u} I := symm_comp x
  -- the equivalence, lifted
  have w : H ≫ q = (fst _ _ ≫ NDelta.overProj.{u} I) ≫ NDelta.cut.{u} n := by
    rw [hHq, Category.assoc, powerValue_comp hq, reassoc_of% hx', Category.assoc]
  have : Mono (ι₀ : NDelta.over.{u} I ⟶ NDelta.over.{u} I ⊗ Δ[1]) :=
    mono_of_mono_fac (ι₀_fst (NDelta.over.{u} I))
  obtain ⟨K, hK₀, hKε⟩ := exists_lift_of_rlp_mono hr ι₀ x' (pullback.lift H _ w) (by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, hεt', hH₀]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, hε, hx', ι₀_fst_assoc])
  have hKt : K ≫ powerValue q n = H := by
    rw [← hεt', reassoc_of% hKε, pullback.lift_fst]
  have hKp : K ≫ deltaPower.proj q n (1 : ℕ) = fst _ _ ≫ NDelta.overProj.{u} I := by
    rw [← hε, reassoc_of% hKε, pullback.lift_snd]
  have hKi : IsInvertibleTransformation K := fun z => by
    let κ := SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ K)
    have h₁ : (powerValue q n).app _ κ = SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ H) := by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hKt]
    have h₂ : (deltaPower.proj q n (1 : ℕ)).app _ κ =
        (NDelta.{u} n).σ 0 ((NDelta.overProj.{u} I).app _ z) := by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hKp, lift_fst_assoc, SSet.const_comp,
        ← SSet.comp_const (stdSimplex.σ 0), stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    have h₃ := (isCoCartesianEdge_powerValue_iff hq κ).1 (h₁ ▸ isCoCartesianEdge_of_isInvertibleEdge
      hq.1 (Edge.mk' _) ((isInvertibleEdge_iff_edge _).1 (hHi z)))
    obtain ⟨J⟩ := h₃.invStruct_of_degenerate h₂
    exact ⟨J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩
  have hc₀ : DeltaAlg.IsComposite (deltaPower.proj q n (1 : ℕ)) I x' :=
    (vertex_mem_fullSubcomplex_iff _).1 x.2.2
  have hK : AreNaturallyEquivalentOver (deltaPower.proj q n (1 : ℕ)) x' (ι₁ ≫ K) :=
    areNaturallyEquivalentOver_iff.2 ⟨K, hK₀, rfl, by rw [hKp, hx'], hKi⟩
  have hc₁ := (DeltaAlg.isComposite_iff_of_areNaturallyEquivalent _ I
    hK.areNaturallyEquivalent).1 hc₀
  obtain ⟨g, hg⟩ := Checks.MoritaMapping.exists_hom_predAlg K hKp (fun s => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    fin_cases i
    · exact (congrArg (DeltaAlg.IsComposite _ _) hK₀).mpr hc₀
    · exact hc₁)
  have hv : (homVertexEquiv _ _).symm (g.app _ (stdSimplex.obj₀Equiv.symm 1)).1 = ι₁ ≫ K :=
    (symm_app_eq g _).trans (by rw [hg]; rfl)
  have h₀ : (predAlg (deltaPower.proj q n (1 : ℕ))
      (DeltaAlg.IsComposite (deltaPower.proj q n (1 : ℕ))) I : SSet.{u}).δ 1
      (SSet.yonedaEquiv g) = x := by
    refine (yonedaEquiv_symm_app_vertex_zero (SSet.yonedaEquiv g)).symm.trans ?_
    rw [Equiv.symm_apply_apply]
    exact Subtype.ext ((homVertexEquiv _ _).symm.injective ((symm_app_eq g _).trans
      (by rw [hg]; exact hK₀)))
  refine ⟨_, Edge.mk (SSet.yonedaEquiv g) h₀ rfl, isInvertibleEdge_of_letters hp _ fun c => ?_, ?_⟩
  · have e := comp_valueAtObject g (ComparisonTheorems.CompositeAlgebra.corollaVertex c).1
    rw [hg] at e
    have e' := (SSet.yonedaEquiv_comp g _).symm.trans (congrArg SSet.yonedaEquiv e)
    have : Quasicategory (deltaPower q n (1 : ℕ) : SSet.{u}) :=
      quasicategory_of_innerFibration (deltaPower.proj q n (1 : ℕ))
    exact (congrArg (deltaPower q n (1 : ℕ) : SSet.{u}).IsInvertibleEdge e').mpr
      ((isInvertibleEdge_iff_edge _).1 (hKi _))
  · have e := yonedaEquiv_symm_app_vertex_one (SSet.yonedaEquiv g)
    rw [Equiv.symm_apply_apply] at e
    rw [← e, hv, Category.assoc, hKt, hH₁]

end Supplements

end
