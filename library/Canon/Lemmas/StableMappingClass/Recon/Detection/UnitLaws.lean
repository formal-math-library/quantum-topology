/-
The gluing laws of the products of powers of `ψ`.
-/
import Canon.Lemmas.StableMappingClass.Recon.Detection.OpenEuler
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Laws

/-!
# The gluing laws of the products of powers of `ψ`

A product of powers of `ψ` pulls back along a gluing to the product of the same powers, with the
power zero at the node.  So these classes satisfy the laws of the gluings without edges for the
edge matrix which is one at the indices zero.

## Main results

* `StableMappingClass.Recon.hasLoopLaw_unitCoeff`, `hasPairLaw_unitCoeff`: the laws.
* `StableMappingClass.Recon.unitCoeff_eq_zero`: powers above the dimension.
* `StableMappingClass.Recon.pullback_openMap_unitSum_eq_edgeEuler`: the sum on an open stratum.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- Powers above the dimension give zero. -/
theorem unitCoeff_eq_zero (H : IntersectionFacts M) {g m : ℕ} (h : 2 < 2 * g + m)
    (q : Fin m → ℕ × Fin 1) (a : Fin m) (ha : 3 * g + m - 2 ≤ (q a).1) :
    unitCoeff M g m q = 0 :=
  vertexCoeff_eq_zero _ H _ h q a ha

/-- A last power zero may be left out. -/
theorem psiProduct_snoc_zero {g m : ℕ} (p : Fin m → ℕ × Fin 1) :
    psiProduct M (g := g) (fun a => ((Fin.snoc p (0, 0) : Fin (m + 1) → ℕ × Fin 1) a).1) =
      (List.ofFn fun a : Fin m => M.psiClass (g := g) a.castSucc ^ (p a).1).prod := by
  rw [psiProduct, List.ofFn_succ', List.prod_concat]
  simp

/-- **The law of the non-separating gluing.** -/
theorem hasLoopLaw_unitCoeff (C : GluingCalculus M) :
    HasLoopLaw M unitEdge (unitCoeff M) unitEdge 0 := by
  intro g g' n h hn hs K hK p
  have hK' : 0 < K := by omega
  rw [nodeTerm, prevTerm_zero, mul_zero, sub_zero, pairSum_unitEdge hK', loopFamily,
    graphCoeff_zero, graphCoeff_zero, unitCoeff_eq, unitCoeff_eq, psiProduct_snoc_zero,
    List.ofFn_succ', List.prod_concat, psiProduct, map_list_prod, List.map_ofFn]
  simp [Function.comp_def, C.glueNonsep g g' n h hs]

/-- **The law of the separating gluing.** -/
theorem hasPairLaw_unitCoeff (C : GluingCalculus M) :
    HasPairLaw M unitEdge (unitCoeff M) unitEdge 0 := by
  intro g n g₁ n₁ g₂ n₂ hg hn h₁ h₂ K hK p
  have hK' : 0 < K := by omega
  subst hn
  have hl := fun i => C.glueSep_left g (n₁ + n₂) g₁ n₁ g₂ n₂ hg rfl h₁ h₂ i
  have hr := fun i => C.glueSep_right g (n₁ + n₂) g₁ n₁ g₂ n₂ hg rfl h₁ h₂ i
  simp only [Fin.cast_eq_self] at hl hr
  rw [nodeTerm, prevTerm_zero, mul_zero, sub_zero, pairSum_unitEdge hK', pairFamily,
    Fin.sum_univ_one, pairClass]
  simp only [Fin.val_zero, Nat.sub_zero, graphCoeff_zero, unitCoeff_eq, psiProduct_snoc_zero]
  rw [psiProduct, map_list_prod, List.map_ofFn, List.ofFn_add, List.prod_append, map_list_prod,
    map_list_prod, List.map_ofFn, List.map_ofFn]
  simp only [Function.comp_def, map_pow, blockLabel, show ∀ i : Fin n₁,
    Fin.castLE (Nat.le_add_right n₁ n₂) i = Fin.castAdd n₂ i from fun _ => rfl, hl, hr]
  simp

/-- **The sum over the graphs with as many edges pulls back to the open stratum as the product
over the edges of `-ψ' - ψ''`.** -/
theorem pullback_openMap_unitSum_eq_edgeEuler (hM : M.IsDeligneMumford) (C : GluingCalculus M)
    {g n : ℕ} (Γ : StableGraph g n) (hn : 1 ≤ n) :
    ComplexCohomology.pullback (openMap M Γ) (unitSum M Γ.numEdges g n) =
      ComplexCohomology.pullback (openInclusion M Γ) (edgeEuler M Γ) :=
  have H := intersectionFacts_of_isDeligneMumford hM
  have h := fun N => hasLoopLaw_and_hasPairLaw C H (isVertexClass_unitCoeff C) unitEdge_symm
    (hasLoopLaw_unitCoeff C) (hasPairLaw_unitCoeff C) N
  (isOpenEulerAt hM C H (fun N => (h N).1) (fun N => (h N).2) Γ hn).2.2

end StableMappingClass.Recon
