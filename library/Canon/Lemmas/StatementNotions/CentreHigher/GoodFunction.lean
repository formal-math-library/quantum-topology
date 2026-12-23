/-
An invariant function of one handle whose zeros contain all representations that are not good.
-/
import Canon.Lemmas.StatementNotions.CentreHigher.Coefficients
import Canon.Lemmas.StatementNotions.CentreHigher.GeneratingRepresentations
import Canon.Lemmas.StatementNotions.CentreHigher.TraceForm
import Canon.Lemmas.StatementNotions.CentreHigher.TwoPoints
import Canon.Lemmas.StatementNotions.CentreHigher.WordFunction

/-!
# Representations that are not good

On the representations of a surface group in a connected reductive group there is an invariant
function of the points of one handle that is not zero and vanishes at all representations that are
not good.

## Main results

* `StatementNotions.CentreHigher.exists_forall_isGood`
-/

open AffineGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety Module QuantumGroup
open ShortProofs.GoodLocus StatementNotions.SurfaceRelations TensorProduct

noncomputable section

namespace StatementNotions.CentreHigher

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ}

/-- The coefficients of a representation in a basis are a matrix representation. -/
theorem isComatrix_coeff (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V] :
    FDComod.IsComatrix (k := ℂ) fun i j =>
      ClassicalFunctions.coeff L (finBasis ℂ L.V j) ((finBasis ℂ L.V).coord i) :=
  ⟨fun i j => comul_classicalCoeff _ _ _, fun i j => by
    change (finBasis ℂ L.V).coord i (L.ρ 1 (finBasis ℂ L.V j)) = _
    rw [map_one, Module.End.one_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl⟩

-- the module structures of `O(G)` agree only after unfolding its ring structure
set_option backward.isDefEq.respectTransparency false in
/-- **An invariant function of one handle** that is not zero and vanishes at all representations
that are not good. -/
theorem exists_forall_isGood (G : ReductiveDatum I Λ) {g : ℕ} (n : Fin g) :
    ∃ F : ClassicalFunctions G ⊗[ℂ] ClassicalFunctions G, F ≠ 0 ∧
      RepRing.mk (ClassicalFunctions G) g (handleFunction n F) ∈
        CoordinateRing (ClassicalFunctions G) g ∧
      ∀ ρ : Representation (ClassicalFunctions G) g,
        ρ.eval (RepRing.mk _ g (handleFunction n F)) ≠ 0 → ρ.IsGood := by
  have := finiteType_classicalFunctions G
  have := isDomain_classicalFunctions G
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_classicalFunctions G
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType ℂ (ClassicalFunctions G)).out
  obtain ⟨L, hL, hLs⟩ := exists_forall_coeff_eq s
  have hc := isComatrix_coeff L
  let b := finBasis ℂ L.V
  -- the coefficients in the basis generate the functions
  have hgen : Algebra.adjoin ℂ (Set.range fun p : _ × _ =>
      ClassicalFunctions.coeff L (b p.2) (b.coord p.1)) = ⊤ := by
    refine top_le_iff.1 (hs.ge.trans (Algebra.adjoin_le fun f hf => ?_))
    obtain ⟨v, φ, rfl⟩ := hLs f hf
    rw [← entriesOf_coeffMatrix_applyₗ,
      ← b.end.sum_dual_apply_smul_coord (φ ∘ₗ LinearMap.applyₗ v), map_sum]
    refine sum_mem fun p _ => ?_
    rw [map_smul]
    have hp : ClassicalFunctions.coeff L (b p.2) (b.coord p.1) =
        entriesOf (coeffMatrix L) (b.end.coord p) :=
      (entriesOf_coeffMatrix_applyₗ ..).symm.trans (congrArg _ (b.end.ext fun r => by
        by_cases h : r.2 = p.2 <;>
          simp [Basis.end_apply_apply, h, Finsupp.single_apply, Prod.ext_iff]))
    rw [← hp]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self p)) _
  obtain ⟨x, hx⟩ := exists_pair_range_le_adjoin L
  -- points act as elements of `U(𝔤)`
  have hU (x : Points ℂ (ClassicalFunctions G) ℂ) : ∃ u, (∀ v φ, φ (L.ρ u v) =
      x.hom (ClassicalFunctions.coeff L v φ)) ∧ LinearMap.toMatrixAlgEquiv b (L.ρ u) =
        (pointMatrix hc ℂ x).1 := by
    obtain ⟨u, hu⟩ := AzumayaFibre.exists_apply_coeff_eq x.hom.toLinearMap L
    exact ⟨u, fun v φ => (hu v φ).symm, Matrix.ext fun i j =>
      (LinearMap.toMatrixAlgEquiv_apply ..).trans (hu (b j) (b.coord i)).symm⟩
  choose u hu hux using hU
  let e := LinearMap.toMatrixAlgEquiv b
  let R := L.ρ.range.map e.toAlgHom
  have hR (x) : (pointMatrix hc ℂ x).1 ∈ R := ⟨_, ⟨u x, rfl⟩, hux x⟩
  have htr : ∀ a ∈ R, (∀ c ∈ R, (c * a).trace = 0) → a = 0 := by
    rintro _ ⟨a, ha, rfl⟩ h
    refine (congrArg e (eq_zero_of_forall_trace_mul_eq_zero (fun W hW => ?_) ha
      fun c hc => ?_)).trans (map_zero e)
    · obtain ⟨W', hW', h⟩ := exists_isCompl_stable L.ρ L.iSup_weightSpace (W := W)
        fun a w hw => hW _ ⟨a, rfl⟩ w hw
      exact ⟨W', by rintro _ ⟨a, rfl⟩ w hw; exact hW' a w hw, h⟩
    · rw [LinearMap.trace_eq_matrix_trace ℂ b, ← h _ ⟨c, hc, rfl⟩]
      exact congrArg Matrix.trace (map_mul e c a)
  have hxe := Subalgebra.map_mono (f := e.toAlgHom)
    (hx (fun i => L.ρ (u (x i))) fun i => hu (x i))
  rw [AlgHom.map_adjoin, ← Set.range_comp] at hxe
  obtain ⟨F, hF0, hF, hFρ⟩ := exists_handleFunction hc hR htr (hxe.trans_eq
    (congrArg (fun f => Algebra.adjoin ℂ (Set.range f)) (funext fun i => hux (x i)))) n
  refine ⟨F, hF0, hF, fun ρ hρ => isGood_of_forall_mem_adjoin hμ
    (m := Matrix.of fun i j => ClassicalFunctions.coeff L (b j) (b.coord i))
    (fun x y => congrArg Units.val (map_mul (pointMatrix hc ℂ) x y))
    (congrArg Units.val (map_one (pointMatrix hc ℂ))) (fun x y hxy => ?_)
    fun x => hFρ ρ hρ (hR x)⟩
  refine Points.ext fun a => DFunLike.congr_fun (AlgHom.ext_of_adjoin_eq_top hgen ?_) a
  rintro _ ⟨p, rfl⟩
  exact congrFun (congrFun hxy p.1) p.2

end StatementNotions.CentreHigher
