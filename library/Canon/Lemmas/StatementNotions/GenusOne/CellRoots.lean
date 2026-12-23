/-
Split reductive groups have a root decomposition.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.Relation
import Canon.Lemmas.FurtherNotions.Coroot.Bracket
import Canon.Lemmas.FurtherNotions.Coroot.RootHom
import Canon.Lemmas.StatementNotions.GenusOne.RootVector

/-!
# The root decomposition of a group with a big cell

The root vectors of a split reductive group span its Lie algebra together with the tangent vectors
of the torus, and the bracket of opposite root vectors is the coroot.  In characteristic zero the
root subgroups are their exponentials.

## Main results

* `HopfAlgebra.CellDatum.lie_rootDerivation_opp`: the bracket of opposite root vectors.
* `HopfAlgebra.CellDatum.range_torusLieHom_sup_span`: the torus and the root vectors span.
* `HopfAlgebra.CellDatum.exists_rootDecomposition`: the root decomposition.
-/

open FurtherNotions.Coroot Matrix.SpecialLinearGroup

universe u

namespace HopfAlgebra.CellDatum

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- The bracket of opposite root vectors is the coroot. -/
theorem lie_rootDerivation_opp (i : ι) :
    ⁅D.rootDerivation i, D.rootDerivation (D.opp i)⁆ = torusLie D.torus (corootMap k D.P i) := by
  refine lie_eq_torusLie (c := D.P.coroot' i) (D.isRootHom i) (D.isRootHom (D.opp i))
    (D.toForm_rootDerivation i) (D.toForm_rootDerivation _) fun R _ _ s t b hs ht hb => ?_
  have h1 : D.cotor i (1 : Rˣ) = 1 := by
    have h := D.cotor_mul i (1 : Rˣ) 1
    rwa [mul_one, left_eq_mul] at h
  have hU : D.x i s = rootMap D i (transvection zero_ne_one s) := by
    rw [rootMap_of_fst D i (a := 1) (by simp [transvection_coe])]
    simp [cellFst, D.x_zero, h1, transvection_coe]
  have hV : D.x (D.opp i) t = rootMap D i (transvection one_ne_zero t) := by
    rw [rootMap_of_fst D i (a := 1) (by simp [transvection_coe])]
    simp [cellFst, D.x_zero, h1, transvection_coe]
  have hb' : (↑b⁻¹ : R) = 1 - s * t :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hb]; linear_combination -t * t * hs)
  change D.x i s * D.x (D.opp i) t = D.x (D.opp i) t * D.cotor i b * D.x i s
  rw [hU, hV, ← rootMap_mul, rootMap_of_fst D i (a := b)
    (by simp [transvection_coe, Matrix.mul_apply, hb]), ← hU, ← hV, cellFst]
  congr 2
  · congr 1
    simp [transvection_coe, Matrix.mul_apply, hb']
    linear_combination -s * ht
  · simp [transvection_coe, Matrix.mul_apply, hb']
    linear_combination -t * hs

/-- Root vectors do not vanish. -/
theorem rootDerivation_ne_zero (i : ι) : D.rootDerivation i ≠ 0 := fun h => by
  obtain ⟨f, hf⟩ := (D.isRootHom i).1 Polynomial.X
  have h1 := D.toForm_rootDerivation i f
  simp [h, hf] at h1

/-- The root vectors and the tangent vectors of the torus span the Lie algebra. -/
theorem range_torusLieHom_sup_span [Finite ι] :
    LinearMap.range (torusLieHom D.torus) ⊔
      Submodule.span k (Set.range D.rootDerivation) = ⊤ := by
  have := Fintype.ofFinite ι
  refine eq_top_iff.2 fun ξ _ => ?_
  obtain ⟨⟨l, c⟩, h⟩ := (bigCellTangent_bijective (R := k) D.isRootHom D.lneg_nodup D.lpos_nodup
    D.mem_lneg_iff D.cell).2 ⟨PointDerivation.toForm k H ξ, PointDerivation.toForm_mul ξ⟩
  have h1 (f : H) : (torusTangent D.torus l : H →ₗ[k] k) f =
      PointDerivation.toForm k H (torusLie D.torus l) f := by
    have h := congrArg (fun p => (p.toAlgHom f).snd) (tangentPoint_torusTangent D.torus l)
    simp only [toAlgHom_tangentPoint, snd_tangentAlgHom] at h
    have h1 : ∀ p, (AddMonoidAlgebra.lift k (DualNumber k) X (dualCharacter l) p).snd =
        characterForm l p := fun p => by
      induction p using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, TrivSqZeroExt.snd_add, hp, hq]
      | single x c => simp [characterForm_single]
    rw [h, toForm_torusLie, ← h1, torusPoint, Points.toAlgHom_ofAlgHom]
    rfl
  have h2 (i : ι) (f : H) : ((D.isRootHom i).rootTangent k : H →ₗ[k] k) f =
      PointDerivation.toForm k H (D.rootDerivation i) f := by
    have h := congrArg (fun p => (p.toAlgHom f).snd)
      ((D.isRootHom i).tangentPoint_rootTangent (R := k))
    simp only [toAlgHom_tangentPoint, snd_tangentAlgHom] at h
    rw [h, rootPoint, Points.toAlgHom_ofAlgHom, toForm_rootDerivation, AlgHom.comp_apply,
      aeval_of_mul_self_eq_zero DualNumber.eps_mul_eps]
    simp [TrivSqZeroExt.algebraMap_eq_inl']
  have h3 : ξ = torusLie D.torus l + ∑ i, c i • D.rootDerivation i :=
    PointDerivation.ext fun f => by
      have h4 := LinearMap.congr_fun (congrArg Subtype.val h) f
      rw [bigCellTangent_apply] at h4
      refine h4.symm.trans ?_
      simp [h1, h2]
  rw [h3]
  exact Submodule.add_mem_sup ⟨l, rfl⟩ (sum_mem fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-- **The root homomorphisms of a cell datum are the exponentials of a root decomposition.** -/
theorem exists_rootDecomposition [CharZero k] [Finite ι] (hD : Function.Surjective D.torus) :
    ∃ F : RootDecomposition D.torus D.P, F.rootCurve = D.root := by
  let F : RootDecomposition D.torus D.P :=
    { rootVec := D.rootDerivation
      surjective := hD
      rootVec_ne_zero := D.rootDerivation_ne_zero
      lie_torus := fun l i => (D.isRootHom i).lie_torusLie (D.toForm_rootDerivation i) l
      lie_neg := D.lie_rootDerivation_opp
      span_eq_top := D.range_torusLieHom_sup_span }
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  refine ⟨F, funext fun i => AlgHom.ext fun f => Polynomial.ext fun n => ?_⟩
  induction n generalizing f with
  | zero =>
    rw [(D.isRootHom i).coeff_zero]
    simp [RootDecomposition.rootCurve, coeff_expCurve]
  | succ n ih =>
    have h1 := congrArg (Polynomial.coeff · n)
      ((D.isRootHom i).apply_invariantDerivation (D.toForm_rootDerivation i) f)
    have h2 := congrArg (Polynomial.coeff · n) (expCurve_invariantDerivation (F.rootVec i)
      (exists_iterate_invariantDerivation_eq_zero two_ne_zero (F.lie_corootMap_self i)) f)
    simp only [Polynomial.coeff_derivative] at h1 h2
    exact mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) (h2.symm.trans ((ih _).trans h1))

end HopfAlgebra.CellDatum
