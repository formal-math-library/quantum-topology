/-
A regular element in a coset of a maximal fixed torus.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.Lie.AutomorphismFixedVector
import Canon.Lemmas.Lie.ReductiveDecomposition
import Canon.Lemmas.StatementNotions.CommutingPairs.FiniteOrder
import Canon.Lemmas.StatementNotions.CommutingPairs.TraceForm
import Mathlib.Analysis.Complex.Cardinality

/-!
# A regular element

Let `G` be a connected reductive group over `ℂ` with commuting points `s` and `t`, and let `S` be a
maximal torus that they fix.  For a general point `τ` of `S` the tangent vectors that `y = t τ`
fixes are fixed by `t` and commute with the Lie algebra of `S`.  They form a reductive Lie algebra,
and `s` acts on it.  An automorphism of a nonzero semisimple Lie algebra fixes a nonzero vector.
Such a vector would lie in the Lie algebra of `S`, which is central here, so there is none and the
Lie algebra is abelian.

## Main results

* `StatementNotions.CommutingPairs.exists_characterValue_notMem`: general points of a torus.
* `StatementNotions.CommutingPairs.exists_forall_isLieAbelian_fixedLie`: regular elements whose
  translates by the points of finite order are regular.
-/

noncomputable section

open AffineGroup
open HopfAlgebra hiding Points

namespace StatementNotions.CommutingPairs

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {X : Type} [AddCommGroup X]

/-- A torus has a point whose values at finitely many nonzero characters avoid a countable set. -/
theorem exists_characterValue_notMem [Module.Free ℤ X] {S : Set X} (hS : S.Finite)
    (h : ∀ χ ∈ S, χ ≠ 0) {C : Set ℂ} (hC : C.Countable) :
    ∃ τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ, ∀ χ ∈ S, characterValue χ τ ∉ C := by
  have := hS.to_subtype
  obtain ⟨l, hl⟩ : ∃ l : X →+ ℂ, ∀ χ : S, l χ ≠ 0 :=
    Module.Dual.exists_forall_ne_zero_of_forall_exists (fun χ : S ↦
      ({ toFun l := l χ, map_add' _ _ := rfl, map_smul' _ _ := rfl } :
        Module.Dual ℂ (X →+ ℂ))) fun χ ↦ by
        let b := Module.Free.chooseBasis ℤ X
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 ((map_ne_zero_iff b.repr b.repr.injective).2 (h χ χ.2))
        exact ⟨(Int.castAddHom ℂ).comp (b.coord i).toAddMonoidHom, by simpa using hi⟩
  have hbad : (⋃ χ : S, ⋃ c ∈ C, {z : ℂ | Complex.exp (z * l χ) = c}).Countable := by
    refine Set.countable_iUnion fun χ ↦ hC.biUnion fun c _ ↦ ?_
    obtain h0 | ⟨w, hw⟩ := Set.eq_empty_or_nonempty {z : ℂ | Complex.exp (z * l χ) = c}
    · exact h0 ▸ Set.countable_empty
    refine (Set.countable_range fun n : ℤ ↦
      (w * l χ + n * (2 * Real.pi * Complex.I)) / l χ).mono fun z hz ↦ ?_
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hz.trans hw.symm)
    exact ⟨n, (div_eq_iff (hl χ)).2 hn.symm⟩
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).1 fun he ↦ not_countable_complex (he ▸ hbad)
  let σ : Multiplicative X →* ℂ :=
    { toFun χ := Complex.exp (z * l χ.toAdd)
      map_one' := by simp
      map_mul' χ ψ := by rw [toAdd_mul, map_add, mul_add, Complex.exp_add] }
  refine ⟨.of (AddMonoidAlgebra.lift ℂ ℂ X σ), fun χ hχ hc ↦ hz (Set.mem_iUnion₂.2 ?_)⟩
  exact ⟨⟨χ, hχ⟩, _, Set.mem_iUnion.2 ⟨hc,
    ((AddMonoidAlgebra.lift_single _ _ _).trans (one_smul ℂ _)).symm⟩⟩

variable {φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ X}

/-- A vector without components in the other weight spaces is a weight vector. -/
theorem mem_weightSpace_of_act_eq_zero {M : FDComod ℂ H} {v : M} {χ : X}
    (h : ∀ ψ ≠ χ, FDComod.act (FDComod.weightFunctional φ ψ) M v = 0) :
    v ∈ FDComod.weightSpace φ M χ := by
  classical
  obtain ⟨f, hf, rfl⟩ := FDComod.exists_finsupp_weight φ M v
  refine Submodule.sum_mem _ fun ψ hψ ↦ ?_
  by_cases he : ψ = χ
  · exact he ▸ hf ψ
  · have h1 := h ψ he
    simp only [Finsupp.sum, map_sum, FDComod.act_weightFunctional_eq φ M (hf _),
      Finset.sum_ite_eq', if_pos hψ] at h1
    exact h1 ▸ zero_mem _

variable [Algebra.FiniteType ℂ H]

/-- A point of a torus acts on a weight vector by the value of the character. -/
theorem adjoint_torusPoints (σ : Multiplicative X →* ℂ) {χ : X} {ξ : PointDerivation ℂ H}
    (hξ : ξ ∈ FDComod.weightSpace φ (adjointComodule ℂ H) χ) :
    PointDerivation.adjoint (torusPoints φ (.of (AddMonoidAlgebra.lift ℂ ℂ X σ))).hom ξ =
      σ (.ofAdd χ) • ξ :=
  (convAction_adjointComodule_point _ ξ).symm.trans (BorelTorus.act_torusPoint hξ)

/-- A point of a torus acts on a weight space as a scalar. -/
theorem adjoint_torusPoints_eq_smul {χ : X} {ξ : PointDerivation ℂ H}
    (hξ : ξ ∈ FDComod.weightSpace φ (adjointComodule ℂ H) χ)
    (τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ) :
    PointDerivation.adjoint (torusPoints φ τ).hom ξ = characterValue χ τ • ξ := by
  obtain ⟨σ, hσ⟩ := (AddMonoidAlgebra.lift ℂ ℂ X).surjective τ.hom
  obtain rfl : .of (AddMonoidAlgebra.lift ℂ ℂ X σ) = τ := Points.ext fun f ↦ DFunLike.congr_fun hσ f
  rw [adjoint_torusPoints σ hξ]
  exact congrArg (· • ξ) ((AddMonoidAlgebra.lift_single _ _ _).trans (one_smul ℂ _)).symm

/-- A point that fixes the Lie algebra of a torus preserves its weight spaces. -/
theorem adjoint_mem_weightSpace [Module.Free ℤ X] {r : Points ℂ H ℂ}
    (hr : ∀ x, PointDerivation.adjoint r.hom (PointDerivation.map φ x) = PointDerivation.map φ x)
    {χ : X} {ξ : PointDerivation ℂ H} (hξ : ξ ∈ FDComod.weightSpace φ (adjointComodule ℂ H) χ) :
    PointDerivation.adjoint r.hom ξ ∈ FDComod.weightSpace φ (adjointComodule ℂ H) χ :=
  mem_weightSpace_adjointComodule_iff.2 fun l ↦ by
    obtain ⟨x, hx⟩ : ∃ x, PointDerivation.map φ x = torusLie φ l :=
      (range_torusLieHom φ).le ⟨l, rfl⟩
    rw [← hx, ← hr x, ← PointDerivation.adjoint_bracket, hx,
      mem_weightSpace_adjointComodule_iff.1 hξ l, map_smul]

variable [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive ℂ H) {s t : Points ℂ H ℂ}
  (hst : Commute s t) (ht : Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) t.hom))
  [Module.Free ℤ X] (hφ : IsFixedTorus s t φ)

include hH hst ht hφ

/-- **Regular elements**: the tangent vectors that `t τ` fixes commute if the values of the point
`τ` of a maximal torus that `s` and `t` fix are not inverse to eigenvalues of `t`. -/
theorem isLieAbelian_fixedLie {τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ}
    (hτ : ∀ χ ≠ 0, FDComod.weightSpace φ (adjointComodule ℂ H) χ ≠ ⊥ → ¬ Module.End.HasEigenvalue
      (PointDerivation.adjoint (k := ℂ) t.hom) (characterValue χ τ)⁻¹) :
    IsLieAbelian (fixedLie (t * torusPoints φ τ) (t * torusPoints φ τ)) := by
  classical
  let W : X → Submodule ℂ (PointDerivation ℂ H) :=
    FDComod.weightSpace φ (adjointComodule ℂ H)
  let S : Module.End ℂ (PointDerivation ℂ H) := PointDerivation.adjoint s.hom
  let T : Module.End ℂ (PointDerivation ℂ H) := PointDerivation.adjoint t.hom
  have hS {χ : X} {ξ : PointDerivation ℂ H} : ξ ∈ W χ → S ξ ∈ W χ :=
    adjoint_mem_weightSpace fun x ↦ (hφ.map_mem x).1
  have hT {χ : X} {ξ : PointDerivation ℂ H} : ξ ∈ W χ → T ξ ∈ W χ :=
    adjoint_mem_weightSpace fun x ↦ (hφ.map_mem x).2
  have hW (ξ : PointDerivation ℂ H) : ξ ∈ ⨆ χ, W χ :=
    (FDComod.iSup_weightSpace φ (adjointComodule ℂ H)).ge trivial
  let U : Module.End ℂ (PointDerivation ℂ H) := PointDerivation.adjoint (torusPoints φ τ).hom
  let y := t * torusPoints φ τ
  have hU {χ : X} {ξ : PointDerivation ℂ H} : ξ ∈ W χ → U ξ = characterValue χ τ • ξ := fun h ↦
    adjoint_torusPoints_eq_smul h τ
  have hcomm {R : Module.End ℂ (PointDerivation ℂ H)} (hR : ∀ {χ ξ}, ξ ∈ W χ → R ξ ∈ W χ) :
      Commute R U := LinearMap.ext fun ξ ↦ by
    change R (U ξ) = U (R ξ)
    induction hW ξ using Submodule.iSup_induction' with
    | mem χ ξ h => rw [hU h, map_smul, hU (hR h)]
    | zero => simp
    | add ξ η _ _ hξ hη => simp only [map_add, hξ, hη]
  have hy : PointDerivation.adjoint (k := ℂ) y.hom = T * U :=
    LinearMap.ext fun ξ ↦ (PointDerivation.adjoint_adjoint _ _ ξ).symm
  have hyss : Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) y.hom) := by
    rw [hy]
    refine Module.End.IsSemisimple.mul_of_commute (hcomm hT) ht <|
      Module.End.isSemisimple_of_top_le_iSup_eigenspace fun ξ _ ↦ ?_
    exact (iSup_le fun χ ξ hξ ↦ Submodule.mem_iSup_of_mem (characterValue χ τ)
      (Module.End.mem_eigenspace_iff.2 (hU hξ)) : ⨆ χ, W χ ≤ _) (hW ξ)
  have hrad := radical_fixedLie hH (Commute.refl y) hyss hyss
  -- the tangent vectors that `y` fixes
  have hfix {ξ : PointDerivation ℂ H} (hξ : ξ ∈ fixedLie y y) : ξ ∈ W 0 ∧ T ξ = ξ := by
    let p (χ : X) : Module.End ℂ (PointDerivation ℂ H) :=
      FDComod.act (FDComod.weightFunctional φ χ) (adjointComodule ℂ H)
    have hp {χ ψ : X} {η : PointDerivation ℂ H} (h : η ∈ W ψ) : p χ η = if ψ = χ then η else 0 :=
      FDComod.act_weightFunctional_eq φ (adjointComodule ℂ H) h χ
    have hpmem (χ : X) (η : PointDerivation ℂ H) : p χ η ∈ W χ :=
      FDComod.act_weightFunctional_mem φ (adjointComodule ℂ H) χ η
    have hTU (χ : X) (η : PointDerivation ℂ H) :
        p χ (T (U η)) = characterValue χ τ • T (p χ η) := by
      induction hW η using Submodule.iSup_induction' with
      | mem ψ η h =>
        rw [hU h, map_smul, map_smul, hp h, hp (hT h)]
        split_ifs with he
        · rw [he]
        · simp
      | zero => simp
      | add ξ η _ _ hξ hη => simp only [map_add, hξ, hη, smul_add]
    have h1 : T (U ξ) = ξ := (LinearMap.congr_fun hy ξ).symm.trans hξ.1
    have h2 {χ : X} (hχ : χ ≠ 0) : p χ ξ = 0 := by
      by_contra h0
      have h3 : characterValue χ τ • T (p χ ξ) = p χ ξ := by rw [← hTU, h1]
      have h4 : characterValue χ τ ≠ 0 := fun h ↦ h0 (by rw [← h3, h, zero_smul])
      exact hτ χ hχ ((Submodule.ne_bot_iff _).2 ⟨_, hpmem χ ξ, h0⟩)
        (Module.End.hasEigenvalue_of_hasEigenvector
          ⟨Module.End.mem_eigenspace_iff.2 ((eq_inv_smul_iff₀ h4).2 h3), h0⟩)
    have h3 : ξ ∈ W 0 := mem_weightSpace_of_act_eq_zero fun ψ ↦ h2
    refine ⟨h3, ?_⟩
    rwa [hU h3, show characterValue (0 : X) τ = 1 from map_one τ.hom, one_smul] at h1
  let m := fixedLie y y
  have hlie {ξ : PointDerivation ℂ H} (hξ : ξ ∈ m) (x) : ⁅PointDerivation.map φ x, ξ⁆ = 0 := by
    obtain ⟨l, hl⟩ := (range_torusLieHom φ).ge ⟨x, rfl⟩
    exact (congrArg (⁅·, ξ⁆) hl).symm.trans <|
      (mem_weightSpace_adjointComodule_iff.1 (hfix hξ).1 l).trans (by rw [map_zero, zero_smul])
  have hSy : Commute S (PointDerivation.adjoint (k := ℂ) y.hom) := by
    refine hy ▸ Commute.mul_right (LinearMap.ext fun ξ ↦ ?_) (hcomm hS)
    exact (PointDerivation.adjoint_adjoint s.hom t.hom ξ).trans <|
      (congrArg (fun r : Points ℂ H ℂ ↦ PointDerivation.adjoint r.hom ξ) hst.eq).trans
        (PointDerivation.adjoint_adjoint t.hom s.hom ξ).symm
  -- the derived algebra, with the action of `s`
  let d := LieAlgebra.derivedSeries ℂ m 1
  have hd : d = ⊥ := by
    by_contra hne
    have := LieAlgebra.hasTrivialRadical_derivedSeries_of_radical_eq_center hrad
    have : Nontrivial d := (LieSubmodule.nontrivial_iff_ne_bot _ _ _).2 hne
    let Sm : m →ₗ⁅ℂ⁆ m :=
      { toFun ξ := ⟨S ξ, (and_self_iff.2 <| (LinearMap.congr_fun hSy ξ).symm.trans <|
          congrArg S ξ.2.1 : S ξ ∈ fixedLie y y)⟩
        map_add' _ _ := Subtype.ext (map_add S _ _)
        map_smul' _ _ := Subtype.ext (map_smul S _ _)
        map_lie' := Subtype.ext (PointDerivation.adjoint_bracket _ _ _) }
    let Sd : d →ₗ⁅ℂ⁆ d :=
      { toFun ξ := ⟨Sm ξ, LieIdeal.derivedSeries_map_le 1 (LieIdeal.mem_map ξ.2)⟩
        map_add' _ _ := Subtype.ext (map_add Sm _ _)
        map_smul' _ _ := Subtype.ext (map_smul Sm _ _)
        map_lie' := Subtype.ext (Sm.map_lie _ _) }
    have hinj : Function.Injective Sd := fun ξ η h ↦ Subtype.ext <| Subtype.ext <|
      (PointDerivation.adjoint_pointInv_adjoint s.hom _).symm.trans <|
        (congrArg (fun ζ : d ↦ PointDerivation.adjoint (pointInv s.hom) (ζ : m).1) h).trans
          (PointDerivation.adjoint_pointInv_adjoint s.hom _)
    obtain ⟨v, hv0, hv⟩ := Sd.exists_apply_eq_self hinj
      (LieAlgebra.IsKilling.derivedSeries_one_eq_top ℂ d)
    -- a vector that `s` fixes lies in the Lie algebra of the torus
    obtain ⟨x, hx⟩ := hφ.mem_range v.1.1 ⟨congrArg (fun ζ : d ↦ (ζ : m).1) hv, (hfix v.1.2).2⟩
      (hlie v.1.2)
    have hc : v.1 ∈ LieAlgebra.center ℂ m := (LieModule.mem_maxTrivSubmodule ..).2 fun ξ ↦
      Subtype.ext <| (lie_skew _ _).symm.trans <| neg_eq_zero.2 <|
        (congrArg (⁅·, ξ.1⁆) hx).symm.trans (hlie ξ.2 x)
    exact hv0 <| Subtype.ext <|
      (LieAlgebra.isCompl_center_derivedSeries_of_radical_eq_center hrad).inf_eq_bot.le ⟨hc, v.2⟩
  exact ⟨fun a b ↦ hd.le <|
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (LieSubmodule.mem_top b)⟩

/-- **A regular element whose translates are regular**: for some point `τ₀` of a maximal torus that
`s` and `t` fix, the tangent vectors that `t τ₀ τ` fixes commute, for all `τ` of finite order. -/
theorem exists_forall_isLieAbelian_fixedLie : ∃ τ₀ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ,
    ∀ τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ, (∃ m, 0 < m ∧ τ ^ m = 1) →
      IsLieAbelian (fixedLie (t * torusPoints φ (τ₀ * τ)) (t * torusPoints φ (τ₀ * τ))) := by
  have hC : {ζ : ℂ | ∃ m, 0 < m ∧ ζ ^ m = 1}.Countable :=
    (Set.countable_iUnion fun m : ℕ ↦ (Polynomial.nthRootsFinset m (1 : ℂ)).countable_toSet).mono
      fun ζ ⟨m, hm, h⟩ ↦ Set.mem_iUnion.2 ⟨m, (Polynomial.mem_nthRootsFinset hm _).2 h⟩
  obtain ⟨τ₀, h⟩ := exists_characterValue_notMem
    (S := {χ | χ ≠ 0 ∧ FDComod.weightSpace φ (adjointComodule ℂ H) χ ≠ ⊥})
    ((FDComod.finite_setOf_weightSpace_ne_bot φ (adjointComodule ℂ H)).subset fun _ h ↦ h.2)
    (fun _ h ↦ h.1) (hC.image2 (Module.End.finite_hasEigenvalue
      (PointDerivation.adjoint (k := ℂ) t.hom)).countable fun ζ a ↦ a⁻¹ * ζ⁻¹)
  refine ⟨τ₀, fun τ ⟨m, hm, hτ⟩ ↦ isLieAbelian_fixedLie hH hst ht hφ fun χ hχ hW hE ↦
    h χ ⟨hχ, hW⟩ ⟨characterValue χ τ, ⟨m, hm, by rw [← map_pow, hτ, map_one]⟩, _, hE, ?_⟩⟩
  have h0 : characterValue χ τ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (characterValue χ) hτ
    rw [map_pow, h0, zero_pow hm.ne', map_one] at h1
    exact zero_ne_one h1
  simp only [inv_inv, map_mul, mul_inv_cancel_right₀ h0]

/-- **A regular element**: for some point `τ` of a maximal torus that `s` and `t` fix, the tangent
vectors that `t τ` fixes commute. -/
theorem exists_isLieAbelian_fixedLie : ∃ τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ,
    IsLieAbelian (fixedLie (t * torusPoints φ τ) (t * torusPoints φ τ)) := by
  obtain ⟨τ, h⟩ := exists_forall_isLieAbelian_fixedLie hH hst ht hφ
  exact ⟨τ, mul_one τ ▸ h 1 ⟨1, one_pos, one_pow 1⟩⟩

end StatementNotions.CommutingPairs

end
