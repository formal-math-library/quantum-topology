import Canon.Lemmas.SharedLemmasB.Proofs.BraidExponent
import Canon.Lemmas.SharedLemmasB.Proofs.WeylGroup
import Canon.Lemmas.Links3.Proofs.Braid.FramedClosure
import Canon.Lemmas.Links3.Proofs.QuantumGroup.RMatrixAction
import Canon.Lemmas.Links3.Proofs.QuantumInvariant.FramedInvariant

/-!
# The link invariants of a module over a quantum group

Some proofs define the Reshetikhin–Turaev invariants of links coloured by a module `V` of Lusztig's
specialisation, by a relation between links with components of period one and numbers.  The official
relations are those of the representation of the restricted quantum group on `V`.  They agree for a
Cartan datum with a symmetrizer `1`, as all simple data have, and a module of type one.

## Main results

* `isModuleOperator_iff`: the enhanced Yang–Baxter operators of the module agree.
* `isFramedLinkInvariant_iff`: the invariants of framed links agree.
* `isLinkInvariant_iff`: the invariants of links agree.
-/

noncomputable section

namespace Published3.Links.ModuleInvariant

open QuantumGroup RestrictedUq TensorProduct LetterOperator
open scoped Manifold
open Canon (LusztigSpecialisation FinDimModule)
open Canon.LusztigSpecialisation (IsFramedLinkInvariant IsLinkInvariant pivotalElement)

universe u

/-- Every official enhanced Yang–Baxter operator is one of the proofs. -/
theorem ofOther_surjective {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] :
    Function.Surjective (ofOther (K := K) (V := V)) := fun S =>
  ⟨{ R := S.R
     μ := S.μ
     a := S.a
     b := S.b
     yangBaxter := by
      have h := congrArg (TensorProduct.assoc K V V V).symm.conj S.yangBaxter
      simpa [Module.End.mul_eq_comp, LinearEquiv.conj_comp] using h
     commute_map := S.commute_map_μ
     partialTrace_R := S.partialTrace_R
     partialTrace_R_symm := S.partialTrace_R_symm }, rfl⟩

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [CharZero k] [Algebra ℚ k] {s : kˣ} {w : List I} {V : Type u} [AddCommGroup V] [Module k V]
  [Module (LusztigSpecialisation C.toOther (s ^ C.index)) V]
  [IsScalarTower k (LusztigSpecialisation C.toOther (s ^ C.index)) V] [FiniteDimensional k V]
  [Nontrivial V] (hd : ∃ i, C.d i = 1)
  (hV : Canon.LusztigSpecialisation.IsTypeOne C.toOther (s ^ C.index) V)

include hd hV

/-- **The operator of a module.** -/
theorem isModuleOperator_iff (e : Canon.EnhancedYangBaxterOperator k V) :
    Canon.LusztigSpecialisation.IsModuleOperator C.toOther (s ^ C.index)
        (s ^ (C.index / C.toOther.weightDenominator)) V w e ↔
      QuantumInvariant.IsModuleOperator C s (otherRep C (s ^ C.index) V) w (ofOther e) := by
  by_cases hw : C.IsLongestWord w
  · refine and_congr (isRMatrixCommutor_iff_eq_braiding hd hw (FinDimModule.of k _ V)
      (FinDimModule.of k _ V) hV hV) (and_congr_left' ?_)
    have hK : otherRep C (s ^ C.index) V (RestrictedUq.K (RootDatum.rootLattice C) k
        (s ^ C.index) C.twoRho) = Algebra.lsmul k k V (pivotalElement C.toOther (s ^ C.index)) := by
      refine LinearMap.ext fun v => ?_
      rw [otherRep_apply, otherEquiv_K, ← C.twoRho_toOther hw.isFiniteType]
      rfl
    rw [hK]
    exact ⟨fun h => LinearMap.ext h, fun h => LinearMap.congr_fun h⟩
  · refine iff_of_false (fun h => ?_) fun h => ?_
    · obtain ⟨⟨R, hR, -⟩, -⟩ := h
      exact hw ((SharedLemmasB.WeylGroup.isLongestWord_toOther_iff C).1 hR.2.1)
    · have h0 : (ofOther e).R.toLinearMap = 0 := by
        rw [h.1, RestrictedUq.braiding, rMatrix_of_not_isLongestWord s _ _ hw, map_zero,
          LinearMap.comp_zero]
      obtain ⟨t, ht⟩ := exists_ne (0 : V ⊗[k] V)
      exact ht ((ofOther e).R.map_eq_zero_iff.1 (LinearMap.congr_fun h0 t))

/-- **The invariant of a framed link.** -/
theorem isFramedLinkInvariant_iff {m : ℕ} (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m)
    (x : k) :
    IsFramedLinkInvariant C.toOther (s ^ C.index) (s ^ (C.index / C.toOther.weightDenominator)) V
        L.toPeriodOneFramed x ↔
      QuantumInvariant.IsModuleFramedLinkValue C s (otherRep C (s ^ C.index) V) L x := by
  constructor
  · rintro ⟨_, w, e, n, β, he, hβ, rfl⟩
    obtain ⟨β, rfl⟩ := (Bridge.Braid.groupEquiv n).surjective β
    exact ⟨w, ofOther e, n, β, (isModuleOperator_iff hd hV e).1 he, isFramedClosure_iff.1 hβ,
      FramedInvariant.framedInvariant_groupEquiv e β⟩
  · rintro ⟨w, S, n, β, hS, hβ, rfl⟩
    obtain ⟨e, rfl⟩ := ofOther_surjective S
    exact ⟨inferInstance, w, e, n, Bridge.Braid.groupEquiv n β, (isModuleOperator_iff hd hV e).2 hS,
      isFramedClosure_iff.2 hβ, (FramedInvariant.framedInvariant_groupEquiv e β).symm⟩

/-- **The invariant of a link.** -/
theorem isLinkInvariant_iff {m : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (x : k) :
    IsLinkInvariant C.toOther (s ^ C.index) (s ^ (C.index / C.toOther.weightDenominator)) V
        L.toPeriodOne x ↔
      QuantumInvariant.IsModuleLinkValue C s (otherRep C (s ^ C.index) V) L x := by
  have key (e : Canon.EnhancedYangBaxterOperator k V) {n : ℕ} (β : Braid.BraidGroup n) :
      e.invariant (Bridge.Braid.groupEquiv n β) =
        ((e.a ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β)) : kˣ) : k) *
          QuantumInvariant.framedInvariant (ofOther e) β := by
    rw [← FramedInvariant.framedInvariant_groupEquiv,
      Canon.EnhancedYangBaxterOperator.framedInvariant, SharedLemmasB.exponentSum_groupEquiv,
      ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_mul]
  constructor
  · rintro ⟨_, w, e, n, β, he, hβ, rfl⟩
    obtain ⟨β, rfl⟩ := (Bridge.Braid.groupEquiv n).surjective β
    exact ⟨w, ofOther e, n, β, (isModuleOperator_iff hd hV e).1 he,
      (BraidStrands.isClosure_iff β L).1 hβ, key e β⟩
  · rintro ⟨w, S, n, β, hS, hβ, rfl⟩
    obtain ⟨e, rfl⟩ := ofOther_surjective S
    exact ⟨inferInstance, w, e, n, Bridge.Braid.groupEquiv n β, (isModuleOperator_iff hd hV e).2 hS,
      (BraidStrands.isClosure_iff β L).2 hβ, (key e β).symm⟩

end Published3.Links.ModuleInvariant
