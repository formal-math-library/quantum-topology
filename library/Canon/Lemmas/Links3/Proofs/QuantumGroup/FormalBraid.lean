import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalElements
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalRootVector
import Canon.QuantumGroup.BraidAutomorphism

/-!
# Braid automorphisms of the quantum group over formal power series

For a Cartan datum of finite type Lusztig's symmetry `T_i`, given on the symbols `H j`, `E j`, `F j`
of `Canon.FormalQuantumGroup`, is the official braid automorphism at `q = e^{ℏ / 2}`, and the
composite of the symmetries along a word is the composite of these automorphisms.

## Main results

* `equiv_braidSymmetry`: the symmetry of an index.
* `equiv_braidWord`: the composite along a word.
-/

noncomputable section

namespace Published3.Links.FormalQuantumGroup

open PowerSeries QuantumGroup Canon.FormalQuantumGroup
open QuantumGroup.UhB (halfParameter)

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {d : I → kˣ}

/-- **The symmetry `T_i`**, extended to all series in the symbols, is the official braid
automorphism. -/
theorem equiv_braidSymmetry (hd : ∀ i, (d i : k) = C.d i) (hC : C.IsFiniteType) (i : I)
    (u : PowerSeries (Free I k)) :
    equiv C d hd (mk C.toOther.a d (Canon.HAdic.extend (braidSymmetry C.toOther.a d i) u)) =
      UhB.braidAut k C (halfParameter k) hC (constantCoeff_halfParameter_ne_zero k) i
        (equiv C d hd (mk C.toOther.a d u)) := by
  obtain ⟨T, hT⟩ := exists_braidSymmetry_hom_of_scaling (d := d) (D := C.toOther)
    (C.isFiniteType_toOther hC) one_ne_zero (fun l => by simp [hd]) i
  have h := (UhB.existsUnique_isBraidAut k C (halfParameter k) hC
    (constantCoeff_halfParameter_ne_zero k) i).choose_spec.1
  change UhB.IsBraidAut k C (halfParameter k) i (UhB.braidAut k C (halfParameter k) hC
    (constantCoeff_halfParameter_ne_zero k) i) at h
  set B := UhB.braidAut k C (halfParameter k) hC (constantCoeff_halfParameter_ne_zero k) i
  have hT' : ∀ z, equiv C d hd (T (symbolLift C d z)) = _ := fun z =>
    (congrArg (equiv C d hd)
      (DFunLike.congr_fun (symbolLift_comp_braidSubst hd i T hT) z)).symm.trans
        (DFunLike.congr_fun (equiv_comp_symbolLift hd)
          (braidSubst k⟦X⟧ (UhB.q k (halfParameter k)) C i z))
  have key : (B : UhB k C (halfParameter k) →ₐ[k⟦X⟧] UhB k C (halfParameter k)) =
      (equiv C d hd).toAlgHom.comp (T.comp (equiv C d hd).symm.toAlgHom) := by
    have e : ∀ {x y}, equiv C d hd x = y → B y = equiv C d hd (T x) →
        (B : UhB k C (halfParameter k) →ₐ[k⟦X⟧] UhB k C (halfParameter k)) y =
          (equiv C d hd).toAlgHom.comp (T.comp (equiv C d hd).symm.toAlgHom) y := by
      rintro x _ rfl h
      refine h.trans (congrArg (fun z => equiv C d hd (T z)) ?_)
      exact ((equiv C d hd).symm_apply_apply x).symm
    refine UhB.hom_ext (fun j => e (equiv_E hd j) ?_) (fun j => e (equiv_F hd j) ?_)
      fun j => e (equiv_H hd j) ?_
    · have hj := hT' (FreeAlgebra.ι k⟦X⟧ (Sum.inl j))
      rw [show symbolLift C d (FreeAlgebra.ι k⟦X⟧ (Sum.inl j)) = E C.toOther.a d j by
        simp [symbolLift]] at hj
      rw [hj]
      by_cases hji : j = i
      · subst hji
        simp [braidSubst, h.2.1]
      · simp [braidSubst, hji, h.2.2.2.1 j hji, dividedPowerB]
    · have hj := hT' (FreeAlgebra.ι k⟦X⟧ (Sum.inr (Sum.inl j)))
      rw [show symbolLift C d (FreeAlgebra.ι k⟦X⟧ (Sum.inr (Sum.inl j))) = F C.toOther.a d j by
        simp [symbolLift]] at hj
      rw [hj]
      by_cases hji : j = i
      · subst hji
        simp [braidSubst, h.2.2.1]
      · simp [braidSubst, hji, h.2.2.2.2 j hji, dividedPowerB]
    · have hj : T (H C.toOther.a d j) = H C.toOther.a d j - C.cartan j i • H C.toOther.a d i := by
        rw [H, hT, Canon.HAdic.extend_apply_C, (braidSymmetry_generators C.toOther.a d i j).1]
        simp [H, Int.cast_smul_eq_zsmul]
      rw [hj, h.1, map_sub, map_zsmul, equiv_H, equiv_H]
  have := DFunLike.congr_fun key (equiv C d hd (mk C.toOther.a d u))
  refine Eq.trans ?_ this.symm
  rw [← hT]
  exact congrArg (fun z => equiv C d hd (T z)) ((equiv C d hd).symm_apply_apply _).symm

/-- **The composite along a word**, extended to all series in the symbols, is the composite of the
official braid automorphisms. -/
theorem equiv_braidWord (hd : ∀ i, (d i : k) = C.d i) (hC : C.IsFiniteType) (w : List I)
    (u : PowerSeries (Free I k)) :
    equiv C d hd (mk C.toOther.a d (Canon.HAdic.extend (braidWord C.toOther.a d w) u)) =
      (w.map (UhB.braidAut k C (halfParameter k) hC (constantCoeff_halfParameter_ne_zero k))).prod
        (equiv C d hd (mk C.toOther.a d u)) := by
  induction w with
  | nil =>
    refine congrArg (fun v => equiv C d hd (mk C.toOther.a d v)) ?_
    exact Canon.HAdic.extend_constSeries_comp (AlgHom.id k (Free I k)) u
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, AlgEquiv.mul_apply, ← ih, ← equiv_braidSymmetry hd hC i]
    exact congrArg (fun v => equiv C d hd (mk C.toOther.a d v)) (Canon.HAdic.extend_extend _ _ u)

end Published3.Links.FormalQuantumGroup
