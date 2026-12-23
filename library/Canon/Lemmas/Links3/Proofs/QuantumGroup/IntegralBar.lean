import Canon.Bridge.Proofs.QuantumGroup.Idempotented
import Canon.Lemmas.QuantumGroup.IdempotentedSl2Iso
import Canon.Lemmas.QuantumGroup.Sl2Dot.BarBasic
import Canon.QuantumGroup.IdempotentedBar

/-!
# The bar involution of the integral form of the idempotented quantum group

`Canon.RootDatum.integralBar` is the bar involution of the integral form of `U̇`, on each weight
space, for any root datum. Under the isomorphisms of weight spaces it is the restriction of the
official bar involution `QuantumGroup.Udot.bar`. For the root datum of `sl₂` the integral form is
a part of the official ring `QuantumGroup.Sl2Dot.integralForm`, and the bar involution is the
restriction of `QuantumGroup.Sl2Dot.bar`.

## Main definitions

* `Published3.Links.toSl2Dot`: the integral form of a weight space, for the root datum of `sl₂`, in
  `QuantumGroup.Sl2Dot.integralForm`.

## Main results

* `Published3.Links.ofOther_integralBar`: the two bar involutions agree, for every root datum.
* `Published3.Links.toSl2Dot_integralBar`: for `sl₂` they agree with that of `Sl2Dot`.
-/

noncomputable section

open QuantumGroup

namespace Published3.Links

variable {I X : Type*} [AddCommGroup X] (C : CartanDatum I) (α : I → X) (h : I → X →+ ℤ)
  (hα : ∀ i j, h i (α j) = C.cartan i j)

/-- Conjugating the coefficients of a combination of words is the same in both free algebras. -/
private theorem freeWordEquiv_symm_barWord (a : Canon.RootDatum.FreeWord I) :
    freeWordEquiv.symm (Canon.RootDatum.barWord a) =
      LusztigFree.bar (freeWordEquiv.symm a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single w c =>
    have hw : (MonoidAlgebra.single w c : Canon.RootDatum.FreeWord I) =
        c • Canon.RootDatum.word w.toList := by
      simp [Canon.RootDatum.word]
    rw [hw, LinearMap.map_smulₛₗ, Canon.RootDatum.barWord_word, map_smul, map_smul,
      LusztigFree.bar_smul, freeWordEquiv_symm_word]
    congr 1
    exact (LusztigFree.bar_word _).symm

/-- The bar involution of the idempotented quantum group is the official one on every weight
space. -/
theorem ofOther_idempotentedBar {lam mu : X} (x : (C.rootDatum α h hα).IdempotentedHom lam mu) :
    Udot.ofOther C α h hα lam mu ((C.rootDatum α h hα).idempotentedBar lam mu x) =
      Udot.bar C α h lam mu (Udot.ofOther C α h hα lam mu x) := by
  obtain ⟨a, rfl⟩ := (C.rootDatum α h hα).toHom_surjective _ _ x
  exact Subtype.ext (congrArg (UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam)
    (freeWordEquiv_symm_barWord a.1))

/-- The bar involution of the integral form, `Canon.RootDatum.integralBar`, is the restriction of
the official bar involution of the idempotented quantum group. -/
theorem ofOther_integralBar {lam mu : X} (x : (C.rootDatum α h hα).integralForm lam mu) :
    (AUdot.ofOther C α h hα lam mu ((C.rootDatum α h hα).integralBar lam mu x)).1 =
      Udot.bar C α h lam mu (AUdot.ofOther C α h hα lam mu x).1 :=
  ofOther_idempotentedBar C α h hα x.1

/-! ### The case of `sl₂` -/

section SlTwo

open Sl2Dot (qUnit idem)
open UdotSl2 (root coroot letter toUdot)

variable (C : CartanDatum (Fin 1)) (hd : C.d 0 = 1)

/-- The simple root and the simple coroot of `sl₂` pair to the Cartan matrix. -/
theorem coroot_root_slTwo (i j : Fin 1) : coroot i (root j) = C.cartan i j := by
  rw [Subsingleton.elim j i, C.cartan_diag]
  rfl

/-- A product of divided powers of `E` and `F` and an idempotent lies in the integral form. -/
private theorem exists_mem_integralForm (w : List (ℤˣ × Fin 1 × ℕ)) (n : ℤ) :
    ∃ y ∈ Sl2Dot.integralForm, (∃ m, idem m * Sl2Dot.Udot.incl y = Sl2Dot.Udot.incl y) ∧
      Sl2Dot.Udot.incl y =
        (w.map fun s => dividedPowerB qUnit (letter (s.1, s.2.1)) s.2.2).prod * idem n := by
  have hE : ∀ (a : ℕ) (m : ℤ), ∃ y ∈ Sl2Dot.integralForm,
      Sl2Dot.Udot.incl y = dividedPowerB qUnit Sl2Dot.E a * idem m := fun a m =>
    ⟨⟨_, NonUnitalAlgebra.subset_adjoin (RatFunc ℚ) ⟨_, 1, m, (mul_one _).symm⟩⟩,
      NonUnitalSubring.subset_closure ⟨0, a, m, Or.inl (by rw [zpow_zero, one_smul]; rfl)⟩, rfl⟩
  have hF : ∀ (a : ℕ) (m : ℤ), ∃ y ∈ Sl2Dot.integralForm,
      Sl2Dot.Udot.incl y = dividedPowerB qUnit Sl2Dot.F a * idem m := fun a m =>
    ⟨⟨_, NonUnitalAlgebra.subset_adjoin (RatFunc ℚ) ⟨_, 1, m, (mul_one _).symm⟩⟩,
      NonUnitalSubring.subset_closure ⟨0, a, m, Or.inr (by rw [zpow_zero, one_smul]; rfl)⟩, rfl⟩
  induction w with
  | nil =>
    obtain ⟨y, hy, e⟩ := hE 0 n
    have e' : Sl2Dot.Udot.incl y = idem n := by rw [e]; simp [dividedPowerB]
    exact ⟨y, hy, ⟨n, by rw [e', Sl2Dot.idem_mul_idem]⟩, by rw [e']; simp⟩
  | cons s w ih =>
    obtain ⟨y, hy, ⟨m, hm⟩, e⟩ := ih
    obtain ⟨z, hz, ⟨m', hm'⟩, ez⟩ : ∃ z ∈ Sl2Dot.integralForm,
        (∃ m', idem m' * Sl2Dot.Udot.incl z = Sl2Dot.Udot.incl z) ∧
        Sl2Dot.Udot.incl z = dividedPowerB qUnit (letter (s.1, s.2.1)) s.2.2 * idem m := by
      rcases Int.units_eq_one_or s.1 with h | h
      · obtain ⟨z, hz, ez⟩ := hE s.2.2 m
        refine ⟨z, hz, ⟨m + 2 * s.2.2, ?_⟩, by rw [ez, letter, if_pos h]⟩
        rw [ez, Sl2Dot.divPow_E_mul_idem, ← mul_assoc, Sl2Dot.idem_mul_idem]
      · obtain ⟨z, hz, ez⟩ := hF s.2.2 m
        refine ⟨z, hz, ⟨m - 2 * s.2.2, ?_⟩, by rw [ez, letter, if_neg (by rw [h]; decide)]⟩
        rw [ez, Sl2Dot.divPow_F_mul_idem, ← mul_assoc, Sl2Dot.idem_mul_idem]
    refine ⟨z * y, mul_mem hz hy, ⟨m', by rw [map_mul, ← mul_assoc, hm']⟩, ?_⟩
    rw [map_mul, ez, mul_assoc, hm, e, List.map_cons, List.prod_cons, mul_assoc]

/-- The value at `q` of a Laurent polynomial with integral coefficients lies in `ℤ[q, q⁻¹]`. -/
private theorem laurentEval_mem (p : LaurentPolynomial ℤ) :
    UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate p ∈
      Subring.closure {Sl2Dot.q, Sl2Dot.q⁻¹} := by
  induction p using LaurentPolynomial.induction_on' with
  | add p r hp hr => rw [map_add]; exact add_mem hp hr
  | C_mul_T n a =>
    rw [map_mul, UdotOver.laurentEval_C, UdotOver.laurentEval_T]
    refine mul_mem (intCast_mem _ a) ?_
    have hq : ((Udot.indeterminate : (RatFunc ℚ)ˣ) : RatFunc ℚ) = Sl2Dot.q := rfl
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · have h := pow_mem (Subring.subset_closure (s := {Sl2Dot.q, Sl2Dot.q⁻¹}) (Or.inl rfl)) k
      simpa [hq] using h
    · have h := pow_mem (Subring.subset_closure (s := {Sl2Dot.q, Sl2Dot.q⁻¹}) (Or.inr rfl)) k
      simpa [hq] using h

/-- The integral form of a weight space, for the root datum of `sl₂`, lies in the integral form of
`U̇(sl₂)`. -/
theorem toUdot_mem_integralForm {lam mu : ℤ} (x : AUdot.Hom C root coroot lam mu) :
    toUdot C hd lam mu x.1 ∈ Sl2Dot.integralForm := by
  obtain ⟨x, hx⟩ := x
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨y, hy, -, e⟩ := exists_mem_integralForm w lam
    rw [← UdotSl2.incl_toUdot_divWord C hd w lam mu hw] at e
    exact Sl2Dot.Udot.incl_injective e ▸ hy
  | zero => exact (map_zero (toUdot C hd lam mu)).symm ▸ zero_mem _
  | add x y _ _ hx hy => exact (map_add (toUdot C hd lam mu) x y).symm ▸ add_mem hx hy
  | smul p x _ hx =>
    exact (map_smul (toUdot C hd lam mu) (UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate p)
      x).symm ▸ Sl2Dot.smul_mem_integralForm (laurentEval_mem p) hx

/-- The integral form of a weight space, for the root datum of `sl₂`, as a part of the integral
form of `U̇(sl₂)`. -/
def toSl2Dot (lam mu : ℤ) :
    (C.rootDatum root coroot (coroot_root_slTwo C)).integralForm lam mu →+
      Sl2Dot.integralForm where
  toFun x := ⟨toUdot C hd lam mu (AUdot.ofOther C root coroot (coroot_root_slTwo C) lam mu x).1,
    toUdot_mem_integralForm C hd _⟩
  map_zero' := Subtype.ext ((congrArg (fun y : AUdot.Hom C root coroot lam mu =>
    toUdot C hd lam mu y.1) (map_zero _)).trans
    (map_zero (toUdot C hd lam mu)))
  map_add' x y := Subtype.ext ((congrArg (fun y : AUdot.Hom C root coroot lam mu =>
    toUdot C hd lam mu y.1) (map_add _ x y)).trans
    (map_add (toUdot C hd lam mu) _ _))

/-- Distinct elements of a weight space are distinct elements of `U̇(sl₂)`. -/
theorem toSl2Dot_injective (lam mu : ℤ) : Function.Injective (toSl2Dot C hd lam mu) := fun _ _ e =>
  (AUdot.ofOther C root coroot (coroot_root_slTwo C) lam mu).injective
    (Subtype.ext (UdotSl2.toUdot_injective C hd lam mu (congrArg Subtype.val e)))

/-- The bar involution of `U̇(sl₂)` conjugates the coefficients of a combination of products of
`E` and `F`. -/
private theorem barExt_wordHom (a : FreeAlgebra (RatFunc ℚ) (ℤˣ × Fin 1)) :
    Sl2Dot.barExt (UdotSl2.wordHom a) = UdotSl2.wordHom (LusztigFree.bar a) := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [LusztigFree.bar_algebraMap, AlgHom.commutes, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact (Sl2Dot.semilinearEnd_smul _ _ _ r 1).trans (congrArg _ (map_one _))
  | grade1 s =>
    rw [LusztigFree.bar_ι, UdotSl2.wordHom_ι, letter]
    split_ifs
    exacts [Sl2Dot.barExt_E, Sl2Dot.barExt_F]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- For the root datum of `sl₂` the bar involution of the integral form is that of
`QuantumGroup.Sl2Dot`. -/
theorem toSl2Dot_integralBar {lam mu : ℤ}
    (x : (C.rootDatum root coroot (coroot_root_slTwo C)).integralForm lam mu) :
    toSl2Dot C hd lam mu
        ((C.rootDatum root coroot (coroot_root_slTwo C)).integralBar lam mu x) =
      Sl2Dot.bar (toSl2Dot C hd lam mu x) := by
  refine Subtype.ext (Sl2Dot.Udot.incl_injective ?_)
  rw [Sl2Dot.incl_bar]
  set y := (AUdot.ofOther C root coroot (coroot_root_slTwo C) lam mu x).1 with hy
  have h₁ := ofOther_integralBar C root coroot (coroot_root_slTwo C) x
  obtain ⟨a, ha⟩ := UdotOver.mkFrom_surjective C root coroot (RatFunc ℚ) Udot.indeterminate lam y.1
  have h₂ : Sl2Dot.Udot.incl (toUdot C hd lam mu y) = UdotSl2.wordHom a * idem lam :=
    (congrArg (UdotSl2.fromMap C hd lam) ha.symm).trans (UdotSl2.fromMap_mkFrom C hd lam a)
  have h₃ : Sl2Dot.Udot.incl (toUdot C hd lam mu (Udot.bar C root coroot lam mu y)) =
      UdotSl2.wordHom (LusztigFree.bar a) * idem lam :=
    (congrArg (fun z => UdotSl2.fromMap C hd lam (Udot.barFrom C root coroot lam z)) ha.symm).trans
      (UdotSl2.fromMap_mkFrom C hd lam _)
  calc Sl2Dot.Udot.incl (toUdot C hd lam mu _) = _ :=
        congrArg (fun z => Sl2Dot.Udot.incl (toUdot C hd lam mu z)) h₁
    _ = _ := h₃
    _ = Sl2Dot.barExt (UdotSl2.wordHom a * idem lam) := by
        rw [map_mul, barExt_wordHom, Sl2Dot.barExt_idem]
    _ = _ := congrArg _ h₂.symm

end SlTwo

end Published3.Links

end
