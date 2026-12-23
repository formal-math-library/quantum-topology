import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Lemmas.Links3.Proofs.QuantumGroup.LatticeEquiv
import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Descent
import Canon.Published3.QuantumGroup.BraidAutomorphism

/-!
# Lusztig's braid automorphisms of a quantum group: two versions that agree

For a Cartan datum `D`, the quantum group `Canon.QuantumGroup D.rootLattice q` of the root lattice
is the official one, by the isomorphism `rootLatticeEquiv` that keeps the generators. The proofs
construct Jantzen's symmetry `T_i` on it, as an endomorphism `Canon.QuantumGroup.braidHom` with
inverse `Canon.QuantumGroup.braidInv`, for every Cartan datum and every `q` that is not a root of
unity. Along the isomorphism it is the only automorphism with Lusztig's values on the generators,
that is, with the official property `Published3.QuantumGroup.IsBraidAut`. So for a Cartan datum of
finite type it is the official `Published3.QuantumGroup.braidAut`.

## Main results

* `isBraidAut_iff`: the automorphism for every Cartan datum.
* `rootLatticeEquiv_braidEquiv`, `rootLatticeEquiv_braidHom`, `rootLatticeEquiv_braidInv`,
  `rootLatticeEquiv_braidF`: the automorphism, the endomorphism, the inverse and the images of the
  generators `F j` for a Cartan datum of finite type.
-/

noncomputable section

open _root_.QuantumGroup

namespace Published3.Links.BraidAutomorphism

open Published3.QuantumGroup (IsBraidAut braidAut existsUnique_isBraidAut)
open Published3.Links.RootDatum (cartanDatum latticeDatum quantumGroupEquiv)

variable {I : Type*} (D : Canon.CartanDatum I) {k : Type*} [Field k] (q : kˣ)

/-- The lattice data of the root lattice are the official ones. -/
theorem latticeDatum_rootLattice :
    latticeDatum D.rootLattice = _root_.QuantumGroup.RootDatum.rootLattice (cartanDatum D) :=
  Subtype.ext (Prod.ext rfl (funext fun i => AddMonoidHom.ext fun μ =>
    (pairing_rootLattice_eq (cartanDatum D) i μ).symm))

variable {D} {X : Type*} [AddCommGroup X] {L L' : LatticeDatum (cartanDatum D) X}

/-- Equal lattice data have the same quantum group. -/
private def castEquiv (h : L = L') : Uq k q L ≃ₐ[k] Uq k q L' :=
  h ▸ AlgEquiv.refl

private theorem castEquiv_E (h : L = L') (i : I) :
    castEquiv q h (Uq.E k q L i) = Uq.E k q L' i := by
  subst h
  rfl

private theorem castEquiv_F (h : L = L') (i : I) :
    castEquiv q h (Uq.F k q L i) = Uq.F k q L' i := by
  subst h
  rfl

private theorem castEquiv_K (h : L = L') (γ : X) :
    castEquiv q h (Uq.K k q L γ) = Uq.K k q L' γ := by
  subst h
  rfl

variable (D)

/-- The isomorphism of the quantum group of the root lattice with the official one. -/
def rootLatticeEquiv : Canon.QuantumGroup D.rootLattice q ≃ₐ[k]
    Uq k q (_root_.QuantumGroup.RootDatum.rootLattice (cartanDatum D)) :=
  (quantumGroupEquiv D.rootLattice q).trans (castEquiv q (latticeDatum_rootLattice D))

variable {D}

/-- The isomorphism keeps `E i`. -/
@[simp]
theorem rootLatticeEquiv_E (i : I) :
    rootLatticeEquiv D q (Canon.QuantumGroup.E i) = Uq.E k q _ i :=
  (congrArg _ (Published3.Links.RootDatum.quantumGroupEquiv_E _ q i)).trans (castEquiv_E q _ i)

/-- The isomorphism keeps `F i`. -/
@[simp]
theorem rootLatticeEquiv_F (i : I) :
    rootLatticeEquiv D q (Canon.QuantumGroup.F i) = Uq.F k q _ i :=
  (congrArg _ (Published3.Links.RootDatum.quantumGroupEquiv_F _ q i)).trans (castEquiv_F q _ i)

/-- The isomorphism keeps `K γ`. -/
@[simp]
theorem rootLatticeEquiv_K (γ : I →₀ ℤ) :
    rootLatticeEquiv D q (Canon.QuantumGroup.K γ) = Uq.K k q _ γ :=
  (congrArg _ (Published3.Links.RootDatum.quantumGroupEquiv_K _ q γ)).trans (castEquiv_K q _ γ)

variable {q} (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (i : I)

/-- The simple reflections of the root lattice agree. -/
theorem reflection_eq (γ : I →₀ ℤ) :
    D.rootLattice.reflection i γ = (cartanDatum D).rootLatticeReflection i γ :=
  (cartanDatum D).simpleReflection_toOther_apply i γ

/-- The coefficient of a product of divided powers. -/
private theorem smul_dividedPower {A : Type*} [Ring A] [Algebra k A] (v : kˣ) (c : k) (m n : ℕ)
    (x y : A) :
    (c / (Canon.qFactorial v m * Canon.qFactorial v n)) • (x ^ m * y * x ^ n) =
      c • (dividedPowerB v x m * y * dividedPowerB v x n) := by
  rw [dividedPowerB, dividedPowerB, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_smul, otherQFactorial_eq, otherQFactorial_eq, Ring.inverse_eq_inv', div_eq_mul_inv,
    mul_inv, ← mul_assoc c]

/-- Jantzen's symmetry has Lusztig's values on the generators. -/
theorem isBraidAut_braidEquiv : IsBraidAut i
    ((rootLatticeEquiv D q).symm.trans
      ((Canon.QuantumGroup.braidEquiv D hq i).trans (rootLatticeEquiv D q))) := by
  have hE : ∀ j, (rootLatticeEquiv D q).symm (Uq.E k q _ j) = Canon.QuantumGroup.E j := fun j => by
    rw [AlgEquiv.symm_apply_eq, rootLatticeEquiv_E]
  have hF : ∀ j, (rootLatticeEquiv D q).symm (Uq.F k q _ j) = Canon.QuantumGroup.F j := fun j => by
    rw [AlgEquiv.symm_apply_eq, rootLatticeEquiv_F]
  have hK : ∀ γ, (rootLatticeEquiv D q).symm (Uq.K k q _ γ) = Canon.QuantumGroup.K γ := fun γ => by
    rw [AlgEquiv.symm_apply_eq, rootLatticeEquiv_K]
  refine ⟨fun γ => ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hK, Canon.QuantumGroup.braidEquiv_K,
      rootLatticeEquiv_K, reflection_eq]
  · rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hE, Canon.QuantumGroup.braidEquiv_E,
      Canon.QuantumGroup.braidE_self]
    simp
  · rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hF, Canon.QuantumGroup.braidEquiv_F,
      Canon.QuantumGroup.braidF_self]
    simp
  · rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hE, Canon.QuantumGroup.braidEquiv_E,
      Canon.QuantumGroup.braidE, Canon.RootDatum.braidLift, FreeAlgebra.lift_ι_apply]
    simp only [Sum.elim_inl, if_neg hj, map_sum, map_smul, map_mul, map_pow]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← smul_dividedPower]
    have h : ∀ l, rootLatticeEquiv D q (Canon.QuantumGroup.mk D.rootLattice q
        (FreeAlgebra.ι k (Sum.inl l))) = Uq.E k q _ l := rootLatticeEquiv_E q
    rw [h, h]
    rfl
  · rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hF, Canon.QuantumGroup.braidEquiv_F,
      Canon.QuantumGroup.braidF, Canon.RootDatum.braidLift, FreeAlgebra.lift_ι_apply]
    simp only [Sum.elim_inr, Sum.elim_inl, if_neg hj, map_sum, map_smul, map_mul, map_pow]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← smul_dividedPower]
    have h : ∀ l, rootLatticeEquiv D q (Canon.QuantumGroup.mk D.rootLattice q
        (FreeAlgebra.ι k (Sum.inr (Sum.inl l)))) = Uq.F k q _ l := rootLatticeEquiv_F q
    rw [h, h]
    rfl

/-- **The braid automorphism for every Cartan datum.** Along the isomorphism of the two quantum
groups, Jantzen's symmetry `Canon.QuantumGroup.braidEquiv` is the only automorphism with Lusztig's
values on the generators. -/
theorem isBraidAut_iff
    (T : Uq k q (_root_.QuantumGroup.RootDatum.rootLattice (cartanDatum D)) ≃ₐ[k]
      Uq k q (_root_.QuantumGroup.RootDatum.rootLattice (cartanDatum D))) :
    IsBraidAut i T ↔ T = (rootLatticeEquiv D q).symm.trans
      ((Canon.QuantumGroup.braidEquiv D hq i).trans (rootLatticeEquiv D q)) := by
  refine ⟨fun h => ?_, fun h => h ▸ isBraidAut_braidEquiv hq i⟩
  have h' := isBraidAut_braidEquiv (D := D) hq i
  have e : T.toAlgHom = ((rootLatticeEquiv D q).symm.trans
      ((Canon.QuantumGroup.braidEquiv D hq i).trans (rootLatticeEquiv D q))).toAlgHom := by
    refine Uq.hom_ext (fun j => ?_) (fun j => ?_) fun μ => (h.1 μ).trans (h'.1 μ).symm
    · by_cases hj : j = i
      · subst hj
        exact h.2.1.trans h'.2.1.symm
      · exact (h.2.2.2.1 j hj).trans (h'.2.2.2.1 j hj).symm
    · by_cases hj : j = i
      · subst hj
        exact h.2.2.1.trans h'.2.2.1.symm
      · exact (h.2.2.2.2 j hj).trans (h'.2.2.2.2 j hj).symm
  exact AlgEquiv.ext fun x => DFunLike.congr_fun e x

section FiniteType

variable [Fintype I] (hC : (cartanDatum D).IsFiniteType) (hq' : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- **The braid automorphism.** For a Cartan datum of finite type, Jantzen's symmetry
`Canon.QuantumGroup.braidEquiv` is the official braid automorphism. -/
theorem rootLatticeEquiv_braidEquiv (x : Canon.QuantumGroup D.rootLattice q) :
    rootLatticeEquiv D q (Canon.QuantumGroup.braidEquiv D hq i x) =
      braidAut k q hC hq' i (rootLatticeEquiv D q x) := by
  have h : braidAut k q hC hq' i = _ :=
    (isBraidAut_iff hq i _).1 (existsUnique_isBraidAut hC hq' i).choose_spec.1
  rw [h]
  simp

/-- **The braid operator as an endomorphism.** It is the official braid automorphism. -/
theorem rootLatticeEquiv_braidHom (x : Canon.QuantumGroup D.rootLattice q) :
    rootLatticeEquiv D q (Canon.QuantumGroup.braidHom D hq i x) =
      braidAut k q hC hq' i (rootLatticeEquiv D q x) :=
  rootLatticeEquiv_braidEquiv hq i hC hq' x

/-- **The inverse braid operator.** It is the inverse of the official braid automorphism. -/
theorem rootLatticeEquiv_braidInv (x : Canon.QuantumGroup D.rootLattice q) :
    rootLatticeEquiv D q (Canon.QuantumGroup.braidInv D hq i x) =
      (braidAut k q hC hq' i).symm (rootLatticeEquiv D q x) := by
  rw [AlgEquiv.eq_symm_apply, ← rootLatticeEquiv_braidHom hq]
  exact congrArg _ (AlgHom.congr_fun (Canon.QuantumGroup.braidHom_comp_braidInv hq i) x)

/-- **The image of `F j`.** The element `Canon.QuantumGroup.braidF` is the image of the generator
`F j` under the official braid automorphism. -/
theorem rootLatticeEquiv_braidF (j : I) :
    rootLatticeEquiv D q (Canon.QuantumGroup.braidF D q i j) =
      braidAut k q hC hq' i (Uq.F k q _ j) := by
  have hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1 := fun n hn => hq' n hn.ne'
  rw [← rootLatticeEquiv_F, ← rootLatticeEquiv_braidEquiv hq, Canon.QuantumGroup.braidEquiv_F]

/-- The element `Canon.QuantumGroup.braidE` is the image of the generator `E j` under the official
braid automorphism. -/
theorem rootLatticeEquiv_braidE (j : I) :
    rootLatticeEquiv D q (Canon.QuantumGroup.braidE D q i j) =
      braidAut k q hC hq' i (Uq.E k q _ j) := by
  have hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1 := fun n hn => hq' n hn.ne'
  rw [← rootLatticeEquiv_E, ← rootLatticeEquiv_braidEquiv hq, Canon.QuantumGroup.braidEquiv_E]

end FiniteType

end Published3.Links.BraidAutomorphism
