/-
One-dimensional representations of a quantum group and its simple modules that are not of type 1.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.Classification
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.Hopf.Representation
import Canon.QuantumGroup.Hopf

/-!
# Sign characters and the simple modules of `U_q(𝔤)` that are not of type 1

Throughout, the quantum group is the one of the root lattice datum of a Cartan datum `C`, and
`q` is not a root of unity.

* `Uq.character_generators`, `Uq.oneDim_generators`: an algebra map from `U_q(𝔤)` to the ground
  field, or a representation on the one-dimensional space, kills the `E i` and the `F i` and
  sends each `K_i` to `1` or `-1`.
* `Uq.signCharacter b`: the character with `K_i ↦ 1` if `b i` and `K_i ↦ -1` otherwise;
  `Uq.characterEquiv`: these are all the characters, so that there are `2 ^ r` representations
  on the one-dimensional space (`Uq.card_oneDim`).
* `Uq.tensorRep_E_tmul`, `Uq.tensorRep_F_tmul`: the action of the generators on a tensor product
  of two representations.
* `exists_equiv_tensor_oneDim`: for a Cartan datum of finite type, every simple
  finite-dimensional module is isomorphic to the tensor product of a simple module of dominant
  highest weight with a representation on the one-dimensional space.
-/

namespace QuantumGroup

open scoped TensorProduct

open Hopf

namespace Uq

section OneDim

variable {k : Type*} [Field k]

/-- Evaluation at `1`, an algebra map from the endomorphisms of the one-dimensional space to
the ground field. -/
def evalOne : Module.End k k →ₐ[k] k :=
  AlgHom.ofLinearMap (LinearMap.applyₗ (1 : k)) rfl fun f g => by
    show f (g 1) = f 1 * g 1
    conv_lhs => rw [← mul_one (g 1), ← smul_eq_mul, map_smul, smul_eq_mul, mul_comm]

/-- Evaluation at `1` of an endomorphism of the one-dimensional space. -/
theorem evalOne_apply (f : Module.End k k) : evalOne f = f 1 :=
  rfl

/-- A representation of an algebra on the one-dimensional space acts through scalars. -/
theorem eq_scalarRep_evalOne {A : Type*} [Ring A] [Algebra k A] (σ : A →ₐ[k] Module.End k k) :
    σ = scalarRep k (evalOne.comp σ) := by
  ext a
  rw [scalarRep_apply, AlgHom.comp_apply, evalOne_apply, smul_eq_mul, mul_one]

/-- Evaluation at `1` undoes the passage from a character to its representation on the
one-dimensional space. -/
theorem evalOne_comp_scalarRep {A : Type*} [Ring A] [Algebra k A] (χ : A →ₐ[k] k) :
    evalOne.comp (scalarRep k χ) = χ := by
  ext a
  rw [AlgHom.comp_apply, evalOne_apply, scalarRep_apply, smul_eq_mul, mul_one]

end OneDim

section Character

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- If `q` is not a root of unity, every algebra map from `U_q(𝔤)` to the ground field kills the
`E i` and the `F i` and sends each `K_i` to `1` or `-1`. -/
theorem character_generators (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (χ : Uq k q (RootDatum.rootLattice C) →ₐ[k] k) (i : I) :
    χ (E k q _ i) = 0 ∧ χ (F k q _ i) = 0 ∧
      (χ (K k q _ (Finsupp.single i 1)) = 1 ∨ χ (K k q _ (Finsupp.single i 1)) = -1) := by
  have hroot : (RootDatum.rootLattice C).root i = Finsupp.single i 1 := rfl
  have hpair : (RootDatum.rootLattice C).pairing i (Finsupp.single i 1) = (C.d i : ℤ) * 2 := by
    rw [← hroot, LatticeDatum.pairing_root, C.cartan_diag]
  have hd : 0 < C.d i := C.d_pos i
  have hq2 : q ^ ((C.d i : ℤ) * 2) ≠ 1 := by
    intro h
    refine hq (C.d i * 2) (by omega) ?_
    rw [← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
    exact h
  have hc : ((q ^ ((C.d i : ℤ) * 2) : kˣ) : k) ≠ 1 := fun h => hq2 (Units.ext h)
  have hc' : ((q ^ (-((C.d i : ℤ) * 2)) : kˣ) : k) ≠ 1 := by
    intro h
    have h2 : q ^ (-((C.d i : ℤ) * 2)) = 1 := Units.ext h
    rw [zpow_neg, inv_eq_one] at h2
    exact hq2 h2
  have hinv : χ (K k q _ (Finsupp.single i 1)) * χ (K k q _ (-Finsupp.single i 1)) = 1 := by
    rw [← map_mul, K_mul_K_neg, map_one]
  have hK0 : χ (K k q _ (Finsupp.single i 1)) ≠ 0 := left_ne_zero_of_mul_eq_one hinv
  have hE : χ (E k q _ i) = 0 := by
    have h := congrArg χ (K_mul_E (k := k) (q := q) (R := RootDatum.rootLattice C)
      (Finsupp.single i 1) i)
    rw [map_mul, map_smul, map_mul, hpair, smul_eq_mul] at h
    by_contra hne
    apply hc
    have h3 : ((q ^ ((C.d i : ℤ) * 2) : kˣ) : k) *
        (χ (E k q _ i) * χ (K k q _ (Finsupp.single i 1))) =
        1 * (χ (E k q _ i) * χ (K k q _ (Finsupp.single i 1))) := by
      rw [← h, one_mul, mul_comm]
    exact mul_right_cancel₀ (mul_ne_zero hne hK0) h3
  have hF : χ (F k q _ i) = 0 := by
    have h := congrArg χ (K_mul_F (k := k) (q := q) (R := RootDatum.rootLattice C)
      (Finsupp.single i 1) i)
    rw [map_mul, map_smul, map_mul, hpair, smul_eq_mul] at h
    by_contra hne
    apply hc'
    have h3 : ((q ^ (-((C.d i : ℤ) * 2)) : kˣ) : k) *
        (χ (F k q _ i) * χ (K k q _ (Finsupp.single i 1))) =
        1 * (χ (F k q _ i) * χ (K k q _ (Finsupp.single i 1))) := by
      rw [← h, one_mul, mul_comm]
    exact mul_right_cancel₀ (mul_ne_zero hne hK0) h3
  refine ⟨hE, hF, mul_self_eq_one_iff.mp ?_⟩
  have h := congrArg χ (E_mul_F_sub (k := k) (q := q) (R := RootDatum.rootLattice C) i)
  rw [map_sub, map_mul, map_mul, hE, zero_mul, mul_zero, sub_zero, map_smul, map_sub, hroot,
    smul_eq_mul] at h
  have hne : (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ ≠ 0 := by
    apply inv_ne_zero
    intro h0
    have h1 : q ^ C.d i = (q ^ C.d i)⁻¹ := Units.ext (sub_eq_zero.mp h0)
    refine hq (C.d i * 2) (by omega) ?_
    rw [pow_mul, pow_two]
    nth_rewrite 2 [h1]
    rw [mul_inv_cancel]
  have h2 : χ (K k q _ (Finsupp.single i 1)) = χ (K k q _ (-Finsupp.single i 1)) :=
    sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hne)
  rw [← hinv]
  exact congrArg _ h2

/-- If `q` is not a root of unity, every representation of `U_q(𝔤)` on the one-dimensional space
kills the `E i` and the `F i` and sends each `K_i` to `1` or `-1`. -/
theorem oneDim_generators (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (σ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k k) (i : I) :
    σ (E k q _ i) = 0 ∧ σ (F k q _ i) = 0 ∧
      (σ (K k q _ (Finsupp.single i 1)) = 1 ∨ σ (K k q _ (Finsupp.single i 1)) = -1) := by
  obtain ⟨hE, hF, hK⟩ := character_generators hq (evalOne.comp σ) i
  have key : ∀ a, σ a = algebraMap k (Module.End k k) ((evalOne.comp σ) a) := fun a => by
    conv_lhs => rw [eq_scalarRep_evalOne σ]
    rfl
  refine ⟨by rw [key, hE, map_zero], by rw [key, hF, map_zero], ?_⟩
  rcases hK with h | h
  · left
    rw [key, h, map_one]
  · right
    rw [key, h, map_neg, map_one]

variable (k q C) in
/-- The additive map on the root lattice with value `0` at the `i`-th simple root if `b i`, and
`1` otherwise. -/
noncomputable def signExponent (b : I → Bool) : (I →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun i => zmultiplesHom ℤ (if b i then 0 else 1)

omit [Field k] in
/-- The value of `signExponent` at a simple root. -/
theorem signExponent_single (b : I → Bool) (i : I) :
    signExponent b (Finsupp.single i 1) = if b i then 0 else 1 := by
  simp [signExponent]

variable (k q C) in
/-- The sign character of `U_q(𝔤)` attached to `b : I → Bool`: it kills the `E i` and the `F i`
and sends `K_i` to `1` if `b i`, and to `-1` otherwise. -/
noncomputable def signCharacter (b : I → Bool) : Uq k q (RootDatum.rootLattice C) →ₐ[k] k :=
  signHom q (RootDatum.rootLattice C) (signExponent b)

/-- The sign character kills `E i`. -/
theorem signCharacter_E (b : I → Bool) (i : I) : signCharacter k q C b (E k q _ i) = 0 :=
  signHom_E _ _ _ _

/-- The sign character kills `F i`. -/
theorem signCharacter_F (b : I → Bool) (i : I) : signCharacter k q C b (F k q _ i) = 0 :=
  signHom_F _ _ _ _

/-- The sign character at `K_i`. -/
theorem signCharacter_K_single (b : I → Bool) (i : I) :
    signCharacter k q C b (K k q _ (Finsupp.single i 1)) = if b i then 1 else -1 := by
  rw [signCharacter, signHom_K, signExponent_single]
  split_ifs <;> simp

/-- The square of the value of a sign character at `K μ` is `1`. -/
theorem signCharacter_K_mul_self (b : I → Bool) (μ : I →₀ ℤ) :
    signCharacter k q C b (K k q _ μ) * signCharacter k q C b (K k q _ μ) = 1 := by
  rw [signCharacter, signHom_K, ← Units.val_mul, ← mul_zpow, neg_one_mul, neg_neg, one_zpow,
    Units.val_one]

open Classical in
/-- If `q` is not a root of unity and `2 ≠ 0` in the ground field, the algebra maps from
`U_q(𝔤)` to the ground field are the sign characters: such a map corresponds to the family of
truth values of `χ (K_i) = 1`. -/
noncomputable def characterEquiv (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (h2 : (2 : k) ≠ 0) :
    (Uq k q (RootDatum.rootLattice C) →ₐ[k] k) ≃ (I → Bool) where
  toFun χ i := decide (χ (K k q _ (Finsupp.single i 1)) = 1)
  invFun b := signCharacter k q C b
  left_inv χ := by
    have hne : (-1 : k) ≠ 1 := fun h => h2 (by linear_combination (-1 : k) * h)
    refine hom_ext_rootLattice (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · exact (signCharacter_E _ i).trans (character_generators hq χ i).1.symm
    · exact (signCharacter_F _ i).trans (character_generators hq χ i).2.1.symm
    · refine (signCharacter_K_single _ i).trans ?_
      rcases (character_generators hq χ i).2.2 with h | h
      · simp [h]
      · simp [h, hne]
  right_inv b := by
    have hne : (-1 : k) ≠ 1 := fun h => h2 (by linear_combination (-1 : k) * h)
    funext i
    show decide (signCharacter k q C b (K k q _ (Finsupp.single i 1)) = 1) = b i
    rw [signCharacter_K_single]
    cases b i <;> simp [hne]

/-- If `q` is not a root of unity and `2 ≠ 0` in the ground field, `U_q(𝔤)` has exactly `2 ^ r`
representations on the one-dimensional space, `r` being the rank. -/
theorem card_oneDim [Fintype I] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (h2 : (2 : k) ≠ 0) :
    Nat.card (Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k k) = 2 ^ Fintype.card I := by
  classical
  let e : (Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k k) ≃
      (Uq k q (RootDatum.rootLattice C) →ₐ[k] k) :=
    ⟨fun σ => evalOne.comp σ, fun χ => scalarRep k χ,
      fun σ => (eq_scalarRep_evalOne σ).symm, evalOne_comp_scalarRep⟩
  rw [Nat.card_congr (e.trans (characterEquiv hq h2)), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool]

end Character

section Tensor

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The coproduct of the Hopf algebra structure is the algebra map `Uq.comul`. -/
theorem coalgebra_comul_apply (a : Uq k q R) : Coalgebra.comul (R := k) a = comul k q R a :=
  rfl

/-- The generator `E i` acts on a tensor product of two representations as
`E_i ⊗ K_i + 1 ⊗ E_i`. -/
theorem tensorRep_E_tmul (ρ : Uq k q R →ₐ[k] Module.End k V)
    (σ : Uq k q R →ₐ[k] Module.End k W) (i : I) (v : V) (w : W) :
    tensorRep ρ σ (E k q R i) (v ⊗ₜ[k] w) =
      ρ (E k q R i) v ⊗ₜ[k] σ (K k q R (R.root i)) w + v ⊗ₜ[k] σ (E k q R i) w := by
  rw [tensorRep_apply, coalgebra_comul_apply, comul_E]
  simp [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply]

/-- The generator `F i` acts on a tensor product of two representations as
`F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
theorem tensorRep_F_tmul (ρ : Uq k q R →ₐ[k] Module.End k V)
    (σ : Uq k q R →ₐ[k] Module.End k W) (i : I) (v : V) (w : W) :
    tensorRep ρ σ (F k q R i) (v ⊗ₜ[k] w) =
      ρ (F k q R i) v ⊗ₜ[k] w + ρ (K k q R (-R.root i)) v ⊗ₜ[k] σ (F k q R i) w := by
  rw [tensorRep_apply, coalgebra_comul_apply, comul_F]
  simp [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply]

end Tensor

section SignTensor

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}
  {V : Type*} [AddCommGroup V] [Module k V]

/-- On the tensor product with a sign character, `E i` acts as `E i` on the first factor, up to
the sign of `K_i`. -/
theorem tensorRep_signCharacter_E (ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V)
    (b : I → Bool) (i : I) (v : V) (z : k) :
    tensorRep ρ (scalarRep k (signCharacter k q C b)) (E k q _ i) (v ⊗ₜ[k] z) =
      signCharacter k q C b (K k q _ (Finsupp.single i 1)) • (ρ (E k q _ i) v ⊗ₜ[k] z) := by
  rw [tensorRep_E_tmul, scalarRep_apply, scalarRep_apply, signCharacter_E, zero_smul,
    TensorProduct.tmul_zero, add_zero, TensorProduct.tmul_smul]
  rfl

/-- On the tensor product with a sign character, `F i` acts as `F i` on the first factor. -/
theorem tensorRep_signCharacter_F (ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V)
    (b : I → Bool) (i : I) (v : V) (z : k) :
    tensorRep ρ (scalarRep k (signCharacter k q C b)) (F k q _ i) (v ⊗ₜ[k] z) =
      ρ (F k q _ i) v ⊗ₜ[k] z := by
  rw [tensorRep_F_tmul, scalarRep_apply, signCharacter_F, zero_smul, TensorProduct.tmul_zero,
    add_zero]

/-- On the tensor product with a sign character, `K μ` acts as `K μ` on the first factor, up to
its sign. -/
theorem tensorRep_signCharacter_K (ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V)
    (b : I → Bool) (μ : I →₀ ℤ) (v : V) (z : k) :
    tensorRep ρ (scalarRep k (signCharacter k q C b)) (K k q _ μ) (v ⊗ₜ[k] z) =
      signCharacter k q C b (K k q _ μ) • (ρ (K k q _ μ) v ⊗ₜ[k] z) := by
  rw [tensorRep_apply, coalgebra_comul_apply, comul_K, Algebra.TensorProduct.map_tmul,
    Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul, scalarRep_apply,
    TensorProduct.tmul_smul]

end SignTensor

section Twist

variable {I : Type*} {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)
  (V : Type*) [AddCommGroup V] [Module k V] [Module (Uq k q (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V]

/-- The linear isomorphism `v ↦ v ⊗ 1` from a module onto the module of its tensor product with
a sign character. -/
noncomputable def signTwist (b : I → Bool) :
    V ≃ₗ[k] RepModule (tensorRep (rep q (RootDatum.rootLattice C) V)
      (scalarRep k (signCharacter k q C b))) :=
  (TensorProduct.rid k V).symm ≪≫ₗ RepModule.of _

variable {q C V}

/-- `E i` acts on `v ⊗ 1` as on `v`, up to the sign of `K_i`. -/
theorem E_smul_signTwist (b : I → Bool) (i : I) (v : V) :
    E k q (RootDatum.rootLattice C) i • signTwist q C V b v =
      signCharacter k q C b (K k q _ (Finsupp.single i 1)) •
        signTwist q C V b (E k q (RootDatum.rootLattice C) i • v) := by
  show RepModule.of _ (tensorRep _ _ _ (v ⊗ₜ[k] (1 : k))) = _
  rw [tensorRep_signCharacter_E, map_smul]
  rfl

/-- `F i` acts on `v ⊗ 1` as on `v`. -/
theorem F_smul_signTwist (b : I → Bool) (i : I) (v : V) :
    F k q (RootDatum.rootLattice C) i • signTwist q C V b v =
      signTwist q C V b (F k q (RootDatum.rootLattice C) i • v) := by
  show RepModule.of _ (tensorRep _ _ _ (v ⊗ₜ[k] (1 : k))) = _
  rw [tensorRep_signCharacter_F]
  rfl

/-- `K μ` acts on `v ⊗ 1` as on `v`, up to its sign. -/
theorem K_smul_signTwist (b : I → Bool) (μ : I →₀ ℤ) (v : V) :
    K k q (RootDatum.rootLattice C) μ • signTwist q C V b v =
      signCharacter k q C b (K k q _ μ) •
        signTwist q C V b (K k q (RootDatum.rootLattice C) μ • v) := by
  show RepModule.of _ (tensorRep _ _ _ (v ⊗ₜ[k] (1 : k))) = _
  rw [tensorRep_signCharacter_K, map_smul]
  rfl

/-- The tensor product of a simple module with a sign character is a simple module. -/
theorem isSimpleModule_tensor_signCharacter [IsSimpleModule (Uq k q (RootDatum.rootLattice C)) V]
    (b : I → Bool) :
    IsSimpleModule (Uq k q (RootDatum.rootLattice C))
      (RepModule (tensorRep (rep q (RootDatum.rootLattice C) V)
        (scalarRep k (signCharacter k q C b)))) := by
  have hsq := signCharacter_K_mul_self (k := k) (q := q) (C := C) b
  have : Nontrivial V := IsSimpleModule.nontrivial (Uq k q (RootDatum.rootLattice C)) V
  have : Nontrivial (RepModule (tensorRep (rep q (RootDatum.rootLattice C) V)
      (scalarRep k (signCharacter k q C b)))) := (signTwist q C V b).toEquiv.symm.nontrivial
  refine { toIsSimpleOrder := { eq_bot_or_eq_top := fun N => ?_ } }
  -- the subspace of `V` that corresponds to `N`
  let N' : Submodule k V := (N.restrictScalars k).comap (signTwist q C V b).toLinearMap
  have hN' : ∀ w, w ∈ N' ↔ signTwist q C V b w ∈ N := fun w => Iff.rfl
  have stE : ∀ i, ∀ w ∈ N', E k q (RootDatum.rootLattice C) i • w ∈ N' := by
    intro i w hw
    rw [hN'] at hw ⊢
    have h1 := N.smul_of_tower_mem (signCharacter k q C b (K k q _ (Finsupp.single i 1)))
      (N.smul_mem (E k q (RootDatum.rootLattice C) i) hw)
    rwa [E_smul_signTwist, smul_smul, hsq, one_smul] at h1
  have stF : ∀ i, ∀ w ∈ N', F k q (RootDatum.rootLattice C) i • w ∈ N' := by
    intro i w hw
    rw [hN'] at hw ⊢
    have h1 := N.smul_mem (F k q (RootDatum.rootLattice C) i) hw
    rwa [F_smul_signTwist] at h1
  have stK : ∀ μ, ∀ w ∈ N', K k q (RootDatum.rootLattice C) μ • w ∈ N' := by
    intro μ w hw
    rw [hN'] at hw ⊢
    have h1 := N.smul_of_tower_mem (signCharacter k q C b (K k q _ μ))
      (N.smul_mem (K k q (RootDatum.rootLattice C) μ) hw)
    rwa [K_smul_signTwist, smul_smul, hsq, one_smul] at h1
  have st := smul_mem_of_generators stE stF stK
  let N'' : Submodule (Uq k q (RootDatum.rootLattice C)) V :=
    { N' with smul_mem' := fun u w hw => st u w hw }
  have hN'' : ∀ w, w ∈ N'' ↔ signTwist q C V b w ∈ N := fun w => Iff.rfl
  rcases eq_bot_or_eq_top N'' with h | h
  · left
    rw [eq_bot_iff]
    intro n hn
    have h1 : (signTwist q C V b).symm n ∈ N'' :=
      (hN'' _).mpr (by rwa [(signTwist q C V b).apply_symm_apply])
    rw [h, Submodule.mem_bot] at h1
    rw [Submodule.mem_bot]
    exact (signTwist q C V b).symm.map_eq_zero_iff.mp h1
  · right
    rw [eq_top_iff]
    intro n _
    have h1 : (signTwist q C V b).symm n ∈ N'' := by
      rw [h]
      trivial
    have h2 := (hN'' _).mp h1
    rwa [(signTwist q C V b).apply_symm_apply] at h2

end Twist

end Uq

section Classification

open Uq

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V]

/-- For a Cartan datum of finite type and `q` not a root of unity, every simple
finite-dimensional module of `U_q(𝔤)` is isomorphic to the tensor product of a simple module of
dominant highest weight with a representation on the one-dimensional space. -/
theorem exists_equiv_tensor_oneDim [IsSimpleModule (Uq k q (RootDatum.rootLattice C)) V]
    [FiniteDimensional k V] (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    ∃ (x : I → ℤ) (σ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k k),
      C.IsDominant x ∧
      ∃ f : V ≃ₗ[k] SimpleModule q (RootDatum.rootLattice C) (C.weight x) ⊗[k] k,
        IsRepHom (Algebra.lsmul k k V)
          (tensorRep (Algebra.lsmul k k (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))
            σ) f.toLinearMap := by
  classical
  have hsep := Uq.serreDatum_wt_ne_one (k := k) hq (LatticeDatum.separates_rootLattice C hC)
  have : Nontrivial V := IsSimpleModule.nontrivial (Uq k q (RootDatum.rootLattice C)) V
  obtain ⟨v, -, hv0, hEv, c, m, hKv, hsq⟩ := Words.exists_primitive hC hq
    (Uq.isPreRep_rep q (RootDatum.rootLattice C) V) (W := ⊤) top_ne_bot
    (fun _ _ _ => Submodule.mem_top) (fun _ _ _ => Submodule.mem_top)
  -- the signs of the eigenvalues of the `K_i` on the primitive vector
  let b : I → Bool := fun i => decide (c i = ((q ^ ((C.d i : ℤ) * (m i : ℤ)) : kˣ) : k))
  have hb : ∀ i, signCharacter k q C b (K k q _ (Finsupp.single i 1)) * c i =
      ((q ^ ((C.d i : ℤ) * (m i : ℤ)) : kˣ) : k) := by
    intro i
    rw [signCharacter_K_single]
    by_cases h : c i = ((q ^ ((C.d i : ℤ) * (m i : ℤ)) : kˣ) : k)
    · have hbi : b i = true := decide_eq_true h
      rw [hbi, if_pos rfl, one_mul, h]
    · have hbi : b i = false := decide_eq_false h
      have h2 : c i = -((q ^ ((C.d i : ℤ) * (m i : ℤ)) : kˣ) : k) := by
        have h3 := hsq i
        rw [two_mul, zpow_add, Units.val_mul, ← sq] at h3
        exact (sq_eq_sq_iff_eq_or_eq_neg.mp h3).resolve_left h
      rw [hbi, h2]
      simp
  have hsq' := signCharacter_K_mul_self (k := k) (q := q) (C := C) b
  have hsimple := isSimpleModule_tensor_signCharacter (q := q) (C := C) (V := V) b
  -- the image of the primitive vector is a highest weight vector of dominant weight
  have hw : IsHighestWeightVector q (RootDatum.rootLattice C) _
      (C.weight fun i => (m i : ℤ)) (signTwist q C V b v) := by
    refine ⟨(signTwist q C V b).map_ne_zero_iff.mpr hv0, ?_, fun i => ?_⟩
    · rw [mem_weightSpace_rootLattice_iff]
      intro i
      have h1 : K k q (RootDatum.rootLattice C) (Finsupp.single i 1) • v = c i • v := hKv i
      rw [K_smul_signTwist, h1, map_smul, smul_smul, hb, CartanDatum.weight_single, one_mul]
    · have h1 : E k q (RootDatum.rootLattice C) i • v = 0 := hEv i
      rw [E_smul_signTwist, h1, map_zero, smul_zero]
  obtain ⟨e⟩ := nonempty_equiv_simpleModule hsep hw
  have hek : ∀ (a : k) x, e (a • x) = a • e x := fun a x => (e.restrictScalars k).map_smul a x
  let f : V ≃ₗ[k]
      SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (m i : ℤ)) ⊗[k] k :=
    signTwist q C V b ≪≫ₗ e.restrictScalars k ≪≫ₗ (TensorProduct.rid k _).symm
  have hf : ∀ w, f w = e (signTwist q C V b w) ⊗ₜ[k] (1 : k) := fun w => rfl
  refine ⟨fun i => (m i : ℤ), scalarRep k (signCharacter k q C b),
    fun i => Int.natCast_nonneg _, f, ?_⟩
  refine isRepHom_of_adjoin_eq_top adjoin_generators ?_
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
  · ext w
    show f (E k q (RootDatum.rootLattice C) i • w) = tensorRep _ _ _ (f w)
    rw [hf, hf, tensorRep_signCharacter_E]
    show _ = _ •
      ((E k q (RootDatum.rootLattice C) i • e (signTwist q C V b w)) ⊗ₜ[k] (1 : k))
    rw [← map_smul e, E_smul_signTwist, hek, TensorProduct.smul_tmul', smul_smul, hsq', one_smul]
  · ext w
    show f (F k q (RootDatum.rootLattice C) i • w) = tensorRep _ _ _ (f w)
    rw [hf, hf, tensorRep_signCharacter_F]
    show _ = (F k q (RootDatum.rootLattice C) i • e (signTwist q C V b w)) ⊗ₜ[k] (1 : k)
    rw [← map_smul e, F_smul_signTwist]
  · ext w
    show f (K k q (RootDatum.rootLattice C) μ • w) = tensorRep _ _ _ (f w)
    rw [hf, hf, tensorRep_signCharacter_K]
    show _ = _ •
      ((K k q (RootDatum.rootLattice C) μ • e (signTwist q C V b w)) ⊗ₜ[k] (1 : k))
    rw [← map_smul e, K_smul_signTwist, hek, TensorProduct.smul_tmul', smul_smul, hsq', one_smul]

end Classification

end QuantumGroup

