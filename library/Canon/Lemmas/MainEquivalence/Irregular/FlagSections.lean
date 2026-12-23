/-
Sections of a coherent module over a flag variety.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Sl2Points
import Canon.Lemmas.MainEquivalence.Irregular.HighestFunctions
import Canon.Lemmas.MainEquivalence.Irregular.LineFiniteness
import Canon.Lemmas.MainEquivalence.Irregular.ValuesCoefficient

/-!
# Finiteness of sections over a flag variety

Let `P` be a finitely generated module over the functions on a connected reductive group with values
in an algebra `S`, and let `V` be an `S`-submodule of `P` whose relations over the functions on the
group are stable under the translations by a Borel subgroup.  Then `V` is finitely generated.  In
geometric terms, `V` consists of sections of a coherent module over the flag variety.

The proof needs no charts: a projective line leads from an ideal of functions whose relations are of
this kind to the largest stable ideal in it, so one such ideal is stable under all translations, and
this ideal is zero.

## Main definitions

* `HopfAlgebra.valuesModule`: functions with values in a module.
* `HopfAlgebra.valuesDerivation`: left-invariant derivations on functions with values.
* `HopfAlgebra.TriangularFrame.IsFlagSubmodule`: relations that are stable under a Borel subgroup.

## Main results

* `HopfAlgebra.TriangularFrame.finite_of_ker_stable`, `finite_of_derivations`
-/

noncomputable section

open Coalgebra TensorProduct Module.End RootPairing

namespace HopfAlgebra

open PointDerivation (leftInvariant leftInvariant_apply leftInvariant_lie)

section Values

variable (k H S V : Type*) [Field k] [CommRing H] [Ring S] [Algebra k S] [AddCommGroup V]
  [Module k V] [Module S V] [IsScalarTower k S V]

/-- Functions with values in a module over `S` as a module over functions with values in `S`. -/
@[reducible]
def valuesModule [Algebra k H] : Module (H ⊗[k] S) (H ⊗[k] V) :=
  Module.compHom _ ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := H) (N := V)).comp
    (Algebra.TensorProduct.map (Algebra.lmul k H) (Algebra.lsmul k k V))).toRingHom

attribute [local instance] valuesModule

variable {k H S V} [HopfAlgebra k H]

theorem tmul_smul_tmul (a b : H) (s : S) (v : V) : (a ⊗ₜ[k] s) • (b ⊗ₜ[k] v) = (a * b) ⊗ₜ (s • v) :=
  rfl

theorem tmul_one_smul (a : H) (x : H ⊗[k] V) : (a ⊗ₜ[k] (1 : S)) • x = a • x := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [smul_add, hx, hy]
  | tmul b v => rw [tmul_smul_tmul, one_smul]; rfl

instance : IsScalarTower k (H ⊗[k] S) (H ⊗[k] V) := ⟨fun c a x => by
  induction a with
  | zero => simp
  | add a b ha hb => simp only [smul_add, add_smul, ha, hb]
  | tmul a s =>
    induction x with
    | zero => simp
    | add x y hx hy => simp only [smul_add, hx, hy]
    | tmul b v => rw [smul_tmul', tmul_smul_tmul, tmul_smul_tmul, smul_mul_assoc, smul_tmul']⟩

variable (k H) in
/-- The left-invariant derivations depend linearly on the point derivation. -/
def leftInvariantLinear : PointDerivation k H →ₗ[k] Module.End k H where
  toFun ξ := (leftInvariant ξ).toLinearMap
  map_add' ξ η := LinearMap.ext fun a => by
    have h := PointDerivation.leftInvariant_smul_add 1 ξ η a
    rwa [one_smul, one_smul] at h
  map_smul' c ξ := LinearMap.ext fun a => by
    have h := PointDerivation.leftInvariant_smul_add c ξ 0 a
    rwa [add_zero, leftInvariant_apply 0, map_zero, LinearMap.lTensor_zero, LinearMap.zero_apply,
      map_zero, add_zero] at h

variable (V) in
/-- The left-invariant derivations on functions with values. -/
def valuesDerivation : PointDerivation k H →ₗ[k] Module.End k (H ⊗[k] V) :=
  LinearMap.rTensorHom V ∘ₗ leftInvariantLinear k H

theorem valuesDerivation_tmul (ξ : PointDerivation k H) (a : H) (v : V) :
    valuesDerivation V ξ (a ⊗ₜ v) = leftInvariant ξ a ⊗ₜ v :=
  rfl

theorem isOverDerivation_valuesDerivation (ξ : PointDerivation k H) :
    IsOverDerivation (H ⊗[k] S) (valuesDerivation V ξ) := fun a => by
  refine ⟨(leftInvariant ξ).toLinearMap.rTensor S a, fun x => ?_⟩
  induction a with
  | zero => simp
  | add a b ha hb => 
    simp only [map_add, add_smul, ha, hb]
    abel
  | tmul a s =>
    induction x with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, smul_add, hx, hy]
      abel
    | tmul b v =>
      rw [tmul_smul_tmul, valuesDerivation_tmul, valuesDerivation_tmul, LinearMap.rTensor_tmul,
        tmul_smul_tmul, tmul_smul_tmul, ← add_tmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        add_comm, mul_comm b]
      rfl

theorem valuesDerivation_lie (ξ η : PointDerivation k H) (x : H ⊗[k] V) :
    valuesDerivation V ξ (valuesDerivation V η x) =
      valuesDerivation V η (valuesDerivation V ξ x) + valuesDerivation V ⁅ξ, η⁆ x := by
  induction x with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | tmul a v =>
    rw [valuesDerivation_tmul, valuesDerivation_tmul, valuesDerivation_tmul, valuesDerivation_tmul,
      valuesDerivation_tmul, ← add_tmul, leftInvariant_lie, add_sub_cancel]

end Values

attribute [local instance] valuesModule

/-- Locally nilpotent derivations are locally nilpotent on functions with values. -/
theorem exists_pow_valuesDerivation_eq_zero {k H V : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup V] [Module k V] {ξ : PointDerivation k H}
    (hξ : ∀ a, ∃ n, (leftInvariant ξ)^[n] a = 0) (x : H ⊗[k] V) :
    ∃ n, (valuesDerivation V ξ ^ n) x = 0 := by
  have hpow (n : ℕ) (a : H) (v : V) :
      (valuesDerivation V ξ ^ n) (a ⊗ₜ v) = ((leftInvariant ξ)^[n] a) ⊗ₜ v := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply, ih, Function.iterate_succ_apply']; rfl
  induction x with
  | zero => exact ⟨0, rfl⟩
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨m + n, ?_⟩
    rw [map_add, pow_add, mul_apply, mul_apply, hn, map_zero, zero_add, ← mul_apply, ← pow_add,
      add_comm, pow_add, mul_apply, hm, map_zero]
  | tmul a v =>
    obtain ⟨n, hn⟩ := hξ a
    exact ⟨n, by rw [hpow, hn, zero_tmul]⟩

/-- A module is finitely generated if the functions with values in it are. -/
theorem finite_of_finite_values (k H S V : Type*) [Field k] [CommRing H] [HopfAlgebra k H] [Ring S]
    [Algebra k S] [AddCommGroup V] [Module k V] [Module S V] [IsScalarTower k S V]
    [Module.Finite (H ⊗[k] S) (H ⊗[k] V)] : Module.Finite S V := by
  let σ : H ⊗[k] S →+* S := ((Algebra.TensorProduct.lid k S).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k S))).toRingHom
  have : RingHomSurjective σ := ⟨fun s => ⟨1 ⊗ₜ s, by simp [σ]⟩⟩
  let f : H ⊗[k] V →ₛₗ[σ] V :=
    { toFun := fun x => TensorProduct.lid k V (counit.rTensor V x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun a x => by
        induction a with
        | zero => simp
        | add a b ha hb => rw [add_smul, map_add, map_add, ha, hb, map_add, add_smul]
        | tmul a s =>
          induction x with
          | zero => simp
          | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, map_add, map_add, smul_add]
          | tmul c v =>
            change counit (R := k) (a * c) • s • v = (counit (R := k) a • s) • counit (R := k) c • v
            rw [Bialgebra.counit_mul, mul_smul, smul_assoc,
              smul_algebra_smul_comm (counit (R := k) c) s v] }
  exact Module.Finite.of_surjective f fun v => ⟨1 ⊗ₜ v, by simp [f]⟩

namespace TriangularFrame

variable {k H S V P : Type*} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Ring S]
  [Algebra k S] [AddCommGroup V] [Module k V] [Module S V] [IsScalarTower k S V]
  {X ι Y : Type*} [AddCommGroup X] [AddCommGroup Y] {R : RootDatum ι X Y}
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {b : R.Base} (F : TriangularFrame φ b)

/-- Relations between functions with values that are stable under a Borel subgroup and have a
finitely generated quotient. -/
structure IsFlagSubmodule (K : Submodule (H ⊗[k] S) (H ⊗[k] V)) : Prop where
  torus_mem (l) {x} : x ∈ K → valuesDerivation V (torusLie φ l) x ∈ K
  e_mem (i) {x} : x ∈ K → valuesDerivation V (F.e i) x ∈ K
  finite : Module.Finite (H ⊗[k] S) ((H ⊗[k] V) ⧸ K)

variable {F} in
/-- A projective line leads to the largest submodule that is stable under a lowering operator. -/
theorem IsFlagSubmodule.core [IsNoetherianRing (H ⊗[k] S)] {K : Submodule (H ⊗[k] S) (H ⊗[k] V)}
    (hK : F.IsFlagSubmodule K) (i : b.support) :
    F.IsFlagSubmodule ((isOverDerivation_valuesDerivation (S := S) (F.f i)).core K) := by
  have h1 (l : X →+ k) (x : H ⊗[k] V) :
      valuesDerivation V (F.f i) (valuesDerivation V (torusLie φ l) x) =
        valuesDerivation V (torusLie φ l) (valuesDerivation V (F.f i) x) +
          l (R.root i) • valuesDerivation V (F.f i) x := by
    rw [valuesDerivation_lie, ← lie_skew, F.lie_torus_f, ← neg_smul, neg_neg, map_smul]
    rfl
  have h2 (x : H ⊗[k] V) : valuesDerivation V (F.f i) (valuesDerivation V (F.e i) x) =
      valuesDerivation V (F.e i) (valuesDerivation V (F.f i) x) -
        valuesDerivation V (torusLie φ (corootMap k R i)) x := by
    rw [valuesDerivation_lie, ← lie_skew, F.lie_e_f, if_pos rfl, map_neg, sub_eq_add_neg]
    rfl
  have h3 : corootMap k R i (R.root i) = 2 := by simp [corootMap_apply]
  have h4 (ξ : PointDerivation k H) (v : V) : valuesDerivation V ξ (1 ⊗ₜ v) = 0 :=
    (congrArg (· ⊗ₜ v) (Derivation.map_one_eq_zero _)).trans (zero_tmul _ _)
  have := hK.finite
  refine ⟨fun l x hx => IsOverDerivation.weight_mem_core (h1 l) (fun _ => hK.torus_mem l) hx,
    fun j x hx => ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      exact IsOverDerivation.raise_mem_core (h1 _) (fun _ => hK.torus_mem _) h2
        (fun _ => hK.e_mem i) hx
    · refine IsOverDerivation.raise_mem_core (h := 0) (c := 0) (fun x => by simp)
        (fun x _ => K.zero_mem) (fun x => ?_) (fun _ => hK.e_mem j) hx
      rw [valuesDerivation_lie, ← lie_skew, F.lie_e_f, if_neg (Ne.symm hij), neg_zero, map_zero,
        LinearMap.zero_apply, add_zero]
      exact (sub_zero _).symm
  · refine IsOverDerivation.finite_quotient_core (isOverDerivation_valuesDerivation (F.e i)) _
      (fun x => h3 ▸ h1 (corootMap k R i) x) h2 (exists_pow_valuesDerivation_eq_zero
        (exists_iterate_invariantDerivation_eq_zero (c := 2) two_ne_zero
          (h3 ▸ F.lie_torus_e (corootMap k R i) i)))
      (exists_pow_valuesDerivation_eq_zero
        (exists_iterate_invariantDerivation_eq_zero (c := -2) (neg_ne_zero.2 two_ne_zero)
          (h3 ▸ F.lie_torus_f (corootMap k R i) i))) (V := Set.range (TensorProduct.mk k H V 1))
      (eq_top_iff.2 fun x _ => ?_) (Set.forall_mem_range.2 fun v => h4 _ v)
      (Set.forall_mem_range.2 fun v => h4 _ v) (fun _ => hK.e_mem i) fun _ => hK.torus_mem _
    induction x with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | tmul a v =>
      have h5 : a ⊗ₜ[k] v = (a ⊗ₜ[k] (1 : S)) • ((1 : H) ⊗ₜ[k] v) := by
        rw [tmul_smul_tmul, mul_one, one_smul]
      rw [h5]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

variable [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup P] [Module k P] [Module (H ⊗[k] S) P] [IsScalarTower k (H ⊗[k] S) P]
  [IsNoetherianRing (H ⊗[k] S)] [Module.Finite (H ⊗[k] S) P]

/-- **Sections of a coherent module over a flag variety are finitely generated.** -/
theorem finite_of_ker_stable (m : H ⊗[k] V →ₗ[H ⊗[k] S] P) (hm : ∀ v, m (1 ⊗ₜ v) = 0 → v = 0)
    (he : ∀ i x, m x = 0 → m (valuesDerivation V (F.e i) x) = 0)
    (ht : ∀ l x, m x = 0 → m (valuesDerivation V (torusLie φ l) x) = 0) : Module.Finite S V := by
  have := Algebra.FiniteType.isNoetherianRing k H
  let m' : H ⊗[k] V →ₗ[k] P := m.restrictScalars k
  let D : (X →+ k) ⊕ (b.support ⊕ b.support) → PointDerivation k H :=
    Sum.elim (torusLie φ) (Sum.elim F.e F.f)
  -- the ideals whose relations are stable
  let 𝒮 : Set (Ideal H) := {J | ∃ K : Submodule (H ⊗[k] S) (H ⊗[k] V), F.IsFlagSubmodule K ∧
    ∀ x, x ∈ K ↔ ∀ η : P →ₗ[k] k, valuesCoefficient (η ∘ₗ m') x ∈ J}
  have h0 : RingHom.ker (Bialgebra.counitAlgHom k H) ∈ 𝒮 := by
    refine ⟨LinearMap.ker m, ⟨fun l x hx => ht l x hx, fun i x hx => he i x hx,
      Module.Finite.equiv m.quotKerEquivRange.symm⟩, fun x => ?_⟩
    refine (Module.forall_dual_apply_eq_zero_iff k (m x)).symm.trans (forall_congr' fun η => ?_)
    rw [RingHom.mem_ker]
    exact (counit_valuesCoefficient (η ∘ₗ m') x).symm.congr_left
  have hcore : ∀ J ∈ 𝒮, ∀ i, (leftInvariant (D i)).isOverDerivation.core J ∈ 𝒮 := by
    rintro J ⟨K, hK, hKJ⟩ i
    have hpow (η : H ⊗[k] V →ₗ[k] k) (l : ℕ) (x : H ⊗[k] V) : valuesCoefficient η
        ((valuesDerivation V (D i) ^ l) x) =
          ((leftInvariant (D i)).toLinearMap ^ l) (valuesCoefficient η x) := by
      induction l with
      | zero => rfl
      | succ l ih =>
        rw [pow_succ', pow_succ', mul_apply, mul_apply, ← ih]
        exact valuesCoefficient_leftInvariant η _ _
    have hmem (x) : x ∈ (isOverDerivation_valuesDerivation (S := S) (D i)).core K ↔
        ∀ η : P →ₗ[k] k, valuesCoefficient (η ∘ₗ m') x ∈
          (leftInvariant (D i)).isOverDerivation.core J := by
      refine (forall_congr' fun l => (hKJ _).trans (forall_congr' fun η => ?_)).trans forall_comm
      rw [hpow]
    have hst (h : ∀ x ∈ K, valuesDerivation V (D i) x ∈ K) :
        (leftInvariant (D i)).isOverDerivation.core J ∈ 𝒮 :=
      ⟨K, hK, fun x => IsOverDerivation.core_eq
        (hf := isOverDerivation_valuesDerivation (S := S) (D i)) h ▸ hmem x⟩
    rcases i with l | i | i
    · exact hst fun x => hK.torus_mem l
    · exact hst fun x => hK.e_mem i
    · exact ⟨_, hK.core i, hmem⟩
  obtain ⟨J, ⟨K, hK, hKJ⟩, hJ, hst⟩ := Derivation.exists_stable (fun i => leftInvariant (D i))
    (RingHom.ker_isPrime (Bialgebra.counitAlgHom k H)) h0 hcore
  have hJ0 : J = ⊥ := by
    by_contra hne
    refine hJ (eq_top_of_forall_leftInvariant (k := k) hne fun ξ a ha => ?_)
    induction ξ using F.induction generalizing a with
    | ht l => exact hst (Sum.inl l) a ha
    | he i => exact hst (Sum.inr (Sum.inl i)) a ha
    | hf i => exact hst (Sum.inr (Sum.inr i)) a ha
    | h0 => exact congrArg (· a) (map_zero (leftInvariantLinear k H)) ▸ J.zero_mem
    | hadd ξ η hξ hη =>
      exact congrArg (· a) (map_add (leftInvariantLinear k H) ξ η) ▸ J.add_mem (hξ a ha) (hη a ha)
    | hsmul c ξ hξ =>
      exact congrArg (· a) (map_smul (leftInvariantLinear k H) c ξ) ▸
        Submodule.smul_of_tower_mem J c (hξ a ha)
    | hlie ξ η hξ hη =>
      rw [leftInvariant_lie]
      exact sub_mem (hξ _ (hη a ha)) (hη _ (hξ a ha))
  have hK0 : K = ⊥ := by
    refine eq_bot_iff.2 fun x hx => ?_
    have h1 : valuesTranslate m' x = 0 := eq_zero_of_forall_lid_rTensor fun η => by
      rw [← valuesCoefficient_comp]
      exact (Submodule.mem_bot H).1 (hJ0 ▸ (hKJ x).1 hx η)
    let _ : Module H P :=
      Module.compHom P (Algebra.TensorProduct.includeLeftRingHom : H →+* H ⊗[k] S)
    have : IsScalarTower k H P := ⟨fun c a p => by
      change ((c • a) ⊗ₜ[k] (1 : S)) • p = c • (a ⊗ₜ[k] (1 : S)) • p
      rw [← smul_tmul', smul_assoc]⟩
    exact (Submodule.mem_bot _).2 (valuesTranslate_injective (m := m') (fun a x =>
      (congrArg m (tmul_one_smul a x).symm).trans (m.map_smul (a ⊗ₜ 1) x)) hm
        (h1.trans (map_zero _).symm))
  have := hK.finite
  have : Module.Finite (H ⊗[k] S) (H ⊗[k] V) :=
    Module.Finite.equiv (Submodule.quotEquivOfEqBot K hK0)
  exact finite_of_finite_values k H S V

/-- **Sections of a coherent module over a flag variety are finitely generated**: vectors in a
module over functions on the group on which the Borel subgroup acts trivially. -/
theorem finite_of_derivations (j : V →ₗ[k] P) (hj : Function.Injective j)
    (hjs : ∀ (s : S) v, j (s • v) = ((1 : H) ⊗ₜ[k] s) • j v)
    (he : ∀ i, ∃ t : P →+ P, ∀ (a : H) v,
      t ((a ⊗ₜ[k] (1 : S)) • j v) = (leftInvariant (F.e i) a ⊗ₜ[k] (1 : S)) • j v)
    (ht : ∀ l, ∃ t : P →+ P, ∀ (a : H) v,
      t ((a ⊗ₜ[k] (1 : S)) • j v) = (leftInvariant (torusLie φ l) a ⊗ₜ[k] (1 : S)) • j v) :
    Module.Finite S V := by
  let f : H ⊗[k] V →ₗ[k] P := TensorProduct.lift
    { toFun := fun a => (Algebra.lsmul k k P (a ⊗ₜ[k] (1 : S))) ∘ₗ j
      map_add' := fun a b => by rw [add_tmul, map_add, LinearMap.add_comp]
      map_smul' := fun c a => by
        rw [← smul_tmul', map_smul, LinearMap.smul_comp, RingHom.id_apply] }
  have hf (a : H) (v : V) : f (a ⊗ₜ v) = (a ⊗ₜ[k] (1 : S)) • j v := rfl
  let m : H ⊗[k] V →ₗ[H ⊗[k] S] P :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun a x => by
        induction a with
        | zero => simp
        | add a b ha hb => rw [add_smul, map_add, ha, hb, map_add, add_smul]
        | tmul a s =>
          induction x with
          | zero => simp
          | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
          | tmul c v =>
            rw [tmul_smul_tmul, hf, hf, hjs, smul_smul, RingHom.id_apply, smul_smul,
              Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
              mul_one, one_mul] }
  have key (ξ : PointDerivation k H) (h : ∃ t : P →+ P, ∀ (a : H) v,
      t ((a ⊗ₜ[k] (1 : S)) • j v) = (leftInvariant ξ a ⊗ₜ[k] (1 : S)) • j v) (x : H ⊗[k] V)
      (hx : m x = 0) : m (valuesDerivation V ξ x) = 0 := by
    obtain ⟨t, ht⟩ := h
    have h1 : m (valuesDerivation V ξ x) = t (m x) := by
      clear hx
      induction x with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
      | tmul a v => exact (ht a v).symm
    rw [h1, hx, map_zero]
  refine F.finite_of_ker_stable m (fun v hv => ?_) (fun i => key _ (he i)) fun l => key _ (ht l)
  refine (map_eq_zero_iff j hj).1 (Eq.trans ?_ hv)
  exact (one_smul (H ⊗[k] S) (j v)).symm

end TriangularFrame

end HopfAlgebra
