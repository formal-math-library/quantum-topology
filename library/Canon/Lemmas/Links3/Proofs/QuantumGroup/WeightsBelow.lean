import Canon.Lemmas.Links3.Proofs.QuantumGroup.Character
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.Lemmas.QuantumGroup.WeightBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.LowestWeight
import Canon.Published3.QuantumGroup.ChevalleyTwist
import Canon.Published3.QuantumGroup.WeightsBelow

/-!
# Bounds on the weights of a module, and twisted modules

For a module on which the quantum group of the root lattice acts in both forms alike, the
eigenspaces of `K_i` agree. So do the bounds on the weights, once every weight has integral
coordinates in the fundamental weights: a weight in `Canon.QuantumGroup` is given by these
coordinates, while an official weight is any additive map on the root lattice. The module whose
action is composed with the exchange of `E_i` and `F_i` is the official twist by the Chevalley
involution.

## Main results

* `kiSpace_eq`: the eigenspaces of `K_i`.
* `hasWeightsBelow_iff`, `hasWeightsBelow_iff_of_isTypeOne`: bounds on the weights, in general and
  for modules that are the sum of their weight spaces.
* `flippedEquiv`, `flippedEquiv_smul`: the twisted module.
-/

open QuantumGroup

namespace Published3.Links.WeightsBelow

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k] (q : kˣ)
  {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V]
  [Module (Canon.QuantumGroup C.toOther.rootLattice q) V]
  [IsScalarTower k (Canon.QuantumGroup C.toOther.rootLattice q) V]
  (h : ∀ (u : Uq k q (RootDatum.rootLattice C)) (v : V), Uq.otherEquiv C q u • v = u • v)

include h in
/-- **The eigenspaces of `K_i`** for the eigenvalue `q_i ^ m`. -/
theorem kiSpace_eq (i : I) (m : ℤ) : Canon.QuantumGroup.kiSpace C.toOther q V i m =
    QuantumGroup.simpleWeightSpace q (RootDatum.rootLattice C) V i m := by
  ext v
  rw [Canon.QuantumGroup.mem_kiSpace, QuantumGroup.simpleWeightSpace,
    Module.End.mem_eigenspace_iff, LatticeDatum.rootLattice_root]
  change _ ↔ Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1) • v = _
  rw [← h, Uq.otherEquiv_K]
  rfl

/-- A sum of simple roots in the two forms. -/
theorem weight_rootHom (η : I →₀ ℤ) : C.weight (C.toOther.weightLattice.rootHom η) =
    η.sum fun i n => n • (RootDatum.rootLattice C).pairing i := by
  induction η using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, CartanDatum.weight_add, ha, hb, Finsupp.sum_add_index' (by simp)
      fun _ _ _ => add_smul _ _ _]
  | single i n =>
    rw [Canon.RootDatum.rootHom_single, CartanDatum.weight_zsmul,
      Finsupp.sum_single_index (by simp), LatticeDatum.rootLattice_pairing]
    rfl

/-- A weight lies below `l` by a sum of simple roots in the one form if and only if it does in the
other. -/
theorem exists_sub_iff (l x : I → ℤ) :
    (∃ ν : I →₀ ℕ, C.weight x =
        C.weight l - ν.sum fun i n => n • (RootDatum.rootLattice C).pairing i) ↔
      ∃ η, 0 ≤ η ∧ x = l - C.toOther.weightLattice.rootHom η := by
  constructor
  · rintro ⟨ν, hν⟩
    refine ⟨ν.mapRange (fun n : ℕ => (n : ℤ)) rfl, fun i => by simp, C.weight_injective ?_⟩
    rw [CartanDatum.weight_sub, weight_rootHom, Finsupp.sum_mapRange_index (by simp), hν]
    simp
  · rintro ⟨η, hη, rfl⟩
    refine ⟨η.mapRange Int.toNat rfl, ?_⟩
    rw [CartanDatum.weight_sub, weight_rootHom, Finsupp.sum_mapRange_index (by simp)]
    refine congrArg _ (Finsupp.sum_congr fun i _ => ?_)
    rw [← natCast_zsmul, Int.toNat_of_nonneg (hη i)]

include h in
/-- **Bounds on the weights.**  All weights of a module lie below `l` in the official sense if and
only if they do so in the sense of the proofs and every weight has integral coordinates in the
fundamental weights. -/
theorem hasWeightsBelow_iff (l : I → ℤ) :
    QuantumGroup.HasWeightsBelow q (RootDatum.rootLattice C) V (C.weight l) ↔
      Canon.QuantumGroup.HasWeightsBelow C.toOther q V l ∧
        ∀ wt, weightSpace q (RootDatum.rootLattice C) V wt ≠ ⊥ → ∃ x, wt = C.weight x := by
  constructor
  · refine fun H => ⟨fun x hx => ?_, fun wt hwt => ?_⟩
    · rw [weightSpace_eq C q h] at hx
      exact (exists_sub_iff C l x).1 (H _ hx)
    · obtain ⟨ν, rfl⟩ := H wt hwt
      refine ⟨l - C.toOther.weightLattice.rootHom (ν.mapRange (fun n : ℕ => (n : ℤ)) rfl), ?_⟩
      rw [CartanDatum.weight_sub, weight_rootHom, Finsupp.sum_mapRange_index (by simp)]
      simp
  · rintro ⟨H, H'⟩ wt hwt
    obtain ⟨x, rfl⟩ := H' wt hwt
    rw [← weightSpace_eq C q h] at hwt
    exact (exists_sub_iff C l x).2 (H x hwt)

include h in
/-- The bounds on the weights agree for a module that is the sum of its weight spaces, if the
parameter is not a root of unity.  The proofs use them for such modules. -/
theorem hasWeightsBelow_iff_of_isTypeOne (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hV : Canon.QuantumGroup.IsTypeOne C.toOther q V) (l : I → ℤ) :
    QuantumGroup.HasWeightsBelow q (RootDatum.rootLattice C) V (C.weight l) ↔
      Canon.QuantumGroup.HasWeightsBelow C.toOther q V l := by
  refine (hasWeightsBelow_iff C q h l).trans (and_iff_left fun wt hwt => ?_)
  by_contra hne
  refine hwt (weightSpace_eq_bot_of_notMem hq (S := Set.range C.weight) ?_
    fun ⟨x, hx⟩ => hne ⟨x, hx.symm⟩)
  rw [iSup_range, ← show _ = ⊤ from hV]
  exact iSup_congr fun x => (weightSpace_eq C q h x).symm

/-- **The twisted module** of the proofs and the official one have the same vectors. -/
noncomputable def flippedEquiv : Canon.QuantumGroup.Flipped C.toOther q V ≃ₗ[k]
    QuantumGroup.ChevalleyTwist q (RootDatum.rootLattice C) V :=
  (Canon.QuantumGroup.Flipped.mk C.toOther q V).symm.trans
    (QuantumGroup.ChevalleyTwist.of q (RootDatum.rootLattice C) V)

omit [Module (Canon.QuantumGroup C.toOther.rootLattice q) V]
  [IsScalarTower k (Canon.QuantumGroup C.toOther.rootLattice q) V] in
/-- The isomorphism keeps every vector of `V`. -/
theorem flippedEquiv_mk (v : V) :
    flippedEquiv C q (Canon.QuantumGroup.Flipped.mk C.toOther q V v) =
      QuantumGroup.ChevalleyTwist.of q (RootDatum.rootLattice C) V v :=
  rfl

/-- The exchange of the `E_i` and the `F_i` is the Chevalley involution. -/
theorem otherEquiv_chevalleyInvolution (u : Uq k q (RootDatum.rootLattice C)) :
    Uq.otherEquiv C q (chevalleyInvolution k q (RootDatum.rootLattice C) u) =
      Canon.QuantumGroup.flipHom C.toOther.rootLattice q (Uq.otherEquiv C q u) := by
  refine AlgHom.congr_fun (φ₁ := (Uq.otherEquiv C q).toAlgHom.comp
      (chevalleyInvolution k q (RootDatum.rootLattice C)).toAlgHom)
    (φ₂ := (Canon.QuantumGroup.flipHom C.toOther.rootLattice q).comp
      (Uq.otherEquiv C q).toAlgHom)
    (Uq.hom_ext_rootLattice (fun i => ?_) (fun i => ?_) fun i => ?_) u
  · show Uq.otherEquiv C q (Uq.chevalleyHom k q _ (Uq.E k q _ i)) =
      Canon.QuantumGroup.flipHom C.toOther.rootLattice q (Uq.otherEquiv C q (Uq.E k q _ i))
    rw [Uq.chevalleyHom_E, Uq.otherEquiv_E, Uq.otherEquiv_F, Canon.QuantumGroup.flipHom_E]
  · show Uq.otherEquiv C q (Uq.chevalleyHom k q _ (Uq.F k q _ i)) =
      Canon.QuantumGroup.flipHom C.toOther.rootLattice q (Uq.otherEquiv C q (Uq.F k q _ i))
    rw [Uq.chevalleyHom_F, Uq.otherEquiv_E, Uq.otherEquiv_F, Canon.QuantumGroup.flipHom_F]
  · show Uq.otherEquiv C q (Uq.chevalleyHom k q _ (Uq.K k q _ _)) =
      Canon.QuantumGroup.flipHom C.toOther.rootLattice q (Uq.otherEquiv C q (Uq.K k q _ _))
    rw [Uq.chevalleyHom_K, Uq.otherEquiv_K, Uq.otherEquiv_K, Canon.QuantumGroup.flipHom_K]

omit [IsScalarTower k (Canon.QuantumGroup C.toOther.rootLattice q) V] in
include h in
/-- The quantum group acts alike on the two twisted modules. -/
theorem flippedEquiv_smul (u : Uq k q (RootDatum.rootLattice C))
    (v : Canon.QuantumGroup.Flipped C.toOther q V) :
    flippedEquiv C q (Uq.otherEquiv C q u • v) = u • flippedEquiv C q v := by
  obtain ⟨v, rfl⟩ := (Canon.QuantumGroup.Flipped.mk C.toOther q V).surjective v
  rw [Canon.QuantumGroup.Flipped.smul_mk, ← otherEquiv_chevalleyInvolution, h, flippedEquiv_mk]
  rfl

end Published3.Links.WeightsBelow
