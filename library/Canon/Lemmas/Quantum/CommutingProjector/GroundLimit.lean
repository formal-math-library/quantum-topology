/-
Local ground states in large finite volumes are near a unique ground state.
-/
import Canon.Lemmas.Quantum.Lattice.LimitGroundState
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Finite-volume local ground states and a unique ground state

Let an interaction of finite range have one ground state `ψ` only. A state of a finite volume
that has the ground state property for all the elements deep inside a large enough region is
then close to `ψ` on any given local element: otherwise, by compactness of the states, there
would be a second ground state.

* `Quantum.Lattice.IsQuasiLocalAlgebra.exists_isState_extend`: states of a volume extend.
* `Quantum.Lattice.IsQuasiLocalAlgebra.exists_finset_forall_norm_sub_lt`: closeness to the
  unique ground state.
-/

open Filter Topology Set
open scoped ComplexOrder

namespace Quantum.Lattice

open CStarAlgebra (IsState)

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

namespace IsQuasiLocalAlgebra

variable (hι : IsQuasiLocalAlgebra d ι)
include hι

/-- A state of the operators of a finite volume extends to a state of the quasi-local algebra. -/
theorem exists_isState_extend {Λ : Finset V} {η : VolumeOp d Λ →ₗ[ℂ] ℂ} (hη : IsState η) :
    ∃ φ : StrongDual ℂ A, IsState φ.toLinearMap ∧ ∀ a, φ (ι Λ a) = η a := by
  let e : VolumeOp d Λ ≃ₗ[ℂ] LinearMap.range (ι Λ).toAlgHom.toLinearMap :=
    LinearEquiv.ofInjective _ (hι.injective Λ)
  have he : ∀ y, ι Λ (e.symm y) = (y : A) := fun y =>
    congrArg Subtype.val (e.apply_symm_apply y)
  let f : StrongDual ℂ (LinearMap.range (ι Λ).toAlgHom.toLinearMap) :=
    (η ∘ₗ e.symm.toLinearMap).mkContinuous 1 fun y => by
      rw [one_mul]
      refine (hη.norm_apply_le (e.symm y)).trans_eq ?_
      rw [← hι.norm_apply Λ, he, Submodule.norm_coe]
  obtain ⟨φ, hφ, hn⟩ := exists_extension_norm_eq _ f
  have happ : ∀ a, φ (ι Λ a) = η a := fun a => by
    have h := hφ (e a)
    exact h.trans (by simp [f])
  refine ⟨φ, .of_norm_le ?_ ?_, happ⟩
  · rw [hn]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · rw [← map_one (ι Λ), happ, hη.apply_one]

/-- In two volumes that contain the terms meeting `Z`, a local element of `Z` has the same
commutator with the Hamiltonian. -/
theorem commutator_volumeHamiltonian_eq {Φ : ∀ X : Finset V, VolumeOp d X} {Z N Λ Λ' : Finset V}
    (hN : ∀ Y : Finset V, ¬ Disjoint Y Z → ¬ Y ⊆ N → Φ Y = 0) (hΛ : N ⊆ Λ) (hΛ' : N ⊆ Λ')
    (a : VolumeOp d Z) :
    ι Λ (volumeHamiltonian Φ Λ) * ι Z a - ι Z a * ι Λ (volumeHamiltonian Φ Λ) =
      ι Λ' (volumeHamiltonian Φ Λ') * ι Z a - ι Z a * ι Λ' (volumeHamiltonian Φ Λ') := by
  obtain ⟨c, hc⟩ := hι.exists_commutator_volumeHamiltonian_eq Φ Z N hN a
  rw [hc Λ hΛ, hc Λ' hΛ']

/-- **Local ground states are near the unique ground state.** Let the terms be self-adjoint and every finite set be met by
non-zero terms of a finite set only, and let `ψ` be the only ground state. For a local element
and `0 < ε` there is a finite set `Y` such that every state of a larger finite volume with
`0 ≤ η (a⋆ [H, a])` for all `a` of the volumes `Z ⊆ Y` that meet non-zero terms inside `Y` only
is within `ε` of `ψ` at that element. -/
theorem exists_finset_forall_norm_sub_lt {Φ : ∀ X : Finset V, VolumeOp d X}
    (hrange : ∀ X : Finset V, ∃ N, ∀ Y : Finset V, ¬ Disjoint Y X → ¬ Y ⊆ N → Φ Y = 0)
    (hsa : ∀ X, IsSelfAdjoint (Φ X))
    {ψ : A →ₗ[ℂ] ℂ} (huniq : ∀ ω : A →ₗ[ℂ] ℂ, IsGroundState ι Φ ω → ω = ψ)
    (X : Finset V) (x : VolumeOp d X) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y, X ⊆ Y ∧ ∀ (Λ : Finset V) (hY : Y ⊆ Λ) (η : VolumeOp d Λ →ₗ[ℂ] ℂ), IsState η →
      (∀ (Z : Finset V) (hZ : Z ⊆ Y), (∀ W : Finset V, ¬ Disjoint W Z → ¬ W ⊆ Y → Φ W = 0) →
        ∀ a : VolumeOp d Z,
          0 ≤ η (star (includeOp (hZ.trans hY) a) *
            (volumeHamiltonian Φ Λ * includeOp (hZ.trans hY) a -
              includeOp (hZ.trans hY) a * volumeHamiltonian Φ Λ))) →
      ∀ hX : X ⊆ Λ, ‖η (includeOp hX x) - ψ (ι X x)‖ < ε := by
  classical
  set c : Finset V → ∀ Z : Finset V, VolumeOp d Z → A := fun Y Z a =>
    star (ι Z a) *
      (ι Y (volumeHamiltonian Φ Y) * ι Z a - ι Z a * ι Y (volumeHamiltonian Φ Y))
  set t : Finset V → Set (WeakDual ℂ A) := fun Y =>
    {φ | (∀ Z : Finset V, Z ⊆ Y → (∀ W : Finset V, ¬ Disjoint W Z → ¬ W ⊆ Y → Φ W = 0) →
      ∀ a : VolumeOp d Z, 0 ≤ φ (c Y Z a)) ∧ ε ≤ ‖φ (ι X x) - ψ (ι X x)‖}
  have hc : ∀ {Y Y' : Finset V}, Y ⊆ Y' → ∀ {Z : Finset V},
      (∀ W : Finset V, ¬ Disjoint W Z → ¬ W ⊆ Y → Φ W = 0) → ∀ a : VolumeOp d Z,
      c Y Z a = c Y' Z a := fun hYY' Z hZ a =>
    congrArg (star (ι Z a) * ·) (hι.commutator_volumeHamiltonian_eq hZ subset_rfl hYY' a)
  have hclosed : ∀ Y, IsClosed (t Y) := fun Y => by
    refine IsClosed.inter ?_ (isClosed_le continuous_const
      ((WeakDual.eval_continuous (ι X x)).sub continuous_const).norm)
    show IsClosed {φ : WeakDual ℂ A | _}
    simp only [ofPred_forall]
    exact isClosed_iInter fun Z => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun a => isClosed_Ici.preimage (WeakDual.eval_continuous _)
  have hanti : ∀ {Y Y' : Finset V}, Y ⊆ Y' → t Y' ⊆ t Y := fun {Y Y'} h φ hφ =>
    ⟨fun Z hZ hN a => (hc h hN a).symm ▸ hφ.1 Z (hZ.trans h)
      (fun W hW hW' => hN W hW fun h' => hW' (h'.trans h)) a, hφ.2⟩
  have hempty : {φ : WeakDual ℂ A | IsState (WeakDual.toStrongDual φ).toLinearMap} ∩ ⋂ Y, t Y
      = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun φ ⟨hφ, hφt⟩ => ?_
    rw [mem_iInter] at hφt
    have hg : IsGroundState ι Φ (WeakDual.toStrongDual φ).toLinearMap := by
      refine ⟨hι, hφ, hsa, fun Z a => ?_⟩
      obtain ⟨N, hN⟩ := hrange Z
      have hN' : ∀ W : Finset V, ¬ Disjoint W Z → ¬ W ⊆ N ∪ Z → Φ W = 0 := fun W hW hW' =>
        hN W hW fun h => hW' (h.trans Finset.subset_union_left)
      refine ⟨ι (N ∪ Z) (volumeHamiltonian Φ (N ∪ Z)) * ι Z a -
        ι Z a * ι (N ∪ Z) (volumeHamiltonian Φ (N ∪ Z)), tendsto_const_nhds.congr'
          ((eventually_ge_atTop (N ∪ Z)).mono fun Λ hΛ => ?_),
        (hφt (N ∪ Z)).1 Z Finset.subset_union_right hN' a⟩
      exact hι.commutator_volumeHamiltonian_eq hN' subset_rfl hΛ a
    have h := LinearMap.congr_fun (huniq _ hg) (ι X x)
    have := (hφt ∅).2
    rw [show φ (ι X x) = ψ (ι X x) from h, sub_self, norm_zero] at this
    linarith
  obtain ⟨Y, hY⟩ := CStarAlgebra.isCompact_states.elim_directed_family_closed t hclosed hempty
    fun Y Y' => ⟨Y ∪ Y', hanti Finset.subset_union_left, hanti Finset.subset_union_right⟩
  refine ⟨Y ∪ X, Finset.subset_union_right, fun Λ hΛ η hη hpos hX => ?_⟩
  obtain ⟨φ, hφ, hval⟩ := hι.exists_isState_extend hη
  have hmem : StrongDual.toWeakDual φ ∉ t (Y ∪ X) := fun h =>
    (eq_empty_iff_forall_notMem.1 hY) _ ⟨hφ, hanti Finset.subset_union_left h⟩
  simp only [t, mem_ofPred_eq, not_and, not_le] at hmem
  have := hmem fun Z hZ hN a => by
    have h := hpos Z hZ hN a
    rw [← hval] at h
    simp only [map_mul, map_star, map_sub, hι.apply_includeOp] at h
    rw [hc hΛ hN a]
    exact h
  rwa [show StrongDual.toWeakDual φ (ι X x) = η (includeOp hX x) by
    rw [← hval, hι.apply_includeOp]; rfl] at this

end IsQuasiLocalAlgebra

end Quantum.Lattice
