import Canon.Lemmas.StableHomotopy.SignThom.EquivariantThom
import Canon.Lemmas.StableHomotopy.SignThom.GammaTwist
import Canon.Lemmas.Topology.InfiniteStiefel.Contraction

/-!
# `S^γ` as an equivariant Thom spectrum

Freed and Hopkins (Example 6.17) define the sphere of a virtual representation as the equivariant
Thom spectrum of its class.  The sphere `S^γ` of `γ = 1 - σ` is the twist of the sphere spectrum by
`γ`.

## Main statements

* `GSpectrum.exists_iso_gammaTwist_equivariantThomSpectrum`
-/

open CategoryTheory Grassmannian Matrix
open scoped RealInfinity

noncomputable section

/-- The unit vectors of `ℝ^∞` are contractible, so that the lines of `ℝ^∞` are a space `Bℤ/2`. -/
theorem BO.UnitVector.contractibleSpace : ContractibleSpace BO.UnitVector := by
  obtain ⟨N, hN, -, h⟩ := exists_continuous_line_eq_span
  have := StiefelManifold.contractibleSpace 1
  have hf : Continuous BO.UnitVector.frame := (continuous_pi fun _ =>
    continuous_subtype_val).subtype_mk _
  refine (contractible_iff_id_nullhomotopic _).2 ?_
  have h' := ((id_nullhomotopic (StiefelManifold ℝ RealInfinity 1)).comp_left
    ⟨_, hf⟩).comp_right ⟨N, hN⟩
  rwa [show (ContinuousMap.mk N hN).comp ((ContinuousMap.id _).comp ⟨_, hf⟩) =
    ContinuousMap.id _ from ContinuousMap.ext h] at h'

namespace GSpectrum

open SignThom

/-- **`S^γ` is the equivariant Thom spectrum of `γ = 1 - σ`.**  The unit vectors of `ℝ^∞` are a
contractible double cover of the space of lines `BO(1) = Bℤ/2`.  The virtual bundle of `γ` is
classified by the map `W` to `BO` that takes a line of `ℝ^{n+1}` to its complement, of dimension
`n`.  As `BO(n) → BO(n+1)` puts a new coordinate before the others, the coordinates of the lines are
read in the opposite order. -/
theorem exists_iso_gammaTwist_equivariantThomSpectrum :
    ContractibleSpace BO.unitVectors.E ∧ ∃ W : C(BO 1, StableGrassmannian),
      (∀ (n : ℕ) (L : BO 1) (V : BO n), (∀ x ∈ L.1, ∀ i > n, x i = 0) →
        (∀ v ∈ V.1, ∀ i > n, v i = 0) →
        (∀ x ∈ L.1, ∀ v ∈ V.1, ∑ i ∈ Finset.range (n + 1), x (n - i) * v i = 0) →
        W L = VirtualBundleTower.ofBO n V) ∧
      Nonempty ((toBorelHomotopyCategory ℤˣ).obj
          (gammaTwist ((trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum)) ≅
        (toBorelHomotopyCategory ℤˣ).obj
          (VirtualBundleTower.equivariantThomSpectrum W BO.unitVectors 0)) := by
  obtain ⟨e⟩ := nonempty_iso_signThom_gammaTwist
  obtain ⟨e'⟩ := nonempty_iso_signThom_equivariantThomSpectrum
  refine ⟨BO.UnitVector.contractibleSpace, lineComplement, fun n L V hL hV h => ?_,
    ⟨e.symm ≪≫ e'⟩⟩
  obtain ⟨x, rfl⟩ := BO.UnitVector.surjective_line L
  obtain ⟨y, rfl⟩ := exists_unitVector_eq (x := x) fun i hi =>
    hL x.1 (Submodule.mem_span_singleton_self x.1) i hi
  refine (lineComplement_eq ⟨y.1, ne_zero_of_dotProduct_eq_one y.2⟩ rfl).trans
    (congrArg (VirtualBundleTower.ofBO n) (eq_of_le fun v hv => ?_)).symm
  rw [← RealInfty.incl_eq_of_mem_stage (k := n + 1) (x := v) fun i hi => hV v hv i hi]
  refine incl_mem_hyperplane ((?_ : _ = _).trans
    (h _ (Submodule.mem_span_singleton_self _) v hv))
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => congrArg (· * v i) ?_
  have hi : n - (i : ℕ) = (Fin.rev i : Fin (n + 1)) := by
    rw [Fin.val_rev]
    omega
  refine Eq.symm ?_
  rw [hi]
  exact (RealInfty.incl_apply_val (y.1 ∘ Fin.rev) (Fin.rev i)).trans (congrArg y.1 (Fin.rev_rev i))

end GSpectrum
