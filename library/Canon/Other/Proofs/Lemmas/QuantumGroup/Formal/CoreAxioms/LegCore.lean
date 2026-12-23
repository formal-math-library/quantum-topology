import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.AdjointLeg
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.CommutatorBeads
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Conjugation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.ConjugationExpansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Membership
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.MergeCrossing
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.RibbonAnchors

/-!
# The tensor powers of the core subalgebra are cores of systems of legs

Over a field of characteristic zero the tensor powers of the core subalgebra are closed under
products, normalised by the beads, contain their commutators and are stable under merging, where
a bead between merged legs becomes an inverse ribbon element.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.isLegCore_coreSubring`: the tensor powers as cores.
* `Canon.FormalQuantumGroup.IsStandardData.rootUniversalInvariant_mem_coreTensorPower`: the
  universal invariant lies in the core.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

/-- A central element of `U_√ℏ` is central in each leg of a tensor power. -/
theorem commute_rootPlace_of_forall_commute {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*}
    {a : I → I → ℤ} {d : I → kˣ} {n : ℕ} {c : RootPower a d 1} (hc : ∀ z, Commute c z)
    (j : Fin n) (x : RootPower a d n) : Commute (rootPlace a d (singleLeg j) c) x := by
  set C := rootPlace a d (singleLeg j) c
  have hleg : ∀ i y, rootLeg a d i y ∈ Subalgebra.centralizer k {C} := fun i y ↦ by
    rw [Subalgebra.mem_centralizer_iff k]
    rintro _ rfl
    rw [show rootLeg a d i y = rootPlace a d (singleLeg i) (rootLeg a d 0 y) from
      (rootPlace_rootLeg (singleLeg i) 0 y).symm]
    rcases eq_or_ne j i with rfl | hji
    · exact ((hc _).map (rootPlace a d (singleLeg j))).eq
    · exact (commute_rootPlace (σ := singleLeg j) (τ := singleLeg i) hji c _).eq
  exact LinearMap.congr_fun (rootPower_linearMap_ext (L := LinearMap.mulLeft (PowerSeries k) C)
    (L' := LinearMap.mulRight (PowerSeries k) C) fun b ↦
      (Subalgebra.mem_centralizer_iff k).1 (rootMk_C_mem _ hleg b) C rfl) x

namespace IsStandardData

variable {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] {I : Type*} [Fintype I] [DecidableEq I]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w)

/-- The tensor powers of the core subalgebra are cores of systems of legs. -/
theorem isLegCore_coreSubring (N : ℕ) :
    IsLegCore h (h.coreSubring (fun _ hx _ hy ↦ h.coreTensorPower_mul_mem hx hy) N) := by
  have hmul : ∀ x ∈ coreTensorPower D d w h 1, ∀ y ∈ coreTensorPower D d w h 1,
      x * y ∈ coreTensorPower D d w h 1 := fun _ hx _ hy ↦ h.coreTensorPower_mul_mem hx hy
  have hS : ∀ x ∈ coreTensorPower D d w h 1, rootAntipode h x ∈ coreTensorPower D d w h 1 :=
    fun _ hx ↦ h.rootAntipode_mem_coreTensorPower hx
  have had : ∀ u, ∀ x ∈ coreTensorPower D d w h 1,
      sandwichLeg h (0 : Fin 1) (h.rootComul u) x ∈ coreTensorPower D d w h 1 :=
    fun u _ hx ↦ h.sandwichLeg_rootComul_mem_coreTensorPower u hx
  have hbead : ∀ (n : ℕ) (a : Fin n) (x : RootPower D.a d n),
      Commute (legBead h a a : RootPower D.a d n) x := fun n a x ↦ by
    rw [coe_legBead_self]
    exact commute_rootPlace_of_forall_commute (fun z ↦ (h.ribbonUnit_commute z).units_inv_left) a x
  obtain ⟨ι, e, u, v, he, hu, hv, hexp⟩ := h.exists_bead₁_expansion hmul
  have hconj := h.conj_legBead_mem hmul hS
    (fun b x hx ↦ h.conj_singleLeg_mem_of_expansion hmul had (he b) (hv b) hx (hexp b x)) hbead
  exact
    { conj_mem := fun p q _ hx ↦ (hconj N p q hx).1
      conj_inv_mem := fun p q _ hx ↦ (hconj N p q hx).2
      commutator_mem := h.commutator_legBead_mem_of_expansion hmul hS
        (fun _ hx ↦ h.rootComul_mem_coreTensorPower hx) had e u v he hu hv hexp
        (fun n a b _ hx ↦ hconj n a b hx)
        (fun hab _ hx ↦ h.rootMerge_mem_coreTensorPower h.one_mem_coreSubalgebra hmul hab hx) hbead
      merge_mem := fun hpq hx ↦
        h.rootMerge_mem_coreTensorPower h.one_mem_coreSubalgebra hmul hpq hx
      merge_crossing := fun f b hpq hf hx hxS hq ↦ h.exists_merge_crossing hmul hS
        (fun e ↦ h.rootLeg_balancedSeries_mem hmul 0 e) (fun p q _ hy ↦ hconj 2 p q hy)
        h.ribbonUnit_commute h.sandwichLeg_rMatrix_one h.sandwichLeg_flipRMatrix_balanced
        f b hpq hf hx hxS hq }

/-- The universal invariant of a bottom tangle with zero linking matrix lies in the tensor power of
the core subalgebra. -/
theorem rootUniversalInvariant_mem_coreTensorPower {n : ℕ} (T : BottomTangleDiagram n)
    (hT : T.HasZeroLinkingMatrix) :
    rootUniversalInvariant D d w h T ∈ coreTensorPower D d w h n :=
  h.rootUniversalInvariant_mem _ h.isLegCore_coreSubring T hT

end IsStandardData

end Canon.FormalQuantumGroup

end
