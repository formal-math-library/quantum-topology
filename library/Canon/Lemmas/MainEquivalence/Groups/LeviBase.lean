import Canon.Lemmas.SatakeTheory.Parabolic.Levi
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate

/-!
# Bases of Levi subdata

The simple roots on which a dominant coweight vanishes are a base of the roots on which it vanishes.

## Main definitions

* `MainEquivalence.leviBase`: the base.
-/

noncomputable section

open RootPairing SatakeTheory.Parabolic Set

namespace MainEquivalence

/-- If an additive map is nonnegative on a set, then the sums of elements of the set that it kills
are sums of elements that it kills. -/
theorem mem_closure_of_apply_eq_zero {M : Type*} [AddCommMonoid M] {A : Set M} (l : M →+ ℤ)
    (h : ∀ a ∈ A, 0 ≤ l a) {x : M} (hx : x ∈ AddSubmonoid.closure A) :
    0 ≤ l x ∧ (l x = 0 → x ∈ AddSubmonoid.closure {a ∈ A | l a = 0}) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem a ha => exact ⟨h a ha, fun h0 => AddSubmonoid.subset_closure ⟨ha, h0⟩⟩
  | zero => exact ⟨(map_zero l).ge, fun _ => zero_mem _⟩
  | add a c _ _ ha hc =>
    rw [map_add]
    exact ⟨add_nonneg ha.1 hc.1, fun h0 => add_mem (ha.2 (by omega)) (hc.2 (by omega))⟩

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {R : RootDatum ι X Y}

/-- For every linear form on the weights there is one on the coweights with the same sign on the
coroots as the first one has on the roots. -/
theorem exists_sign_apply_coroot (R : RootDatum ι X Y) (l : X →+ ℤ) :
    ∃ m : Y →+ ℤ, ∀ i, (0 ≤ m (R.coroot i) ↔ 0 ≤ l (R.root i)) ∧
      (m (R.coroot i) = 0 ↔ l (R.root i) = 0) := by
  have := Fintype.ofFinite ι
  let m : Y →+ ℤ := l.comp R.CoPolarization.toAddMonoidHom
  refine ⟨m, fun i => ?_⟩
  have h := congrArg l (R.corootForm_self_smul_root i)
  have h0 : 0 < R.CorootForm (R.coroot i) (R.coroot i) :=
    (R.flip.zero_le_rootForm _).lt_of_ne (IsAnisotropic.corootForm_coroot_ne_zero i).symm
  rw [map_zsmul, map_nsmul, smul_eq_mul, nsmul_eq_mul] at h
  have hm : R.CorootForm (R.coroot i) (R.coroot i) * l (R.root i) = 2 * m (R.coroot i) := h
  have h1 := mul_nonneg_iff_of_pos_left (b := l (R.root i)) h0
  have h2 := mul_eq_zero_iff_left (b := l (R.root i)) h0.ne'
  rw [hm] at h1 h2
  omega

variable (l : X →+ ℤ)

/-- The simple roots on which a dominant coweight vanishes are a base of the roots on which it
vanishes. -/
def leviBase (b : R.Base) (hl : ∀ i ∈ b.support, 0 ≤ l (R.root i)) : (leviDatum R l).Base where
  support := b.support.subtype _
  linearIndepOn_root := (b.linearIndepOn_root.mono fun i hi => by
    obtain ⟨j, hj, rfl⟩ := hi
    exact Finset.mem_subtype.1 hj).comp_of_image Subtype.val_injective.injOn
  linearIndepOn_coroot := (b.linearIndepOn_coroot.mono fun i hi => by
    obtain ⟨j, hj, rfl⟩ := hi
    exact Finset.mem_subtype.1 hj).comp_of_image Subtype.val_injective.injOn
  root_mem_or_neg_mem i := by
    have key (x : X) (hx : l x = 0) (h : x ∈ AddSubmonoid.closure (R.root '' b.support)) :
        x ∈ AddSubmonoid.closure
          ((leviDatum R l).root '' ↑(b.support.subtype fun i => l (R.root i) = 0)) := by
      refine AddSubmonoid.closure_mono ?_ ((mem_closure_of_apply_eq_zero l ?_ h).2 hx)
      · rintro _ ⟨⟨j, hj, rfl⟩, h0⟩
        exact ⟨⟨j, h0⟩, Finset.mem_subtype.2 hj, rfl⟩
      · rintro _ ⟨j, hj, rfl⟩
        exact hl j hj
    exact (b.root_mem_or_neg_mem i.1).imp (key _ i.2)
      (key _ ((map_neg l _).trans (neg_eq_zero.2 i.2)))
  coroot_mem_or_neg_mem i := by
    obtain ⟨m, hm⟩ := exists_sign_apply_coroot R l
    have key (x : Y) (hx : m x = 0) (h : x ∈ AddSubmonoid.closure (R.coroot '' b.support)) :
        x ∈ AddSubmonoid.closure
          ((leviDatum R l).coroot '' ↑(b.support.subtype fun i => l (R.root i) = 0)) := by
      refine AddSubmonoid.closure_mono ?_ ((mem_closure_of_apply_eq_zero m ?_ h).2 hx)
      · rintro _ ⟨⟨j, hj, rfl⟩, h0⟩
        exact ⟨⟨j, (hm j).2.1 h0⟩, Finset.mem_subtype.2 hj, rfl⟩
      · rintro _ ⟨j, hj, rfl⟩
        exact (hm j).1.2 (hl j hj)
    have h0 := (hm i.1).2.2 i.2
    exact (b.coroot_mem_or_neg_mem i.1).imp (key _ h0)
      (key _ ((map_neg m _).trans (neg_eq_zero.2 h0)))

end MainEquivalence

end
