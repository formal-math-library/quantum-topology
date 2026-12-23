/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Čech complexes of a differential module with null-homotopic scalars

Let `M` be a module over a commutative ring with an endomorphism `d`, `d * d = 0`, and let `g` be a
finite family of scalars.  The total Čech complex puts at every set `J` of indices the localization
of `M` at the product of the `g j`, `j ∈ J`; its differential is `d` up to the sign `(-1)^|J|` plus
the alternating restrictions.  The empty set is the augmentation, and a convex family `U` of sets
cuts out the subquotient complex of the cochains supported on `U`.

Call a scalar null-homotopic if it is `d h + h d` for some endomorphism `h` of `M`.  When the
null-homotopic scalars and the `g i` generate the unit ideal the augmented complex is exact, and
when the further members of a larger family lie in the radical of the ideal they generate, the
restriction from the larger cover to the smaller one is bijective on homology.  So two covers of
the same locus compute the same, as long as they agree away from the zeros of the null-homotopic
scalars.

## Main definitions

* `LocalizedCech.differential`: the differential on the cochains over all sets of indices.
* `LocalizedCech.ExactOn`: exactness of the subquotient on a family of sets of indices.

## Main results

* `LocalizedCech.exactOn_univ`: the augmented complex is exact.
* `LocalizedCech.exists_lift_of_subcover`, `LocalizedCech.isBoundary_of_subcover`: a subcover
  computes the same homology.
-/

noncomputable section

open Finset

namespace LocalizedCech

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {ι : Type*} [LinearOrder ι]
  (g : ι → R) {N : Finset ι → Type*} [∀ J, AddCommGroup (N J)] [∀ J, Module R (N J)]
  (φ : ∀ J, M →ₗ[R] N J) [∀ J, IsLocalizedModule (Submonoid.powers (∏ j ∈ J, g j)) (φ J)]

/-- The sign of the restriction to `J` from `J` without `i`. -/
def sign (i : ι) (J : Finset ι) : R :=
  (-1) ^ (J.filter (· < i)).card

include φ in
/-- The members of a subfamily act invertibly on the localization at the product of a family. -/
theorem isUnit_prod_of_subset {I J : Finset ι} (h : I ⊆ J)
    (x : Submonoid.powers (∏ j ∈ I, g j)) :
    IsUnit (algebraMap R (Module.End R (N J)) x) := by
  obtain ⟨_, n, rfl⟩ := x
  have hJ : IsUnit (algebraMap R (Module.End R (N J)) (∏ j ∈ J, g j)) :=
    IsLocalizedModule.map_units (φ J)
      (⟨∏ j ∈ J, g j, Submonoid.mem_powers _⟩ : Submonoid.powers (∏ j ∈ J, g j))
  rw [← Finset.prod_sdiff h, map_mul] at hJ
  rw [map_pow]
  exact ((Algebra.commute_algebraMap_left _ _).isUnit_mul_iff.1 hJ).2.pow n

/-- The restriction from the index set `I` to a larger one `J`, zero if there is none. -/
def restrict (I J : Finset ι) : N I →ₗ[R] N J :=
  if h : I ⊆ J then
    IsLocalizedModule.lift (Submonoid.powers (∏ j ∈ I, g j)) (φ I) (φ J)
      (isUnit_prod_of_subset g φ h)
  else 0

/-- Restriction does not move the elements of `M`. -/
@[simp]
theorem restrict_apply {I J : Finset ι} (h : I ⊆ J) (m : M) :
    restrict g φ I J (φ I m) = φ J m := by
  rw [restrict, dif_pos h]
  exact IsLocalizedModule.lift_apply _ _ _ _ _

/-- Restrictions compose. -/
theorem restrict_restrict {I J K : Finset ι} (hIJ : I ⊆ J) (hJK : J ⊆ K) (x : N I) :
    restrict g φ J K (restrict g φ I J x) = restrict g φ I K x := by
  refine LinearMap.congr_fun (IsLocalizedModule.ext (Submonoid.powers (∏ j ∈ I, g j)) (φ I)
    (j := restrict g φ J K ∘ₗ restrict g φ I J) (isUnit_prod_of_subset g φ (hIJ.trans hJK)) ?_) x
  ext m
  simp [hIJ, hJK, hIJ.trans hJK]

/-- The endomorphism of the localization at `J` induced by an endomorphism of `M`. -/
def localEnd (J : Finset ι) : Module.End R M →ₗ[R] Module.End R (N J) :=
  IsLocalizedModule.map (Submonoid.powers (∏ j ∈ J, g j)) (φ J) (φ J)

omit [LinearOrder ι] in
/-- The induced endomorphism on an element of `M`. -/
@[simp]
theorem localEnd_apply (J : Finset ι) (f : Module.End R M) (m : M) :
    localEnd g φ J f (φ J m) = φ J (f m) :=
  IsLocalizedModule.map_apply _ _ _ _ _

omit [LinearOrder ι] in
/-- The induced endomorphisms compose. -/
theorem localEnd_mul (J : Finset ι) (f f' : Module.End R M) :
    localEnd g φ J (f * f') = localEnd g φ J f * localEnd g φ J f' :=
  IsLocalizedModule.linearMap_ext (Submonoid.powers (∏ j ∈ J, g j)) (φ J) (φ J)
    (LinearMap.ext fun m => by simp)

omit [LinearOrder ι] in
/-- The identity induces the identity. -/
theorem localEnd_one (J : Finset ι) : localEnd g φ J 1 = 1 :=
  IsLocalizedModule.linearMap_ext (Submonoid.powers (∏ j ∈ J, g j)) (φ J) (φ J)
    (LinearMap.ext fun m => by simp)

/-- The induced endomorphisms commute with restriction. -/
theorem localEnd_restrict {I J : Finset ι} (h : I ⊆ J) (f : Module.End R M) (x : N I) :
    localEnd g φ J f (restrict g φ I J x) = restrict g φ I J (localEnd g φ I f x) := by
  refine LinearMap.congr_fun (IsLocalizedModule.ext (Submonoid.powers (∏ j ∈ I, g j)) (φ I)
    (j := localEnd g φ J f ∘ₗ restrict g φ I J) (k := restrict g φ I J ∘ₗ localEnd g φ I f)
    (isUnit_prod_of_subset g φ h) ?_) x
  ext m
  simp [h]

/-- The differential on the cochains over all sets of indices. -/
def differential (d : Module.End R M) : Module.End R (∀ J, N J) :=
  LinearMap.pi fun J => ((-1 : R) ^ J.card) • (localEnd g φ J d ∘ₗ LinearMap.proj J) +
    ∑ i ∈ J, (sign i J : R) • (restrict g φ (J.erase i) J ∘ₗ LinearMap.proj (J.erase i))

/-- A component of the differential. -/
theorem differential_apply (d : Module.End R M) (x : ∀ J, N J) (J : Finset ι) :
    differential g φ d x J = ((-1 : R) ^ J.card) • localEnd g φ J d (x J) +
      ∑ i ∈ J, (sign i J : R) • restrict g φ (J.erase i) J (x (J.erase i)) := by
  simp [differential]

/-- Removing a smaller index changes the sign of a larger one. -/
theorem sign_erase_of_lt {i j : ι} {J : Finset ι} (hi : i ∈ J) (h : i < j) :
    (sign j J : R) = -sign j (J.erase i) := by
  have e : (J.filter (· < j)).card = ((J.erase i).filter (· < j)).card + 1 := by
    rw [Finset.filter_erase, Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hi, h⟩)]
  simp [sign, e, pow_succ]

/-- Removing a larger index keeps the sign of a smaller one. -/
theorem sign_erase_of_gt {i j : ι} (J : Finset ι) (h : j < i) :
    (sign j (J.erase i) : R) = sign j J := by
  rw [sign, sign, Finset.filter_erase, Finset.erase_eq_of_notMem]
  simp [not_lt.2 h.le]

/-- Two restrictions in the two orders cancel. -/
theorem sign_mul_sign_add {i j : ι} {J : Finset ι} (hi : i ∈ J) (hj : j ∈ J) (h : i ≠ j) :
    (sign i J : R) * sign j (J.erase i) + sign j J * sign i (J.erase j) = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [sign_erase_of_lt hi h, sign_erase_of_gt J h]
    ring
  · rw [sign_erase_of_lt (i := j) (j := i) hj h, sign_erase_of_gt J h]
    ring

/-- The square of the differential is the square of `d` on every component. -/
theorem differential_differential_apply (d : Module.End R M) (x : ∀ J, N J) (J : Finset ι) :
    differential g φ d (differential g φ d x) J = localEnd g φ J (d * d) (x J) := by
  have h0 : ∀ y, localEnd g φ J d (localEnd g φ J d y) = localEnd g φ J (d * d) y := fun y => by
    rw [localEnd_mul, Module.End.mul_apply]
  have hsign : ∀ i ∈ J, (-1 : R) ^ J.card = -(-1 : R) ^ (J.erase i).card := fun i hi => by
    rw [← Finset.card_erase_add_one hi, pow_succ]
    ring
  simp only [differential_apply, map_add, map_sum, map_smul, h0,
    Finset.smul_sum, smul_add, Finset.sum_add_distrib]
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, add_assoc,
    add_eq_left, ← add_assoc, ← Finset.sum_add_distrib]
  have hmixed : ∀ i ∈ J, (-1 : R) ^ J.card • (sign i J : R) •
      localEnd g φ J d (restrict g φ (J.erase i) J (x (J.erase i))) +
      (sign i J : R) • (-1 : R) ^ (J.erase i).card •
        restrict g φ (J.erase i) J (localEnd g φ (J.erase i) d (x (J.erase i))) = 0 := by
    intro i hi
    rw [localEnd_restrict g φ (J.erase_subset i), hsign i hi]
    module
  rw [Finset.sum_eq_zero hmixed, zero_add, Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i, j⟩ hp
    obtain ⟨hi, hji, hj⟩ : i ∈ J ∧ j ≠ i ∧ j ∈ J := by simpa using hp
    rw [restrict_restrict g φ ((J.erase i).erase_subset j) (J.erase_subset i),
      restrict_restrict g φ ((J.erase j).erase_subset i) (J.erase_subset j), smul_smul, smul_smul]
    rw [show ((J.erase j).erase i) = (J.erase i).erase j from Finset.erase_right_comm ..,
      ← add_smul, sign_mul_sign_add hi hj hji.symm, zero_smul]
  · rintro ⟨i, j⟩ hp -
    have hji : j ≠ i := (by simpa using hp : i ∈ J ∧ j ≠ i ∧ j ∈ J).2.1
    simp [hji]
  · rintro ⟨i, j⟩ hp
    obtain ⟨hi, hji, hj⟩ : i ∈ J ∧ j ≠ i ∧ j ∈ J := by simpa using hp
    simp [hi, hj, hji.symm]

/-- The differential squares to zero. -/
theorem differential_differential {d : Module.End R M} (hd : d * d = 0) (x : ∀ J, N J) :
    differential g φ d (differential g φ d x) = 0 :=
  funext fun J => by
    rw [differential_differential_apply, hd, map_zero, LinearMap.zero_apply, Pi.zero_apply]

open scoped Classical in
/-- The projection to the cochains supported on `U`. -/
def proj (U : Set (Finset ι)) : Module.End R (∀ J, N J) :=
  LinearMap.pi fun J => if J ∈ U then LinearMap.proj J else 0

variable {U V W : Set (Finset ι)} {J : Finset ι} {x : ∀ J, N J}

omit [LinearOrder ι] in
/-- The projection on a member of `U`. -/
theorem proj_apply_of_mem (h : J ∈ U) : (proj (R := R) U : Module.End R _) x J = x J := by
  simp [proj, h]

omit [LinearOrder ι] in
/-- The projection outside `U`. -/
theorem proj_apply_of_notMem (h : J ∉ U) : (proj (R := R) U : Module.End R _) x J = 0 := by
  simp [proj, h]

omit [LinearOrder ι] in
/-- A cochain is supported on `U` if and only if the projection fixes it. -/
theorem proj_eq_self_iff : (proj (R := R) U : Module.End R _) x = x ↔ ∀ J ∉ U, x J = 0 := by
  refine ⟨fun h J hJ => by rw [← h, proj_apply_of_notMem hJ], fun h => funext fun J => ?_⟩
  by_cases hJ : J ∈ U
  · exact proj_apply_of_mem hJ
  · rw [proj_apply_of_notMem hJ, h J hJ]

/-- The subquotient on `U` is exact. -/
def ExactOn (d : Module.End R M) (U : Set (Finset ι)) : Prop :=
  ∀ x : ∀ J, N J, (∀ J ∉ U, x J = 0) → (∀ J ∈ U, differential g φ d x J = 0) →
    ∃ y : ∀ J, N J, (∀ J ∉ U, y J = 0) ∧ ∀ J ∈ U, differential g φ d y J = x J

/-- The empty subquotient is exact. -/
theorem exactOn_empty (d : Module.End R M) : ExactOn g φ d (∅ : Set (Finset ι)) :=
  fun _ _ _ => ⟨0, fun _ _ => rfl, fun _ h => h.elim⟩

/-- A component of the differential sees only the components at subsets. -/
theorem differential_congr (d : Module.End R M) {y : ∀ J, N J} (h : ∀ I ⊆ J, x I = y I) :
    differential g φ d x J = differential g φ d y J := by
  rw [differential_apply, differential_apply, h J subset_rfl]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [h _ (J.erase_subset i)]

/-- On a convex family the square of the restricted differential is the square of `d`. -/
theorem differential_proj_differential_apply (d : Module.End R M)
    (hU : U.OrdConnected) {y : ∀ J, N J} (hy : ∀ J ∉ U, y J = 0) (hJ : J ∈ U) :
    differential g φ d (proj (R := R) U (differential g φ d y)) J =
      localEnd g φ J (d * d) (y J) := by
  rw [differential_congr g φ d (y := differential g φ d y),
    differential_differential_apply g φ d]
  intro I hI
  by_cases hIU : I ∈ U
  · exact proj_apply_of_mem hIU
  · rw [proj_apply_of_notMem hIU, differential_congr g φ d (y := 0) fun K hK => ?_, map_zero,
      Pi.zero_apply]
    by_cases hKU : K ∈ U
    · exact absurd (hU.out hKU hJ ⟨hK, hI⟩) hIU
    · exact hy K hKU

/-- On a convex family the restricted differential squares to zero. -/
theorem differential_proj_differential {d : Module.End R M} (hd : d * d = 0)
    (hU : U.OrdConnected) {y : ∀ J, N J} (hy : ∀ J ∉ U, y J = 0) (hJ : J ∈ U) :
    differential g φ d (proj (R := R) U (differential g φ d y)) J = 0 := by
  rw [differential_proj_differential_apply g φ d hU hy hJ, hd, map_zero, LinearMap.zero_apply]

/-- A subquotient is exact if an upper part and the part below it are. -/
theorem ExactOn.union {d : Module.End R M} (hd : d * d = 0) (hU : (V ∪ W).OrdConnected)
    (hup : ∀ I ∈ W, ∀ J ∈ V, ¬I ⊆ J) (hV : ExactOn g φ d V)
    (hW : ExactOn g φ d W) : ExactOn g φ d (V ∪ W) := by
  intro x hx hcycle
  have hsub : ∀ J ∈ V, ∀ I ⊆ J, proj (R := R) V x I = x I := fun J hJ I hI => by
    by_cases hIV : I ∈ V
    · exact proj_apply_of_mem hIV
    · rw [proj_apply_of_notMem hIV, hx I (by rintro (h | h); exacts [hIV h, hup I h J hJ hI])]
  obtain ⟨y, hy, hyx⟩ := hV (proj (R := R) V x) (fun J hJ => proj_apply_of_notMem hJ) fun J hJ => by
    rw [differential_congr g φ d (hsub J hJ), hcycle J (Or.inl hJ)]
  have hy' : ∀ J ∉ V ∪ W, y J = 0 := fun J hJ => hy J fun h => hJ (Or.inl h)
  set z := x - proj (R := R) (V ∪ W) (differential g φ d y)
  have hz : ∀ J ∉ W, z J = 0 := fun J hJ => by
    by_cases hJV : J ∈ V
    · simp only [z, Pi.sub_apply]
      rw [proj_apply_of_mem (Or.inl hJV), hyx J hJV, proj_apply_of_mem hJV, sub_self]
    · have hJU : J ∉ V ∪ W := by rintro (h | h); exacts [hJV h, hJ h]
      simp only [z, Pi.sub_apply]
      rw [proj_apply_of_notMem hJU, hx J hJU, sub_self]
  obtain ⟨w, hw, hwz⟩ := hW z hz fun J hJ => by
    simp only [z, map_sub, Pi.sub_apply]
    rw [hcycle J (Or.inr hJ), differential_proj_differential g φ hd hU hy' (Or.inr hJ), sub_zero]
  refine ⟨y + w, fun J hJ => ?_, fun J hJ => ?_⟩
  · rw [Pi.add_apply, hy' J hJ, hw J fun h => hJ (Or.inr h), add_zero]
  · rw [map_add, Pi.add_apply]
    rcases hJ with hJ | hJ
    · rw [hyx J hJ, proj_apply_of_mem hJ, differential_congr g φ d (x := w) (y := 0) fun I hI =>
        hw I fun h => hup I h J hJ hI]
      simp
    · rw [hwz J hJ]
      simp only [z, Pi.sub_apply]
      rw [proj_apply_of_mem (show J ∈ V ∪ W from Or.inr hJ), add_sub_cancel]

/-- The scalars taking a cochain to a boundary of the subquotient on `U`. -/
def boundaryIdeal (d : Module.End R M) (U : Set (Finset ι)) (x : ∀ J, N J) : Ideal R :=
  (LinearMap.range (proj (R := R) U * differential g φ d * proj (R := R) U)).comap
    (LinearMap.toSpanSingleton R _ x)

/-- A scalar is in the boundary ideal if and only if the multiple of the cochain is a boundary. -/
theorem mem_boundaryIdeal_iff {d : Module.End R M} (hx : ∀ J ∉ U, x J = 0) {a : R} :
    a ∈ boundaryIdeal g φ d U x ↔
      ∃ y : ∀ J, N J, (∀ J ∉ U, y J = 0) ∧ ∀ J ∈ U, differential g φ d y J = a • x J := by
  simp only [boundaryIdeal, Submodule.mem_comap, LinearMap.mem_range,
    LinearMap.toSpanSingleton_apply, Module.End.mul_apply]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨proj (R := R) U y, fun J hJ => proj_apply_of_notMem hJ, fun J hJ => by
      rw [← proj_apply_of_mem (R := R) (x := differential g φ d (proj (R := R) U y)) hJ, hy, Pi.smul_apply]⟩
  · rintro ⟨y, hy, hyx⟩
    refine ⟨y, funext fun J => ?_⟩
    rw [proj_eq_self_iff.2 hy, Pi.smul_apply]
    by_cases hJ : J ∈ U
    · rw [proj_apply_of_mem hJ, hyx J hJ]
    · rw [proj_apply_of_notMem hJ, hx J hJ, smul_zero]

/-- A null-homotopic scalar takes every cycle to a boundary. -/
theorem mem_boundaryIdeal_of_homotopy {d : Module.End R M} (hx : ∀ J ∉ U, x J = 0)
    (hcycle : ∀ J ∈ U, differential g φ d x J = 0) {a : R} {h : Module.End R M}
    (ha : d * h + h * d = a • 1) : a ∈ boundaryIdeal g φ d U x := by
  let y : ∀ J, N J := fun J => (-1 : R) ^ J.card • localEnd g φ J h (x J)
  refine (mem_boundaryIdeal_iff g φ hx).2 ⟨y, fun J hJ => by simp [y, hx J hJ], fun J hJ => ?_⟩
  have hsq : (-1 : R) ^ J.card * (-1 : R) ^ J.card = 1 := by rw [← mul_pow]; simp
  have key : ∀ v, localEnd g φ J d (localEnd g φ J h v) + localEnd g φ J h (localEnd g φ J d v) =
      a • v := fun v => by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← LinearMap.add_apply, ← localEnd_mul,
      ← localEnd_mul, ← map_add, ha, map_smul, localEnd_one]
    rfl
  have hsum : (∑ i ∈ J, (sign i J : R) • restrict g φ (J.erase i) J (y (J.erase i))) =
      -((-1 : R) ^ J.card • localEnd g φ J h
        (∑ i ∈ J, (sign i J : R) • restrict g φ (J.erase i) J (x (J.erase i)))) := by
    rw [map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [y, map_smul]
    rw [localEnd_restrict g φ (J.erase_subset i), ← Finset.card_erase_add_one hi, pow_succ]
    module
  have hc := hcycle J hJ
  rw [differential_apply, add_comm] at hc
  rw [differential_apply, hsum, eq_neg_of_add_eq_zero_left hc]
  simp only [y, map_smul, map_neg, smul_neg, neg_neg, smul_smul, hsq, one_smul]
  exact key (x J)

/-- An element killed by the restriction along `i` is killed by a power of `g i`. -/
theorem exists_pow_smul_eq_zero {i : ι} (hi : i ∉ J) {v : N J}
    (hv : restrict g φ J (insert i J) v = 0) : ∃ n, g i ^ n • v = 0 := by
  obtain ⟨⟨m, c⟩, hm⟩ := IsLocalizedModule.surj (Submonoid.powers (∏ j ∈ J, g j)) (φ J) v
  dsimp only at hm
  have hm0 : φ (insert i J) m = 0 := by
    rw [← restrict_apply g φ (Finset.subset_insert i J) m, ← hm, Submonoid.smul_def, map_smul,
      hv, smul_zero]
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers (∏ j ∈ insert i J, g j)) (φ (insert i J))).1
      hm0
  refine ⟨n, IsLocalizedModule.smul_injective (φ J)
    (c * ⟨(∏ j ∈ J, g j) ^ n, ⟨n, rfl⟩⟩) ?_⟩
  simp only [Submonoid.smul_def, Submonoid.coe_mul, smul_zero]
  rw [mul_comm (c : R), mul_smul, smul_comm (c : R), ← Submonoid.smul_def c v, hm, ← map_smul,
    ← map_smul, smul_smul, ← mul_pow, mul_comm, ← Finset.prod_insert hi]
  rw [Submonoid.smul_def] at hn
  simp only at hn
  rw [hn, map_zero]

/-- An element at `J` with `i` comes from one without `i`, up to a power of `g i`. -/
theorem exists_pow_smul_eq_restrict {i : ι} (hi : i ∉ J) (w : N (insert i J)) :
    ∃ (n : ℕ) (v : N J), restrict g φ J (insert i J) v = g i ^ n • w := by
  obtain ⟨⟨m, ⟨_, n, rfl⟩⟩, hm⟩ :=
    IsLocalizedModule.surj (Submonoid.powers (∏ j ∈ insert i J, g j)) (φ (insert i J)) w
  dsimp only at hm
  obtain ⟨v, hv⟩ := ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (φ J)
    (⟨_, n, rfl⟩ : Submonoid.powers (∏ j ∈ J, g j)))).2 (φ J m)
  simp only [Module.algebraMap_end_apply] at hv
  refine ⟨n, v, ((Module.End.isUnit_iff _).1 (isUnit_prod_of_subset g φ
    (Finset.subset_insert i J) (⟨_, n, rfl⟩ : Submonoid.powers (∏ j ∈ J, g j)))).1 ?_⟩
  simp only [Module.algebraMap_end_apply, smul_smul, ← mul_pow]
  rw [← map_smul, hv, restrict_apply g φ (Finset.subset_insert i J), ← hm, Submonoid.smul_def]
  simp only [Finset.prod_insert hi, mul_comm (g i)]

variable [Fintype ι]

/-- If `U` is invariant under adding and removing `i`, every cycle on `U` becomes a boundary
after multiplication by a power of `g i`. -/
theorem exists_pow_mem_boundaryIdeal {d : Module.End R M} (hd : d * d = 0) (hU : U.OrdConnected)
    {i : ι} (hins : ∀ J ∈ U, insert i J ∈ U) (hera : ∀ J ∈ U, J.erase i ∈ U)
    (hx : ∀ J ∉ U, x J = 0) (hcycle : ∀ J ∈ U, differential g φ d x J = 0) :
    ∃ n, g i ^ n ∈ boundaryIdeal g φ d U x := by
  classical
  choose k hk using fun (J : {J : Finset ι // i ∉ J}) =>
    exists_pow_smul_eq_restrict g φ J.2 (x (insert i J.1))
  let a : ℕ := Finset.univ.sup k
  have hlift : ∀ J, i ∉ J → ∃ v : N J, (J ∉ U → v = 0) ∧
      (sign i (insert i J) : R) • restrict g φ J (insert i J) v = g i ^ a • x (insert i J) := by
    intro J hJ
    by_cases hJU : J ∈ U
    · obtain ⟨v, hv⟩ := hk ⟨J, hJ⟩
      refine ⟨((sign i (insert i J) : R) * g i ^ (a - k ⟨J, hJ⟩)) • v,
        fun h => absurd hJU h, ?_⟩
      have hle : k ⟨J, hJ⟩ ≤ a := Finset.le_sup (Finset.mem_univ _)
      have hsq : (sign i (insert i J) : R) * sign i (insert i J) = 1 := by
        rw [sign, ← mul_pow]; simp
      rw [map_smul, hv, smul_smul, smul_smul, ← mul_assoc, hsq, one_mul, ← pow_add,
        Nat.sub_add_cancel hle]
    · refine ⟨0, fun _ => rfl, ?_⟩
      rw [map_zero, smul_zero, hx (insert i J) fun h => hJU ?_, smul_zero]
      simpa [Finset.erase_insert hJ] using hera _ h
  choose v hvU hv using hlift
  let y : ∀ J, N J := fun J => if h : i ∈ J then 0 else v J h
  have hy : ∀ J ∉ U, y J = 0 := fun J hJ => by
    by_cases h : i ∈ J
    · exact dif_pos h
    · rw [show y J = v J h from dif_neg h, hvU J h hJ]
  set z := g i ^ a • x - proj (R := R) U (differential g φ d y) with hzdef
  have hzU : ∀ J ∉ U, z J = 0 := fun J hJ => by
    simp only [hzdef, Pi.sub_apply, Pi.smul_apply]
    rw [proj_apply_of_notMem hJ, hx J hJ, smul_zero, sub_zero]
  have hzcycle : ∀ J ∈ U, differential g φ d z J = 0 := fun J hJ => by
    simp only [hzdef, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply]
    rw [hcycle J hJ, smul_zero, differential_proj_differential g φ hd hU hy hJ, sub_zero]
  have hy0 : ∀ J, i ∈ J → y J = 0 := fun J h => dif_pos h
  have hzi : ∀ J, i ∈ J → z J = 0 := by
    intro J hiJ
    by_cases hJ : J ∈ U
    swap
    · exact hzU J hJ
    obtain ⟨I, hI, rfl⟩ : ∃ I, i ∉ I ∧ insert i I = J :=
      ⟨J.erase i, by simp, Finset.insert_erase hiJ⟩
    simp only [hzdef, Pi.sub_apply, Pi.smul_apply]
    rw [proj_apply_of_mem hJ, differential_apply, hy0 _ hiJ, map_zero, smul_zero, zero_add,
      Finset.sum_eq_single i (fun j _ hj => by
        rw [hy0 _ (by simp [Ne.symm hj]), map_zero, smul_zero]) (fun h => absurd hiJ h),
      Finset.erase_insert hI, show y I = v I hI from dif_neg hI, hv I hI, sub_self]
  have hkill : ∀ J, ∃ n, g i ^ n • z J = 0 := by
    intro J
    by_cases hiJ : i ∈ J
    · exact ⟨0, by rw [hzi J hiJ, smul_zero]⟩
    by_cases hJ : J ∈ U
    swap
    · exact ⟨0, by rw [hzU J hJ, smul_zero]⟩
    refine exists_pow_smul_eq_zero g φ hiJ ?_
    have h := hzcycle _ (hins J hJ)
    rw [differential_apply, hzi _ (Finset.mem_insert_self i J), map_zero, smul_zero, zero_add,
      Finset.sum_eq_single i (fun j _ hj => by
        rw [hzi _ (by simp [Ne.symm hj]), map_zero, smul_zero])
        (fun h => absurd (Finset.mem_insert_self i J) h),
      Finset.erase_insert hiJ] at h
    have hu : (sign i (insert i J) : R) * sign i (insert i J) = 1 := by
      rw [sign, ← mul_pow]; simp
    simpa [smul_smul, hu] using congrArg ((sign i (insert i J) : R) • ·) h
  choose n hn using hkill
  let b : ℕ := Finset.univ.sup n
  refine ⟨b + a, (mem_boundaryIdeal_iff g φ hx).2 ⟨g i ^ b • y,
    fun J hJ => by simp [hy J hJ], fun J hJ => ?_⟩⟩
  have h0 : g i ^ b • z J = 0 := by
    have hle : n J ≤ b := Finset.le_sup (Finset.mem_univ J)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hn J, smul_zero]
  simp only [hzdef, Pi.sub_apply, Pi.smul_apply, proj_apply_of_mem hJ, smul_sub,
    sub_eq_zero] at h0
  rw [map_smul, Pi.smul_apply, ← h0, smul_smul, pow_add]

/-- A subquotient invariant under the indices `i ∈ I₀` on which the null-homotopic scalars and
the `g i` generate an ideal whose radical contains `a` has its cycles carried to boundaries by a
power of `a`. -/
theorem exists_pow_mem_boundaryIdeal_of_mem_radical {d : Module.End R M} (hd : d * d = 0)
    (hU : U.OrdConnected) {S : Set R} (hS : ∀ a ∈ S, ∃ h, d * h + h * d = a • 1) (I₀ : Finset ι)
    (hins : ∀ i ∈ I₀, ∀ J ∈ U, insert i J ∈ U) (hera : ∀ i ∈ I₀, ∀ J ∈ U, J.erase i ∈ U)
    {a : R} (ha : a ∈ (Ideal.span (S ∪ g '' I₀)).radical) (hx : ∀ J ∉ U, x J = 0)
    (hcycle : ∀ J ∈ U, differential g φ d x J = 0) :
    ∃ n, a ^ n ∈ boundaryIdeal g φ d U x := by
  suffices h : Ideal.span (S ∪ g '' I₀) ≤ (boundaryIdeal g φ d U x).radical by
    have h' := Ideal.radical_mono h ha
    rwa [Ideal.radical_idem] at h'
  refine Ideal.span_le.2 ?_
  rintro b (hb | ⟨i, hi, rfl⟩)
  · obtain ⟨h, hh⟩ := hS b hb
    exact Ideal.le_radical (mem_boundaryIdeal_of_homotopy g φ hx hcycle hh)
  · exact exists_pow_mem_boundaryIdeal g φ hd hU (hins i hi) (hera i hi) hx hcycle

omit [Fintype ι] in
/-- A subquotient all of whose sets contain `j` is exact if a power of `g j` carries its cycles
to boundaries. -/
theorem exactOn_of_forall_mem {d : Module.End R M} {j : ι} (hj : ∀ J ∈ U, j ∈ J)
    (h : ∀ x : ∀ J, N J, (∀ J ∉ U, x J = 0) → (∀ J ∈ U, differential g φ d x J = 0) →
      ∃ n, g j ^ n ∈ boundaryIdeal g φ d U x) :
    ExactOn g φ d U := by
  intro x hx hcycle
  obtain ⟨n, hn⟩ := h x hx hcycle
  obtain ⟨y, hy, hyx⟩ := (mem_boundaryIdeal_iff g φ hx).1 hn
  have hbij : ∀ J ∈ U, Function.Bijective fun v : N J => g j ^ n • v := by
    intro J hJ
    have := (Module.End.isUnit_iff _).1 (isUnit_prod_of_subset g φ
      (Finset.singleton_subset_iff.2 (hj J hJ))
      (⟨_, n, rfl⟩ : Submonoid.powers (∏ l ∈ ({j} : Finset ι), g l)))
    simp only [Finset.prod_singleton] at this
    exact this
  have hw : ∀ J, ∃ w : N J, g j ^ n • w = y J ∧ (J ∉ U → w = 0) := fun J => by
    by_cases hJ : J ∈ U
    · obtain ⟨w, hw⟩ := (hbij J hJ).2 (y J)
      exact ⟨w, hw, fun h => absurd hJ h⟩
    · exact ⟨0, by rw [smul_zero, hy J hJ], fun _ => rfl⟩
  choose w hwy hw0 using hw
  refine ⟨w, hw0, fun J hJ => (hbij J hJ).1 ?_⟩
  show g j ^ n • differential g φ d w J = g j ^ n • x J
  rw [← hyx J hJ, ← Pi.smul_apply, ← map_smul, show g j ^ n • w = y from funext hwy]

/-- **The augmented Čech complex is exact** if the null-homotopic scalars and the family generate
the unit ideal. -/
theorem exactOn_univ {d : Module.End R M} (hd : d * d = 0) {S : Set R}
    (hS : ∀ a ∈ S, ∃ h, d * h + h * d = a • 1) (hspan : Ideal.span (S ∪ Set.range g) = ⊤) :
    ExactOn g φ d (Set.univ : Set (Finset ι)) := by
  intro x hx hcycle
  obtain ⟨n, hn⟩ := exists_pow_mem_boundaryIdeal_of_mem_radical g φ hd Set.ordConnected_univ hS
    Finset.univ (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (a := 1) (Ideal.le_radical (by simp [hspan])) hx hcycle
  rw [one_pow] at hn
  simpa using (mem_boundaryIdeal_iff g φ hx).1 hn

/-- The sets of indices of `I₁` that meet the complement of `I₀` form an exact subquotient if
every `g j`, `j ∈ I₁ \ I₀`, is in the radical of the ideal of the null-homotopic scalars and the
`g i`, `i ∈ I₀`. -/
theorem exactOn_not_subset {d : Module.End R M} (hd : d * d = 0) {S : Set R}
    (hS : ∀ a ∈ S, ∃ h, d * h + h * d = a • 1) {I₀ B : Finset ι}
    (hrad : ∀ j ∈ B, g j ∈ (Ideal.span (S ∪ g '' I₀)).radical) :
    ExactOn g φ d {J | J ⊆ I₀ ∪ B ∧ ¬J ⊆ I₀} := by
  induction B using Finset.induction_on with
  | empty =>
    convert exactOn_empty g φ d
    ext J
    simp
  | @insert j B hjB ih =>
    have ih' := ih fun l hl => hrad l (Finset.mem_insert_of_mem hl)
    by_cases hj : j ∈ I₀
    · simpa [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left B hj)] using ih'
    let W : Set (Finset ι) := {J | J ⊆ I₀ ∪ insert j B ∧ j ∈ J}
    have heq : {J : Finset ι | J ⊆ I₀ ∪ insert j B ∧ ¬J ⊆ I₀} =
        {J | J ⊆ I₀ ∪ B ∧ ¬J ⊆ I₀} ∪ W := by
      ext J
      simp only [W, Set.mem_ofPred_eq, Set.mem_union, Finset.union_insert]
      constructor
      · intro h
        by_cases hjJ : j ∈ J
        · exact Or.inr ⟨h.1, hjJ⟩
        · exact Or.inl ⟨(Finset.subset_insert_iff_of_notMem hjJ).1 h.1, h.2⟩
      · rintro (h | h)
        · exact ⟨h.1.trans (Finset.subset_insert _ _), h.2⟩
        · exact ⟨h.1, fun hsub => hj (hsub h.2)⟩
    rw [heq]
    refine ExactOn.union g φ hd (heq ▸ ⟨fun A hA C hC K hK => ⟨hK.2.trans hC.1,
      fun h => hA.2 (hK.1.trans h)⟩⟩)
      (fun I hI J hJ hIJ => ?_) ih' (exactOn_of_forall_mem g φ (fun J hJ => hJ.2)
        fun x hx hc => exists_pow_mem_boundaryIdeal_of_mem_radical g φ hd
          (⟨fun _ hA _ hC _ hK => ⟨hK.2.trans hC.1, hK.1 hA.2⟩⟩ : W.OrdConnected) hS I₀
          (fun i hi J hJ => ⟨Finset.insert_subset (Finset.mem_union_left _ hi) hJ.1,
            Finset.mem_insert_of_mem hJ.2⟩)
          (fun i hi J hJ => ⟨(J.erase_subset i).trans hJ.1,
            Finset.mem_erase.2 ⟨fun h => hj (h ▸ hi), hJ.2⟩⟩)
          (hrad j (Finset.mem_insert_self j B)) hx hc)
    rcases Finset.mem_union.1 (hJ.1 (hIJ hI.2)) with h | h
    exacts [hj h, hjB h]

/-- The nonempty subsets of a set of indices: the Čech complex of a cover. -/
def cover (I : Finset ι) : Set (Finset ι) :=
  {J | J.Nonempty ∧ J ⊆ I}

omit [Fintype ι] [LinearOrder ι] in
/-- The index sets of a cover are convex. -/
theorem ordConnected_cover (I : Finset ι) : (cover I).OrdConnected :=
  ⟨fun _ hA _ hC _ hK => ⟨hA.1.mono hK.1, hK.2.trans hC.2⟩⟩

variable {d : Module.End R M} {S : Set R} {I₀ I₁ : Finset ι}

/-- A cycle on a subcover extends to a cycle on the cover. -/
theorem exists_lift_of_subcover (hd : d * d = 0) (hS : ∀ a ∈ S, ∃ h, d * h + h * d = a • 1)
    (hsub : I₀ ⊆ I₁) (hrad : ∀ j ∈ I₁, g j ∈ (Ideal.span (S ∪ g '' I₀)).radical)
    (hx : ∀ J ∉ cover I₀, x J = 0) (hcycle : ∀ J ∈ cover I₀, differential g φ d x J = 0) :
    ∃ z : ∀ J, N J, (∀ J ∉ cover I₁, z J = 0) ∧ (∀ J ∈ cover I₁, differential g φ d z J = 0) ∧
      ∀ J ∈ cover I₀, z J = x J := by
  have hW := exactOn_not_subset g φ hd hS (I₀ := I₀) (B := I₁) hrad
  rw [Finset.union_eq_right.2 hsub] at hW
  let W : Set (Finset ι) := {J | J ⊆ I₁ ∧ ¬J ⊆ I₀}
  have hWne : ∀ J, ¬J ⊆ I₀ → J.Nonempty := fun J h =>
    (Finset.not_subset.1 h).imp fun _ hh => hh.1
  have hxU : ∀ J ∉ cover I₁, x J = 0 := fun J hJ =>
    hx J fun h => hJ ⟨h.1, h.2.trans hsub⟩
  set u := proj (R := R) (cover I₁) (differential g φ d x) with hu
  have hu0 : ∀ J ∉ W, u J = 0 := fun J hJ => by
    by_cases hJ₁ : J ∈ cover I₁
    · have hJ₀ : J ⊆ I₀ := by_contra fun h => hJ ⟨hJ₁.2, h⟩
      rw [hu, proj_apply_of_mem hJ₁, hcycle J ⟨hJ₁.1, hJ₀⟩]
    · rw [hu, proj_apply_of_notMem hJ₁]
  obtain ⟨y, hy, hyu⟩ := hW u hu0 fun J hJ =>
    differential_proj_differential g φ hd (ordConnected_cover I₁) hxU ⟨hWne J hJ.2, hJ.1⟩
  refine ⟨x - y, fun J hJ => ?_, fun J hJ => ?_, fun J hJ => ?_⟩
  · rw [Pi.sub_apply, hxU J hJ, hy J fun h => hJ ⟨hWne J h.2, h.1⟩, sub_zero]
  · rw [map_sub, Pi.sub_apply]
    by_cases hJ₀ : J ⊆ I₀
    · rw [hcycle J ⟨hJ.1, hJ₀⟩, differential_congr g φ d (x := y) (y := 0) fun I hI =>
        hy I fun h => h.2 (hI.trans hJ₀)]
      simp
    · rw [hyu J ⟨hJ.2, hJ₀⟩, hu, proj_apply_of_mem hJ, sub_self]
  · rw [Pi.sub_apply, hy J fun h => h.2 hJ.2, sub_zero]

/-- A cycle on a cover which is a boundary on a subcover is a boundary. -/
theorem isBoundary_of_subcover (hd : d * d = 0) (hS : ∀ a ∈ S, ∃ h, d * h + h * d = a • 1)
    (hsub : I₀ ⊆ I₁) (hrad : ∀ j ∈ I₁, g j ∈ (Ideal.span (S ∪ g '' I₀)).radical)
    (hx : ∀ J ∉ cover I₁, x J = 0) (hcycle : ∀ J ∈ cover I₁, differential g φ d x J = 0)
    {y : ∀ J, N J} (hy : ∀ J ∉ cover I₀, y J = 0)
    (hyx : ∀ J ∈ cover I₀, differential g φ d y J = x J) :
    ∃ z : ∀ J, N J, (∀ J ∉ cover I₁, z J = 0) ∧
      ∀ J ∈ cover I₁, differential g φ d z J = x J := by
  have hW := exactOn_not_subset g φ hd hS (I₀ := I₀) (B := I₁) hrad
  rw [Finset.union_eq_right.2 hsub] at hW
  let W : Set (Finset ι) := {J | J ⊆ I₁ ∧ ¬J ⊆ I₀}
  have hWne : ∀ J, ¬J ⊆ I₀ → J.Nonempty := fun J h =>
    (Finset.not_subset.1 h).imp fun _ hh => hh.1
  have hyU : ∀ J ∉ cover I₁, y J = 0 := fun J hJ => hy J fun h => hJ ⟨h.1, h.2.trans hsub⟩
  set u := x - proj (R := R) (cover I₁) (differential g φ d y) with hu
  have hu0 : ∀ J ∉ W, u J = 0 := fun J hJ => by
    simp only [hu, Pi.sub_apply]
    by_cases hJ₁ : J ∈ cover I₁
    · have hJ₀ : J ⊆ I₀ := by_contra fun h => hJ ⟨hJ₁.2, h⟩
      rw [proj_apply_of_mem hJ₁, hyx J ⟨hJ₁.1, hJ₀⟩, sub_self]
    · rw [proj_apply_of_notMem hJ₁, hx J hJ₁, sub_zero]
  obtain ⟨w, hw, hwu⟩ := hW u hu0 fun J hJ => by
    have hJ₁ : J ∈ cover I₁ := ⟨hWne J hJ.2, hJ.1⟩
    simp only [hu, map_sub, Pi.sub_apply]
    rw [hcycle J hJ₁, differential_proj_differential g φ hd (ordConnected_cover I₁) hyU hJ₁,
      sub_zero]
  refine ⟨y + w, fun J hJ => ?_, fun J hJ => ?_⟩
  · rw [Pi.add_apply, hyU J hJ, hw J fun h => hJ ⟨hWne J h.2, h.1⟩, add_zero]
  · rw [map_add, Pi.add_apply]
    by_cases hJ₀ : J ⊆ I₀
    · rw [hyx J ⟨hJ.1, hJ₀⟩, differential_congr g φ d (x := w) (y := 0) fun I hI =>
        hw I fun h => h.2 (hI.trans hJ₀)]
      simp
    · rw [hwu J ⟨hJ.2, hJ₀⟩]
      simp [hu, proj_apply_of_mem hJ]

end LocalizedCech

end
