/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.LocalizedCech

/-!
# The product of the Čech complex with itself

Let `Y` be a module of Čech cochains of a differential module `M`, with its total differential.  A
cochain of `Y` has components in two sets of indices.  Cutting a set of indices at each of its
members, into the part up to it and the part from it on, gives a map from the Čech complex of `Y`
to that of `M` which anticommutes with the differentials.  On the cochains that come from `Y`
itself it is, up to sign, the identity.

## Main definitions

* `LocalizedCech.component`: the component at `J` of a section over `I` of the cochains.
* `LocalizedCech.cutProduct`: the map from the Čech complex of the cochains to the cochains.

## Main results

* `LocalizedCech.cutProduct_differential`: it anticommutes with the differentials.
-/

noncomputable section

open Finset

namespace LocalizedCech

/-- A cut of a finite set at one of its members counts that member twice. -/
theorem card_cut {ι : Type*} [LinearOrder ι] {K : Finset ι} {k : ι} (hk : k ∈ K) :
    (K.filter (· ≤ k)).card + (K.filter (k ≤ ·)).card = K.card + 1 := by
  have h1 : K.filter (· ≤ k) ∪ K.filter (k ≤ ·) = K := by
    ext x
    simp only [mem_union, mem_filter]
    exact ⟨fun h => h.elim (·.1) (·.1), fun h => (le_total x k).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
  have h2 : K.filter (· ≤ k) ∩ K.filter (k ≤ ·) = {k} := by
    ext x
    simp only [mem_inter, mem_filter, mem_singleton]
    exact ⟨fun h => le_antisymm h.1.2 h.2.2,
      fun h => by rw [h]; exact ⟨⟨hk, le_rfl⟩, ⟨hk, le_rfl⟩⟩⟩
  have := card_union_add_card_inter (K.filter (· ≤ k)) (K.filter (k ≤ ·))
  rw [h1, h2, card_singleton] at this
  exact this.symm

section Cuts

variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] {V : Type*} [AddCommGroup V]
  [Module R V]

/-- The differences along the initial segments of a finite set add up. -/
theorem sum_sub_initial (G : Finset ι → V) (K : Finset ι) :
    ∑ k ∈ K, (G (K.filter (· ≤ k)) - G (K.filter (· < k))) = G K - G ∅ := by
  induction K using Finset.induction_on_max with
  | empty => simp
  | insert a K ha ih =>
    have haK : a ∉ K := fun h => lt_irrefl a (ha a h)
    rw [Finset.sum_insert haK]
    have h1 : (insert a K).filter (· ≤ a) = insert a K :=
      Finset.filter_true_of_mem fun x hx =>
        (Finset.mem_insert.1 hx).elim (·.le) fun h => (ha x h).le
    have h2 : (insert a K).filter (· < a) = K := by
      rw [Finset.filter_insert, if_neg (lt_irrefl a)]
      exact Finset.filter_true_of_mem ha
    have h3 : ∀ k ∈ K, G ((insert a K).filter (· ≤ k)) - G ((insert a K).filter (· < k)) =
        G (K.filter (· ≤ k)) - G (K.filter (· < k)) := fun k hk => by
      rw [Finset.filter_insert, if_neg (not_le.2 (ha k hk)), Finset.filter_insert,
        if_neg (ha k hk).not_gt]
    rw [h1, h2, Finset.sum_congr rfl h3, ih]
    abel

theorem sign_of_lt {i k : ι} {K : Finset ι} (h : i < k) :
    (sign i (K.filter (· ≤ k)) : R) = sign i K := by
  rw [sign, sign, Finset.filter_filter]
  congr 2
  exact Finset.filter_congr fun x _ => ⟨fun h' => h'.2, fun h' => ⟨(h'.trans h).le, h'⟩⟩

theorem sign_of_gt {i k : ι} {K : Finset ι} (hk : k ∈ K) (h : k < i) :
    (sign i K : R) * (-1) ^ (K.filter (· ≤ k)).card = -sign i (K.filter (k ≤ ·)) := by
  have e : (K.filter (· < i)).card + 1 =
      (K.filter (· ≤ k)).card + ((K.filter (k ≤ ·)).filter (· < i)).card := by
    have h1 : K.filter (· < i) = K.filter (· ≤ k) ∪ (K.filter (k ≤ ·)).filter (· < i) := by
      ext x
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hx, hi⟩
        rcases le_total x k with h' | h'
        exacts [Or.inl ⟨hx, h'⟩, Or.inr ⟨⟨hx, h'⟩, hi⟩]
      · rintro (⟨hx, h'⟩ | ⟨⟨hx, -⟩, h'⟩)
        exacts [⟨hx, h'.trans_lt h⟩, ⟨hx, h'⟩]
    have h2 : K.filter (· ≤ k) ∩ (K.filter (k ≤ ·)).filter (· < i) = {k} := by
      ext x
      simp only [mem_filter, mem_inter, mem_singleton]
      constructor
      · rintro ⟨⟨-, h1⟩, ⟨-, h2⟩, -⟩
        exact le_antisymm h1 h2
      · rintro rfl
        exact ⟨⟨hk, le_rfl⟩, ⟨hk, le_rfl⟩, h⟩
    have := Finset.card_union_add_card_inter (K.filter (· ≤ k)) ((K.filter (k ≤ ·)).filter (· < i))
    rwa [← h1, h2, Finset.card_singleton] at this
  rw [sign, sign, ← pow_add]
  have : (-1 : R) ^ ((K.filter (· < i)).card + (K.filter (· ≤ k)).card) * (-1) =
      (-1) ^ ((K.filter (k ≤ ·)).filter (· < i)).card := by
    rw [← pow_succ, add_right_comm, e, add_right_comm, pow_add, ← two_mul, pow_mul]
    simp
  rw [← this]
  ring

/-- The sum over the cuts of a finite set at one of its members, with signs, anticommutes with the
removal of members, up to the two trivial cuts. -/
theorem sum_cut (T : Finset ι → Finset ι → V) (K : Finset ι) :
    ∑ k ∈ K, (∑ j ∈ K.filter (k ≤ ·), (sign j (K.filter (k ≤ ·)) : R) •
          T (K.filter (· ≤ k)) ((K.filter (k ≤ ·)).erase j) +
        (-1 : R) ^ (K.filter (· ≤ k)).card •
          ∑ i ∈ K.filter (· ≤ k), (sign i (K.filter (· ≤ k)) : R) •
          T ((K.filter (· ≤ k)).erase i) (K.filter (k ≤ ·))) =
      T K ∅ - T ∅ K - ∑ i ∈ K, (sign i K : R) • ∑ k ∈ K.erase i,
        (-1 : R) ^ ((K.erase i).filter (· ≤ k)).card •
          T ((K.erase i).filter (· ≤ k)) ((K.erase i).filter (k ≤ ·)) := by
  have hswap : ∑ i ∈ K, (sign i K : R) • ∑ k ∈ K.erase i,
        (-1 : R) ^ ((K.erase i).filter (· ≤ k)).card •
          T ((K.erase i).filter (· ≤ k)) ((K.erase i).filter (k ≤ ·)) =
      ∑ k ∈ K, ∑ i ∈ K.erase k, (sign i K : R) • (-1 : R) ^ ((K.erase i).filter (· ≤ k)).card •
          T ((K.erase i).filter (· ≤ k)) ((K.erase i).filter (k ≤ ·)) := by
    simp only [Finset.smul_sum]
    exact Finset.sum_comm' fun i k => by
      simp only [mem_erase]
      exact ⟨fun h => ⟨⟨h.2.1.symm, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2, h.1.1.symm, h.2⟩⟩
  have hG := sum_sub_initial (fun S => T S (K \ S)) K
  simp only [sdiff_self, sdiff_empty, Finset.bot_eq_empty] at hG
  rw [hswap, ← hG, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hhi : K.filter (k ≤ ·) = insert k (K.filter (k < ·)) := by
    ext x
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hx, h⟩
      exact h.eq_or_lt.imp (·.symm) fun h => ⟨hx, h⟩
    · rintro (rfl | ⟨hx, h⟩)
      exacts [⟨hk, le_rfl⟩, ⟨hx, h.le⟩]
  have hlo : K.filter (· ≤ k) = insert k (K.filter (· < k)) := by
    ext x
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hx, h⟩
      exact h.eq_or_lt.imp id fun h => ⟨hx, h⟩
    · rintro (rfl | ⟨hx, h⟩)
      exacts [⟨hk, le_rfl⟩, ⟨hx, h.le⟩]
  have hkhi : k ∉ K.filter (k < ·) := by simp
  have hklo : k ∉ K.filter (· < k) := by simp
  have hers : K.erase k = K.filter (· < k) ∪ K.filter (k < ·) := by
    ext x
    simp only [mem_erase, mem_filter, mem_union]
    constructor
    · rintro ⟨h, hx⟩
      exact (lt_or_gt_of_ne h).imp (⟨hx, ·⟩) (⟨hx, ·⟩)
    · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
      exacts [⟨h.ne, hx⟩, ⟨h.ne', hx⟩]
  have hdis : Disjoint (K.filter (· < k)) (K.filter (k < ·)) :=
    Finset.disjoint_filter.2 fun x _ h => h.not_gt
  have s1 : ∑ j ∈ K.filter (k ≤ ·), (sign j (K.filter (k ≤ ·)) : R) •
        T (K.filter (· ≤ k)) ((K.filter (k ≤ ·)).erase j) =
      T (K.filter (· ≤ k)) (K.filter (k < ·)) +
        ∑ j ∈ K.filter (k < ·), (sign j (K.filter (k ≤ ·)) : R) •
          T (K.filter (· ≤ k)) ((K.filter (k ≤ ·)).erase j) := by
    conv_lhs => rw [Finset.sum_congr hhi fun _ _ => rfl]
    rw [Finset.sum_insert hkhi]
    congr 1
    have : (sign k (K.filter (k ≤ ·)) : R) = 1 := by
      rw [sign, Finset.filter_filter, Finset.filter_false_of_mem, Finset.card_empty, pow_zero]
      exact fun x _ h => h.1.not_gt h.2
    rw [this, one_smul, show (K.filter (k ≤ ·)).erase k = K.filter (k < ·) by
      rw [hhi, Finset.erase_insert hkhi]]
  have s2 : (-1 : R) ^ (K.filter (· ≤ k)).card • ∑ i ∈ K.filter (· ≤ k),
        (sign i (K.filter (· ≤ k)) : R) • T ((K.filter (· ≤ k)).erase i) (K.filter (k ≤ ·)) =
      -T (K.filter (· < k)) (K.filter (k ≤ ·)) +
        ∑ i ∈ K.filter (· < k), (-1 : R) ^ (K.filter (· ≤ k)).card •
          (sign i (K.filter (· ≤ k)) : R) • T ((K.filter (· ≤ k)).erase i) (K.filter (k ≤ ·)) := by
    rw [Finset.smul_sum]
    conv_lhs => rw [Finset.sum_congr hlo fun _ _ => rfl]
    rw [Finset.sum_insert hklo]
    congr 1
    have : (sign k (K.filter (· ≤ k)) : R) = (-1) ^ (K.filter (· < k)).card := by
      rw [sign, Finset.filter_filter]
      congr 2
      exact Finset.filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
    rw [this, smul_smul, show (K.filter (· ≤ k)).erase k = K.filter (· < k) by
      rw [hlo, Finset.erase_insert hklo], hlo, Finset.card_insert_of_notMem hklo, pow_succ,
      mul_right_comm, ← mul_pow]
    simp
  rw [s1, s2, hers, Finset.sum_union hdis,
    show K \ K.filter (· ≤ k) = K.filter (k < ·) by ext x; simp; tauto,
    show K \ K.filter (· < k) = K.filter (k ≤ ·) by ext x; simp; tauto]
  have t1 : ∑ j ∈ K.filter (k < ·), (sign j (K.filter (k ≤ ·)) : R) •
          T (K.filter (· ≤ k)) ((K.filter (k ≤ ·)).erase j) =
      -∑ i ∈ K.filter (k < ·), (sign i K : R) • (-1 : R) ^ ((K.erase i).filter (· ≤ k)).card •
          T ((K.erase i).filter (· ≤ k)) ((K.erase i).filter (k ≤ ·)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hki := (mem_filter.1 hi).2
    have e1 : (K.erase i).filter (· ≤ k) = K.filter (· ≤ k) := by
      rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
      simp [hki]
    rw [e1, Finset.filter_erase, smul_smul, sign_of_gt hk hki, neg_smul, neg_neg]
  have t2 : ∑ i ∈ K.filter (· < k), (-1 : R) ^ (K.filter (· ≤ k)).card •
          (sign i (K.filter (· ≤ k)) : R) • T ((K.filter (· ≤ k)).erase i) (K.filter (k ≤ ·)) =
      -∑ i ∈ K.filter (· < k), (sign i K : R) • (-1 : R) ^ ((K.erase i).filter (· ≤ k)).card •
          T ((K.erase i).filter (· ≤ k)) ((K.erase i).filter (k ≤ ·)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hiK, hik⟩ := mem_filter.1 hi
    have e1 : (K.erase i).filter (k ≤ ·) = K.filter (k ≤ ·) := by
      rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
      simp [hik]
    have hi' : i ∈ K.filter (· ≤ k) := mem_filter.2 ⟨hiK, hik.le⟩
    rw [e1, Finset.filter_erase, sign_of_lt hik, ← Finset.card_erase_add_one hi', pow_succ,
      smul_smul, smul_smul, ← neg_smul]
    congr 1
    ring
  rw [t1, t2]
  abel

end Cuts

section Product

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {ι : Type*} [LinearOrder ι]
  (g : ι → R) {N : Finset ι → Type*} [∀ J, AddCommGroup (N J)] [∀ J, Module R (N J)]
  (φ : ∀ J, M →ₗ[R] N J) [∀ J, IsLocalizedModule (Submonoid.powers (∏ j ∈ J, g j)) (φ J)]
  {Y : Type*} [AddCommGroup Y] [Module R Y]
  {N' : Finset ι → Type*} [∀ J, AddCommGroup (N' J)] [∀ J, Module R (N' J)]
  (φ' : ∀ J, Y →ₗ[R] N' J) [∀ J, IsLocalizedModule (Submonoid.powers (∏ j ∈ J, g j)) (φ' J)]
  (e : ∀ J, Y →ₗ[R] N J)

/-- The component at `J` of a section over `I` of a module of cochains, restricted to `K`. -/
def component (I J K : Finset ι) : N' I →ₗ[R] N K :=
  if h : I ⊆ K then
    IsLocalizedModule.lift (Submonoid.powers (∏ j ∈ I, g j)) (φ' I) (restrict g φ J K ∘ₗ e J)
      (isUnit_prod_of_subset g φ h)
  else 0

variable {I J K : Finset ι}

@[simp]
theorem component_apply (h : I ⊆ K) (y : Y) :
    component g φ φ' e I J K (φ' I y) = restrict g φ J K (e J y) := by
  rw [component, dif_pos h]
  exact IsLocalizedModule.lift_apply _ _ _ _ _

theorem component_restrict {I' : Finset ι} (h : I ⊆ I') (h' : I' ⊆ K) (x : N' I) :
    component g φ φ' e I' J K (restrict g φ' I I' x) = component g φ φ' e I J K x := by
  refine LinearMap.congr_fun (IsLocalizedModule.ext (Submonoid.powers (∏ j ∈ I, g j)) (φ' I)
    (j := component g φ φ' e I' J K ∘ₗ restrict g φ' I I')
    (isUnit_prod_of_subset g φ (h.trans h')) ?_) x
  ext m
  simp [h, h', h.trans h']

theorem restrict_component {K' : Finset ι} (hI : I ⊆ K) (hJ : J ⊆ K) (hK : K ⊆ K') (x : N' I) :
    restrict g φ K K' (component g φ φ' e I J K x) = component g φ φ' e I J K' x := by
  refine LinearMap.congr_fun (IsLocalizedModule.ext (Submonoid.powers (∏ j ∈ I, g j)) (φ' I)
    (j := restrict g φ K K' ∘ₗ component g φ φ' e I J K)
    (isUnit_prod_of_subset g φ (hI.trans hK)) ?_) x
  ext m
  simp [hI, hI.trans hK, restrict_restrict g φ hJ hK]

/-- A differential of the module of cochains, in components. -/
def IsCochainDifferential (d : Module.End R M) (dY : Module.End R Y) : Prop :=
  ∀ J : Finset ι, J.Nonempty → ∀ y, e J (dY y) = ((-1 : R) ^ J.card) • localEnd g φ J d (e J y) +
    ∑ i ∈ J, (sign i J : R) • restrict g φ (J.erase i) J (e (J.erase i) y)

variable {e} {d : Module.End R M} {dY : Module.End R Y}

theorem component_localEnd (hd : IsCochainDifferential g φ e d dY) (hI : I ⊆ K) (hJ : J ⊆ K)
    (hne : J.Nonempty) (x : N' I) :
    component g φ φ' e I J K (localEnd g φ' I dY x) =
      ((-1 : R) ^ J.card) • localEnd g φ K d (component g φ φ' e I J K x) +
        ∑ i ∈ J, (sign i J : R) • component g φ φ' e I (J.erase i) K x := by
  have := LinearMap.congr_fun (IsLocalizedModule.ext (Submonoid.powers (∏ j ∈ I, g j)) (φ' I)
    (j := component g φ φ' e I J K ∘ₗ localEnd g φ' I dY)
    (k := ((-1 : R) ^ J.card) • (localEnd g φ K d ∘ₗ component g φ φ' e I J K) +
        ∑ i ∈ J, (sign i J : R) • component g φ φ' e I (J.erase i) K)
    (isUnit_prod_of_subset g φ hI) ?_) x
  · simpa using this
  ext m
  simp only [LinearMap.comp_apply, localEnd_apply, component_apply _ _ _ _ hI, hd J hne,
    LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, map_sum, LinearMap.sum_apply,
    localEnd_restrict g φ hJ]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [restrict_restrict g φ (J.erase_subset i) hJ]

/-- Where the cochains have no component, the sections have none. -/
theorem component_eq_zero (he : e J = 0) (x : N' I) : component g φ φ' e I J K x = 0 := by
  by_cases h : I ⊆ K
  · refine LinearMap.congr_fun (IsLocalizedModule.ext (Submonoid.powers (∏ j ∈ I, g j)) (φ' I)
      (j := component g φ φ' e I J K) (k := 0) (isUnit_prod_of_subset g φ h) ?_) x
    ext m
    simp [h, he]
  · rw [component, dif_neg h, LinearMap.zero_apply]

variable (e) in
/-- The sum over the cuts of the set of indices at its members. -/
def cutProduct : (∀ I, N' I) →ₗ[R] ∀ K, N K :=
  LinearMap.pi fun K => ∑ k ∈ K, (-1 : R) ^ (K.filter (· ≤ k)).card •
    (component g φ φ' e (K.filter (· ≤ k)) (K.filter (k ≤ ·)) K ∘ₗ
      LinearMap.proj (K.filter (· ≤ k)))

theorem cutProduct_apply (y : ∀ I, N' I) (K : Finset ι) :
    cutProduct g φ φ' e y K = ∑ k ∈ K, (-1 : R) ^ (K.filter (· ≤ k)).card •
      component g φ φ' e (K.filter (· ≤ k)) (K.filter (k ≤ ·)) K (y (K.filter (· ≤ k))) := by
  simp [cutProduct]

/-- **The product anticommutes with the differentials.** -/
theorem cutProduct_differential (hd : IsCochainDifferential g φ e d dY) (he : e ∅ = 0)
    {y : ∀ I, N' I} (hy : y ∅ = 0) :
    cutProduct g φ φ' e (differential g φ' dY y) = -differential g φ d (cutProduct g φ φ' e y) := by
  funext K
  have hlo : ∀ k, K.filter (· ≤ k) ⊆ K := fun k => K.filter_subset _
  have hhi : ∀ k, K.filter (k ≤ ·) ⊆ K := fun k => K.filter_subset _
  let T : Finset ι → Finset ι → N K := fun A B => component g φ φ' e A B K (y A)
  have h1 : cutProduct g φ φ' e (differential g φ' dY y) K =
      ∑ k ∈ K, (-1 : R) ^ (K.filter (k ≤ ·)).card • localEnd g φ K d
          (T (K.filter (· ≤ k)) (K.filter (k ≤ ·))) +
        ∑ k ∈ K, (∑ j ∈ K.filter (k ≤ ·), (sign j (K.filter (k ≤ ·)) : R) •
          T (K.filter (· ≤ k)) ((K.filter (k ≤ ·)).erase j) +
        (-1 : R) ^ (K.filter (· ≤ k)).card •
          ∑ i ∈ K.filter (· ≤ k), (sign i (K.filter (· ≤ k)) : R) •
          T ((K.filter (· ≤ k)).erase i) (K.filter (k ≤ ·))) := by
    rw [cutProduct_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hs : (-1 : R) ^ (K.filter (· ≤ k)).card * (-1 : R) ^ (K.filter (· ≤ k)).card = 1 := by
      rw [← mul_pow]; simp
    rw [differential_apply, map_add, map_smul, smul_add, smul_smul, hs, one_smul,
      component_localEnd g φ φ' hd (hlo k) (hhi k) ⟨k, mem_filter.2 ⟨hk, le_rfl⟩⟩, add_assoc,
      map_sum]
    congr 2
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, component_restrict g φ φ' e (Finset.erase_subset _ _) (hlo k)]
  have h2 : differential g φ d (cutProduct g φ φ' e y) K =
      -∑ k ∈ K, (-1 : R) ^ (K.filter (k ≤ ·)).card • localEnd g φ K d
          (T (K.filter (· ≤ k)) (K.filter (k ≤ ·))) +
        ∑ i ∈ K, (sign i K : R) • ∑ k ∈ K.erase i,
        (-1 : R) ^ ((K.erase i).filter (· ≤ k)).card •
          T ((K.erase i).filter (· ≤ k)) ((K.erase i).filter (k ≤ ·)) := by
    rw [differential_apply]
    congr 1
    · rw [cutProduct_apply, map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [map_smul, smul_smul, ← neg_smul]
      congr 1
      have : (-1 : R) ^ K.card = -(-1) ^ (K.card + 1) := by rw [pow_succ]; ring
      rw [this, ← card_cut hk, neg_mul, pow_add, mul_right_comm, ← mul_pow]
      simp
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [cutProduct_apply, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, restrict_component g φ φ' e ((K.erase i).filter_subset _)
        ((K.erase i).filter_subset _) (K.erase_subset i)]
  have h3 : T K ∅ = 0 := by
    exact component_eq_zero g φ φ' he (y K)
  have h4 : T ∅ K = 0 := by
    show component g φ φ' e ∅ K K (y ∅) = 0
    rw [hy, map_zero]
  rw [Pi.neg_apply, h1, h2, sum_cut T K, h3, h4]
  abel

end Product

end LocalizedCech
