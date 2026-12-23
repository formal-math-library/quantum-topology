/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CechProduct

/-!
# Sections of the Čech complex over the charts

A module of Čech cochains is determined by its localizations at the single members of the family,
and localizations that agree at the products of two members come from an element of the module.
So the Čech complex of a periodic complex has the same sections over the stable locus as over the
space of all triples.

## Main results

* `OblomkovRozansky.PeriodicComplex.eq_zero_of_toLocal_eq_zero`: a cochain that vanishes on every
  chart is zero.
* `OblomkovRozansky.PeriodicComplex.exists_forall_toLocal_eq`: sections over the charts that agree
  on the intersections glue.
-/

noncomputable section

open Finset

namespace LocalizedCech

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {ι : Type*} [LinearOrder ι]
  (g : ι → R) {N : Finset ι → Type*} [∀ J, AddCommGroup (N J)] [∀ J, Module R (N J)]
  (φ : ∀ J, M →ₗ[R] N J) [∀ J, IsLocalizedModule (Submonoid.powers (∏ j ∈ J, g j)) (φ J)]
  {Y : Type*} [AddCommGroup Y] [Module R Y]
  {N' : Finset ι → Type*} [∀ J, AddCommGroup (N' J)] [∀ J, Module R (N' J)]
  (φ' : ∀ J, Y →ₗ[R] N' J) [∀ J, IsLocalizedModule (Submonoid.powers (∏ j ∈ J, g j)) (φ' J)]
  {e : ∀ J, Y →ₗ[R] N J}

/-- The restriction from a set of indices to itself is the identity. -/
theorem restrict_self (J : Finset ι) (x : N J) : restrict g φ J J x = x :=
  LinearMap.congr_fun (IsLocalizedModule.ext (Submonoid.powers (∏ j ∈ J, g j)) (φ J)
    (j := restrict g φ J J) (k := LinearMap.id) (isUnit_prod_of_subset g φ subset_rfl)
    (LinearMap.ext fun m => restrict_apply g φ subset_rfl m)) x

include g φ in
/-- A module of cochains is determined by its localizations at the members of the family. -/
theorem eq_zero_of_forall_singleton (he : e ∅ = 0) (hinj : ∀ y, (∀ J, e J y = 0) → y = 0) {y : Y}
    (hy : ∀ i, φ' {i} y = 0) : y = 0 := by
  refine hinj y fun J => ?_
  obtain rfl | ⟨i, hi⟩ := J.eq_empty_or_nonempty
  · rw [he, LinearMap.zero_apply]
  · have h := component_apply g φ φ' e (J := J) (singleton_subset_iff.2 hi) y
    rwa [hy i, map_zero, restrict_self, eq_comm] at h

include φ in
/-- Localizations of a module of cochains at the members of the family that agree at the products
of two come from an element of the module. -/
theorem exists_forall_singleton_eq [Finite ι] (he : e ∅ = 0)
    (hinj : ∀ y, (∀ J, e J y = 0) → y = 0)
    (hsurj : ∀ z : ∀ J, N J, z ∅ = 0 → ∃ y, ∀ J, e J y = z J) {x : ∀ i, N' {i}}
    (hx : ∀ i j, restrict g φ' {i} {i, j} (x i) = restrict g φ' {j} {i, j} (x j)) :
    ∃ y, ∀ i, φ' {i} y = x i := by
  classical
  have hc : ∀ {i j J K}, i ∈ K → j ∈ K →
      component g φ φ' e {i} J K (x i) = component g φ φ' e {j} J K (x j) := by
    intro i j J K hi hj
    have h : ({i, j} : Finset ι) ⊆ K := insert_subset hi (singleton_subset_iff.2 hj)
    rw [← component_restrict g φ φ' e (by simp) h, hx, component_restrict g φ φ' e (by simp) h]
  obtain ⟨y, hy⟩ := hsurj (fun J => if h : J.Nonempty then
    component g φ φ' e {h.choose} J J (x h.choose) else 0) (dif_neg Finset.not_nonempty_empty)
  have hy' : ∀ {i J}, i ∈ J → e J y = component g φ φ' e {i} J J (x i) := fun {i J} hi => by
    rw [hy, dif_pos ⟨i, hi⟩]
    exact hc (Exists.choose_spec (p := (· ∈ J)) _) hi
  refine ⟨y, fun i => ?_⟩
  obtain ⟨⟨c, s⟩, hs⟩ :=
    IsLocalizedModule.surj (Submonoid.powers (∏ j ∈ {i}, g j)) (φ' {i}) (x i)
  have hs : (s : R) • x i = φ' {i} c := hs
  have hk : ∀ J, ∃ n, g i ^ n • e J ((s : R) • y - c) = 0 := fun J => by
    by_cases hi : i ∈ J
    · refine ⟨0, ?_⟩
      rw [map_sub, map_smul, hy' hi, ← map_smul, hs,
        component_apply g φ φ' e (singleton_subset_iff.2 hi), restrict_self, sub_self, smul_zero]
    obtain rfl | ⟨j, hj⟩ := J.eq_empty_or_nonempty
    · exact ⟨0, by rw [he, LinearMap.zero_apply, smul_zero]⟩
    · refine exists_pow_smul_eq_zero g φ hi ?_
      rw [map_sub, map_smul, map_sub, map_smul, hy' hj,
        restrict_component g φ φ' e (singleton_subset_iff.2 hj) subset_rfl (subset_insert i J),
        hc (mem_insert_of_mem hj) (mem_insert_self i J), ← map_smul, hs,
        component_apply g φ φ' e (singleton_subset_iff.2 (mem_insert_self i J)), sub_self]
  choose n hn using hk
  have := Fintype.ofFinite ι
  have h0 : g i ^ univ.sup n • ((s : R) • y - c) = 0 := hinj _ fun J => by
    rw [map_smul, ← Nat.sub_add_cancel (le_sup (f := n) (mem_univ J)), pow_add, mul_smul, hn J,
      smul_zero]
  refine IsLocalizedModule.smul_injective (φ' {i})
    (s * ⟨g i ^ univ.sup n, univ.sup n, congrArg (· ^ _) (prod_singleton g i)⟩) ?_
  show ((s : R) * _) • φ' {i} y = ((s : R) * _) • x i
  rw [mul_comm, mul_smul, mul_smul, hs, ← map_smul, ← map_smul, ← map_smul]
  exact congrArg _ (sub_eq_zero.1 (by rw [← smul_sub, h0]))

end LocalizedCech

namespace OblomkovRozansky.PeriodicComplex

open FreeTriple

variable {n : ℕ} {P : PeriodicComplex n}

/-- A cochain of the Čech complex that vanishes on every chart is zero. -/
theorem eq_zero_of_toLocal_eq_zero {m : P.cechResolution.carrier}
    (hm : ∀ w : ChartIndex n, P.cechResolution.toLocal {w} m = 0) : m = 0 :=
  LocalizedCech.eq_zero_of_forall_singleton (fun w : ChartIndex n => chartFunction w) P.toLocal
    P.cechResolution.toLocal (e := P.cechComponent) (LinearMap.ext fun y => y.2)
    (fun _ h => Subtype.ext (funext h)) hm

/-- Sections of the Čech complex over the charts that agree on the intersections glue. -/
theorem exists_forall_toLocal_eq {x : ∀ w : ChartIndex n, P.cechResolution.Local {w}}
    (hx : ∀ v w, P.cechResolution.restriction {v} {v, w} (x v) =
      P.cechResolution.restriction {w} {v, w} (x w)) :
    ∃ m : P.cechResolution.carrier, ∀ w, P.cechResolution.toLocal {w} m = x w := by
  have h : ∀ v w K L, K = L → P.cechResolution.restriction {v} K (x v) =
      P.cechResolution.restriction {w} K (x w) → P.cechResolution.restriction {v} L (x v) =
        P.cechResolution.restriction {w} L (x w) := by
    rintro v w K _ rfl h
    exact h
  exact LocalizedCech.exists_forall_singleton_eq (fun w : ChartIndex n => chartFunction w) P.toLocal
    P.cechResolution.toLocal (e := P.cechComponent) (LinearMap.ext fun y => y.2)
    (fun _ h => Subtype.ext (funext h)) (fun z hz => ⟨⟨z, hz⟩, fun _ => rfl⟩)
    fun v w => h v w _ _ (by congr!) (hx v w)

end OblomkovRozansky.PeriodicComplex
