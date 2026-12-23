/-
The highest class of a complex of free abelian groups and of its reduction modulo two.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.FreeHomology
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.GradedTops
import Mathlib.RingTheory.Nakayama

/-!
# Highest classes modulo two

When the homology of a complex of free abelian groups has no torsion, all classes modulo two are
reductions.  So the complex has a graded top when it has one modulo two, in the same degree.

## Main results

* `RefinedNotions.SignedNaturality.exists_isGradedTop_of_mod_two`: the statement.
-/

open Module Finsupp

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- A cycle that bounds no multiple, and of which the others are fractions. -/
theorem exists_isFreeTop_of_smul {R C : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup C] [Module R C] {d : C →ₗ[R] C} {T : Submodule R C}
    (h : IsTorsionFree R (C ⧸ LinearMap.range d)) {t : C} (ht : t ∈ T) (ht0 : d t = 0)
    (hfree : t ∉ LinearMap.range d) {r : R} (hr : r ≠ 0)
    (hgen : ∀ s ∈ T, d s = 0 → r • s ∈ LinearMap.range d ⊔ Submodule.span R {t}) :
    ∃ t', IsFreeTop d T t' := by
  rw [isTorsionFree_quotient_iff] at h
  have h0 : ∀ q : R, q • t ∈ LinearMap.range d → q = 0 := fun q hq => by
    by_contra hne
    exact hfree (h q hne t hq)
  -- the factors with which `t` is `r` times a cycle
  let I : Ideal R := (LinearMap.range d ⊔ (T ⊓ LinearMap.ker d).map (r • LinearMap.id)).comap
    (LinearMap.toSpanSingleton R C t)
  have hI : ∀ q, q ∈ I ↔ ∃ s ∈ T, d s = 0 ∧ q • t - r • s ∈ LinearMap.range d := fun q => by
    refine Submodule.mem_sup.trans ⟨?_, fun ⟨s, hs, hs0, hb⟩ =>
      ⟨_, hb, r • s, ⟨s, ⟨hs, hs0⟩, rfl⟩, sub_add_cancel _ _⟩⟩
    rintro ⟨y, hy, _, ⟨s, ⟨hs, hs0⟩, rfl⟩, e⟩
    exact ⟨s, hs, hs0, eq_sub_of_add_eq e ▸ hy⟩
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal I
  obtain ⟨t', ht', ht0', hb⟩ := (hI g).1 (hg ▸ Submodule.mem_span_singleton_self g)
  refine ⟨t', ht', ht0', fun q hq => ?_, fun s hs hs0 => ?_⟩
  · have hg0 : g ≠ 0 := by
      rintro rfl
      have : r ∈ I := (hI r).2 ⟨t, ht, ht0, by rw [sub_self]; exact zero_mem _⟩
      exact hr (by simpa [hg] using this)
    have := add_mem (Submodule.smul_mem _ q hb) (Submodule.smul_mem _ r hq)
    rw [smul_sub, smul_comm r q t', sub_add_cancel, smul_smul] at this
    exact (mul_eq_zero.1 (h0 _ this)).resolve_right hg0
  · obtain ⟨y, hy, _, hc, e⟩ := Submodule.mem_sup.1 (hgen s hs hs0)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hc
    have hcI : c ∈ I := (hI c).2 ⟨s, hs, hs0, by rw [← e, sub_add_cancel_right]; exact neg_mem hy⟩
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 (hg ▸ hcI)
    refine ⟨q, h r hr _ ?_⟩
    have := add_mem hy (Submodule.smul_mem _ q hb)
    convert this using 1
    rw [smul_sub, ← e]
    module

section Reduction

variable {A : Type*}

variable (A) in
/-- The reduction modulo two. -/
def reduction : (A →₀ ℤ) →+ (A →₀ ZMod 2) :=
  mapRange.addMonoidHom (Int.castAddHom (ZMod 2))

theorem reduction_apply (s : A →₀ ℤ) (x : A) : reduction A s x = s x :=
  rfl

theorem reduction_surjective : Function.Surjective (reduction A) :=
  mapRange_surjective _ Int.cast_zero (ZMod.intCast_surjective)

/-- Chains that vanish modulo two. -/
theorem exists_eq_two_smul {s : A →₀ ℤ} (h : reduction A s = 0) : ∃ s', s = (2 : ℤ) • s' := by
  refine ⟨s.mapRange (· / 2) (Int.zero_ediv 2), Finsupp.ext fun x => ?_⟩
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (s x) 2).1 (DFunLike.congr_fun h x)
  exact (Int.mul_ediv_cancel' this).symm

/-- The reduction of a linear map. -/
theorem reduction_matrixMap [Finite A] (c : A → A → ℤ) (s : A →₀ ℤ) :
    reduction A (matrixMap c s) = matrixMap (fun x y => (c x y : ZMod 2)) (reduction A s) := by
  have := Fintype.ofFinite A
  refine Finsupp.ext fun y => ?_
  rw [reduction_apply, matrixMap_apply, matrixMap_apply, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Int.cast_sum]
  exact Finset.sum_congr rfl fun x _ => Int.cast_mul _ _

variable [Finite A] {c : A → A → ℤ} {M : A → ℤ} (hM : ShiftsDegree M M (-1) (matrixMap c))
  (hsq : ∀ s, matrixMap c (matrixMap c s) = 0)

include hM hsq in
open Classical in
/-- Cycles that bound modulo two are twice a cycle, up to boundaries. -/
theorem exists_sub_two_smul_mem_range {k : ℤ} {s : A →₀ ℤ} (hs : s ∈ chainsOfDegree ℤ M k)
    (hs0 : matrixMap c s = 0)
    (h : reduction A s ∈ LinearMap.range (matrixMap fun x y => (c x y : ZMod 2))) :
    ∃ s' ∈ chainsOfDegree ℤ M k, matrixMap c s' = 0 ∧
      s - (2 : ℤ) • s' ∈ LinearMap.range (matrixMap c) := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w, rfl⟩ := reduction_surjective w
  obtain ⟨v, hv⟩ := exists_eq_two_smul (s := s - matrixMap c w) (by
    rw [map_sub, reduction_matrixMap, hw, sub_self])
  have hv0 : matrixMap c v = 0 := (smul_eq_zero_iff_right (two_ne_zero (α := ℤ))).1 (by
    rw [← map_smul, ← hv, map_sub, hs0, hsq, sub_self])
  refine ⟨v.filter (M · = k), filter_mem_chainsOfDegree k v, by rw [hM.filter, hv0, filter_zero],
    w.filter (M · = k + 1), ?_⟩
  rw [hM.filter, add_neg_cancel_right, ← filter_smul, ← hv, filter_sub, filter_eq_self_of_mem hs,
    sub_sub_cancel]

/-- Chains that are twice one of them modulo a submodule have a common multiple in it. -/
theorem exists_smul_mem_of_two_smul {Z B : Submodule ℤ (A →₀ ℤ)}
    (h : ∀ s ∈ Z, ∃ s' ∈ Z, s - (2 : ℤ) • s' ∈ B) : ∃ r : ℤ, r ≠ 0 ∧ ∀ s ∈ Z, r • s ∈ B := by
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {(2 : ℤ)}) (Z.map B.mkQ) (IsNoetherian.noetherian _) (by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨s', hs', hb⟩ := h s hs
      have : B.mkQ s = (2 : ℤ) • B.mkQ s' := (Submodule.Quotient.eq B).2 hb
      exact this ▸ Submodule.smul_mem_smul (Ideal.mem_span_singleton_self 2) ⟨s', hs', rfl⟩)
  refine ⟨r, ?_, fun s hs => ?_⟩
  · rintro rfl
    have := Ideal.mem_span_singleton.1 hr
    omega
  · rw [← Submodule.Quotient.mk_eq_zero]
    exact hr' _ ⟨s, hs, rfl⟩

include hM hsq in
open Classical in
/-- **A complex of free abelian groups whose homology has no torsion** has a graded top when it has
one modulo two. -/
theorem exists_isGradedTop_of_mod_two
    (h : IsTorsionFree ℤ ((A →₀ ℤ) ⧸ LinearMap.range (matrixMap c))) {e : ℤ} {t : A →₀ ZMod 2}
    (ht : IsGradedTop (matrixMap fun x y => (c x y : ZMod 2)) M e t) :
    ∃ t', IsGradedTop (matrixMap c) M e t' := by
  have h' := isTorsionFree_quotient_iff.1 h
  have hρ : ∀ s, matrixMap c s = 0 → reduction A s ∈ LinearMap.ker (matrixMap fun x y =>
      (c x y : ZMod 2)) := fun s hs => by
    rw [LinearMap.mem_ker, ← reduction_matrixMap, hs, map_zero]
  have hdeg : ∀ {k} {s : A →₀ ℤ}, s ∈ chainsOfDegree ℤ M k →
      reduction A s ∈ chainsOfDegree (ZMod 2) M k := fun {k s} hs =>
    (mem_supported' _ _).2 fun x hx => by
      rw [reduction_apply, (mem_supported' _ _).1 hs x hx, Int.cast_zero]
  -- the class modulo two is the reduction of a class
  obtain ⟨t', ht', ht0', rfl⟩ : ∃ t' ∈ chainsOfDegree ℤ M e, matrixMap c t' = 0 ∧
      reduction A t' = t := by
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ chainsOfDegree ℤ M e, reduction A s = t := by
      obtain ⟨s, rfl⟩ := reduction_surjective t
      refine ⟨s.filter (M · = e), filter_mem_chainsOfDegree e s, Finsupp.ext fun x => ?_⟩
      by_cases hx : M x = e
      · rw [reduction_apply, filter_apply_pos (M · = e) _ hx, reduction_apply]
      · rw [reduction_apply, filter_apply_neg (M · = e) _ hx, Int.cast_zero,
          (mem_supported' _ _).1 ht.isFreeTop.mem x hx]
    obtain ⟨w, hw⟩ := exists_eq_two_smul (s := matrixMap c s) (by
      rw [reduction_matrixMap, ht.isFreeTop.map_eq_zero])
    obtain ⟨u, rfl⟩ := h' 2 two_ne_zero w ⟨s, hw⟩
    refine ⟨s - (2 : ℤ) • u.filter (M · = e), sub_mem hs (Submodule.smul_mem _ _
      (filter_mem_chainsOfDegree e u)), ?_, ?_⟩
    · rw [map_sub, map_smul, hM.filter, ← filter_smul, ← hw, ← hM.filter, filter_eq_self_of_mem hs,
        sub_self]
    · rw [map_sub, two_smul, map_add, ZModModule.add_self, sub_zero]
  have hfree : t' ∉ LinearMap.range (matrixMap c) := by
    rintro ⟨w, rfl⟩
    exact one_ne_zero (ht.isFreeTop.eq_zero_of_smul_mem_range (1 : ZMod 2) (by
      rw [one_smul, reduction_matrixMap]
      exact ⟨_, rfl⟩))
  obtain ⟨r, hr, hrZ⟩ := exists_smul_mem_of_two_smul
    (Z := chainsOfDegree ℤ M e ⊓ LinearMap.ker (matrixMap c))
    (B := LinearMap.range (matrixMap c) ⊔ Submodule.span ℤ {t'}) fun s ⟨hs, hs0⟩ => by
      obtain ⟨q, hq⟩ := ht.isFreeTop.exists_sub_smul_mem_range _ (hdeg hs) (hρ s hs0)
      obtain ⟨q, rfl⟩ := ZMod.intCast_surjective q
      obtain ⟨s', hs', hs0', hb⟩ := exists_sub_two_smul_mem_range hM hsq (s := s - q • t')
        (sub_mem hs (Submodule.smul_mem _ _ ht')) (by rw [map_sub, map_smul, hs0, ht0']; simp) (by
          rwa [map_sub, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod 2)])
      refine ⟨s', ⟨hs', hs0'⟩, ?_⟩
      rw [← sub_add_cancel s (q • t'), add_sub_right_comm]
      exact Submodule.add_mem_sup hb (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  obtain ⟨t'', h''⟩ := exists_isFreeTop_of_smul h ht' ht0' hfree hr fun s hs hs0 => hrZ s ⟨hs, hs0⟩
  refine ⟨t'', h'', fun {k} hk s hs hs0 => ?_⟩
  obtain ⟨r, hr, hrZ⟩ := exists_smul_mem_of_two_smul
    (Z := chainsOfDegree ℤ M k ⊓ LinearMap.ker (matrixMap c))
    (B := LinearMap.range (matrixMap c)) fun s ⟨hs, hs0⟩ => by
      obtain ⟨s', hs', hs0', hb⟩ := exists_sub_two_smul_mem_range hM hsq hs hs0
        (ht.mem_range hk (hdeg hs) (hρ s hs0))
      exact ⟨s', ⟨hs', hs0'⟩, hb⟩
  exact h' r hr s (hrZ s ⟨hs, hs0⟩)

end Reduction

end RefinedNotions.SignedNaturality
