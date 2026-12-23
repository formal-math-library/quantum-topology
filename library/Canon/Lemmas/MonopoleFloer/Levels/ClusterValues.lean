/-
The values of homotopy equivalences that respect clusters of generators.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ClusterEquiv
import Canon.Lemmas.MonopoleFloer.Levels.FunctionalSum

/-!
# Values of equivalences of clusters

We consider homotopy equivalences by maps that respect the clusters of generators. The second
complex has a single generator with a given label. The value of the equivalence on a cycle in the
cluster with this label is seen by each functional which vanishes on boundaries. The differential
between clusters is the sum of such values.

## Main results

* `MonopoleFloer.IsClusterEquiv.apply_mul_functional`
* `MonopoleFloer.IsClusterMap.apply_differential_eq_sum`
* `MonopoleFloer.IsFunctionalSum.isUnit_apply`
* `MonopoleFloer.IsFunctionalSum.apply_differential_eq`
* `MonopoleFloer.IsClusterMap.apply_differential_apply_eq`
* `MonopoleFloer.IsClusterEquiv.isUnit_apply_single`
-/

open Finsupp

noncomputable section

namespace MonopoleFloer

variable {R Λ G G' G'' : Type*} [CommRing R] {A : Λ → ℝ} {a : ℝ} {lab : G → Λ} {deg : G → ℤ}
  {lab' : G' → Λ} {deg' : G' → ℤ} {lab'' : G'' → Λ} {deg'' : G'' → ℤ} {δ : Module.End R (G →₀ R)}
  {δ' : Module.End R (G' →₀ R)} {δ'' : Module.End R (G'' →₀ R)}

/-- A functional that vanishes on generators of small action does so on their images. -/
private theorem functional_apply_eq_zero {t : (G →₀ R) →ₗ[R] R} {c : ℝ}
    (ht : ∀ g, A (lab g) < c → t (single g 1) = 0) {F : (G' →₀ R) →ₗ[R] (G →₀ R)}
    (hF : IsFilteredMap A a lab' lab F) (hc : c ≤ a) {x : G' →₀ R}
    (hx : ∀ g, x g ≠ 0 → A (lab' g) < c) : t (F x) = 0 :=
  eqOn_supported (f := t ∘ₗ F) (g := 0) (s := {g | A (lab' g) < c}) (fun g hg =>
    eqOn_supported (f := t) (g := 0) (s := {g | A (lab g) < c}) ht fun g' h =>
      (hF g (hg.le.trans hc) g' (mem_support_iff.1 h)).trans_lt hg) fun g h =>
        hx g (mem_support_iff.1 h)

/-- **The value of an equivalence on a cycle** in a cluster: it is seen by a functional which
vanishes on boundaries. -/
theorem IsClusterEquiv.apply_mul_functional (hδ : IsClusterMap A a lab deg lab deg (-1) δ) {F F'}
    (hF : IsClusterEquiv A a lab deg lab' deg' δ δ' F F') {s : G'} (hs : A (lab' s) ≤ a)
    (hs1 : ∀ g, lab' g = lab' s → g = s) {z : G →₀ R} (hz : ∀ g, z g ≠ 0 → lab g = lab' s)
    (hzδ : ∀ g, lab g = lab' s → δ z g = 0) {t : (G →₀ R) →ₗ[R] R}
    (ht : ∀ g, A (lab g) < A (lab' s) → t (single g 1) = 0)
    (htδ : ∀ g, lab g = lab' s → t (δ (single g 1)) = 0) : F z s * t (F' (single s 1)) = t z := by
  obtain ⟨H, hH, h1⟩ := hF.exists_homotopy
  have h2 : F' (F z) - z = δ (H z) + H (δ z) := eqOn_supported (f := F' ∘ₗ F - LinearMap.id)
    (g := δ ∘ₗ H + H ∘ₗ δ) (s := {g | A (lab g) ≤ a}) (fun g hg => h1 g hg) fun g h =>
      (congrArg A (hz g (mem_support_iff.1 h))).trans_le hs
  have h3 : t (H (δ z)) = 0 := by
    refine functional_apply_eq_zero ht hH.isFilteredMap hs fun g hg => by_contra fun h3 => hg ?_
    by_cases h4 : lab g = lab' s
    · exact hzδ g h4
    · refine apply_eq_zero_of_forall fun g₁ h5 => by_contra fun h6 => h3 ?_
      have h7 := hz g₁ h5
      exact h7 ▸ ((hδ g₁ (h7 ▸ hs) g h6).resolve_left fun h8 => h4 (h8.1.trans h7)).1
  have h4 : t (δ (H z)) = 0 := by
    refine eqOn_supported (f := t ∘ₗ δ) (g := 0) (s := {g | t (δ (single g 1)) = 0})
      (fun g hg => hg) fun g hg => by_contra fun h4 => mem_support_iff.1 hg ?_
    refine apply_eq_zero_of_forall fun g₁ h5 => by_contra fun h6 => h4 ?_
    have h7 := hz g₁ h5
    obtain ⟨h8, -⟩ | ⟨h8, -⟩ := hH g₁ (h7 ▸ hs) g h6
    · exact htδ g (h8.trans h7)
    · refine functional_apply_eq_zero ht hδ.isFilteredMap hs fun g₂ h9 => ?_
      obtain rfl : g₂ = g := by_contra fun h10 => h9 (single_eq_of_ne h10)
      exact h7 ▸ h8
  have h5 : t (F' (F z - F z s • single s 1)) = 0 := by
    refine functional_apply_eq_zero ht hF.isClusterMap_inverse.isFilteredMap hs fun g hg => ?_
    obtain rfl | h5 := eq_or_ne g s
    · simp at hg
    · rw [sub_apply, smul_apply, single_eq_of_ne h5, smul_zero, sub_zero] at hg
      refine by_contra fun h6 => hg (apply_eq_zero_of_forall fun g₁ h7 => by_contra fun h8 => ?_)
      have h9 := hz g₁ h7
      obtain ⟨h10, -⟩ | ⟨h10, -⟩ := hF.isClusterMap g₁ (h9 ▸ hs) g h8
      · exact h5 (hs1 g (h10.trans h9))
      · exact h6 (h9 ▸ h10)
  have h6 := congrArg t h2
  rw [map_sub, map_add, h3, h4, add_zero] at h6
  rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul] at h5
  exact (sub_eq_zero.1 h5).symm.trans (sub_eq_zero.1 h6)

/-- **The differential between clusters** as a sum over cycles. -/
theorem IsClusterMap.apply_differential_eq_sum {Q : Type*} [Fintype Q]
    (hδ : IsClusterMap A a lab deg lab deg (-1) δ) {F : (G →₀ R) →ₗ[R] (G' →₀ R)}
    (hF : IsClusterMap A a lab deg lab' deg' 0 F) {s : G} (hs : A (lab s) ≤ a) (hs0 : deg s = 0)
    (hs1 : ∀ g, lab g = lab s → g = s) {s' : G'} (hs' : deg' s' = 0) {z : Q → G →₀ R}
    (hz : ∀ q g, z q g ≠ 0 → lab g = lab' s')
    (h : ∀ g, lab g = lab' s' → δ (single s 1) g = ∑ q, z q g) :
    F (δ (single s 1)) s' = ∑ q, F (z q) s' := by
  rw [← sub_eq_zero, ← finsetSum_apply, ← map_sum, ← sub_apply, ← map_sub]
  refine apply_eq_zero_of_forall fun g hg => by_contra fun h1 => hg ?_
  rw [sub_apply, finsetSum_apply]
  by_cases h2 : lab g = lab' s'
  · exact sub_eq_zero.2 (h g h2)
  rw [Finset.sum_eq_zero fun q _ => not_imp_comm.1 (hz q g) h2, sub_zero]
  by_contra h3
  obtain ⟨h4, h5⟩ | ⟨h4, h5⟩ := hδ s hs g h3
  · rw [hs1 g h4] at h5
    omega
  · obtain ⟨h6, -⟩ | ⟨-, h6⟩ := hF g (h4.le.trans hs) s' h1
    · exact h2 h6.symm
    · omega

namespace IsFunctionalSum

variable {l : Λ} {t : G} {Q : Type*} [Fintype Q] {ε : Q → Rˣ} {ζ : Q → (G →₀ R) →ₗ[R] R}
  (h : IsFunctionalSum A lab deg δ l t ε ζ) (hδ : IsClusterMap A a lab deg lab deg (-1) δ) {F F'}
  (hF : IsClusterEquiv A a lab' deg' lab deg δ' δ F F') {s : G'} (hs : lab' s = l) (hl : A l ≤ a)
include h hδ hF hs hl

/-- The functionals have units as values on the images of single generators. -/
theorem isUnit_apply (hs1 : ∀ g, lab' g = l → g = s) (q : Q) :
    IsUnit (ζ q (F (single s 1))) := by
  subst hs
  obtain ⟨z, hz, hzδ, hu⟩ := h.exists_cycle q
  exact isUnit_of_mul_isUnit_right (IsClusterEquiv.apply_mul_functional hδ
    ⟨hF.2, hF.1, hF.4, hF.3, hF.6, hF.5⟩ hl hs1 hz hzδ (fun g hg => h.apply_eq_zero hg q)
    (fun g hg => h.apply_differential hg q) ▸ hu)

/-- **The differential between two single generators** is a sum of units. -/
theorem apply_differential_eq (hs0 : deg' s = 0) (ht0 : deg t = 0)
    (ht1 : ∀ g, lab g = lab t → g = t) :
    δ (F (single s 1)) t = ∑ q, ε q * ζ q (F (single s 1)) := by
  have h1 := eqOn_supported (f := lapply t ∘ₗ δ) (g := ∑ q, (ε q : R) • ζ q) (x := F (single s 1))
    (s := {g | F (single s 1) g ≠ 0}) (fun g hg => ?_) fun g hg => mem_support_iff.1 hg
  · simpa using h1
  · subst hs
    obtain ⟨h2, h3⟩ | ⟨h2, h3⟩ := hF.isClusterMap s hl g hg
    · simpa using h.apply_eq h2 (by omega)
    · have h4 : δ (single g 1) t = 0 := by
        by_contra h4
        obtain ⟨h5, -⟩ | ⟨-, h5⟩ := hδ g (h2.le.trans hl) t h4
        · rw [ht1 g h5.symm] at h3
          omega
        · omega
      simp [h4, h.apply_eq_zero h2]

end IsFunctionalSum

/-- The coefficient of a map, if only one generator contributes. -/
private theorem apply_eq_mul {F : (G →₀ R) →ₗ[R] (G' →₀ R)} {x : G →₀ R} {t : G} {t' : G'}
    (h : ∀ g, x g ≠ 0 → F (single g 1) t' ≠ 0 → g = t) : F x t' = x t * F (single t 1) t' := by
  rw [← sub_eq_zero, ← smul_eq_mul, ← smul_apply, ← map_smul, ← sub_apply, ← map_sub]
  refine apply_eq_zero_of_forall fun g hg => by_contra fun h1 => hg ?_
  obtain rfl | h2 := eq_or_ne g t
  · simp
  · rw [sub_apply, smul_apply, single_eq_of_ne h2, smul_zero, sub_zero]
    exact by_contra fun h3 => h2 (h g h3 h1)

/-- **The differential between two single generators** does not change, up to a factor, if a map
leads to another complex. -/
theorem IsClusterMap.apply_differential_apply_eq
    (hδ'' : IsClusterMap A a lab'' deg'' lab'' deg'' (-1) δ'') {F : (G'' →₀ R) →ₗ[R] (G →₀ R)}
    (hF : IsClusterMap A a lab'' deg'' lab deg 0 F)
    (hFδ : ∀ g, A (lab'' g) ≤ a → F (δ'' (single g 1)) = δ (F (single g 1)))
    {H : (G →₀ R) →ₗ[R] (G' →₀ R)} (hH : IsClusterMap A a lab deg lab' deg' 0 H)
    (hHδ : ∀ g, A (lab g) ≤ a → H (δ (single g 1)) = δ' (H (single g 1))) {s : G''}
    (hs : A (lab'' s) ≤ a) (hs0 : deg'' s = 0) (hs1 : ∀ g, lab'' g = lab'' s → g = s) {t : G}
    (ht1 : ∀ g, lab g = lab t → g = t) {t' : G'} (ht' : lab' t' = lab t) (ht0 : deg' t' = 0) :
    δ' (H (F (single s 1))) t' = δ (F (single s 1)) t * H (single t 1) t' := by
  have h1 : H (δ (F (single s 1))) = δ' (H (F (single s 1))) :=
    hF.isFilteredMap.congr (X := H ∘ₗ δ) (Y := δ' ∘ₗ H) hHδ hs
  rw [← h1]
  refine apply_eq_mul fun g hg hgt => ?_
  rw [← hFδ s hs] at hg
  obtain ⟨g₁, h2, h3⟩ : ∃ g₁, δ'' (single s 1) g₁ ≠ 0 ∧ F (single g₁ 1) g ≠ 0 := by
    by_contra! h2
    exact hg (apply_eq_zero_of_forall h2)
  obtain ⟨h4, h5⟩ | ⟨h4, h5⟩ := hδ'' s hs g₁ h2
  · rw [hs1 g₁ h4] at h5
    omega
  have h6 : A (lab g) ≤ a := (hF.isFilteredMap g₁ (h4.le.trans hs) g h3).trans (h4.le.trans hs)
  have h7 : 0 ≤ deg g := by
    obtain ⟨-, h7⟩ | ⟨-, h7⟩ := hF g₁ (h4.le.trans hs) g h3 <;> omega
  obtain ⟨h8, -⟩ | ⟨-, h8⟩ := hH g h6 t' hgt
  · exact ht1 g (h8.symm.trans ht')
  · omega

/-- **The coefficient of an equivalence** between single generators is a unit. -/
theorem IsClusterEquiv.isUnit_apply_single {F F'}
    (hF : IsClusterEquiv A a lab deg lab' deg' δ δ' F F')
    (hδ : IsClusterMap A a lab deg lab deg (-1) δ) {s : G} (hs : A (lab s) ≤ a)
    (hs1 : ∀ g, lab g = lab s → g = s) {s' : G'} (hs1' : ∀ g, lab' g = lab s → g = s') :
    IsUnit (F (single s 1) s') := by
  obtain ⟨K, hK, h1⟩ := hF.exists_homotopy
  -- the compositions of two maps of clusters
  have h2 : F' (F (single s 1)) s = F (single s 1) s' * F' (single s' 1) s := by
    refine apply_eq_mul fun g hg hgs => ?_
    obtain ⟨h2, -⟩ | ⟨h2, -⟩ := hF.isClusterMap s hs g hg
    · exact hs1' g h2
    · exact absurd (hF.isClusterMap_inverse.isFilteredMap g (h2.le.trans hs) s hgs) h2.not_ge
  have h3 {e e' : ℤ} (he : e ≠ 0) {P Q : Module.End R (G →₀ R)}
      (hP : IsClusterMap A a lab deg lab deg e P) (hQ : IsClusterMap A a lab deg lab deg e' Q) :
      Q (P (single s 1)) s = 0 := by
    refine apply_eq_zero_of_forall fun g hg => by_contra fun hgs => ?_
    obtain ⟨h2, h3⟩ | ⟨h2, -⟩ := hP s hs g hg
    · rw [hs1 g h2] at h3
      omega
    · exact absurd (hQ.isFilteredMap g (h2.le.trans hs) s hgs) h2.not_ge
  have h4 := DFunLike.congr_fun (h1 s hs) s
  rw [sub_apply, add_apply, h2, h3 one_ne_zero hK hδ, h3 (by norm_num) hδ hK, single_eq_same,
    add_zero, sub_eq_zero] at h4
  exact .of_mul_eq_one _ h4

end MonopoleFloer
