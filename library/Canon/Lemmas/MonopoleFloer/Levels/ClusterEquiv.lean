/-
Homotopy equivalences that respect clusters of generators.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ClusterContraction

/-!
# Equivalences of clusters

Homotopy equivalences of complexes by maps that respect the clusters of generators can be composed.
If the second complex has a single generator with a given label, then the cluster with this label in
the first one is contracted by the two given maps, and these maps show the differential between
clusters.

## Main definition

* `MonopoleFloer.IsClusterEquiv A a lab deg lab' deg' δ δ' F F'`: the maps `F` and `F'` are inverse
  to each other up to homotopies that respect the clusters.

## Main results

* `MonopoleFloer.IsClusterEquiv.trans`: compositions.
* `MonopoleFloer.IsClusterEquiv.exists_isClusterContraction`: **clusters are contractible** by given
  maps.
* `MonopoleFloer.innerPart_differential_innerPart_apply`: **the differential between clusters**.
* `MonopoleFloer.IsClusterEquiv.degree_eq`: degrees of single generators of equivalent clusters.
-/

open Finsupp

noncomputable section

namespace MonopoleFloer

variable {R Λ G G' G'' : Type*} [CommRing R] {A : Λ → ℝ} {a : ℝ} {lab : G → Λ} {deg : G → ℤ}
  {lab' : G' → Λ} {deg' : G' → ℤ} {lab'' : G'' → Λ} {deg'' : G'' → ℤ} {δ : Module.End R (G →₀ R)}
  {δ' : Module.End R (G' →₀ R)} {δ'' : Module.End R (G'' →₀ R)}

/-- Sums of maps of clusters. -/
theorem IsClusterMap.add {e : ℤ} {F F' : (G →₀ R) →ₗ[R] (G' →₀ R)}
    (hF : IsClusterMap A a lab deg lab' deg' e F) (hF' : IsClusterMap A a lab deg lab' deg' e F') :
    IsClusterMap A a lab deg lab' deg' e (F + F') := fun g hg g' h => by
  rcases eq_or_ne (F (single g 1) g') 0 with h0 | h0
  · exact hF' g hg g' fun h1 => h (by rw [LinearMap.add_apply, add_apply, h0, h1, add_zero])
  · exact hF g hg g' h0

/-- The map `F` is a homotopy equivalence with the inverse `F'` on the generators of action at most
`a`, by maps that respect the clusters. -/
structure IsClusterEquiv (A : Λ → ℝ) (a : ℝ) (lab : G → Λ) (deg : G → ℤ) (lab' : G' → Λ)
    (deg' : G' → ℤ) (δ : Module.End R (G →₀ R)) (δ' : Module.End R (G' →₀ R))
    (F : (G →₀ R) →ₗ[R] (G' →₀ R)) (F' : (G' →₀ R) →ₗ[R] (G →₀ R)) : Prop where
  isClusterMap : IsClusterMap A a lab deg lab' deg' 0 F
  isClusterMap_inverse : IsClusterMap A a lab' deg' lab deg 0 F'
  comp_differential : ∀ g, A (lab g) ≤ a → F (δ (single g 1)) = δ' (F (single g 1))
  inverse_comp_differential : ∀ g, A (lab' g) ≤ a → F' (δ' (single g 1)) = δ (F' (single g 1))
  exists_homotopy : ∃ H, IsClusterMap A a lab deg lab deg 1 H ∧ ∀ g, A (lab g) ≤ a →
    F' (F (single g 1)) - single g 1 = δ (H (single g 1)) + H (δ (single g 1))
  exists_homotopy_inverse : ∃ H, IsClusterMap A a lab' deg' lab' deg' 1 H ∧ ∀ g, A (lab' g) ≤ a →
    F (F' (single g 1)) - single g 1 = δ' (H (single g 1)) + H (δ' (single g 1))

namespace IsClusterEquiv

/-- The homotopy of a composition. -/
private theorem exists_homotopy_comp {F : (G →₀ R) →ₗ[R] (G' →₀ R)}
    {F' : (G' →₀ R) →ₗ[R] (G →₀ R)} {P : (G' →₀ R) →ₗ[R] (G'' →₀ R)}
    {P' : (G'' →₀ R) →ₗ[R] (G' →₀ R)} (hF : IsClusterEquiv A a lab deg lab' deg' δ δ' F F')
    (hP : ∃ H, IsClusterMap A a lab' deg' lab' deg' 1 H ∧ ∀ g, A (lab' g) ≤ a →
      P' (P (single g 1)) - single g 1 = δ' (H (single g 1)) + H (δ' (single g 1))) :
    ∃ H, IsClusterMap A a lab deg lab deg 1 H ∧ ∀ g, A (lab g) ≤ a →
      F' (P' (P (F (single g 1)))) - single g 1 = δ (H (single g 1)) + H (δ (single g 1)) := by
  obtain ⟨H, hH, h1⟩ := hF.exists_homotopy
  obtain ⟨K, hK, h2⟩ := hP
  have h3 : IsClusterMap A a lab deg lab deg 1 (F' ∘ₗ K ∘ₗ F) := by
    simpa using (hF.isClusterMap.comp hK).comp hF.isClusterMap_inverse
  refine ⟨F' ∘ₗ K ∘ₗ F + H, h3.add hH, fun g hg => ?_⟩
  have h4 := hF.isClusterMap.isFilteredMap.congr (X := P' ∘ₗ P - .id) (Y := δ' ∘ₗ K + K ∘ₗ δ') h2 hg
  have h5 := (hF.isClusterMap.comp hK).isFilteredMap.congr (X := F' ∘ₗ δ') (Y := δ ∘ₗ F')
    hF.inverse_comp_differential hg
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
    map_add] at h4 h5 ⊢
  have h6 := congrArg F' h4
  rw [map_sub, map_add, h5, ← hF.comp_differential g hg] at h6
  rw [← sub_add_sub_cancel _ (F' (F (single g 1))), h6, h1 g hg, add_add_add_comm]

theorem trans {F : (G →₀ R) →ₗ[R] (G' →₀ R)} {F' : (G' →₀ R) →ₗ[R] (G →₀ R)}
    {P : (G' →₀ R) →ₗ[R] (G'' →₀ R)} {P' : (G'' →₀ R) →ₗ[R] (G' →₀ R)}
    (hF : IsClusterEquiv A a lab deg lab' deg' δ δ' F F')
    (hP : IsClusterEquiv A a lab' deg' lab'' deg'' δ' δ'' P P') :
    IsClusterEquiv A a lab deg lab'' deg'' δ δ'' (P ∘ₗ F) (F' ∘ₗ P') where
  isClusterMap := by simpa using hF.isClusterMap.comp hP.isClusterMap
  isClusterMap_inverse := by simpa using hP.isClusterMap_inverse.comp hF.isClusterMap_inverse
  comp_differential g hg := (congrArg P (hF.comp_differential g hg)).trans <|
    hF.isClusterMap.isFilteredMap.congr (X := P ∘ₗ δ') (Y := δ'' ∘ₗ P) hP.comp_differential hg
  inverse_comp_differential g hg := (congrArg F' (hP.inverse_comp_differential g hg)).trans <|
    hP.isClusterMap_inverse.isFilteredMap.congr (X := F' ∘ₗ δ') (Y := δ ∘ₗ F')
      hF.inverse_comp_differential hg
  exists_homotopy := hF.exists_homotopy_comp hP.exists_homotopy
  exists_homotopy_inverse := exists_homotopy_comp ⟨hP.2, hP.1, hP.4, hP.3, hP.6, hP.5⟩
    hF.exists_homotopy_inverse

variable (hδ : IsClusterMap A a lab deg lab deg (-1) δ)
include hδ

/-- **Clusters are contractible**, by given maps `F` and `P` from and to a complex with one
generator of the label in question. -/
theorem exists_isClusterContraction {F F' P P'}
    (hδ' : IsClusterMap A a lab' deg' lab' deg' (-1) δ')
    (hF : IsClusterEquiv A a lab' deg' lab deg δ' δ F F')
    (hP : IsClusterEquiv A a lab deg lab' deg' δ δ' P P') {s : G'} (hs : A (lab' s) ≤ a)
    (hs0 : deg' s = 0) (hs1 : ∀ g, lab' g = lab' s → g = s) :
    ∃ u h, u * P (F (single s 1)) s = 1 ∧ IsClusterContraction lab deg δ (lab' s)
      (innerPart lab' lab F (single s 1)) (u • lapply s ∘ₗ innerPart lab lab' P) h := by
  -- the two maps within the cluster of the second complex
  have h0 {X : Module.End R (G' →₀ R)} (hX : IsClusterMap A a lab' deg' lab' deg' 0 X) :
      innerPart lab' lab' X (single s 1) = X (single s 1) s • single s 1 := by
    refine Finsupp.ext fun g => ?_
    obtain rfl | h := eq_or_ne g s
    · rw [innerPart_single_apply rfl, smul_apply, single_eq_same, smul_eq_mul, mul_one]
    · rw [smul_apply, single_eq_of_ne h, smul_zero]
      exact innerPart_single_apply_of_ne fun h' => h (hs1 g h')
  have h0' {e : ℤ} (he : e ≠ 0) {X : Module.End R (G' →₀ R)}
      (hX : IsClusterMap A a lab' deg' lab' deg' e X) : innerPart lab' lab' X (single s 1) = 0 := by
    refine Finsupp.ext fun g => by_contra fun h => ?_
    obtain ⟨h1, h2⟩ := hX.innerPart_single_apply_ne_zero hs h
    rw [hs1 g h1] at h2
    omega
  have hFP := hF.trans hP
  obtain ⟨H, hH, h1⟩ := hFP.exists_homotopy
  have hu : (F' ∘ₗ P') (single s 1) s * P (F (single s 1)) s = 1 := by
    have h3 := innerPart_single_congr (lab := lab') (lab' := lab')
      (F := (F' ∘ₗ P') ∘ₗ P ∘ₗ F - .id) (F' := δ' ∘ₗ H + H ∘ₗ δ') (h1 s hs)
    rw [innerPart_sub, innerPart_id, innerPart_add, LinearMap.sub_apply, LinearMap.add_apply,
      hH.innerPart_comp_apply hδ' hs,
      hδ'.innerPart_comp_apply hH hs, h0' one_ne_zero hH, h0' (by norm_num) hδ', map_zero, map_zero,
      add_zero, hFP.isClusterMap.innerPart_comp_apply hFP.isClusterMap_inverse hs,
      h0 hFP.isClusterMap, map_smul, h0 hFP.isClusterMap_inverse, LinearMap.id_apply] at h3
    have h4 := congr($(sub_eq_zero.1 h3) s)
    rw [smul_apply, smul_apply, single_eq_same, smul_eq_mul, smul_eq_mul, mul_one] at h4
    exact (mul_comm _ _).trans h4
  set u := (F' ∘ₗ P') (single s 1) s
  obtain ⟨K, hK, h2⟩ := hF.exists_homotopy_inverse
  obtain ⟨K', hK', h3⟩ := hF.exists_homotopy
  obtain ⟨L, hL, h4⟩ := hP.exists_homotopy
  obtain ⟨L', hL', h5⟩ := hP.exists_homotopy_inverse
  have hc := isClusterContraction_innerPart hδ hδ' hF.isClusterMap hF.isClusterMap_inverse hK hK'
    hF.comp_differential hF.inverse_comp_differential h2 h3 hs hs0 hs1
  have hc' := isClusterContraction_innerPart hδ hδ' hP.isClusterMap_inverse hP.isClusterMap hL hL'
    hP.inverse_comp_differential hP.comp_differential h4 h5 hs hs0 hs1
  set i := innerPart lab' lab F (single s 1)
  set q := lapply s ∘ₗ innerPart lab lab' P
  set h := innerPart lab lab K
  have hq {x : G →₀ R} {M : Module.End R (G →₀ R)} (hx : ∀ g, x g ≠ 0 → q (M (single g 1)) = 0) :
      q (M x) = 0 := apply_eq_zero_of_forall (F := innerPart lab lab' P ∘ₗ M) hx
  have hi : (u • q) i = 1 := by
    refine (congrArg (u * · s) (hF.isClusterMap.innerPart_comp_apply hP.isClusterMap hs)).symm.trans
      ((congrArg (u * ·) ?_).trans hu)
    exact innerPart_single_apply rfl
  refine ⟨u, h - ((u • q) ∘ₗ h).smulRight i, hu, hc.chain_apply,
    fun hg => hc'.functional_single (right_ne_zero_of_mul hg), fun {g} hg {g'} h6 => ?_, hi,
    hc.differential_chain, fun hg => mul_eq_zero_of_right u (hc'.functional_differential hg),
    fun {g} hg => ?_⟩
  · by_cases h7 : h (single g 1) g' = 0
    · have h8 : (u • q) (h (single g 1)) * i g' ≠ 0 := fun h8 => h6 <|
        (congrArg₂ (· - ·) h7 h8).trans (sub_zero 0)
      obtain ⟨h9, h10⟩ := hc.chain_apply (right_ne_zero_of_mul h8)
      refine ⟨h9, by_contra fun h11 => right_ne_zero_of_mul (left_ne_zero_of_mul h8) ?_⟩
      refine hq (M := .id) fun g₁ h12 => by_contra fun h13 => h11 ?_
      rw [h10, ← (hc'.functional_single h13).2, (hc.homotopy_single hg h12).2]
    · exact hc.homotopy_single hg h7
  · have h6 := hc.smul_sub hg
    have h7 := congrArg (u • q) h6
    have h8 : (u • q) (innerPart lab lab δ (h (single g 1))) = 0 :=
      mul_eq_zero_of_right u <| hq fun g₁ h8 =>
        hc'.functional_differential (hc.homotopy_single hg h8).1
    rw [map_sub, map_smul, hi, map_add, h8, zero_add, smul_eq_mul, mul_one] at h7
    rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smulRight_apply,
      LinearMap.smulRight_apply, map_sub, map_smul, hc.differential_chain, smul_zero, sub_zero,
      ← add_sub_assoc, ← h6, show ((u • q) ∘ₗ h) _ = _ from h7.symm, sub_smul,
      sub_sub_sub_cancel_left]

end IsClusterEquiv

/-- **The differential between clusters** does not see the terms of other labels. -/
theorem innerPart_differential_innerPart_apply {F : (G' →₀ R) →ₗ[R] (G →₀ R)}
    {P : (G →₀ R) →ₗ[R] (G'' →₀ R)} (hδ : IsClusterMap A a lab deg lab deg (-1) δ)
    (hδ' : IsClusterMap A a lab' deg' lab' deg' (-1) δ')
    (hδ'' : IsClusterMap A a lab'' deg'' lab'' deg'' (-1) δ'')
    (hF : IsClusterMap A a lab' deg' lab deg 0 F)
    (hFδ : ∀ g, A (lab' g) ≤ a → F (δ' (single g 1)) = δ (F (single g 1)))
    (hP : IsClusterMap A a lab deg lab'' deg'' 0 P)
    (hPδ : ∀ g, A (lab g) ≤ a → P (δ (single g 1)) = δ'' (P (single g 1))) {s : G'} {t : G''}
    (hs : A (lab' s) ≤ a) (hs0 : deg' s = 0) (hs1 : ∀ g, lab' g = lab' s → g = s)
    (ht0 : deg'' t = 0) (ht1 : ∀ g, lab'' g = lab'' t → g = t) :
    innerPart lab lab'' P (δ (innerPart lab' lab F (single s 1))) t = P (δ (F (single s 1))) t := by
  -- generators of positive degree do not contribute
  have h1 {g : G} (hg : A (lab g) ≤ a) (hg0 : 0 < deg g) : (P ∘ₗ δ) (single g 1) t = 0 := by
    by_contra h
    obtain ⟨h2, h3⟩ := (hδ.comp hP g hg t h).resolve_right fun h2 => by omega
    rw [LinearMap.comp_apply, hPδ g hg] at h
    refine h (apply_eq_zero_of_forall (F := δ'') fun g' hg' => by_contra fun h4 => ?_)
    obtain ⟨h5, h6⟩ | ⟨h5, -⟩ := hP g hg g' hg'
    · rw [ht1 g' (h5.trans h2.symm)] at h6
      omega
    · obtain ⟨h7, -⟩ | ⟨h7, -⟩ := hδ'' g' (h5.le.trans hg) t h4
      · exact h5.ne (by rw [← h7, h2])
      · exact (h2 ▸ h7).not_gt h5
  set x := innerPart lab' lab F (single s 1)
  have h2 {g : G} (h : x g ≠ 0) : lab g = lab' s ∧ deg g = 0 := by
    obtain ⟨h3, h4⟩ := hF.innerPart_single_apply_ne_zero hs h
    exact ⟨h3, by omega⟩
  have h3 : P (δ (F (single s 1))) t = P (δ x) t := by
    rw [← sub_eq_zero, ← sub_apply, ← map_sub, ← map_sub]
    refine apply_eq_zero_of_forall (F := P ∘ₗ δ) fun g hg => ?_
    rw [sub_apply] at hg
    have h4 : lab g ≠ lab' s := fun h4 => hg (sub_eq_zero.2 (innerPart_single_apply h4).symm)
    rw [show x g = 0 from innerPart_single_apply_of_ne h4, sub_zero] at hg
    obtain ⟨h5, h6⟩ := (hF s hs g hg).resolve_left fun h5 => h4 h5.1
    exact h1 (h5.le.trans hs) (by omega)
  have h4 : innerPart lab lab δ x = 0 := by
    rw [← hF.innerPart_comp_apply hδ hs,
      ← innerPart_single_congr (F := F ∘ₗ δ') (F' := δ ∘ₗ F) (hFδ s hs),
      hδ'.innerPart_comp_apply hF hs]
    refine (congrArg _ (Finsupp.ext fun g => by_contra fun h => ?_)).trans (map_zero _)
    obtain ⟨h5, h6⟩ := hδ'.innerPart_single_apply_ne_zero hs h
    rw [hs1 g h5] at h6
    omega
  rw [h3, ← sub_eq_zero, ← sub_apply, ← LinearMap.sub_apply]
  refine apply_eq_zero_of_forall fun g hg => by_contra fun h => ?_
  have h5 : lab g ≠ lab' s := fun h5 => hg (by
    rw [← innerPart_apply (fun g h => (h2 h).1) h5, h4, coe_zero, Pi.zero_apply])
  have h6 : A (lab g) < A (lab' s) ∧ 0 ≤ deg g := by
    by_contra h6
    refine hg (apply_eq_zero_of_forall fun g' hg' => by_contra fun h7 => h6 ?_)
    obtain ⟨h8, h9⟩ := h2 hg'
    obtain ⟨h10, -⟩ | ⟨h10, h11⟩ := hδ g' (h8 ▸ hs) g h7
    · exact absurd (h10.trans h8) h5
    · exact ⟨h8 ▸ h10, by omega⟩
  rw [LinearMap.sub_apply, sub_apply] at h
  by_cases h7 : lab'' t = lab g
  · exact h (sub_eq_zero.2 (innerPart_single_apply h7))
  · rw [innerPart_single_apply_of_ne h7, zero_sub, neg_eq_zero] at h
    have h8 := (hP g (h6.1.le.trans hs) t h).resolve_left fun h8 => h7 h8.1
    omega

/-- Equivalent clusters with one generator each have it in the same degree. -/
theorem IsClusterEquiv.degree_eq [Nontrivial R] {F : (G →₀ R) →ₗ[R] (G' →₀ R)}
    {F' : (G' →₀ R) →ₗ[R] (G →₀ R)} (h : IsClusterEquiv A a lab deg lab' deg' δ δ' F F')
    (hδ : IsClusterMap A a lab deg lab deg (-1) δ) {y : G} {y' : G'} (ha : A (lab y) ≤ a)
    (hy : ∀ z, lab z = lab y → z = y) (hy' : ∀ z, lab' z = lab y → z = y') : deg' y' = deg y := by
  -- a map that changes the inner degrees is zero within the cluster
  have h0 {e : ℤ} (he : e ≠ 0) {X : Module.End R (G →₀ R)}
      (hX : IsClusterMap A a lab deg lab deg e X) : innerPart lab lab X (single y 1) = 0 := by
    refine Finsupp.ext fun g => by_contra fun h => ?_
    obtain ⟨h1, h2⟩ := hX.innerPart_single_apply_ne_zero ha h
    rw [hy g h1] at h2
    omega
  obtain ⟨H, hH, h1⟩ := h.exists_homotopy
  have h2 := innerPart_single_congr (lab := lab) (lab' := lab) (F := F' ∘ₗ F - .id)
    (F' := δ ∘ₗ H + H ∘ₗ δ) (h1 y ha)
  rw [innerPart_sub, innerPart_id, innerPart_add, LinearMap.sub_apply, LinearMap.add_apply,
    hH.innerPart_comp_apply hδ ha, hδ.innerPart_comp_apply hH ha, h0 one_ne_zero hH,
    h0 (by norm_num) hδ, map_zero, map_zero, add_zero,
    h.isClusterMap.innerPart_comp_apply h.isClusterMap_inverse ha, sub_eq_zero] at h2
  obtain ⟨g, hg⟩ : ∃ g, innerPart lab lab' F (single y 1) g ≠ 0 := by
    by_contra! h3
    rw [show innerPart lab lab' F (single y 1) = 0 from Finsupp.ext h3, map_zero] at h2
    exact single_ne_zero.2 one_ne_zero h2.symm
  obtain ⟨h3, h4⟩ := h.isClusterMap.innerPart_single_apply_ne_zero ha hg
  rw [← hy' g h3, h4, add_zero]

end MonopoleFloer
