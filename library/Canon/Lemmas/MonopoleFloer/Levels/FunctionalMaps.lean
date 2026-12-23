/-
Functionals of one complex, seen from other complexes.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ClusterValues
import Canon.Lemmas.MonopoleFloer.Levels.GridMaps

/-!
# Functionals seen through maps

The differential of a complex may be a sum of functionals, one for each holomorphic disc.  Their
values on the images of generators of other complexes do not see homotopies, and they see only one
generator of a complex with a single generator where the discs start.

## Main results

* `MonopoleFloer.IsFunctionalSum.apply_eq_of_areFilteredHomotopic`: homotopic maps.
* `MonopoleFloer.IsFunctionalSum.apply_comp`: maps through a complex with a single generator.
* `MonopoleFloer.IsFunctionalSum.apply_mul_apply_eq_sum`: **the differential between single
  generators** of two complexes.
-/

open Finsupp

noncomputable section

namespace MonopoleFloer.IsFunctionalSum

variable {Λ B B₁ B₂ Q : Type*} [Fintype Q] {A : Λ → ℝ} {a : ℝ} {lab : B → Λ} {lab₁ : B₁ → Λ}
  {lab₂ : B₂ → Λ} {deg : B → ℤ} {deg₁ : B₁ → ℤ} {deg₂ : B₂ → ℤ} {δ : Module.End ℤ (B →₀ ℤ)}
  {δ₁ : Module.End ℤ (B₁ →₀ ℤ)} {δ₂ : Module.End ℤ (B₂ →₀ ℤ)} {l : Λ} {t : B} {ε : Q → ℤˣ}
  {ζ : Q → (B →₀ ℤ) →ₗ[ℤ] ℤ} (h : IsFunctionalSum A lab deg δ l t ε ζ)
include h

/-- The functionals vanish on chains of lower action. -/
theorem map_eq_zero (q : Q) {x : B →₀ ℤ} (hx : ∀ g, x g ≠ 0 → A (lab g) < A l) : ζ q x = 0 :=
  eqOn_supported (f := ζ q) (g := 0) (s := {g | A (lab g) < A l}) (fun _ hg => h.apply_eq_zero hg q)
    fun g hg => hx g (mem_support_iff.1 hg)

/-- **Homotopic maps** look the same to the functionals. -/
theorem apply_eq_of_areFilteredHomotopic (hδ : IsClusterMap A a lab deg lab deg (-1) δ)
    (hδ₁ : IsClusterMap A a lab₁ deg₁ lab₁ deg₁ (-1) δ₁) {F F' : (B₁ →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ)}
    (hF : IsClusterMap A a lab₁ deg₁ lab deg 0 F) (hF' : IsClusterMap A a lab₁ deg₁ lab deg 0 F')
    (hFF : AreFilteredHomotopic A a lab₁ lab δ₁ δ F F') (hl : A l ≤ a) {s : B₁} (hs : lab₁ s = l)
    (hs1 : ∀ g, lab₁ g = l → g = s) (q : Q) : ζ q (F (single s 1)) = ζ q (F' (single s 1)) := by
  classical
  obtain ⟨K, hK, hFF⟩ := hFF
  subst hs
  -- the functional, restricted to the label
  let t' : (B →₀ ℤ) →ₗ[ℤ] ℤ :=
    linearCombination ℤ fun g => if lab g = lab₁ s then ζ q (single g 1) else 0
  have h1 {x : B →₀ ℤ} (hx : ∀ g, x g ≠ 0 → lab g = lab₁ s ∨ A (lab g) < A (lab₁ s)) :
      ζ q x = t' x :=
    eqOn_supported (s := {g | lab g = lab₁ s ∨ A (lab g) < A (lab₁ s)}) (fun g hg => by
      rw [linearCombination_single, one_smul]
      split_ifs with h1
      · rfl
      · exact h.apply_eq_zero (hg.resolve_left h1) q) fun g hg => hx g (mem_support_iff.1 hg)
  have h2 {x : B →₀ ℤ} (hx : ∀ g, x g ≠ 0 → lab g ≠ lab₁ s) : t' x = 0 :=
    eqOn_supported (f := t') (g := 0) (s := {g | lab g ≠ lab₁ s}) (fun g hg => by
      rw [linearCombination_single, if_neg hg, smul_zero, LinearMap.zero_apply])
      fun g hg => hx g (mem_support_iff.1 hg)
  have h3 {F : (B₁ →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ)} (hF : IsClusterMap A a lab₁ deg₁ lab deg 0 F) :
      ζ q (F (single s 1)) = t' (F (single s 1)) :=
    h1 fun g hg => (hF s hl g hg).imp And.left And.left
  have h4 : t' (δ (K (single s 1))) = 0 := by
    refine eqOn_supported (f := t' ∘ₗ δ) (g := 0) (s := {g | A (lab g) ≤ A (lab₁ s)})
      (fun g hg => ?_) fun g hg => hK s hl g (mem_support_iff.1 hg)
    have hga : A (lab g) ≤ a := le_trans hg hl
    by_cases h5 : lab g = lab₁ s
    · refine (h1 fun g' h6 => ?_).symm.trans (h.apply_differential h5 q)
      exact h5 ▸ (hδ g hga g' h6).imp And.left And.left
    · refine h2 fun g' h6 h7 => ?_
      obtain ⟨h8, -⟩ | ⟨h8, -⟩ := hδ g hga g' h6
      · exact h5 (h8.symm.trans h7)
      · exact (h8.trans_le hg).ne (congrArg A h7)
  have h5 : t' (K (δ₁ (single s 1))) = 0 := by
    refine h2 fun g h5 h6 => h5 (apply_eq_zero_of_forall fun g₁ h7 => by_contra fun h8 => ?_)
    obtain ⟨h9, h10⟩ | ⟨h9, -⟩ := hδ₁ s hl g₁ h7
    · rw [hs1 g₁ h9] at h10
      omega
    · exact ((hK g₁ (h9.le.trans hl) g h8).trans_lt h9).ne (congrArg A h6)
  rw [h3 hF, h3 hF', hFF s hl, map_add, map_add, h4, h5, add_zero, add_zero]

/-- **Maps through a complex** whose only generator with the label is `s'`. -/
theorem apply_comp {G : (B₁ →₀ ℤ) →ₗ[ℤ] (B₂ →₀ ℤ)}
    (hG : IsClusterMap A a lab₁ deg₁ lab₂ deg₂ 0 G) {F : (B₂ →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ)}
    (hF : IsFilteredMap A a lab₂ lab F) (hl : A l ≤ a) {s : B₁} (hs : lab₁ s = l) {s' : B₂}
    (hs' : ∀ g, lab₂ g = l → g = s') (q : Q) :
    ζ q (F (G (single s 1))) = G (single s 1) s' * ζ q (F (single s' 1)) := by
  subst hs
  rw [← sub_eq_zero, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_sub, ← map_sub]
  refine h.map_eq_zero q fun g hg => by_contra fun h1 =>
    hg (apply_eq_zero_of_forall fun g₁ h2 => ?_)
  by_contra h3
  obtain rfl | h4 := eq_or_ne g₁ s'
  · simp at h2
  · rw [Finsupp.sub_apply, Finsupp.smul_apply, single_eq_of_ne h4, smul_zero, sub_zero] at h2
    obtain ⟨h5, -⟩ | ⟨h5, -⟩ := hG s hl g₁ h2
    · exact h4 (hs' g₁ h5)
    · exact h1 ((hF g₁ (h5.le.trans hl) g h3).trans_lt h5)

/-- **Other beginnings.**  A map `F` from a complex whose only generator with the label is `s'`
agrees with the map through a middle complex.  It shows the values of the functionals on maps from
other complexes. -/
theorem apply_apply_eq_mul {B₀ : Type*} {lab₀ : B₀ → Λ} {deg₀ : B₀ → ℤ}
    {δ₀ : Module.End ℤ (B₀ →₀ ℤ)} (hδ : IsClusterMap A a lab deg lab deg (-1) δ)
    (hδ₁ : IsClusterMap A a lab₁ deg₁ lab₁ deg₁ (-1) δ₁) {K H P P' R R' F F'}
    {K' : (B₂ →₀ ℤ) →ₗ[ℤ] (B₀ →₀ ℤ)} (hK : IsClusterEquiv A a lab₁ deg₁ lab₀ deg₀ δ₁ δ₀ K H)
    (hP : IsClusterEquiv A a lab₀ deg₀ lab deg δ₀ δ P P')
    (hR : IsClusterEquiv A a lab₀ deg₀ lab₂ deg₂ δ₀ δ₂ R R')
    (hF : IsClusterEquiv A a lab₂ deg₂ lab deg δ₂ δ F F')
    (h1 : AreFilteredHomotopic A a lab₀ lab₀ δ₀ δ₀ .id (K' ∘ₗ R))
    (h2 : AreFilteredHomotopic A a lab₂ lab δ₂ δ (P ∘ₗ K') F) (hl : A l ≤ a) {s : B₁}
    (hs : lab₁ s = l) (hs1 : ∀ g, lab₁ g = l → g = s) {s' : B₂} (hs' : ∀ g, lab₂ g = l → g = s')
    (q : Q) : ζ q (P (K (single s 1))) = R (K (single s 1)) s' * ζ q (F (single s' 1)) := by
  have h3 := (h1.comp_right hK.isClusterMap.isFilteredMap fun g hg =>
    (hK.comp_differential g hg).symm).comp_left hP.isClusterMap.isFilteredMap fun g hg =>
      (hP.comp_differential g hg).symm
  have h4 := h2.comp_right (hK.trans hR).isClusterMap.isFilteredMap fun g hg =>
    ((hK.trans hR).comp_differential g hg).symm
  exact (h.apply_eq_of_areFilteredHomotopic hδ hδ₁ (hK.trans hP).isClusterMap
    ((hK.trans hR).trans hF).isClusterMap (h3.trans h4) hl hs hs1 q).trans
      (h.apply_comp (hK.trans hR).isClusterMap hF.isClusterMap.isFilteredMap hl hs hs' q)

/-- **The differential between single generators** `s` and `s'` of two complexes, seen in a third
one where it is a sum of functionals. -/
theorem apply_mul_apply_eq_sum (hδ : IsClusterMap A a lab deg lab deg (-1) δ)
    (hδ₁ : IsClusterMap A a lab₁ deg₁ lab₁ deg₁ (-1) δ₁) {F F' H H'}
    (hF : IsClusterEquiv A a lab₁ deg₁ lab₂ deg₂ δ₁ δ₂ F F')
    (hH : IsClusterEquiv A a lab₂ deg₂ lab deg δ₂ δ H H') (hl : A l ≤ a) {s : B₁}
    (hs : lab₁ s = l ∧ deg₁ s = 0 ∧ ∀ g, lab₁ g = l → g = s) {m : Λ} {s' : B₂}
    (hs' : lab₂ s' = m ∧ deg₂ s' = 0 ∧ ∀ g, lab₂ g = m → g = s')
    (ht : lab t = m ∧ deg t = 0 ∧ ∀ g, lab g = m → g = t) :
    δ₂ (F (single s 1)) s' * H (single s' 1) t = ∑ q, ε q * ζ q (H (F (single s 1))) := by
  obtain ⟨rfl, hs0, hs1⟩ := hs
  obtain ⟨rfl, hs0', hs1'⟩ := hs'
  obtain ⟨ht, ht0, ht1⟩ := ht
  exact (hδ₁.apply_differential_apply_eq hF.isClusterMap hF.comp_differential hH.isClusterMap
    hH.comp_differential hl hs0 hs1 hs1' ht ht0).symm.trans
      (h.apply_differential_eq hδ (hF.trans hH) rfl hl hs0 ht0 (ht ▸ ht1))

end MonopoleFloer.IsFunctionalSum
