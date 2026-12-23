/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.WeightedCechLeading
import Canon.Lemmas.OblomkovRozansky.FinitenessFiltration
import Canon.Lemmas.OblomkovRozansky.WeightedCechCover

/-!
# Finiteness from the graded pieces of a differential

When the differential of a module with weights does not lower a finite grading that the action
preserves, its Čech homology in a weight is finite-dimensional as soon as, in each degree, the
cycles of the part that keeps the degree are finitely generated modulo boundaries of any weights.

## Main results

* `LocalizedCech.WeightedModule.finiteDimensional_homology_of_diag`.
-/

noncomputable section

open Finset MatrixFactorization MvPolynomial

namespace LocalizedCech.WeightedModule

variable {ι : Type} [LinearOrder ι] {Γ : Type*} [CommGroup Γ] {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ}
  (N : WeightedModule χ δ) {I : Finset ι} {c : Γ →* ℂˣ}

/-- The differential with another differential of the module, in terms of the sections of the
module. -/
theorem coverDifferential_withDifferential_apply
    {d₀ : Module.End (MvPolynomial ι ℂ) N.carrier}
    (hd₀ : ∀ s x, d₀ (N.action s x) = (δ s : ℂ) • N.action s (d₀ x))
    (x : N.Cochain) {J : Finset ι} (hJ : J ∈ cover I) :
    (N.withDifferential d₀ hd₀).coverDifferential I x J =
      (-1 : MvPolynomial ι ℂ) ^ J.card • N.localOp J d₀ (x J) +
        ∑ i ∈ J, (LocalizedCech.sign i J : MvPolynomial ι ℂ) •
          restrict (fun i => (X i : MvPolynomial ι ℂ)) N.toLocal (J.erase i) J (x (J.erase i)) :=
  IsLeadingPart.coverDifferential_apply_eq (N := N.withDifferential d₀ hd₀) hJ

/-- On cochains that vanish in the degrees below `z` only the part of the differential that keeps
the degree reaches degree `z`. -/
theorem cochainMap_coverDifferential_diag {m : ℕ}
    {e : ℕ → Module.End (MvPolynomial ι ℂ) N.carrier}
    {d₀ : Module.End (MvPolynomial ι ℂ) N.carrier}
    (hd₀ : ∀ s x, d₀ (N.action s x) = (δ s : ℂ) • N.action s (d₀ x))
    (hsum : ∑ z ∈ Finset.range m, e z = 1)
    (hproj : ∀ z w, e z * e w = if z = w then e z else 0)
    (hlower : ∀ z w, z < w → e z * N.differential * e w = 0)
    (hdiag : ∀ z, e z * N.differential * e z = d₀ * e z)
    {x : N.Cochain} {z : ℕ} (hx : ∀ w < z, cochainMap (M := N) (e w) x = 0) :
    cochainMap (M := N) (e z) (N.coverDifferential I x) =
      (N.withDifferential d₀ hd₀).coverDifferential I (cochainMap (M := N) (e z) x) := by
  funext J
  by_cases hJ : J ∈ cover I
  swap
  · rw [coverDifferential_apply (M := N.withDifferential d₀ hd₀), proj_apply_of_notMem hJ,
      cochainMap_apply, coverDifferential_apply, proj_apply_of_notMem hJ, map_zero]
  have hlead : N.localOp J (e z) (N.localOp J N.differential (x J)) =
      N.localOp J d₀ (N.localOp J (e z) (x J)) := by
    have hsum' : e z * N.differential = ∑ w ∈ Finset.range m, e z * N.differential * e w := by
      rw [← Finset.mul_sum, hsum, mul_one]
    rw [localOp_localOp, hsum', map_sum, LinearMap.sum_apply, Finset.sum_eq_single z]
    · rw [hdiag, localOp_localOp]
    · intro w _ hw
      rcases lt_or_gt_of_ne hw with hw' | hw'
      · rw [← localOp_localOp, show N.localOp J (e w) (x J) = 0 from congrFun (hx w hw') J,
          map_zero]
      · rw [hlower z w hw', map_zero, LinearMap.zero_apply]
    · intro hz
      have h0 : e z = 0 := by
        rw [← mul_one (e z), ← hsum, Finset.mul_sum]
        exact Finset.sum_eq_zero fun w hw => by rw [hproj, if_neg fun e : z = w => hz (e ▸ hw)]
      rw [h0, zero_mul, zero_mul, map_zero, LinearMap.zero_apply]
  show N.localOp J (e z) (N.coverDifferential I x J) = _
  rw [IsLeadingPart.coverDifferential_apply_eq hJ,
    IsLeadingPart.coverDifferential_apply_eq (N := N.withDifferential d₀ hd₀) hJ,
    map_add, map_smul, map_sum, hlead]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul]
  exact congrArg _ (localEnd_restrict _ _ (J.erase_subset i) _ _)

/-- **Finiteness from the graded pieces.** -/
theorem finiteDimensional_homology_of_diag [Fintype ι] {m : ℕ}
    (e : ℕ → Module.End (MvPolynomial ι ℂ) N.carrier)
    (d₀ : Module.End (MvPolynomial ι ℂ) N.carrier)
    (hd₀ : ∀ s x, d₀ (N.action s x) = (δ s : ℂ) • N.action s (d₀ x))
    (hsum : ∑ z ∈ Finset.range m, e z = 1)
    (hproj : ∀ z w, e z * e w = if z = w then e z else 0)
    (haction : ∀ z s x, e z (N.action s x) = N.action s (e z x))
    (hlower : ∀ z w, z < w → e z * N.differential * e w = 0)
    (hdiag : ∀ z, e z * N.differential * e z = d₀ * e z)
    (hcomm : ∀ z, e z * d₀ = d₀ * e z)
    (hsq : N.differential * N.differential = 0)
    (h : ∀ z, ∃ S : Submodule ℂ N.Cochain, S.FG ∧
      ∀ x ∈ (N.withDifferential d₀ hd₀).cycles I c, cochainMap (M := N) (e z) x = x →
        ∃ y : N.Cochain, (∀ J ∉ cover I, y J = 0) ∧
          x - (N.withDifferential d₀ hd₀).coverDifferential I y ∈ S) :
    FiniteDimensional ℂ (N.Homology I c) := by
  classical
  let N₀ := N.withDifferential d₀ hd₀
  let π : ℕ → Module.End ℂ N.Cochain := fun z => (cochainMap (M := N) (e z)).restrictScalars ℂ
  have hππ : ∀ z w x, π z (π w x) = if z = w then π z x else 0 := fun z w x => funext fun J => by
    show N.localOp J (e z) (N.localOp J (e w) (x J)) = _
    rw [localOp_localOp, hproj]
    split_ifs with hzw
    · rfl
    · rw [map_zero, LinearMap.zero_apply]
      rfl
  have hgr : ∀ {z} {a : Γ →* ℂˣ} {x : N.Cochain}, x ∈ N.graded I a → π z x ∈ N.graded I a :=
    fun {z a x} hx => (MulOneClass.mul_one a) ▸
      (shiftsWeights_one fun s v => (haction z s v).symm).cochainMap_mem_graded hx
  have hkey : ∀ {x : N.Cochain} {z : ℕ}, (∀ w < z, π w x = 0) →
      π z (N.coverDifferential I x) = N₀.coverDifferential I (π z x) := fun hx =>
    N.cochainMap_coverDifferential_diag hd₀ hsum hproj hlower hdiag hx
  have hcomm' : ∀ z x, π z (N₀.coverDifferential I x) = N₀.coverDifferential I (π z x) :=
    fun z x => cochainMap_coverDifferential (M := N₀) (M' := N₀)
      (fun v => LinearMap.congr_fun (hcomm z) v) I x
  have hdd : ∀ {a : Γ →* ℂˣ} {x : N.Cochain}, x ∈ N.graded I a →
      N.coverDifferential I (N.coverDifferential I x) = 0 := by
    intro a x hx
    rw [coverDifferential_coverDifferential (x := 0) (u := 0) (by rw [hsq, zero_mul]) hx.1]
    funext J
    simp [cochainMap_apply]
  have hBZ : N.boundaries I c ≤ N.cycles I c := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨N.coverDifferential_mem_graded I hy, hdd hy⟩
  let F : ℕ → Submodule ℂ N.Cochain := fun w => ⨅ z : ℕ, ⨅ _ : z < w, LinearMap.ker (π z)
  have hF : ∀ {w : ℕ} {x : N.Cochain}, x ∈ F w ↔ ∀ z < w, π z x = 0 := by simp [F]
  suffices hex : ∃ S : Submodule ℂ N.Cochain,
      S.FG ∧ S ≤ N.cycles I c ∧ N.cycles I c ≤ S ⊔ N.boundaries I c by
    obtain ⟨S, hS, -, hle⟩ := hex
    exact Submodule.finite_quotient_submoduleOf_iff.2 ⟨S, hS, hle⟩
  refine Submodule.exists_fg_le_sup_of_filtration hBZ F m (fun x _ => hF.2 fun z hz => by omega)
    ?_ fun w _ => ?_
  · rintro x ⟨-, hxF⟩
    suffices hx0 : x = 0 by rw [hx0]; exact zero_mem _
    funext J
    rw [← Module.End.one_apply (R := MvPolynomial ι ℂ) (x J),
      ← localEnd_one (fun i => (X i : MvPolynomial ι ℂ)) N.toLocal J, ← hsum, map_sum,
      LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun z hz => congrFun (hF.1 hxF z (Finset.mem_range.1 hz)) J
  obtain ⟨S, hS, hle⟩ := h w
  let Y : Submodule ℂ N.Cochain :=
    ⨅ (J : Finset ι) (_ : J ∉ cover I), LinearMap.ker (LinearMap.proj J)
  let B₀ : Submodule ℂ N.Cochain := Y.map (N₀.coverDifferential I)
  obtain ⟨G, hG, -, hGle⟩ := Submodule.exists_fg_le_sup_of_fg_map (B₀.mkQ ∘ₗ π w)
    (P := N.cycles I c ⊓ F w) (B := N.boundaries I c ⊔ F (w + 1)) (by
      have : IsNoetherian ℂ (S.map B₀.mkQ) := isNoetherian_of_fg_of_noetherian _ (hS.map _)
      refine Submodule.FG.of_le (hS.map B₀.mkQ) ?_
      rintro _ ⟨x, ⟨⟨hxg, hxc⟩, hxF⟩, rfl⟩
      obtain ⟨y, hy, hys⟩ := hle (π w x)
        ⟨hgr hxg, by
          show N₀.coverDifferential I (π w x) = 0
          rw [← hkey (hF.1 hxF), show N.coverDifferential I x = 0 from hxc, map_zero]⟩
        ((hππ w w x).trans (if_pos rfl))
      refine ⟨_, hys, (Submodule.Quotient.eq B₀).2 ?_⟩
      rw [sub_sub_cancel_left]
      exact neg_mem ⟨y, by simpa [Y] using hy, rfl⟩)
    (by
      rintro x ⟨⟨hxg, hxc⟩, hxF⟩ h0
      obtain ⟨y, hy, hyx⟩ := (Submodule.Quotient.mk_eq_zero B₀).1 h0
      obtain ⟨u, hu, -, hux⟩ := N₀.exists_graded_primitive (W := cover I) subset_rfl (c := c)
        (hgr (z := w) hxg) (fun J hJ => (hgr (z := w) hxg).1 J hJ) (y := y)
        (by simpa [Y] using hy) (fun J hJ => by
          rw [← hyx, coverDifferential_apply, proj_apply_of_mem hJ])
      have hu' : π w u ∈ N.graded I (c * δ) := hgr hu
      have hlow : ∀ z < w, π z (π w u) = 0 := fun z hz => (hππ z w u).trans (if_neg hz.ne)
      have hD₀ : N₀.coverDifferential I u = π w x := funext fun J => by
        by_cases hJ : J ∈ cover I
        · rw [coverDifferential_apply, proj_apply_of_mem hJ]
          exact hux J hJ
        · rw [coverDifferential_apply, proj_apply_of_notMem hJ]
          exact ((hgr (z := w) hxg).1 J hJ).symm
      refine Submodule.mem_sup.2 ⟨N.coverDifferential I (π w u), Submodule.mem_map_of_mem hu',
        x - N.coverDifferential I (π w u), hF.2 fun z hz => ?_, add_sub_cancel _ _⟩
      rw [map_sub, hkey fun v hv => hlow v (by omega)]
      rcases Nat.lt_or_ge z w with hzw | hzw
      · rw [hF.1 hxF z hzw, hlow z hzw, map_zero, sub_zero]
      · obtain rfl : z = w := by omega
        rw [hππ, if_pos rfl, ← hcomm', hD₀, hππ, if_pos rfl, sub_self])
  exact ⟨G, hG, hGle⟩

end LocalizedCech.WeightedModule
