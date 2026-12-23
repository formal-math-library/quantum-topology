/-
Terms of regular functionals in which every point carries a field.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.FreeAlgebra
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.Local
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.Partition

/-!
# Every point carries a field

The points of a configuration that carry no field are integrated out.  So the integral of a form
smooth on the compactified configurations, with fields at some of its points, is the integral of a
free form on the configurations of the points that carry a field.

## Main results

* `QuantisationTheory.BVBFV.exists_isFreeForm_placedValue`: **the points without a field are
  integrated out.**
-/

open Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n m l d k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

omit [IsManifold (𝓡 n) ∞ N] in
/-- Forms smooth on the compactified configurations pull back along injections of the numbers of the
points. -/
theorem isSmoothOnCompactification_pointsPullback {φ : Fin m → Fin l} (hφ : Injective φ)
    {κ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hκ : IsSmoothOnCompactification κ) :
    IsSmoothOnCompactification (pointsPullback φ κ) := by
  intro D ε h₁ h₂ h₃
  obtain ⟨Θ, hΘ, hv⟩ := hκ D ε h₁ h₂ h₃
  refine ⟨fun z => (Θ (forgetPoints φ z)).compContinuousLinearMap (forgetPoints φ),
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (forgetPoints φ) :
      (BlowupSpace D m [⋀^Fin d]→L[ℝ] ℝ) →L[ℝ] _).contDiff.comp
        (hΘ.comp (forgetPoints φ).contDiff), fun y hy w => ?_⟩
  exact (hv (y ∘ φ) (hy.comp hφ) fun a i => w a (φ i)).trans
    (congrArg (fun a => a w) (pointsPullback_blowupPull hφ h₂.injective Θ hy))

omit [IsManifold (𝓡 n) ∞ N] in
/-- Multiples of forms smooth on the compactified configurations are smooth. -/
theorem isSmoothOnCompactification_smul (u : ℝ)
    {κ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hκ : IsSmoothOnCompactification κ) :
    IsSmoothOnCompactification (u • κ) := by
  intro D ε h₁ h₂ h₃
  obtain ⟨Θ, hΘ, hv⟩ := hκ D ε h₁ h₂ h₃
  exact ⟨u • Θ, hΘ.const_smul u, fun y hy w => congrArg (u * ·) (hv y hy w)⟩

omit [IsManifold (𝓡 n) ∞ N] in
/-- Sums of forms smooth on the compactified configurations are smooth. -/
theorem isSmoothOnCompactification_add {κ κ' : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ}
    (hκ : IsSmoothOnCompactification κ) (hκ' : IsSmoothOnCompactification κ') :
    IsSmoothOnCompactification (κ + κ') := by
  intro D ε h₁ h₂ h₃
  obtain ⟨Θ, hΘ, hv⟩ := hκ D ε h₁ h₂ h₃
  obtain ⟨Θ', hΘ', hv'⟩ := hκ' D ε h₁ h₂ h₃
  exact ⟨Θ + Θ', hΘ.add hΘ', fun y hy w => congrArg₂ (· + ·) (hv y hy w) (hv' y hy w)⟩

variable [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N} {oN : Manifold.Orientation (𝓡 n) N}

/-- The points of a smooth form may be renumbered. -/
theorem exists_smooth_placedValue_comp (e : Fin m ≃ Fin l) (p : Fin k → Fin m)
    {κ : (Fin l → N) → PowerVector n l [⋀^Fin d]→L[ℝ] ℝ} (hκ : IsSmoothOnCompactification κ) :
    ∃ δ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ, IsSmoothOnCompactification δ ∧
      ∀ c : Fin k → WordKind ι,
        placedValue (aPart := aPart) oN (e ∘ p) κ c = placedValue oN p δ c := by
  obtain rfl : m = l := by simpa using Fintype.card_congr e
  exact ⟨_, isSmoothOnCompactification_smul _
    (isSmoothOnCompactification_pointsPullback e.symm.injective hκ), placedValue_comp e p κ⟩

/-- Multiples of free forms are free. -/
theorem IsFreeForm.smul {κ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hκ : IsFreeForm oN κ)
    (u : ℝ) : IsFreeForm oN (u • κ) := by
  obtain ⟨D, ε, h₁, h₂, h₃⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := N)
  exact hκ.smul_pullback h₁ h₂.isEmbedding h₃ (g := fun _ => u) contDiff_const

/-- **The last point**, if it carries no field, is integrated out of a free form. -/
theorem exists_placedValue_castSucc (p : Fin k → Fin m)
    {γ : (Fin (m + 1) → N) → PowerVector n (m + 1) [⋀^Fin d]→L[ℝ] ℝ} (hγ : IsFreeForm oN γ) :
    ∃ (e : ℕ) (δ : (Fin m → N) → PowerVector n m [⋀^Fin e]→L[ℝ] ℝ), IsFreeForm oN δ ∧
      ∀ c : Fin k → WordKind ι, placedValue (aPart := aPart) oN (fun a => (p a).castSucc) γ c =
        placedValue oN p δ c := by
  rcases lt_or_ge d n with hd | hd
  · -- a form of too small a degree has no integral
    refine ⟨0, 0, isFreeForm_zero, fun c => funext fun q => funext fun β => ?_⟩
    rw [placedValue_zero]
    obtain ⟨γ', -, h⟩ := exists_forgetPoint oN hγ.isLogForm (Fin.last m)
    have h' := h (List.ofFn fun a => (p a, ⟨q a, (β a).1⟩)) fun f hf => by
      obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hf
      exact (β a).2.1
    by_cases hq : d + ∑ a, q a = (m + 1) * n
    swap
    · exact placedValue_eq_zero_of_degree_ne _ _ _ _ _ hq
    have h0 := placedValue_eq_zero_of_degree_ne (oN := oN) p γ' c q β (by rw [add_mul] at hq; omega)
    simp only [List.map_ofFn, Function.comp_def, Fin.succAbove_last] at h'
    rw [placedValue, mul_eq_zero] at h0 ⊢
    exact Or.inr (h'.trans (h0.resolve_left (Int.cast_ne_zero.2 (Units.ne_zero _))))
  · obtain ⟨r, rfl⟩ : ∃ r, d = r + n := ⟨d - n, (Nat.sub_add_cancel hd).symm⟩
    refine ⟨r, (-1 : ℝ) ^ ((m * n - r) * n) • lastPointIntegral oN γ, hγ.integral.smul _,
      fun c => funext fun q => funext fun β => ?_⟩
    rw [placedValue_smul, placedValue_lastPointIntegral p hγ.isLogForm, ← mul_assoc]
    push_cast
    rw [← mul_pow]
    simp

/-- The last points, if they carry no field, are integrated out of a free form. -/
theorem exists_placedValue_castAdd (p : Fin k → Fin m) (j : ℕ) :
    ∀ {d : ℕ} {γ : (Fin (m + j) → N) → PowerVector n (m + j) [⋀^Fin d]→L[ℝ] ℝ}, IsFreeForm oN γ →
      ∃ (e : ℕ) (δ : (Fin m → N) → PowerVector n m [⋀^Fin e]→L[ℝ] ℝ), IsFreeForm oN δ ∧
        ∀ c : Fin k → WordKind ι, placedValue (aPart := aPart) oN (fun a => (p a).castAdd j) γ c =
          placedValue oN p δ c := by
  induction j with
  | zero => exact fun {d γ} hγ => ⟨d, γ, hγ, fun c => rfl⟩
  | succ j ih =>
    intro d γ hγ
    obtain ⟨e, δ, hδ, h⟩ := exists_placedValue_castSucc (ι := ι) (aPart := aPart)
      (fun a => (p a).castAdd j) hγ
    obtain ⟨e', δ', hδ', h'⟩ := ih hδ
    exact ⟨e', δ', hδ', fun c => (h c).trans (h' c)⟩

/-- **The points without a field are integrated out**: a smooth form with fields at some of its
points is a free form in which every point carries a field.  The same fields sit at one point. -/
theorem exists_isFreeForm_placedValue (place : Fin k → Fin m)
    {κ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hκ : IsSmoothOnCompactification κ) :
    ∃ (l e : ℕ) (p : Fin k → Fin l) (δ : (Fin l → N) → PowerVector n l [⋀^Fin e]→L[ℝ] ℝ),
      Surjective p ∧ IsFreeForm oN δ ∧ (∀ a b, p a = p b ↔ place a = place b) ∧
      ∀ c : Fin k → WordKind ι,
        placedValue (aPart := aPart) oN place κ c = placedValue oN p δ c := by
  classical
  -- number the points without a field last
  let s := Setoid.ker place
  let f : Fin (classNumber s) → Fin m := fun r =>
    place (surjInv (surjective_classPlace s) r)
  have hf : ∀ a, f (classPlace s a) = place a := fun a =>
    classPlace_eq_iff.1 (surjInv_eq (surjective_classPlace s) (classPlace s a))
  have hfi : Injective f := fun r r' h => by
    obtain ⟨a, rfl⟩ := surjective_classPlace s r
    obtain ⟨b, rfl⟩ := surjective_classPlace s r'
    rw [hf, hf] at h
    exact classPlace_eq_iff.2 h
  obtain ⟨j, e, he⟩ : ∃ (j : ℕ) (e : Fin (classNumber s + j) ≃ Fin m),
      ∀ r, e (r.castAdd j) = f r := by
    let j := Fintype.card ↥(Set.range f)ᶜ
    refine ⟨j, finSumFinEquiv.symm.trans (((Equiv.ofInjective f hfi).sumCongr
      (Fintype.equivFin ↥(Set.range f)ᶜ).symm).trans (Equiv.Set.sumCompl (Set.range f))),
      fun r => ?_⟩
    simp
  have hp : place = e ∘ fun a => (classPlace s a).castAdd j := funext fun a => by
    rw [comp_apply, he, hf]
  obtain ⟨κ', hκ', h⟩ := exists_smooth_placedValue_comp (ι := ι) (aPart := aPart) (oN := oN) e
    (fun a => (classPlace s a).castAdd j) hκ
  obtain ⟨e', δ, hδ, h'⟩ := exists_placedValue_castAdd (ι := ι) (aPart := aPart) (classPlace s) j
    (IsFreeForm.smooth (oN := oN) hκ')
  refine ⟨_, e', classPlace s, δ, surjective_classPlace s, hδ, fun a b => classPlace_eq_iff,
    fun c => ?_⟩
  rw [← h' c, ← h c, ← hp]

end QuantisationTheory.BVBFV

end
