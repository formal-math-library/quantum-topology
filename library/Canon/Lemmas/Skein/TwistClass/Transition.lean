/-
Two parametrisations of one annulus of a framed oriented link.
-/
import Canon.Lemmas.Skein.Wall.IsotopicTrans
import Canon.Lemmas.Skein.WideStrip

/-!
# The change of parameters of an annulus

Two parametrisations of one annulus in a Hausdorff manifold differ by a change of parameters which
goes once around, forwards or backwards.

## Main results

* `Skein.IsBandFamily.exists_isAnnulusReparam`: the change of parameters.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

/-- **The change of parameters between two parametrisations of one annulus.**  It goes once around
the annulus, forwards or backwards. -/
theorem IsBandFamily.exists_isAnnulusReparam (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    {i : Fin n} {i' : Fin n'} (h : band b i = band b' i') :
    ∃ (Φ : ℝ × ℝ → ℝ × ℝ) (K : ℤ), IsAnnulusReparam Φ ∧ (K = 1 ∨ K = -1) ∧
      (∀ s t, Φ (s + 1, t) = Φ (s, t) + ((K : ℝ), 0)) ∧
      ∀ s t, |t| ≤ 1 → b' i' (Φ (s, t)) = b i (s, t) := by
  obtain ⟨Φ, K, hΦs, hΦK, hΦ⟩ := hb.exists_contDiff_transition hb' h.subset
  obtain ⟨Ψ, J, hΨs, hΨJ, hΨ⟩ := hb'.exists_contDiff_transition hb h.symm.subset
  refine ⟨Φ, K, ⟨hΦs, ⟨K, hΦK⟩, fun s t ht => (hΦ s t ht).1, fun s t ht => ?_,
    fun s t s' t' ht ht' k e => ?_, fun s' t' ht' => ?_⟩, ?_, hΦK, fun s t ht => (hΦ s t ht).2⟩
  · have hd1 : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I (b' i') := (hb'.1 i').mdifferentiable (by simp)
    have hd2 : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Φ := hΦs.contMDiff.mdifferentiable (by simp)
    have hinj := hb.2.2.1 i s t ht
    rw [mfderiv_eq_of_eqOn_strip ((hb.1 i).mdifferentiable (by simp)) (hd1.comp hd2)
      (fun s t ht => ((hΦ s t ht).2).symm) ht, mfderiv_comp (s, t) (hd1 _) (hd2 _),
      mfderiv_eq_fderiv] at hinj
    exact Injective.of_comp hinj
  · have h1 : b i (s', t') = b i (s, t) := by
      rw [← (hΦ s' t' ht').2, ← (hΦ s t ht).2, e,
        show Φ (s, t) + ((k : ℝ), 0) = ((Φ (s, t)).1 + k, (Φ (s, t)).2) by ext <;> simp]
      exact apply_add_int_of_periodic (hb'.2.1 i') k _ _
    exact (hb.2.2.2.1 i i s t s' t' ht ht' h1.symm).2
  · obtain ⟨⟨s, t⟩, ⟨-, ht⟩, hst⟩ : b' i' (s', t') ∈ band b i :=
      h ▸ ⟨(s', t'), ⟨mem_univ _, abs_le.1 ht'⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hΦ s t (abs_le.2 ht)
    obtain ⟨-, h3, k, hk⟩ := hb'.2.2.2.1 i' i' _ _ s' t' h1 ht' (h2.trans hst)
    refine ⟨s, t, abs_le.2 ht, -k, Prod.ext ?_ h3⟩
    push_cast
    linarith
  -- one change of parameters undoes the other
  · have hint : ∀ u ∈ univ, ∃ k : ℤ, (Φ (Ψ (u, 0))).1 - u = k := fun u _ => by
      obtain ⟨h1, h2⟩ := hΨ u 0 (by simp)
      obtain ⟨h3, h4⟩ := hΦ _ _ h1
      obtain ⟨-, -, k, hk⟩ := hb'.2.2.2.1 i' i' u 0 _ _ (by simp) h3 (h2.symm.trans h4.symm)
      exact ⟨k, by rw [hk]; ring⟩
    have hc : Continuous fun u => (Φ (Ψ (u, 0))).1 - u :=
      (continuous_fst.comp (hΦs.continuous.comp (hΨs.continuous.comp (by fun_prop)))).sub
        continuous_id
    have h1 : (Φ (Ψ (0 + 1, 0))).1 - (0 + 1) = (Φ (Ψ (0, 0))).1 - 0 :=
      eq_of_continuousOn_of_forall_exists_intCast isPreconnected_univ hc.continuousOn hint
        (mem_univ _) (mem_univ _)
    have h2 : Periodic (fun s => (Φ (s, (Ψ (0, 0)).2)).1 - K * s) 1 := fun s => by
      simp only [hΦK, Prod.fst_add]
      ring
    have h3 := h2.int_mul J (Ψ (0, 0)).1
    have h4 : Ψ (0, 0) + ((J : ℝ), 0) = ((Ψ (0, 0)).1 + J * 1, (Ψ (0, 0)).2) := by ext <;> simp
    rw [hΨJ, h4] at h1
    refine Int.isUnit_iff.1 (IsUnit.of_mul_eq_one J ?_)
    have h5 : (K : ℝ) * J = 1 := by
      simp only [mul_one] at h1 h3
      linarith
    exact_mod_cast h5

end Skein
