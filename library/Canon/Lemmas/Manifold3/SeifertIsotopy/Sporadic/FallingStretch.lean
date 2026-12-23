/-
A folded stretch over an embedded path made to fall throughout.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.MonotoneStretch
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.ReturnCurve
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Transition.Bypass

/-!
# A stretch folded over an embedded path

After an isotopy `G` a stretch of the knot stays in a band about a level, its foot runs forwards
through an embedded path, and its height falls near both ends. If no other point of the knot in the
band has its foot on the path, the stretch may be given a height that falls throughout. A minimum
and a higher maximum of the original height on the stretch then disappear, so the knot is thinner.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_pairWidth_lt_of_embedded_fold`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {γ : ℝ → M} {h : M → ℝ} {Θ : ℝ → M → M} {T δ : ℝ}

/-- **A stretch folded over an embedded path becomes falling, and the knot thinner.** -/
theorem exists_pairWidth_lt_of_embedded_fold (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hΘs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (hΘ : IsBandFlow h Θ T δ) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hper : Periodic γ 1)
    (hγi : ∀ s r, γ s = γ r → ∃ k : ℤ, r = s + k) (hγ' : ∀ s, curveVelocity γ s ≠ 0)
    (hreg : ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ s) ≠ 0) (hext : HasFiniteExtrema (h ∘ γ))
    {G : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hG : Homeomorph.IsotopicThrough ⊤ G.toHomeomorph 1)
    {u₀ v₀ p q : ℝ} (hu₀ : u₀ < p) (hpq : p < q) (hv₀ : q < v₀) (hwin : v₀ ≤ u₀ + 1)
    {φ ν : ℝ → ℝ} {D : ℝ → M} (hD : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ D) (hDt : ∀ r, h (D r) = T)
    (hD' : ∀ r, curveVelocity D r ≠ 0) (hDinj : InjOn D (Icc (-1) 3))
    (hφ : ContDiff ℝ ∞ φ) (hφδ : ∀ u ∈ Ioo u₀ v₀, |φ u| < δ) (hφv : φ v₀ = -δ)
    (hl : ∀ u ∈ Ioo u₀ p, deriv φ u < 0) (hr : ∀ u ∈ Ioo q v₀, deriv φ u < 0)
    (hν : ContDiff ℝ ∞ ν) (hνmono : Monotone ν) (hνl : ∀ u ≤ p, ν u = -1)
    (hνr : ∀ u, q ≤ u → ν u = 3) (himm : ∀ u ∈ Ioo u₀ v₀, deriv ν u = 0 → deriv φ u ≠ 0)
    (hbase : ∀ u ∈ Ioo u₀ v₀, G (γ u) = Θ (φ u) (D (ν u)))
    (hfix : ∀ r ∈ Ico u₀ (u₀ + 1), r ∉ Ioo p q → G (γ r) = γ r)
    (hoff : ∀ r ∈ Ico u₀ (u₀ + 1), r ∉ Ioo u₀ v₀ → |h (γ r) - T| < δ →
      ∀ k ∈ Icc (-1 : ℝ) 3, Θ (T - h (γ r)) (γ r) ≠ D k)
    {m n : ℝ} (hm : m ∈ Icc p q) (hn : n ∈ Icc p q) (hme : IsLocalMin (h ∘ γ) m)
    (hne : IsLocalMax (h ∘ γ) n) (hmn : h (γ m) ≤ h (γ n)) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      HasFiniteExtrema (h ∘ f ∘ γ) ∧ pairWidth (h ∘ f ∘ γ) < pairWidth (h ∘ γ) ∧
      ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (f (γ s)) ≠ 0 := by
  set O := Ioo u₀ v₀
  have hOw : O ⊆ Ioo u₀ (u₀ + 1) := Ioo_subset_Ioo le_rfl hwin
  have hwinO : ∀ u ∈ O, u ∈ Ico u₀ (u₀ + 1) := fun u hu => Ioo_subset_Ico_self (hOw hu)
  -- the new height
  set u₁ := (u₀ + p) / 2
  set p₀ := (u₁ + p) / 2
  have hp0 : u₀ < u₁ ∧ u₁ < p₀ ∧ p₀ < p := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [u₁, p₀] <;> linarith
  obtain ⟨q₀, hq₀, hq₀v⟩ : ∃ q₀ ∈ Ioo q v₀, φ q₀ < φ p₀ := by
    have h1 : φ v₀ < φ p₀ := by linarith [(abs_lt.1 (hφδ p₀ ⟨by linarith, by linarith⟩)).1]
    obtain ⟨r, hr1, hr2⟩ := ((hφ.continuous.continuousAt.eventually
      (gt_mem_nhds h1)).filter_mono (nhdsWithin_le_nhds (s := Iio v₀))).and
      (Ioo_mem_nhdsLT hv₀) |>.exists
    exact ⟨r, hr2, hr1⟩
  set u₂ := (q₀ + v₀) / 2
  have hq0 : q < q₀ ∧ q₀ < u₂ ∧ u₂ < v₀ :=
    ⟨hq₀.1, by simp only [u₂]; linarith [hq₀.2], by simp only [u₂]; linarith [hq₀.2]⟩
  set κ := (φ p₀ + φ q₀) / 2
  obtain ⟨Ψ, hΨ, hΨeq, hΨ'⟩ := exists_descent (f := fun u => φ u - κ) (hφ.sub contDiff_const)
    (u₁ := u₁) (p := p₀) (q := q₀) (u₂ := u₂) hp0.2.1 (by linarith) hq0.2.1
    (fun u hu => by
      rw [deriv_sub_const]
      exact hl u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (fun u hu => by
      rw [deriv_sub_const]
      exact hr u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (by simp only [κ]; linarith) (by simp only [κ]; linarith)
  set ψ : ℝ → ℝ := fun u => Ψ u + κ
  have hψs : ContDiff ℝ ∞ ψ := hΨ.add contDiff_const
  have hψ' : ∀ u ∈ Icc u₁ u₂, deriv ψ u < 0 := fun u hu => by
    simp only [ψ]
    rw [deriv_add_const]
    exact hΨ' u hu
  have h12 : u₁ < u₂ := by linarith
  have hψout : ∀ u, u ∉ Ioo u₁ u₂ → ψ u = φ u := fun u hu => by
    simp only [ψ, hΨeq u (by
      rcases le_or_gt u u₁ with h | h
      · exact Or.inl h
      · exact Or.inr (not_lt.1 fun h' => hu ⟨h, h'⟩))]
    ring
  have hKO : Icc u₁ u₂ ⊆ O := Icc_subset_Ioo hp0.1 hq0.2.2
  have hψδ : ∀ u ∈ O, |ψ u| < δ := fun u hu => by
    by_cases hI : u ∈ Ioo u₁ u₂
    · have hst := strictAntiOn_of_deriv_neg (convex_Icc u₁ u₂) hψs.continuous.continuousOn
        fun v hv => hψ' v (interior_subset hv)
      have h1 := hst (left_mem_Icc.2 h12.le) (Ioo_subset_Icc_self hI) hI.1
      have h2 := hst (Ioo_subset_Icc_self hI) (right_mem_Icc.2 h12.le) hI.2
      rw [hψout u₁ fun h => h.1.false] at h1
      rw [hψout u₂ fun h => h.2.false] at h2
      have h3 := abs_lt.1 (hφδ u₁ (hKO (left_mem_Icc.2 h12.le)))
      have h4 := abs_lt.1 (hφδ u₂ (hKO (right_mem_Icc.2 h12.le)))
      rw [abs_lt]
      constructor <;> linarith
    · rw [hψout u hI]
      exact hφδ u hu
  -- the new parameter of the foot
  set Λ : ℝ → ℝ := fun u => 1 + 2 * edgeStep u₁ u₂ u
  have hΛeq : ∀ u, u ∉ Ioo u₁ u₂ → Λ u = ν u := fun u hu => by
    rcases le_or_gt u u₁ with h | h
    · simp only [Λ, edgeStep_of_le h12 h, hνl u (by linarith)]
      norm_num
    · have h' : u₂ ≤ u := not_lt.1 fun h' => hu ⟨h, h'⟩
      simp only [Λ, edgeStep_of_ge h12 h', hνr u (by linarith)]
      norm_num
  have hνmem : ∀ u, ν u ∈ Icc (-1 : ℝ) 3 := fun u => by
    constructor
    · rw [← hνl (min u p) (min_le_right _ _)]
      exact hνmono (min_le_left _ _)
    · rw [← hνr (max u q) (le_max_right _ _)]
      exact hνmono (le_max_left _ _)
  have hseg : ∀ u, uIcc (ν u) (Λ u) ⊆ Icc (-1 : ℝ) 3 := fun u => uIcc_subset_Icc (hνmem u) (by
    obtain ⟨h1, h2⟩ := edgeStep_mem u₁ u₂ u
    constructor <;> simp only [Λ] <;> linarith)
  have hK : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (G ∘ γ) := G.contMDiff.comp hγ
  have hKi : ∀ s r, (G ∘ γ) s = (G ∘ γ) r → ∃ k : ℤ, r = s + k := fun s r he =>
    hγi s r (G.injective he)
  have hvel : ∀ s, curveVelocity (G ∘ γ) s ≠ 0 := fun s h0 => by
    refine hγ' s ((G.mfderivToContinuousLinearEquiv (by simp) (γ s)).injective
      (Eq.trans ?_ (map_zero _).symm))
    have hc' := mfderiv_comp s (G.mdifferentiable (by simp) (γ s))
      (hγ.mdifferentiableAt (x := s) (by simp))
    exact ((congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) hc').symm).trans h0
  have hout : ∀ r ∈ Ico u₀ (u₀ + 1), r ∉ O → G (γ r) = γ r := fun r hr hrO =>
    hfix r hr fun h => hrO ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨k, hk, hkO, hkout⟩ := exists_isotopic_embedded_height (γ := G ∘ γ) hh hΘs hΘ hK
    (hper.comp G) hKi hvel isOpen_Ioo ordConnected_Ioo hOw hKO hD hDt hD' hφ.contDiffOn
    hψs.contDiffOn (fun u hu => (hφδ u hu).le) (fun u hu => (hψδ u hu).le) hν.contDiffOn
    ((contDiff_const.add (contDiff_const.mul (contDiff_edgeStep u₁ u₂))).contDiffOn)
    (fun u _ v _ r hr s hs he => hDinj (hseg u hr) (hseg v hs) he) hbase
    (fun u _ => Monotone.deriv_nonneg hνmono)
    (fun u hu => by
      have hd := (((contDiff_edgeStep u₁ u₂).differentiable (by simp) u).hasDerivAt.const_mul
        (2 : ℝ)).const_add (1 : ℝ)
      rw [show deriv Λ u = _ from hd.deriv]
      exact mul_pos two_pos (deriv_edgeStep_pos hu))
    (fun u hu v hv h1 h2 => by
      obtain ⟨k, hk⟩ := hγi u v (G.injective
        (show G (γ u) = G (γ v) by rw [hbase u hu, hbase v hv, h1, h2]))
      exact eq_of_eq_add_int hk (by linarith [(hOw hu).1, (hOw hv).2])
        (by linarith [(hOw hu).2, (hOw hv).1]))
    himm (fun u _ hu => ⟨hψout u hu, hΛeq u hu⟩)
    (fun u hu r hr hrO hv s hs he => by
      simp only [comp_apply, hout r hr hrO] at hv he
      refine hoff r hr hrO ?_ s (hseg u hs) he
      obtain ⟨h3, h4⟩ := abs_lt.1 (hφδ u (hKO hu))
      obtain ⟨h5, h6⟩ := abs_lt.1 (hψδ u (hKO hu))
      rw [mem_uIcc] at hv
      rw [abs_lt]
      rcases hv with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> constructor <;> linarith)
  have hiso : Homeomorph.IsotopicThrough ⊤ (G.trans k).toHomeomorph 1 := by
    have h1 := hk.mul hG
    rw [mul_one] at h1
    exact h1
  have hheq : ∀ u ∈ O, h (k (G (γ u))) = T + ψ u := fun u hu => by
    rw [show k (G (γ u)) = _ from hkO u hu, hΘ.height_of_eq (hψδ u hu).le (hDt _)]
  obtain ⟨hfin', hlt⟩ := pairWidth_lt_of_no_extremum (g := h ∘ γ) (g' := h ∘ (G.trans k) ∘ γ) hext
    (hper.comp h) ((hper.comp _).comp h) (isCompact_Icc (a := u₁) (b := u₂))
    (fun u hu => hwinO u (hKO hu))
    (fun u hu hu' => by
      show h (k (G (γ u))) = h (γ u)
      by_cases huO : u ∈ O
      · rw [hheq u huO, hψout u fun h => hu' (Ioo_subset_Icc_self h),
          ← hΘ.height_of_eq (hφδ u huO).le (hDt (ν u)), ← hbase u huO,
          hfix u hu fun h => hu' ⟨by linarith [h.1], by linarith [h.2]⟩]
      · rw [show k (G (γ u)) = _ from hkout u hu huO]
        exact congrArg h (hout u hu huO))
    (show m ∈ Icc u₁ u₂ from ⟨by linarith [hm.1], by linarith [hm.2]⟩)
    (show n ∈ Icc u₁ u₂ from ⟨by linarith [hn.1], by linarith [hn.2]⟩)
    hme hne hmn
    fun u hu hext' => by
      have hev : h ∘ (G.trans k) ∘ γ =ᶠ[𝓝 u] fun r => T + ψ r :=
        eventually_of_mem (isOpen_Ioo.mem_nhds (hKO hu)) hheq
      have h0 := hext'.deriv_eq_zero
      rw [hev.deriv_eq, deriv_const_add] at h0
      exact (hψ' u hu).ne h0
  refine ⟨G.trans k, hiso, hfin', hlt, fun s => ?_⟩
  set v := inWindow u₀ s
  have hvI : v ∈ Ico u₀ (u₀ + 1) := inWindow_mem u₀ s
  rw [← apply_inWindow hper u₀ s]
  show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (k (G (γ v))) ≠ 0
  by_cases hvO : v ∈ O
  · refine hΘ.mfderiv_ne_zero hh hΘs ?_
    rw [hheq v hvO, add_sub_cancel_left]
    exact hψδ v hvO
  · rw [show k (G (γ v)) = _ from hkout v hvI hvO, show (G ∘ γ) v = γ v from hout v hvI hvO]
    exact hreg v

end Manifold3.SeifertIsotopy.Thin
