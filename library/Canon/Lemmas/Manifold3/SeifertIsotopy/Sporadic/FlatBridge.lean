/-
A bridge whose foot runs along the projection of the arc.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LayeredStretch
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.ArcChart
import Mathlib.Topology.Separation.Connected

/-!
# A flat bridge

A bridge in coordinates along a returning arc lies in a slab with a flow that keeps the knot. Sliding
it along the layers of the slab leaves its height as it is and makes its foot run once along the
projection of the arc, so the foot is embedded.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_isotopic_flatten`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {h : M → ℝ} {Θ : ℝ → M → M} {t T c d : ℝ}

/-- **A curve of the band in coordinates of an arc is flattened.** The knot moved by `f` runs on
`[p, q]` along `a (C (y, τ))` within the slab and elsewhere either stays or has other heights.
An isotopy leaves the height and the rest and makes the foot on the level `T` the projection of the
arc run through by `y`. -/
theorem exists_isotopic_flatten (B : IsBandMap γ α a) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    {C : ℝ × ℝ → ℝ × ℝ} {δ : ℝ} (hC : IsArcChart (h ∘ a) t C δ) (hΘ : IsKnotFlow h γ Θ c d)
    (hfin : ∀ v ∈ Icc c d, (range γ ∩ h ⁻¹' {v}).Finite) (ht : t ∈ Icc c d)
    (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) {y τ : ℝ → ℝ} (hy : ContDiff ℝ ∞ y) (hτ : ContDiff ℝ ∞ τ)
    {u₀ p q η : ℝ} (hpq : p < q) (hη : 0 < η) (hOw : Ioo (p - η) (q + η) ⊆ Ioo u₀ (u₀ + 1))
    (hnear' : ∀ u ∈ Ioo (p - η) (q + η), f (γ u) = a (C (y u, τ u)) ∧ |τ u| ≤ δ)
    (hslab : ∀ u ∈ Ioo (p - η) (q + η), t + τ u ∈ Icc c d)
    (hend : ∀ u ∈ Ioo (p - η) (q + η), u ∉ Ioo p q → f (γ u) = γ u)
    (hout : ∀ r ∈ Ico u₀ (u₀ + 1), r ∉ Ioo (p - η) (q + η) →
      f (γ r) = γ r ∨ ∀ u ∈ Icc p q, h (f (γ r)) ≠ t + τ u)
    (hymono : StrictMonoOn y (Icc p q)) (hyp : ∀ u ≤ p, y u = -1) (hyq : ∀ u, q ≤ u → y u = 1)
    (hyd : ∀ u ∈ Ioo p q, 0 < deriv y u)
    (hne : ∀ u ∈ Icc p q, u ∈ Ioo p q ∨ deriv τ u ≠ 0) :
    ∃ g : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ g.toHomeomorph 1 ∧
      (∀ u ∈ Ioo (p - η) (q + η), h (g (f (γ u))) = t + τ u ∧
        g (f (γ u)) = Θ (t + τ u - T) (levelProj h Θ T (a (C (y u, 0))))) ∧
      (∀ u ∈ Ioo (p - η) (q + η), u ∉ Ioo p q → g (f (γ u)) = γ u) ∧
      ∀ u ∈ Ico u₀ (u₀ + 1), u ∉ Ioo (p - η) (q + η) → g (f (γ u)) = f (γ u) := by
  set O := Ioo (p - η) (q + η)
  have hKO : Icc p q ⊆ O := Icc_subset_Ioo (by linarith) (by linarith)
  have hyI : ∀ u, y u ∈ Icc (-1 : ℝ) 1 := fun u => by
    rcases le_or_gt u p with h1 | h1
    · rw [hyp u h1]; norm_num
    rcases le_or_gt q u with h2 | h2
    · rw [hyq u h2]; norm_num
    · exact ⟨(hyp p le_rfl).ge.trans (hymono (left_mem_Icc.2 hpq.le) ⟨h1.le, h2.le⟩ h1).le,
        (hymono ⟨h1.le, h2.le⟩ (right_mem_Icc.2 hpq.le) h2).le.trans (hyq q le_rfl).le⟩
  have hyin : ∀ u ∈ Ioo p q, y u ∈ Ioo (-1 : ℝ) 1 := fun u hu =>
    ⟨(hyp p le_rfl).ge.trans_lt (hymono (left_mem_Icc.2 hpq.le) (Ioo_subset_Icc_self hu) hu.1),
      (hymono (Ioo_subset_Icc_self hu) (right_mem_Icc.2 hpq.le) hu.2).trans_le (hyq q le_rfl).le⟩
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  set X : ℝ → ℝ → M := fun r u => a (C (y u, (1 - r) * τ u))
  set S : ℝ → ℝ → M := fun s u => Θ (σ s * τ u) (X (σ s) u)
  have hscale : ∀ r ∈ Icc (0 : ℝ) 1, ∀ u ∈ O, |(1 - r) * τ u| ≤ δ ∧
      h (X r u) = t + (1 - r) * τ u ∧ h (X r u) ∈ Icc c d ∧
      h (X r u) + r * τ u ∈ Icc c d ∧ h (Θ (r * τ u) (X r u)) = t + τ u := by
    intro r hr u hu
    obtain ⟨h1, h2⟩ := hslab u hu
    have h3 : |(1 - r) * τ u| ≤ δ := by
      rw [abs_mul, abs_of_nonneg (by linarith [hr.2])]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hr.1])).trans (hnear' u hu).2
    have h4 : h (X r u) = t + (1 - r) * τ u := hC.height (y u) (hyI u) _ h3
    have h5 : h (X r u) ∈ Icc c d := by
      rw [h4]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left ht.1 hr.1,
        mul_le_mul_of_nonneg_left ht.2 hr.1, mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hr.2),
        mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hr.2)]
    have h6 : h (X r u) + r * τ u ∈ Icc c d := by
      rw [h4]
      constructor <;> linarith
    refine ⟨h3, h4, h5, h6, ?_⟩
    rw [hΘ.height _ _ h5 h6, h4]
    ring
  have hSσ : ∀ s u, S s u = Θ (σ s * τ u) (X (σ s) u) := fun _ _ => rfl
  -- the ends move along the knot, so not at all
  have hside : ∀ u, u ∉ Ioo p q → y u = -1 ∨ y u = 1 := fun u hu' => by
    rcases le_or_gt u p with h1 | h1
    · exact Or.inl (hyp u h1)
    · exact Or.inr (hyq u (not_lt.1 fun h2 => hu' ⟨h1, h2⟩))
  have hX0 : ∀ r u, u ∉ Ioo p q → X r u ∈ range γ := fun r u hu' => by
    have h1 : ∀ z : ℝ × ℝ, z.1 = 1 ∨ z.1 = -1 → a z ∈ range γ := by
      rintro ⟨x, θ⟩ (rfl | rfl)
      · obtain ⟨c', hc'⟩ := B.right_edge
        exact ⟨_, (hc' θ).symm⟩
      · exact ⟨_, (B.left_edge θ).symm⟩
    refine h1 _ ?_
    show (C (y u, (1 - r) * τ u)).1 = 1 ∨ (C (y u, (1 - r) * τ u)).1 = -1
    rw [hC.fst_end _ _ (hside u hu')]
    rcases hside u hu' with h | h <;> rw [h]
    exacts [(abs_eq zero_le_one).1 hC.start, (abs_eq zero_le_one).1 hC.finish]
  have hfix : ∀ s, ∀ u ∈ O, u ∉ Ioo p q → S s u = γ u := by
    intro s u hu hu'
    have hpath : ContinuousOn (fun r : ℝ => Θ (r * τ u) (X r u)) (Icc 0 1) :=
      (hΘ.smooth.continuous.comp ((continuous_id.mul continuous_const).prodMk
        (B.smooth.continuous.comp (hC.smooth.continuous.comp (continuous_const.prodMk
          ((continuous_const.sub continuous_id).mul continuous_const)))))).continuousOn
    have hsub : (fun r : ℝ => Θ (r * τ u) (X r u)) '' Icc 0 1 ⊆
        range γ ∩ h ⁻¹' {t + τ u} := by
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨r', hr'⟩ := hX0 r u hu'
      obtain ⟨-, -, h5, h6, h7⟩ := hscale r hr u hu
      refine ⟨?_, h7⟩
      show Θ (r * τ u) (X r u) ∈ range γ
      rw [← hr'] at h5 h6 ⊢
      exact hΘ.knot _ _ h5 h6
    have hsing : ((fun r : ℝ => Θ (r * τ u) (X r u)) '' Icc 0 1).Subsingleton := by
      by_contra hne
      refine IsPreconnected.infinite_of_nontrivial (isPreconnected_Icc.image _ hpath)
        (not_subsingleton_iff.1 hne) ((hfin _ ?_).subset hsub)
      exact hslab u hu
    rw [hSσ, hsing (mem_image_of_mem _ (hσ s)) (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)),
      zero_mul, hΘ.map_zero, ← hend u hu hu', (hnear' u hu).1]
    simp [X]
  have hoff' : ∀ s, ∀ u ∈ Ioo p q, S s u ∉ range γ := fun s u hu hm' => by
    obtain ⟨h3, h4, h5, h6, h7⟩ := hscale _ (hσ s) u (hKO (Ioo_subset_Icc_self hu))
    obtain ⟨r, hr⟩ := hm'
    rw [hSσ] at hr
    rw [← hr] at h7
    have h9 : h (γ r) ∈ Icc c d := by
      rw [h7]
      exact hslab u (hKO (Ioo_subset_Icc_self hu))
    have h10 := hΘ.knot (-(σ s * τ u)) r h9 (by rw [h7]; rw [h4] at h5; convert h5 using 1; ring)
    rw [hr, ← hΘ.map_add, neg_add_cancel, hΘ.map_zero] at h10
    exact B.interior_off _ (hC.inside _ (hyin u hu) _) h10
  have hwi : ∀ u ∈ O, ∀ v ∈ Ico u₀ (u₀ + 1), γ u = γ v → u = v := fun u hu v hv he => by
    obtain ⟨k, hk⟩ := B.knot_injective u v he
    exact eq_of_eq_add_int hk (by linarith [(hOw hu).1, hv.2]) (by linarith [(hOw hu).2, hv.1])
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (S s) O := by
    intro s _ u hu v hv he
    by_cases hu' : u ∈ Ioo p q <;> by_cases hv' : v ∈ Ioo p q
    · obtain ⟨h3, -, -, -, h7⟩ := hscale _ (hσ s) u hu
      obtain ⟨k3, -, -, -, k7⟩ := hscale _ (hσ s) v hv
      have hτeq : τ u = τ v := by
        have := congrArg h he
        rw [hSσ, hSσ, h7, k7] at this
        linarith
      rw [hSσ, hSσ, hτeq] at he
      have h8 := congrArg (Θ (-(σ s * τ v))) he
      rw [← hΘ.map_add, ← hΘ.map_add, neg_add_cancel, hΘ.map_zero, hΘ.map_zero] at h8
      obtain ⟨k, hk⟩ := B.interior_injective (C (y v, (1 - σ s) * τ v)) (C (y u, (1 - σ s) * τ u))
        (hC.inside _ (hyin v hv') _) (hC.inside _ (hyin u hu') _) h8.symm
      exact hymono.injOn (Ioo_subset_Icc_self hu') (Ioo_subset_Icc_self hv')
        (hC.injOn _ (hyI u) _ (hyI v) _ _ h3 k3 k hk).1
    · exact absurd ⟨v, (hfix s v hv hv').symm.trans he.symm⟩ (hoff' s u hu')
    · exact absurd ⟨u, (hfix s u hu hu').symm.trans he⟩ (hoff' s v hv')
    · rw [hfix s u hu hu', hfix s v hv hv'] at he
      exact hwi u hu v (Ioo_subset_Ico_self (hOw hv)) he
  have hSs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ => S p.1 p.2 :=
    hΘ.smooth.comp ((((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (hτ.comp contDiff_snd)).contMDiff).prodMk (B.smooth.comp
        (hC.smooth.comp ((hy.comp contDiff_snd).prodMk
          ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
            (hτ.comp contDiff_snd)))).contMDiff))
  have himm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc p q, curveVelocity (S s) u ≠ 0 := by
    intro s _ u hu h0
    have hSd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (S s) u :=
      ((hSs.comp (contDiff_const.prodMk contDiff_id).contMDiff).contMDiffAt).mdifferentiableAt
        (by simp)
    by_cases hd0' : deriv τ u = 0
    · have hm : u ∈ Ioo p q := (hne u hu).resolve_right fun hne' => hne' hd0'
      set r := σ s
      set k : ℝ → ℝ × ℝ := fun v => (y v, (1 - r) * τ v)
      set Γ : ℝ × (ℝ × ℝ) → M := fun p => Θ p.1 (a (C p.2))
      have hΓ : MDifferentiableAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 3) Γ (r * τ u, k u) :=
        ((hΘ.smooth.comp ((contDiff_fst.contMDiff).prodMk (B.smooth.comp
          (hC.smooth.comp contDiff_snd).contMDiff))).contMDiffAt).mdifferentiableAt (by simp)
      have hyd' := (hy.differentiable (by simp) u).hasDerivAt
      have hτd' := (hτ.differentiable (by simp) u).hasDerivAt
      rw [hd0'] at hτd'
      have h1 : HasDerivAt (fun v => (r * τ v, k v))
          ((0 : ℝ), ((deriv y u, 0) : ℝ × ℝ)) u :=
        ((hτd'.const_mul r).congr_deriv (mul_zero r)).prodMk
          (hyd'.prodMk ((hτd'.const_mul (1 - r)).congr_deriv (mul_zero _)))
      have h2 : HasDerivAt (fun v => (r * τ u, ((y v, (1 - r) * τ u) : ℝ × ℝ)))
          ((0 : ℝ), ((deriv y u, 0) : ℝ × ℝ)) u :=
        (hasDerivAt_const u _).prodMk (hyd'.prodMk (hasDerivAt_const u _))
      have e1 := curveVelocity_comp (Φ := Γ) (k := fun v => (r * τ v, k v)) hΓ h1
      have e2 := curveVelocity_comp (Φ := Γ)
        (k := fun v => (r * τ u, ((y v, (1 - r) * τ u) : ℝ × ℝ))) hΓ h2
      have h3 : curveVelocity (fun v => Θ (r * τ u) (a (C (y v, (1 - r) * τ u)))) u = 0 :=
        (e2.trans e1.symm).trans h0
      -- undo the flow
      set g : ℝ → M := fun v => a (C (y v, (1 - r) * τ u))
      have hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) g u :=
        ((B.smooth.comp (hC.smooth.comp (hy.prodMk contDiff_const)).contMDiff).contMDiffAt
          ).mdifferentiableAt (by simp)
      have hΨ : MDifferentiableAt (𝓡 3) (𝓡 3) (fun x => Θ (r * τ u) x) (g u) :=
        ((hΘ.smooth.comp (contMDiff_const.prodMk contMDiff_id)).contMDiffAt).mdifferentiableAt
          (by simp)
      have hΨ' : MDifferentiableAt (𝓡 3) (𝓡 3) (fun x => Θ (-(r * τ u)) x) (Θ (r * τ u) (g u)) :=
        ((hΘ.smooth.comp (contMDiff_const.prodMk contMDiff_id)).contMDiffAt).mdifferentiableAt
          (by simp)
      have hz : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun v => Θ (r * τ u) (g v)) u = 0 :=
        ContinuousLinearMap.ext_ring (h3.trans rfl)
      have hgz : curveVelocity g u = 0 := by
        have hcomp := hΨ'.hasMFDerivAt.comp u (hΨ.comp u hg).hasMFDerivAt
        rw [show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((fun x => Θ (r * τ u) x) ∘ g) u = 0 from hz,
          ContinuousLinearMap.comp_zero] at hcomp
        have he : ((fun x => Θ (-(r * τ u)) x) ∘ (fun x => Θ (r * τ u) x) ∘ g) = g :=
          funext fun v => by simp [← hΘ.map_add, hΘ.map_zero]
        show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g u (1 : ℝ) = 0
        rw [← he, hcomp.mfderiv]
        rfl
      have hym : y u ∈ Icc (-1 : ℝ) 1 := hyI u
      have hτm : |(1 - r) * τ u| ≤ δ := (hscale r (hσ s) u (hKO hu)).1
      have hdC : HasDerivAt (fun v => C (y v, (1 - r) * τ u))
          (fderiv ℝ C (y u, (1 - r) * τ u) (deriv y u, 0)) u :=
        ((hC.smooth.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt u
          (hyd'.prodMk (hasDerivAt_const u _))
      have h4 := (curveVelocity_comp (Φ := a) (B.smooth.mdifferentiableAt (by simp)) hdC).symm.trans
        hgz
      have h5 := B.immersed _ (le_of_lt (hC.inside _ (hyin u hm) _)) (h4.trans (map_zero _).symm)
      have h6 := hC.immersed _ hym _ hτm (h5.trans (map_zero _).symm)
      exact (hyd u hm).ne' (Prod.ext_iff.1 h6).1
    · have hz : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (S s) u = 0 := ContinuousLinearMap.ext_ring (h0.trans rfl)
      have hcomp := ((hh.mdifferentiableAt (x := S s u) (by simp)).hasMFDerivAt).comp u
        hSd.hasMFDerivAt
      rw [hz, ContinuousLinearMap.comp_zero] at hcomp
      have hF : HasFDerivAt (h ∘ S s) (0 : ℝ →L[ℝ] ℝ) u := hasMFDerivAt_iff_hasFDerivAt.1 hcomp
      have hd0 : HasDerivAt (h ∘ S s) 0 u := by simpa using hF.hasDerivAt
      have hev : h ∘ S s =ᶠ[𝓝 u] fun v => t + τ v :=
        eventually_of_mem (isOpen_Ioo.mem_nhds (hKO hu)) fun v hv =>
          (hscale _ (hσ s) v hv).2.2.2.2
      have hd1 := (hd0.congr_of_eventuallyEq hev.symm).deriv
      rw [deriv_const_add] at hd1
      exact hd0' hd1
  -- move the knot with the first bridge
  have hB' : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (f ∘ γ) := f.contMDiff.comp B.knot_smooth
  have hvel : ∀ s, curveVelocity (f ∘ γ) s ≠ 0 := fun s h0 => by
    refine B.knot_immersed s ((f.mfderivToContinuousLinearEquiv (by simp) (γ s)).injective
      (Eq.trans ?_ (map_zero _).symm))
    have hc' := mfderiv_comp s (f.mdifferentiable (by simp) (γ s))
      (B.knot_smooth.mdifferentiableAt (x := s) (by simp))
    exact ((congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) hc').symm).trans h0
  have hoffK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc p q, ∀ r ∈ Ico u₀ (u₀ + 1), r ∉ O →
      S s u ≠ (f ∘ γ) r := by
    intro s _ u hu r hr hrO he
    rcases hout r hr hrO with hfr | hfr
    · rw [comp_apply, hfr] at he
      by_cases hu' : u ∈ Ioo p q
      · exact hoff' s u hu' ⟨r, he.symm⟩
      · rw [hfix s u (hKO hu) hu'] at he
        exact hrO (hwi u (hKO hu) r hr he ▸ hKO hu)
    · refine hfr u hu ?_
      rw [show h (f (γ r)) = h (S s u) from congrArg h he.symm]
      exact (hscale _ (hσ s) u (hKO hu)).2.2.2.2
  obtain ⟨g, hg, hgO, hgout⟩ := exists_isotopic_movingStretch (γ := f ∘ γ) hB'
    (B.knot_period.comp f) (fun s r he => B.knot_injective s r (f.injective he)) hvel
    isOpen_Ioo isCompact_Icc hKO hOw hSs.contMDiffOn
    (fun s u hu hu' => (hfix s u hu fun h => hu' (Ioo_subset_Icc_self h)).trans
      (hend u hu fun h => hu' (Ioo_subset_Icc_self h)).symm)
    (fun u hu => by simp [S, σ, X, hΘ.map_zero, Real.smoothTransition.zero_of_nonpos le_rfl,
      (hnear' u hu).1]) hinj hoffK himm
  refine ⟨g, hg, fun u hu => ?_, fun u hu hu' => ?_, fun u hu huO => hgout u hu huO⟩
  · have hlast : g (f (γ u)) = Θ (τ u) (a (C (y u, 0))) := by
      have h1 := hgO u hu
      simpa [S, σ, X, Real.smoothTransition.one_of_one_le le_rfl] using h1
    have hw : h (a (C (y u, 0))) = t := by
      have := hC.height (y u) (hyI u) 0 (by simpa using hC.pos.le)
      rw [comp_apply, add_zero] at this
      exact this
    refine ⟨?_, ?_⟩
    · have := (hscale _ (right_mem_Icc.2 zero_le_one) u hu).2.2.2.2
      simpa [X, hlast] using this
    · rw [hlast, levelProj, hw, ← hΘ.map_add]
      congr 1
      ring
  · rw [show g (f (γ u)) = S 1 u from hgO u hu, hfix 1 u hu hu']

end Manifold3.SeifertIsotopy.Thin
