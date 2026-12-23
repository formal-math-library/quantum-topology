/-
Almost every small motion makes a height Morse on knot and band.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.GeneralPosition.Crossing
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Morse functions on knot and band

A family which varies the height with every differential at regular points makes, for almost
every small parameter, every zero of the differential of the height along an immersed map a
regular zero, also when only points of a submanifold of the domain are considered.  So the height
becomes Morse on knot and band and regular on the edges of the band.

## Main results

* `Manifold3.SeifertIsotopy.Thin.eventually_regular_critical_of_jets`
* `Manifold3.SeifertIsotopy.Thin.IsGenericFamily.eventually_regular_critical`
* `Manifold3.SeifertIsotopy.Thin.IsGenericFamily.eventually_morse`
-/

open Set Function Filter Topology MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- An injective linear map pulls every functional back from the model of space. -/
theorem exists_comp_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {A : V →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hA : Injective A) (ℓ : V →L[ℝ] ℝ) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, φ.comp A = ℓ := by
  obtain ⟨L, hL⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hA)
  exact ⟨ℓ.comp L.toContinuousLinearMap,
    ContinuousLinearMap.ext fun u => congrArg ℓ (DFunLike.congr_fun hL u)⟩

/-- A bilinear form of the plane has trivial kernel exactly when it is onto the functionals. -/
theorem surjective_iff_nondegenerate (D : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) :
    Surjective D ↔ ∀ u, u ≠ 0 → ∃ v, D u v ≠ 0 := by
  have hfin : finrank ℝ (ℝ × ℝ) = finrank ℝ (ℝ × ℝ →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (ℝ × ℝ →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).finrank_eq,
      Module.finrank_linearMap_self]
  refine Iff.trans (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := D.toLinearMap)).symm ⟨fun h u hu => ?_, fun h => ?_⟩
  · by_contra! hv
    exact hu ((map_eq_zero_iff D.toLinearMap h).1 (ContinuousLinearMap.ext hv))
  · refine (injective_iff_map_eq_zero D.toLinearMap).2 fun u hu => ?_
    by_contra hu0
    obtain ⟨v, hv⟩ := h u hu0
    exact hv (DFunLike.congr_fun hu v)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {P V W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] (μ : Measure P) [μ.IsAddHaarMeasure] {h : M → ℝ}
  {Φ : P → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- **Regular critical points of a family with jets.**  Only the jets at the points of the map are
used. -/
theorem eventually_regular_critical_of_jets (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hsm : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞ (fun p : P × M => Φ p.1 p.2))
    (hzero : Φ 0 = Diffeomorph.refl (𝓡 3) M ∞) {ψ : V → M} (hψ : ContMDiff 𝓘(ℝ, V) (𝓡 3) ∞ ψ) {j : W → V}
    (hj : ContDiff ℝ ∞ j) {K : Set W} (hK : IsCompact K)
    (hjets : ∀ w ∈ K, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (ψ (j w)) ≠ 0 →
      ∀ φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, ∃ e : P,
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => fderiv ℝ (fun v => h (Φ v y)) 0 e) (ψ (j w)) = φ)
    (h0 : ∀ w ∈ K, fderiv ℝ (h ∘ ψ) (j w) = 0 →
      (Injective (modelDeriv ψ (j w)) ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (ψ (j w)) ≠ 0) ∨
        Surjective (fderiv ℝ (fun w => fderiv ℝ (h ∘ ψ) (j w)) w)) :
    ∀ᶠ v in ae μ ⊓ 𝓝 0, ∀ w ∈ K, fderiv ℝ (h ∘ Φ v ∘ ψ) (j w) = 0 →
      Surjective (fderiv ℝ (fun w => fderiv ℝ (h ∘ Φ v ∘ ψ) (j w)) w) := by
  set G : P × V → ℝ := fun q => h (Φ q.1 (ψ q.2))
  have hG : ContDiff ℝ ∞ G := (hh.comp (hsm.comp (contDiff_fst.contMDiff.prodMk
    (hψ.comp contDiff_snd.contMDiff)))).contDiff
  have hG' : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right le_rfl
  have hslice : ∀ v x, fderiv ℝ (h ∘ Φ v ∘ ψ) x =
      (fderiv ℝ G (v, x)).comp (ContinuousLinearMap.inr ℝ P V) := fun v x =>
    (((hG.differentiable (by simp)) (v, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right v x)).fderiv
  set F : P × W → V →L[ℝ] ℝ := fun q => (fderiv ℝ G (q.1, j q.2)).comp
    (ContinuousLinearMap.inr ℝ P V)
  set L : (P × V →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ V (P × V) ℝ).flip (ContinuousLinearMap.inr ℝ P V) with hLdef
  have hFd : ∀ (q : P × W), HasFDerivAt F
      (L.comp ((fderiv ℝ (fderiv ℝ G) (q.1, j q.2)).comp
        ((ContinuousLinearMap.fst ℝ P W).prod
          ((fderiv ℝ j q.2).comp (ContinuousLinearMap.snd ℝ P W))))) q := fun q => by
    have h1 : HasFDerivAt (fun q : P × W => fderiv ℝ G (q.1, j q.2)) _ q :=
      HasFDerivAt.comp (g := fderiv ℝ G) q
        ((hG'.differentiable (by simp)) (q.1, j q.2)).hasFDerivAt
        (hasFDerivAt_fst.prodMk (((hj.differentiable (by simp)) q.2).hasFDerivAt.comp q
          hasFDerivAt_snd))
    exact L.hasFDerivAt.comp q h1
  have hF : ContDiff ℝ ∞ F :=
    (hG'.comp (contDiff_fst.prodMk (hj.comp contDiff_snd))).clm_comp contDiff_const
  have hFv : ∀ v, (fun w => fderiv ℝ (h ∘ Φ v ∘ ψ) (j w)) = fun w => F (v, w) :=
    fun v => funext fun w => hslice v (j w)
  have hFw : ∀ v w, fderiv ℝ (fun w => fderiv ℝ (h ∘ Φ v ∘ ψ) (j w)) w =
      (fderiv ℝ F (v, w)).comp (ContinuousLinearMap.inr ℝ P W) := fun v w => by
    rw [hFv]
    exact (((hF.differentiable (by simp)) (v, w)).hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right v w)).fderiv
  have h00 : h ∘ Φ 0 ∘ ψ = h ∘ ψ := by rw [hzero]; rfl
  have hev := eventually_surjective_of_zero μ isOpen_univ hF.contDiffOn hK (fun _ _ => mem_univ _)
    fun w hw hF0 => by
      have hz : fderiv ℝ (h ∘ ψ) (j w) = 0 := by rw [← h00, hslice]; exact hF0
      rcases h0 w hw hz with ⟨hinj, hreg⟩ | hs
      · intro ℓ
        obtain ⟨φ, hφ⟩ := exists_comp_eq hinj ℓ
        rcases eq_or_ne φ 0 with rfl | hφ0
        · exact ⟨0, by rw [_root_.map_zero, ← hφ, ContinuousLinearMap.zero_comp]⟩
        obtain ⟨e, he⟩ := hjets w hw hreg φ
        set g : M → ℝ := fun y => fderiv ℝ (fun v => h (Φ v y)) 0 e
        have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (ψ (j w)) := by
          by_contra hn
          exact hφ0 (he ▸ mfderiv_zero_of_not_mdifferentiableAt hn)
        refine ⟨(e, 0), ?_⟩
        rw [(hFd (0, w)).fderiv]
        ext y
        simp only [hLdef, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.compL_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', _root_.map_zero,
          ContinuousLinearMap.inr_apply]
        rw [(hG.contDiffAt.isSymmSndFDerivAt (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eq]
        have hgx : (fun x => fderiv ℝ G (0, x) (e, 0)) = g ∘ ψ := funext fun x => by
          refine Eq.symm ?_
          show fderiv ℝ (fun v => G (v, x)) 0 e = _
          have hv : HasFDerivAt (fun v => G (v, x))
              ((fderiv ℝ G (0, x)).comp (ContinuousLinearMap.inl ℝ P V)) 0 :=
            HasFDerivAt.comp (g := G) (0 : P) ((hG.differentiable (by simp)) ((0 : P), x)).hasFDerivAt
              (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : P) x)
          rw [hv.fderiv]
          rfl
        have hx : HasFDerivAt (fun x => fderiv ℝ G (0, x) (e, 0))
            ((ContinuousLinearMap.apply ℝ ℝ ((e, 0) : P × V)).comp
              ((fderiv ℝ (fderiv ℝ G) (0, j w)).comp (ContinuousLinearMap.inr ℝ P V))) (j w) :=
          (ContinuousLinearMap.apply ℝ ℝ ((e, 0) : P × V)).hasFDerivAt.comp (j w)
            (((hG'.differentiable (by simp)) ((0 : P), j w)).hasFDerivAt.comp (j w)
              (hasFDerivAt_prodMk_right (0 : P) (j w)))
        rw [hgx] at hx
        refine (DFunLike.congr_fun hx.fderiv y).symm.trans ?_
        rw [← mfderiv_eq_fderiv]
        refine (congrArg (fun A : V →L[ℝ] ℝ => A y)
          (mfderiv_comp (j w) hg (hψ.mdifferentiableAt (by simp)))).trans ?_
        show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (ψ (j w)) (modelDeriv ψ (j w) y) = ℓ y
        rw [he, ← hφ]
        rfl
      · rw [← h00, hFw] at hs
        exact Surjective.of_comp (g := ContinuousLinearMap.inr ℝ P W) hs
  filter_upwards [hev] with v hv w hw hd
  rw [hFw]
  exact hv w hw (by rw [← hd, hslice])

/-- **Regular critical points.** -/
theorem IsGenericFamily.eventually_regular_critical (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hΦ : IsGenericFamily h Φ) {ψ : V → M} (hψ : ContMDiff 𝓘(ℝ, V) (𝓡 3) ∞ ψ) {j : W → V}
    (hj : ContDiff ℝ ∞ j) {K : Set W} (hK : IsCompact K)
    (h0 : ∀ w ∈ K, fderiv ℝ (h ∘ ψ) (j w) = 0 →
      (Injective (modelDeriv ψ (j w)) ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (ψ (j w)) ≠ 0) ∨
        Surjective (fderiv ℝ (fun w => fderiv ℝ (h ∘ ψ) (j w)) w)) :
    ∀ᶠ v in ae μ ⊓ 𝓝 0, ∀ w ∈ K, fderiv ℝ (h ∘ Φ v ∘ ψ) (j w) = 0 →
      Surjective (fderiv ℝ (fun w => fderiv ℝ (h ∘ Φ v ∘ ψ) (j w)) w) :=
  eventually_regular_critical_of_jets μ hh hΦ.smooth hΦ.map_zero hψ hj hK
    (fun _ _ hx => hΦ.jets _ hx) h0

variable {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M}

/-- A knot is immersed, as a map of the line. -/
theorem IsBandMap.injective_modelDeriv (B : IsBandMap γ α a) (s : ℝ) :
    Injective (modelDeriv γ s) :=
  (injective_iff_map_eq_zero _).2 fun u hu => by
    by_contra hu0
    refine B.knot_immersed s ?_
    have : modelDeriv γ s 1 = 0 := by
      rw [← smul_right_inj hu0, ← map_smul, smul_eq_mul, mul_one, hu, smul_zero]
    exact this

/-- **Morse on knot and band.** -/
theorem IsGenericFamily.eventually_morse (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hΦ : IsGenericFamily h Φ) (B : IsBandMap γ α a) {ι : Type*} {c : ι → ℝ → M} {S : Finset M}
    (hA : AvoidsCritical h c S γ a)
    (hnd : ∀ i t, ∀ ψ : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ → ∀ z, ψ z = c i t →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (c i t) = 0 → IsTransverseMeeting (c i) ψ z t →
        ∀ u, u ≠ 0 → ∃ v, fderiv ℝ (fderiv ℝ (h ∘ ψ)) z u v ≠ 0) :
    ∀ᶠ v in ae μ ⊓ 𝓝 0,
      (∀ s, deriv (h ∘ Φ v ∘ γ) s = 0 → deriv (deriv (h ∘ Φ v ∘ γ)) s ≠ 0) ∧
        ∀ z : ℝ × ℝ, |z.1| ≤ 1 → fderiv ℝ (h ∘ Φ v ∘ a) z = 0 →
          |z.1| < 1 ∧ ∀ u, u ≠ 0 → ∃ w, fderiv ℝ (fderiv ℝ (h ∘ Φ v ∘ a)) z u w ≠ 0 := by
  have hedge : ∀ e θ : ℝ, |e| = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a (e, θ)) ≠ 0 := fun e θ he h0 =>
    (hA.band_crossing (e, θ) he.le h0).1.ne he
  have hI : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have e1 := hΦ.eventually_regular_critical μ hh B.knot_smooth (j := id) contDiff_id hI
    fun s _ _ => Or.inl ⟨B.injective_modelDeriv s, hA.knot_regular s⟩
  have e2 := hΦ.eventually_regular_critical μ hh B.smooth (j := id) contDiff_id
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hI) fun z hz _ => by
      by_cases hc : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z) = 0
      · obtain ⟨-, -, i, t, hit, htr⟩ := hA.band_crossing z (abs_le.2 hz.1) hc
        exact Or.inr ((surjective_iff_nondegenerate _).2
          (hnd i t a B.smooth z hit.symm (hit.symm ▸ hc) htr))
      · exact Or.inl ⟨B.immersed z (abs_le.2 hz.1), hc⟩
  have e3 : ∀ e : ℝ, |e| = 1 → ∀ᶠ v in ae μ ⊓ 𝓝 0, ∀ θ ∈ Icc (0 : ℝ) 1,
      fderiv ℝ (h ∘ Φ v ∘ a) (e, θ) ≠ 0 := fun e he => by
    refine (hΦ.eventually_regular_critical μ hh B.smooth (j := fun θ => (e, θ))
      (contDiff_prodMk_right e) hI fun θ _ _ =>
        Or.inl ⟨B.immersed _ he.le, hedge e θ he⟩).mono fun v hv θ hθ h0 => ?_
    refine not_surjective_of_finrank_lt (A := (fderiv ℝ
      (fun θ => fderiv ℝ (h ∘ Φ v ∘ a) (e, θ)) θ).toLinearMap) ?_ (hv θ hθ h0)
    rw [← (LinearMap.toContinuousLinearMap : (ℝ × ℝ →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).finrank_eq,
      Module.finrank_linearMap_self, Module.finrank_prod, Module.finrank_self]
    norm_num
  filter_upwards [e1, e2, e3 1 abs_one, e3 (-1) (by simp)] with v h1 h2 h3 h4
  refine ⟨fun s hs h0 => ?_, fun z hz hs => ?_⟩
  · set f := h ∘ Φ v ∘ γ
    have hp : Periodic f 1 := fun r => congrArg (fun x => h (Φ v x)) (B.knot_period r)
    have hp' : Periodic (fderiv ℝ f) 1 := fderiv_add_period hp
    have hp'' : Periodic (fderiv ℝ (fderiv ℝ f)) 1 := fderiv_add_period hp'
    set r := Int.fract s
    have hz : fderiv ℝ f r = 0 := by
      rw [apply_fract_of_periodic hp']
      exact ContinuousLinearMap.ext_ring hs
    obtain ⟨u, hu⟩ := h1 r ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ hz
      (ContinuousLinearMap.id ℝ ℝ)
    have hdd : fderiv ℝ (fderiv ℝ f) r 1 1 = 0 := by
      rw [apply_fract_of_periodic hp'', ← h0]
      have hd : HasFDerivAt (fun x => fderiv ℝ f x 1)
          ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp (fderiv ℝ (fderiv ℝ f) s)) s :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp s
          ((((((hh.comp ((Φ v).contMDiff.comp B.knot_smooth)).contDiff).fderiv_right
            (m := ∞) le_rfl).differentiable (by simp)) s).hasFDerivAt)
      show _ = deriv (deriv f) s
      rw [← fderiv_apply_one_eq_deriv]
      rw [show deriv f = fun x => fderiv ℝ f x 1 from funext fun x => fderiv_apply_one_eq_deriv.symm,
        hd.fderiv]
      rfl
    have h11 := DFunLike.congr_fun hu 1
    change fderiv ℝ (fderiv ℝ f) r u 1 = 1 at h11
    rw [show u = u • (1 : ℝ) by simp, map_smul, smul_apply, hdd, smul_zero] at h11
    exact zero_ne_one h11
  · obtain ⟨k, hk, hzI⟩ := exists_translate_mem z
    set z' : ℝ × ℝ := (z.1, z.2 - (k : ℝ))
    set f := h ∘ Φ v ∘ a
    have hper : Periodic f ((0, (k : ℝ)) : ℝ × ℝ) := fun w => by
      have e : ((k : ℤ) : ℝ × ℝ) * (0, 1) = (0, (k : ℝ)) := by ext <;> simp
      rw [← e]
      exact congrArg (fun x => h (Φ v x)) (B.period.int_mul k w)
    have hp' := fderiv_add_period hper
    have hp'' := fderiv_add_period hp'
    have hz0 : fderiv ℝ f z' = 0 := by rw [← hp' z', hk]; exact hs
    have hin : |z.1| < 1 := lt_of_le_of_ne hz fun h1' => by
      rcases (abs_eq zero_le_one).1 h1' with h | h
      · exact h3 _ hzI ((congrArg (fderiv ℝ f) (show (1, z.2 - (k : ℝ)) = z' from
          Prod.ext h.symm rfl)).trans hz0)
      · exact h4 _ hzI ((congrArg (fderiv ℝ f) (show (-1, z.2 - (k : ℝ)) = z' from
          Prod.ext h.symm rfl)).trans hz0)
    refine ⟨hin, (surjective_iff_nondegenerate _).1 ?_⟩
    rw [← hk, hp'' z']
    exact h2 z' ⟨abs_le.1 hz, hzI⟩ hz0

end Manifold3.SeifertIsotopy.Thin
