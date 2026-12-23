/-
Separating the critical values of a height on knot and band.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.GeneralPosition.Basic
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Separating critical values

A field with constant derivative of the height near each of finitely many regular points, which
vanishes near the critical set, has a flow which for small times shifts the values of the height
at these points independently and creates no critical point on knot or band.

## Main results

* `Manifold3.SeifertIsotopy.Thin.eventually_shift`
* `Manifold3.SeifertIsotopy.Thin.exists_shift_flow`
* `Manifold3.SeifertIsotopy.Thin.exists_separated`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- A regular zero is isolated. -/
theorem eventually_eq_of_zero {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V → F}
    {D : V →L[ℝ] F} {x : V} (hd : HasFDerivAt f D x) (hD : Injective D) (hx : f x = 0) :
    ∀ᶠ y in 𝓝 x, f y = 0 → y = x := by
  obtain ⟨C, -, hC⟩ := D.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hD)
  have h := hd.eventually_ne (c := f x) ⟨C, hC⟩
  filter_upwards [eventually_nhdsWithin_iff.1 h] with y hy h0
  by_contra hne
  exact hy hne (h0.trans hx.symm)

/-- Isolated points of a closed property are finite on a compact set. -/
theorem finite_setOf_of_isolated {V : Type*} [TopologicalSpace V] {K : Set V} (hK : IsCompact K)
    {Z : Set V} (hZ : IsClosed Z) (h : ∀ x ∈ Z, ∀ᶠ y in 𝓝 x, y ∈ Z → y = x) :
    (K ∩ Z).Finite := by
  obtain ⟨t, ht⟩ := (hK.inter_right hZ).elim_nhds_subcover (fun x => {y | y ∈ Z → y = x})
    fun x hx => h x hx.2
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht.2 hy)
  rw [hyx hy.2]
  exact hx

/-- **Small shifts.**  If near each critical point of a member the family adds a constant, the
critical points of nearby members on a compact set are the same, with shifted values. -/
theorem eventually_shift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : ℝ × V → ℝ}
    (hG : ContDiff ℝ ∞ G) {K : Set V} (hK : IsCompact K) {c : V → ℝ}
    (h0 : ∀ w ∈ K, fderiv ℝ (fun x => G (0, x)) w = 0 →
      (∀ᶠ q in 𝓝 ((0 : ℝ), w), G q = G (0, q.2) + c w * q.1) ∧
        ∀ᶠ x in 𝓝 w, fderiv ℝ (fun x => G (0, x)) x = 0 → x = w) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ w ∈ K, fderiv ℝ (fun x => G (ε, x)) w = 0 →
      fderiv ℝ (fun x => G (0, x)) w = 0 ∧
        fderiv ℝ (fderiv ℝ fun x => G (ε, x)) w = fderiv ℝ (fderiv ℝ fun x => G (0, x)) w ∧
          G (ε, w) = G (0, w) + c w * ε := by
  refine hK.eventually_forall_of_forall_eventually fun w hw => ?_
  by_cases hcrit : fderiv ℝ (fun x => G (0, x)) w = 0
  · obtain ⟨hev, hiso⟩ := h0 w hw hcrit
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hev
    obtain ⟨B', hB'sub, hB', hwB'⟩ := _root_.mem_nhds_iff.1 (inter_mem hB hiso)
    filter_upwards [prod_mem_nhds hA (hB'.mem_nhds hwB')] with q hq hc
    have he : (fun x => G (q.1, x)) =ᶠ[𝓝 q.2] fun x => G (0, x) + c w * q.1 := by
      filter_upwards [hB'.mem_nhds hq.2] with x hx
      exact hAB (mk_mem_prod hq.1 (hB'sub hx).1)
    have hd : fderiv ℝ (fun x => G (q.1, x)) =ᶠ[𝓝 q.2] fderiv ℝ fun x => G (0, x) := by
      filter_upwards [he.eventuallyEq_nhds] with x hx
      rw [hx.fderiv_eq, fderiv_add_const]
    have hc0 : fderiv ℝ (fun x => G (0, x)) q.2 = 0 := hd.eq_of_nhds ▸ hc
    refine ⟨hc0, hd.fderiv_eq, ?_⟩
    rw [he.eq_of_nhds, (hB'sub hq.2).2 hc0]
  · have hs : ∀ q : ℝ × V, fderiv ℝ (fun x => G (q.1, x)) q.2 =
        (fderiv ℝ G q).comp (ContinuousLinearMap.inr ℝ ℝ V) := fun q =>
      (((hG.differentiable (by simp)) q).hasFDerivAt.comp q.2
        (hasFDerivAt_prodMk_right q.1 q.2)).fderiv
    have hc : Continuous fun q => (fderiv ℝ G q).comp (ContinuousLinearMap.inr ℝ ℝ V) :=
      ((hG.continuous_fderiv (by simp))).clm_comp continuous_const
    filter_upwards [hc.continuousAt.eventually_ne (x := ((0 : ℝ), w))
      (by rw [← hs]; exact hcrit)] with q hq h
    exact absurd ((hs q).symm.trans h) hq

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {h : M → ℝ}

/-- **A shifting flow.**  Near finitely many regular points of an open set the height grows at
given rates, and the points outside the set and, with a neighbourhood, the critical points of the
height are fixed. -/
theorem exists_shift_flow (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (Q : Finset M)
    (hQ : ∀ p ∈ Q, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (n : M → ℝ) {W : Set M} (hW : IsOpen W)
    (hQW : ∀ p ∈ Q, p ∈ W) :
    ∃ Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => Θ q.1 q.2) ∧
      Θ 0 = Diffeomorph.refl (𝓡 3) M ∞ ∧
      (∀ p ∈ Q, ∀ᶠ q in 𝓝 ((0 : ℝ), p), h (Θ q.1 q.2) = h q.2 + n p * q.1) ∧
      (∀ x ∉ W, ∀ s, Θ s x = x) ∧
      ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0 → ∀ᶠ y in 𝓝 x, ∀ s, Θ s y = y := by
  classical
  set R := {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0}
  have hR : IsOpen R := Manifold.isOpen_setOf_mfderiv_ne_zero hh
  have hbasis : ∀ p : Q, ∃ f : SmoothBumpFunction (𝓡 3) (p : M),
      tsupport f ⊆ R ∩ W ∩ ((Q.erase p : Finset M) : Set M)ᶜ := fun p => by
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) (p : M)).mem_iff.1
      (((hR.inter hW).inter (Q.erase p).finite_toSet.isClosed.isOpen_compl).mem_nhds
        ⟨⟨hQ p p.2, hQW p p.2⟩, fun h => (Finset.mem_erase.1 h).1 rfl⟩)
    exact ⟨f, hf⟩
  choose f hf using hbasis
  set χ : M → ℝ := fun x => ∑ p : Q, n p * f p x
  have hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ :=
    contMDiff_finsetSum fun p _ => contMDiff_const.mul (f p).contMDiff
  set C : Set M := ⋃ p : Q, tsupport (f p)
  have hC : IsClosed C := isClosed_iUnion_of_finite fun p => isClosed_tsupport _
  have hCR : C ⊆ R := iUnion_subset fun p => (hf p).trans (inter_subset_left.trans inter_subset_left)
  obtain ⟨Y, hY, hY1⟩ := Manifold.exists_field_mfderiv_eq_one hh hC fun x hx => hCR hx
  obtain ⟨Θ, hΘ, hΘ0, hΘc, hΘadd, hΘfix, -, -⟩ := Manifold.exists_contMDiff_flow
    (v := fun x => χ x • Y x) (hχ.smul_section hY) hC.isCompact
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => by
      rw [show χ x = 0 from Finset.sum_eq_zero fun p _ => mul_eq_zero_of_right _
        (image_eq_zero_of_notMem_tsupport fun hp => hx (mem_iUnion.2 ⟨p, hp⟩)), zero_smul]
  let T : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := fun s =>
    { toFun := Θ s
      invFun := Θ (-s)
      left_inv := fun x => by rw [← hΘadd, neg_add_cancel, hΘ0]
      right_inv := fun x => by rw [← hΘadd, add_neg_cancel, hΘ0]
      contMDiff_toFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨T, hΘ, Diffeomorph.ext hΘ0, fun p hp => ?_, fun x hx s => hΘfix s x fun h => hx
    (iUnion_subset (fun p => (hf p).trans (inter_subset_left.trans inter_subset_right)) h),
      fun x hx => ?_⟩
  · have hN : ∀ᶠ y in 𝓝 p, χ y = n p ∧ y ∈ C := by
      have h1 : ∀ᶠ y in 𝓝 p, f ⟨p, hp⟩ y = 1 := (f ⟨p, hp⟩).eventuallyEq_one
      have h2 : ∀ q : Q, q ≠ ⟨p, hp⟩ → ∀ᶠ y in 𝓝 p, f q y = 0 := fun q hq => by
        refine notMem_tsupport_iff_eventuallyEq.1 fun hmem => (hf q hmem).2 ?_
        exact Finset.mem_erase.2 ⟨fun he => hq (Subtype.ext he.symm), hp⟩
      filter_upwards [h1, eventually_all.2 fun q => eventually_imp_distrib_left.2 (h2 q)]
        with y y1 y2
      refine ⟨?_, mem_iUnion.2 ⟨⟨p, hp⟩, subset_tsupport _ (by simp [mem_support, y1])⟩⟩
      simp only [χ]
      rw [Finset.sum_eq_single ⟨p, hp⟩ (fun q _ hq => by rw [y2 q hq, mul_zero])
        fun h => absurd (Finset.mem_univ _) h, y1, mul_one]
    have hc : Tendsto (fun q : ℝ × M => Θ q.1 q.2) (𝓝 (0, p)) (𝓝 p) :=
      hΘ.continuous.tendsto' _ _ (hΘ0 p)
    obtain ⟨A, hA, U, hU, hAU⟩ := mem_nhds_prod_iff.1 (hc.eventually hN)
    obtain ⟨r, hr, hrA⟩ := Metric.mem_nhds_iff.1 hA
    filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds 0 hr) hU] with q hq
    have hd : ∀ s ∈ Metric.ball (0 : ℝ) r,
        HasDerivAt (fun s => h (Θ s q.2) - n p * s) 0 s := fun s hs => by
      have h1 := Manifold.hasDerivAt_comp_of_hasMFDerivAt
        (hh.mdifferentiableAt (by simp)) (hΘc q.2 s)
      obtain ⟨hχs, hsC⟩ := hAU (mk_mem_prod (hrA hs) hq.2)
      have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (Θ s q.2) (χ (Θ s q.2) • Y (Θ s q.2)) = n p := by
        rw [map_smul, hY1 _ hsC, hχs]
        exact (smul_eq_mul (n p) (1 : ℝ)).trans (mul_one _)
      exact (h1.sub ((hasDerivAt_id s).const_mul (n p))).congr_deriv
        ((congrArg (fun t : ℝ => t - n p * 1) h2).trans (by ring))
    have := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℝ) r).isPreconnected
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s hs).deriv) hq.1 (Metric.mem_ball_self hr)
    show h (Θ q.1 q.2) = _
    simp only [hΘ0, mul_zero, sub_zero] at this
    linarith
  · filter_upwards [hC.isOpen_compl.mem_nhds fun hc => hCR hc hx] with y hy s
    exact hΘfix s y hy

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] in
/-- A family shifts the height of a map by a constant near a point. -/
theorem eventually_eq_add_of_tendsto {V : Type*} [TopologicalSpace V] {Θ : ℝ → M → M} {ψ : V → M}
    (hψ : Continuous ψ) (hΘ0 : ∀ x, Θ 0 x = x) {w : V} {r : ℝ}
    (h1 : ∀ᶠ q in 𝓝 ((0 : ℝ), ψ w), h (Θ q.1 q.2) = h q.2 + r * q.1) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), w), h (Θ q.1 (ψ q.2)) = h (Θ 0 (ψ q.2)) + r * q.1 := by
  filter_upwards [((continuous_fst.prodMk (hψ.comp continuous_snd)).tendsto
    ((0 : ℝ), w)).eventually h1] with q hq
  rw [hΘ0]
  exact hq

variable {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M}

/-- **Separated values**, by a diffeomorphism with any property shared by the small times of
every smooth family starting at the identity. -/
theorem exists_separated (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (B : IsBandMap γ α a) {ι : Type*}
    {c : ι → ℝ → M} {S : Finset M} (hA : AvoidsCritical h c S γ a)
    (hval : (h '' {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0}).Finite)
    (hγm : ∀ s, deriv (h ∘ γ) s = 0 → deriv (deriv (h ∘ γ)) s ≠ 0)
    (ham : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → fderiv ℝ (h ∘ a) z = 0 →
      |z.1| < 1 ∧ ∀ u, u ≠ 0 → ∃ v, fderiv ℝ (fderiv ℝ (h ∘ a)) z u v ≠ 0)
    {P : (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) → Prop} (hP : ∀ T : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => T q.1 q.2) →
      T 0 = Diffeomorph.refl (𝓡 3) M ∞ → ∀ᶠ s in 𝓝 (0 : ℝ), P (T s)) :
    ∃ T : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => T q.1 q.2) ∧
      T 0 = Diffeomorph.refl (𝓡 3) M ∞ ∧ AvoidsCritical h c S (T 1 ∘ γ) (T 1 ∘ a) ∧
      IsGeneralPosition h (T 1 ∘ γ) (T 1 ∘ a) ∧ P (T 1) := by
  classical
  have hgs : ContDiff ℝ ∞ (h ∘ γ) := (hh.comp B.knot_smooth).contDiff
  have has : ContDiff ℝ ∞ (h ∘ a) := (hh.comp B.smooth).contDiff
  set Kb : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 with hKb
  have hKbc : IsCompact Kb := isCompact_Icc.prod isCompact_Icc
  -- critical points are isolated
  have hDf : ∀ f : ℝ → ℝ, ∀ s, deriv f s = fderiv ℝ f s 1 :=
    fun f s => fderiv_apply_one_eq_deriv.symm
  have hisoγ : ∀ s, fderiv ℝ (h ∘ γ) s = 0 → ∀ᶠ r in 𝓝 s, fderiv ℝ (h ∘ γ) r = 0 → r = s := by
    intro s hs
    refine eventually_eq_of_zero (((hgs.fderiv_right (m := ∞) le_rfl).differentiable (by simp))
      s).hasFDerivAt ((injective_iff_map_eq_zero _).2 fun u hu => ?_) hs
    by_contra hu0
    refine hγm s (by rw [hDf, hs]; rfl) ?_
    have hd : HasFDerivAt (deriv (h ∘ γ))
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp (fderiv ℝ (fderiv ℝ (h ∘ γ)) s)) s :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp s
        (((hgs.fderiv_right (m := ∞) le_rfl).differentiable
          (by simp)) s).hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun r => hDf _ r)
    have h1 : fderiv ℝ (fderiv ℝ (h ∘ γ)) s 1 = u⁻¹ • fderiv ℝ (fderiv ℝ (h ∘ γ)) s u := by
      rw [← map_smul, smul_eq_mul, inv_mul_cancel₀ hu0]
    rw [hDf, hd.fderiv, ContinuousLinearMap.comp_apply, h1, hu, smul_zero, map_zero]
  have hisoa : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → fderiv ℝ (h ∘ a) z = 0 →
      ∀ᶠ w in 𝓝 z, fderiv ℝ (h ∘ a) w = 0 → w = z := fun z hz h0 =>
    eventually_eq_of_zero (((has.fderiv_right (m := ∞) le_rfl).differentiable (by simp))
      z).hasFDerivAt ((injective_iff_map_eq_zero _).2 fun u hu => by
        by_contra hu0
        obtain ⟨v, hv⟩ := (ham z hz h0).2 u hu0
        exact hv (DFunLike.congr_fun hu v)) h0
  have hfinγ : (Icc (0 : ℝ) 1 ∩ {s | fderiv ℝ (h ∘ γ) s = 0}).Finite :=
    finite_setOf_of_isolated isCompact_Icc
      (isClosed_eq (hgs.continuous_fderiv (by simp)) continuous_const) hisoγ
  have hfina : (Kb ∩ {z | fderiv ℝ (h ∘ a) z = 0}).Finite := by
    refine (finite_setOf_of_isolated hKbc
      (((isClosed_eq (has.continuous_fderiv (by simp)) continuous_const :
        IsClosed {z | fderiv ℝ (h ∘ a) z = 0})).inter
          (isClosed_le continuous_fst.abs continuous_const : IsClosed {z : ℝ × ℝ | |z.1| ≤ 1}))
      fun z hz => (hisoa z hz.2 hz.1).mono fun w hw h => hw h.1).subset ?_
    exact fun z hz => ⟨hz.1, hz.2, abs_le.2 hz.1.1⟩
  -- the points to shift and their rates
  set Q : Finset M := hfinγ.toFinset.image γ ∪
    (hfina.toFinset.filter fun z => mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z) ≠ 0).image a with hQdef
  have hQreg : ∀ p ∈ Q, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0 := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp
    exacts [hA.knot_regular w, (Finset.mem_filter.1 hw).2]
  set n : M → ℝ := fun x => if hx : x ∈ Q then ((Q.equivFin ⟨x, hx⟩ : ℕ) : ℝ) + 1 else 0
  have hn0 : ∀ p ∈ Q, n p ≠ 0 := fun p hp => by
    simp only [n, dif_pos hp]
    positivity
  have hninj : ∀ p ∈ Q, ∀ q ∈ Q, n p = n q → p = q := fun p hp q hq he => by
    simp only [n, dif_pos hp, dif_pos hq, add_left_inj, Nat.cast_inj] at he
    exact congrArg Subtype.val (Q.equivFin.injective (Fin.ext he))
  obtain ⟨Θ, hΘ, hΘ0, hshift, -, hfix⟩ :=
    exists_shift_flow hh Q hQreg n isOpen_univ fun _ _ => mem_univ _
  have hz0 : ∀ x, Θ 0 x = x := fun x => by rw [hΘ0]; rfl
  have hcritfix : ∀ ε x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (Θ ε x) = 0 ↔
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0 := fun ε x => by
    constructor
    · intro h0
      have hy := (hfix _ h0).self_of_nhds ε
      exact (Θ ε).injective hy ▸ h0
    · intro h0
      rw [(hfix x h0).self_of_nhds ε]
      exact h0
  have hGg : ContDiff ℝ ∞ fun q : ℝ × ℝ => h (Θ q.1 (γ q.2)) := ((hh.comp hΘ).comp
    (contDiff_fst.contMDiff.prodMk (B.knot_smooth.comp contDiff_snd.contMDiff))).contDiff
  have hGa : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => h (Θ q.1 (a q.2)) := ((hh.comp hΘ).comp
    (contDiff_fst.contMDiff.prodMk (B.smooth.comp contDiff_snd.contMDiff))).contDiff
  have h0γ : (fun x => h (Θ 0 (γ x))) = h ∘ γ := funext fun x => congrArg h (hz0 _)
  have h0a : (fun x => h (Θ 0 (a x))) = h ∘ a := funext fun x => congrArg h (hz0 _)
  have eγ := eventually_shift hGg isCompact_Icc (c := fun s => n (γ s)) fun s hs h0 => by
    simp only [h0γ] at h0 ⊢
    exact ⟨eventually_eq_add_of_tendsto (h := h) (Θ := fun ε => ⇑(Θ ε)) B.knot_smooth.continuous
      hz0 (hshift _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hfinγ.mem_toFinset.2 ⟨hs, h0⟩)))),
      hisoγ s h0⟩
  have ea := eventually_shift hGa hKbc (c := fun z => n (a z)) fun z hz h0 => by
    simp only [h0a] at h0 ⊢
    refine ⟨eventually_eq_add_of_tendsto (h := h) (Θ := fun ε => ⇑(Θ ε)) B.smooth.continuous
      hz0 ?_, hisoa z (abs_le.2 hz.1) h0⟩
    by_cases hc : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z) = 0
    · have hnz : n (a z) = 0 := dif_neg fun hp => hQreg _ hp hc
      rw [hnz]
      filter_upwards [(continuous_snd.tendsto ((0 : ℝ), a z)).eventually (hfix _ hc)] with q hq
      rw [hq, zero_mul, add_zero]
    · exact hshift _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨hfina.mem_toFinset.2 ⟨hz, h0⟩, hc⟩)))
  -- small times separate
  have hsep : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), (∀ p ∈ Q, ∀ v ∈ hval.toFinset, h p + n p * ε ≠ v) ∧
      ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → h p + n p * ε ≠ h q + n q * ε := by
    have key : ∀ A N : ℝ, N ≠ 0 → ∀ᶠ ε in 𝓝[≠] (0 : ℝ), A + N * ε ≠ 0 := fun A N hN => by
      rcases eq_or_ne A 0 with rfl | hA0
      · filter_upwards [eventually_mem_nhdsWithin] with ε hε
        simpa [hN] using hε
      · exact (((continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 A
          (by simp)).eventually_ne hA0).filter_mono nhdsWithin_le_nhds
    refine Eventually.and ((eventually_all_finset Q).2 fun p hp =>
      (eventually_all_finset _).2 fun v _ => ?_) ((eventually_all_finset Q).2 fun p hp =>
        (eventually_all_finset Q).2 fun q hq => eventually_imp_distrib_left.2 fun hpq => ?_)
    · filter_upwards [key (h p - v) (n p) (hn0 p hp)] with ε hε he
      exact hε (by linarith)
    · filter_upwards [key (h p - h q) (n p - n q)
        (sub_ne_zero.2 fun he => hpq (hninj p hp q hq he))] with ε hε he
      exact hε (by linarith [sub_mul (n p) (n q) ε])
  obtain ⟨ε, hPε, hγε, haε, hQv, hQd⟩ :=
    (((hP Θ hΘ hΘ0).filter_mono nhdsWithin_le_nhds).and ((eγ.filter_mono nhdsWithin_le_nhds).and
      ((ea.filter_mono nhdsWithin_le_nhds).and hsep))).exists
  refine ⟨fun s => Θ (s * ε), hΘ.comp (((contDiff_id.mul contDiff_const).contMDiff.comp
    contMDiff_fst).prodMk contMDiff_snd), by simp only [zero_mul, hΘ0], ?_⟩
  simp only [one_mul]
  -- knot and band after the shift
  have hknot : ∀ s, deriv (h ∘ Θ ε ∘ γ) s = 0 → deriv (deriv (h ∘ Θ ε ∘ γ)) s ≠ 0 ∧
      γ s ∈ Q ∧ h (Θ ε (γ s)) = h (γ s) + n (γ s) * ε := by
    intro s hs
    set r := Int.fract s with hr
    have hg : Periodic (h ∘ Θ ε ∘ γ) 1 := fun x => congrArg (fun y => h (Θ ε y)) (B.knot_period x)
    have hγr : γ r = γ s := apply_fract_of_periodic B.knot_period s
    have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    have hzero : fderiv ℝ (h ∘ Θ ε ∘ γ) r = 0 := by
      rw [apply_fract_of_periodic (fderiv_add_period hg)]
      exact ContinuousLinearMap.ext_ring ((fderiv_apply_one_eq_deriv).trans hs)
    obtain ⟨hc0, hdd, hv⟩ := hγε r hrI hzero
    simp only [h0γ] at hc0 hdd
    rw [hγr, hz0] at hv
    refine ⟨?_, hγr ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (hfinγ.mem_toFinset.2 ⟨hrI, hc0⟩)), hv⟩
    have hp1 : Periodic (deriv (h ∘ Θ ε ∘ γ)) 1 := fun x => by
      rw [hDf, hDf, fderiv_add_period hg x]
    have hp2 : Periodic (deriv (deriv (h ∘ Θ ε ∘ γ))) 1 := fun x => by
      rw [hDf, hDf, fderiv_add_period hp1 x]
    rw [← apply_fract_of_periodic hp2]
    refine fun h2 => hγm r (by rw [hDf, hc0]; rfl) ?_
    have e : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
        deriv (deriv f) r = fderiv ℝ (fderiv ℝ f) r 1 1 := fun f hf => by
      have hd : HasFDerivAt (deriv f)
          ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp (fderiv ℝ (fderiv ℝ f) r)) r :=
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp r
          (((hf.fderiv_right (m := ∞) le_rfl).differentiable
            (by simp)) r).hasFDerivAt).congr_of_eventuallyEq
            (Eventually.of_forall fun x => hDf _ x)
      rw [hDf, hd.fderiv]
      rfl
    rw [e _ hgs, ← hdd, ← h2, e _ (hh.comp ((Θ ε).contMDiff.comp B.knot_smooth)).contDiff]
    rfl
  have hband : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → fderiv ℝ (h ∘ Θ ε ∘ a) z = 0 →
      (|z.1| < 1 ∧ ∀ u, u ≠ 0 → ∃ v, fderiv ℝ (fderiv ℝ (h ∘ Θ ε ∘ a)) z u v ≠ 0) ∧
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z) ≠ 0 →
        a z ∈ Q ∧ h (Θ ε (a z)) = h (a z) + n (a z) * ε) := by
    intro z hz h0
    obtain ⟨k, hk, hzI⟩ := exists_translate_mem z
    set z' : ℝ × ℝ := (z.1, z.2 - (k : ℝ))
    have hper : Periodic a ((0, (k : ℝ)) : ℝ × ℝ) := fun w => by
      have e : ((k : ℤ) : ℝ × ℝ) * (0, 1) = (0, (k : ℝ)) := by ext <;> simp
      rw [← e]
      exact B.period.int_mul k w
    have haz : a z' = a z := by rw [← hk]; exact (hper z').symm
    have hg : Periodic (h ∘ Θ ε ∘ a) ((0, (k : ℝ)) : ℝ × ℝ) :=
      fun w => congrArg (fun y => h (Θ ε y)) (hper w)
    have hzK : z' ∈ Kb := ⟨abs_le.1 hz, hzI⟩
    have hzero : fderiv ℝ (h ∘ Θ ε ∘ a) z' = 0 := by
      rw [← fderiv_add_period hg z', hk]
      exact h0
    obtain ⟨hc0, hdd, hv⟩ := haε z' hzK hzero
    simp only [h0a] at hc0 hdd
    rw [haz, hz0] at hv
    obtain ⟨hlt, hnd⟩ := ham z' hz hc0
    refine ⟨⟨hlt, ?_⟩, fun hreg => ⟨?_, hv⟩⟩
    · rw [← hk, fderiv_add_period (fderiv_add_period hg) z']
      exact fun u hu => (hnd u hu).imp fun v hv => hdd.symm ▸ hv
    · rw [← haz] at hreg ⊢
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨hfina.mem_toFinset.2 ⟨hzK, hc0⟩, hreg⟩))
  have hreg : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (Θ ε x) ≠ 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0 :=
    fun x hx h0 => hx ((hcritfix ε x).2 h0)
  have hvals : ∀ p ∈ Q, h (Θ ε p) = h p + n p * ε →
      h (Θ ε p) ∉ h '' {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0} :=
    fun p hp he hmem => hQv p hp _ (hval.mem_toFinset.2 hmem) he.symm
  have heq : ∀ p ∈ Q, ∀ q ∈ Q, h (Θ ε p) = h p + n p * ε → h (Θ ε q) = h q + n q * ε →
      h (Θ ε p) = h (Θ ε q) → p = q := fun p hp q hq hp' hq' he => by
    by_contra hne
    exact hQd p hp q hq hne (hp'.symm.trans (he.trans hq'))
  refine ⟨⟨fun s h0 => hA.knot_regular s ((hcritfix ε _).1 h0), fun z hz h0 => ?_⟩,
    ⟨fun s h0 => hA.knot_regular s ((hcritfix ε _).1 h0), fun s hs => (hknot s hs).1,
      fun z hz h0 => (hband z hz h0).1, fun s hs => ?_, fun z hz h0 hr => ?_,
      fun s r hs hr he => ?_, fun z w hz hw hz0' hw0 hzr hwr he => ?_,
      fun s z hs hz h0 hr he => ?_⟩, hPε⟩
  · have h0' := (hcritfix ε _).1 h0
    obtain ⟨hlt, hnS, i, t, hit, htr⟩ := hA.band_crossing z hz h0'
    have hfz : Θ ε (a z) = a z := (hfix _ h0').self_of_nhds ε
    refine ⟨hlt, by rw [comp_apply, hfz]; exact hnS, i, t, by rw [comp_apply, hfz]; exact hit, ?_⟩
    have hloc : Θ ε ∘ a =ᶠ[𝓝 z] a :=
      (B.smooth.continuous.continuousAt.eventually (hfix _ h0')).mono fun w hw => hw ε
    rw [IsTransverseMeeting, show planeDeriv (Θ ε ∘ a) z = planeDeriv a z from hloc.mfderiv_eq]
    exact htr
  · obtain ⟨-, hQs, hv⟩ := hknot s hs
    exact hvals _ hQs hv
  · obtain ⟨hQz, hv⟩ := (hband z hz.le h0).2 (hreg _ hr)
    exact hvals _ hQz hv
  · obtain ⟨-, hQs, hvs⟩ := hknot s hs
    obtain ⟨-, hQr, hvr⟩ := hknot r hr
    exact B.knot_injective s r (heq _ hQs _ hQr hvs hvr he)
  · obtain ⟨hQz, hvz⟩ := (hband z hz.le hz0').2 (hreg _ hzr)
    obtain ⟨hQw, hvw⟩ := (hband w hw.le hw0).2 (hreg _ hwr)
    exact B.interior_injective z w hz hw (heq _ hQz _ hQw hvz hvw he)
  · obtain ⟨-, hQs, hvs⟩ := hknot s hs
    obtain ⟨hQz, hvz⟩ := (hband z hz.le h0).2 (hreg _ hr)
    exact B.interior_off z hz ⟨s, heq _ hQs _ hQz hvs hvz he⟩

end Manifold3.SeifertIsotopy.Thin
