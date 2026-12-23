import Canon.Other.Proofs.Lemmas.Manifold.CurveCriticalValues
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ScaffoldStep
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band

/-!
# Scaffolds in position for the sutures

A flow that keeps the height of a piece shifts the suture function near the sutures by a constant,
so a scaffold of the piece has one with mouths off the sutures and sheet transversal to them.

## Main results

* `Canon.Sutured.Piece.exists_bandShift`
* `Canon.Sutured.Scaffold.exists_suturePosition`
-/

noncomputable section

open Set Filter Function Topology MeasureTheory
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- Diffeomorphisms that keep the height and lower the suture function by a constant near the
points of the edge where it is that constant, exactly these going to the sutures. -/
theorem Piece.exists_bandShift (P : Piece N) :
    ∃ G : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (∀ t x, P.height (G t x) = P.height x) ∧
      ∀ t, |t| < 1 / 2 → ∀ x, P.height x = 0 → (P.sign (G t x) = 0 → P.sign x = t) ∧
        (P.sign x = t → ∀ᶠ y in 𝓝 x, P.sign (G t y) = P.sign y - t) := by
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => (P.height y, P.sign y) :=
    P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign
  have hB : IsCompact {x | P.height x = 0 ∧ |P.sign x| ≤ 1} :=
    P.isCompact_edge.inter_right (isClosed_le P.continuous_sign.abs continuous_const)
  obtain ⟨X, C, V, hX, hC, hX0, hV, hBV, -, hXG⟩ :=
    exists_field_mfderiv_eq isOpen_univ hG.contMDiffOn hB (subset_univ _)
      (fun x hx => P.transverse x hx.1 hx.2) ((0, 1) : ℝ × ℝ)
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    hV.isClosed_compl hB.isClosed (disjoint_left.2 fun x hx hxB => hx (hBV hxB))
  obtain ⟨V₁, hV₁, hBV₁, hχV₁⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  set Y : (y : N) → TangentSpace (𝓡 3) y := fun y => χ y • X y
  have hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 3) N) :=
    χ.contMDiff.smul_section hX
  have hY0 : ∀ y ∉ C, Y y = 0 := fun y hy => by
    simp only [Y, hX0 y hy]
    exact smul_zero _
  obtain ⟨Φ, h0, hadd, hint, -⟩ := exists_flow_of_eq_zero hY hC hY0
  have hsm := contMDiff_flow_of_eq_zero hY h0 hint hC hY0
  have hYG : ∀ y, mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, P.sign y)) y (Y y) =
      ((0 : ℝ), χ y) := fun y => by
    refine (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, P.sign y)) y) _ _).trans ?_
    by_cases hy : y ∈ V
    · rw [hXG y hy]
      exact Prod.ext (mul_zero _) (mul_one _)
    · rw [hχ0.self_of_nhdsSet y hy]
      exact (zero_smul ℝ _).trans Prod.mk_zero_zero.symm
  have hder : ∀ x t, HasDerivAt (fun τ => (P.height (Φ τ x), P.sign (Φ τ x)))
      ((0 : ℝ), χ (Φ t x)) t := fun x t =>
    hasDerivAt_map_curve (hint x) ((hG _).mdifferentiableAt (by simp)) (hYG _)
  have hh : ∀ x t, P.height (Φ t x) = P.height x := fun x t => by
    have hd : ∀ s, HasDerivAt (fun τ => P.height (Φ τ x)) 0 s := fun s =>
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hder x s)
    conv_rhs => rw [← h0 x]
    exact is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt)
      (fun τ => (hd τ).deriv) t 0
  have hΦc : Continuous fun p : ℝ × N => Φ p.1 p.2 := hsm.continuous
  -- in the neighbourhood of the band the suture function rises at unit speed
  have hlin : ∀ x a b, (0 : ℝ) ∈ Icc a b →
      (∀ s ∈ Icc a b, P.sign (Φ s x) = P.sign x + s → Φ s x ∈ V₁) →
      ∀ s ∈ Icc a b, P.sign (Φ s x) = P.sign x + s := fun x a b hab hmem s hs => by
    have h := map_curve_eq_add_smul (v := ((0, 1) : ℝ × ℝ)) (hint x) hG.continuous hV₁
      (fun y hy => ⟨(hG y).mdifferentiableAt (by simp), by rw [hYG y, hχV₁ y hy]⟩)
      (a := a) (b := b) (t₀ := 0) hab (fun r hr he => hmem r hr ?_) s hs
    · simpa [h0] using congrArg Prod.snd h
    · simpa [h0] using congrArg Prod.snd he
  have hband : ∀ z, P.height z = 0 → |P.sign z| ≤ 1 / 2 → ∀ t, |t| ≤ 1 / 2 →
      ∀ s ∈ Icc (min 0 t) (max 0 t), P.sign (Φ s z) = P.sign z + s ∧ Φ s z ∈ V₁ :=
    fun z hz hzs t ht => by
      have hb : ∀ s ∈ Icc (min 0 t) (max 0 t), |P.sign z + s| ≤ 1 := fun s hs => by
        have h1 := abs_le.1 hzs
        have h2 := abs_le.1 ht
        have : -(1 / 2) ≤ s ∧ s ≤ 1 / 2 :=
          ⟨(le_min (by norm_num) h2.1).trans hs.1, hs.2.trans (max_le (by norm_num) h2.2)⟩
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have hline := hlin z _ _ ⟨min_le_left _ _, le_max_left _ _⟩ fun s hs he =>
        hBV₁ ⟨(hh z s).trans hz, he ▸ hb s hs⟩
      exact fun s hs => ⟨hline s hs, hBV₁ ⟨(hh z s).trans hz, hline s hs ▸ hb s hs⟩⟩
  have hΦt : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (Φ t) := fun t =>
    hsm.comp (contMDiff_const.prodMk contMDiff_id)
  let G : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N := fun t =>
    { toEquiv := ⟨Φ (-t), Φ t, fun x => by rw [← hadd, add_neg_cancel, h0],
        fun x => by rw [← hadd, neg_add_cancel, h0]⟩
      contMDiff_toFun := hΦt (-t)
      contMDiff_invFun := hΦt t }
  refine ⟨G, fun t x => hh x _, fun t ht x hx => ⟨fun hz => ?_, fun hxt => ?_⟩⟩
  · have h : P.sign (Φ t (Φ (-t) x)) = P.sign (Φ (-t) x) + t :=
      (hband _ ((hh x _).trans hx) (by rw [show P.sign (Φ (-t) x) = 0 from hz]; norm_num) t ht.le
        t ⟨min_le_right _ _, le_max_right _ _⟩).1
    rw [← hadd, add_neg_cancel, h0, show P.sign (Φ (-t) x) = 0 from hz, zero_add] at h
    exact h
  · set J := Icc (min 0 (-t)) (max 0 (-t))
    have hJ : ∀ s ∈ J, Φ s x ∈ V₁ := fun s hs =>
      (hband x hx (hxt ▸ ht.le) (-t) (by rw [abs_neg]; exact ht.le) s hs).2
    obtain ⟨u, v, -, hv, hJu, hxv, huv⟩ := generalized_tube_lemma
      (isCompact_Icc : IsCompact J) (isCompact_singleton (x := x)) (hV₁.preimage hΦc)
      (by rintro ⟨s, y⟩ ⟨hs, rfl⟩; exact hJ s hs)
    filter_upwards [hv.mem_nhds (hxv rfl)] with y hy
    show P.sign (Φ (-t) y) = _
    rw [hlin y _ _
      ⟨min_le_left _ _, le_max_left _ _⟩ (fun s hs _ => huv (a := (s, y)) ⟨hJu hs, hy⟩) (-t)
      ⟨min_le_right _ _, le_max_right _ _⟩, sub_eq_add_neg]

namespace Scaffold

variable {P : Piece N}

/-- A scaffold of a piece has one with mouths off the sutures and sheet transversal to them. -/
theorem exists_suturePosition (S : Scaffold P.height) :
    ∃ (S' : Scaffold P.height) (e : Fin S'.card ≃ Fin S.card) (Ψ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N),
      (∀ i, S'.core i = S.core (e i) ∘ Ψ.symm) ∧
      (∀ i x, P.height x = 0 → 0 ≤ S'.core i x → P.sign x ≠ 0) ∧
      ∀ x ∈ S'.sheet, P.height x = 0 → P.sign x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (P.height y, P.sign y, (S'.disc y).im)) x) := by
  classical
  have hh := P.isCompactSide
  obtain ⟨G, hGh, hG⟩ := P.exists_bandShift
  have hsigns : ∀ t x, (0 < P.height (G t x) ↔ 0 < P.height x) ∧
      (P.height (G t x) = 0 ↔ P.height x = 0) := fun t x => by simp [hGh]
  -- points of the mouths are moved off the sutures, then the mouths follow
  have hpt : ∀ i, ∃ x, 0 ≤ S.core i x ∧ P.height x = 0 := fun i => by
    obtain ⟨f⟩ := S.mouth i
    exact ⟨_, (f.symm ⟨0, Metric.mem_closedBall_self zero_le_one⟩).2.2,
      (f.symm ⟨0, Metric.mem_closedBall_self zero_le_one⟩).2.1⟩
  choose x hx using hpt
  obtain ⟨t, ht, htx⟩ : ∃ t : ℝ, |t| < 1 / 2 ∧ t ∉ range fun i => P.sign (x i) := by
    obtain ⟨t, ht, ht'⟩ := ((Ioo_infinite (show -(1 / 2 : ℝ) < 1 / 2 by norm_num))
      ).exists_notMem_finset (finite_range fun i => P.sign (x i)).toFinset
    exact ⟨t, abs_lt.2 ht, fun h => ht' ((finite_range _).mem_toFinset.2 h)⟩
  set S₁ := S.map hh.contMDiff hh (G t) (hsigns t)
  obtain ⟨G₁, hG₁, -, hG₁W⟩ := S₁.exists_squeeze_fingers isOpen_univ (fun i => subset_univ _)
    (fun i => G t (x i))
    (fun i => ⟨show 0 ≤ S.core i ((G t).symm (G t (x i))) by simp [(hx i).1],
      (hGh t _).trans (hx i).2⟩)
    (fun _ => P.suturesᶜ) fun i => P.isCompact_sutures.isClosed.isOpen_compl.mem_nhds
      fun h => htx ⟨i, (hG t ht _ (hx i).2).1 h.2⟩
  set S₂ := S₁.map hh.contMDiff hh G₁ hG₁
  have hM : ∀ i y, P.height y = 0 → 0 ≤ S₂.core i y → P.sign y ≠ 0 := fun i y hy hk hs => by
    refine hG₁W i ⟨G₁.symm y, ⟨hk, ?_⟩, G₁.apply_symm_apply y⟩ ⟨hy, hs⟩
    have := (hG₁ (G₁.symm y)).2
    rw [G₁.apply_symm_apply] at this
    exact (this.1 hy).le
  -- a regular value of the suture function on the rims, not taken in the mouths
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  set f : N → ℝ × ℝ := fun y => (P.height y, (S₂.disc y).im)
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ f :=
    hh.contMDiff.prodMk_space (Complex.imCLM.contMDiff.comp S₂.contMDiff)
  set M := ⋃ i, {y | P.height y = 0 ∧ 0 ≤ S₂.core i y}
  have hMc : IsClosed (P.sign '' M) := ((isCompact_iUnion fun i => P.isCompact_edge.inter_right
    (isClosed_le continuous_const (S₂.contMDiff_core i).continuous)).image
      P.continuous_sign).isClosed
  have h0 : (0 : ℝ) ∈ (P.sign '' M)ᶜ := by
    rintro ⟨y, hy, hy0⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact hM i y hi.1 hi.2 hy0
  obtain ⟨ρ, hρ, hρM⟩ := Metric.isOpen_iff.1 hMc.isOpen_compl 0 h0
  obtain ⟨u, hu, huN⟩ := not_subset.1 fun hsub : Ioo (-min ρ (1 / 2)) (min ρ (1 / 2)) ⊆ _ => by
    have := measure_mono_null hsub (volume_image_dependent_eq_zero hf P.contMDiff_sign)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith [lt_min hρ (show (0 : ℝ) < 1 / 2 by norm_num)]
  have hu' : |u| < 1 / 2 := (abs_lt.2 hu).trans_le (min_le_right _ _)
  have huM : u ∉ P.sign '' M := hρM (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_lt.2 hu).trans_le (min_le_left _ _))
  refine ⟨S₂.map hh.contMDiff hh (G u) (hsigns u), Equiv.refl _, (G t).trans (G₁.trans (G u)),
    fun i => rfl, fun i y hy hk hs => huM ?_, fun y hy hy0 hys => ?_⟩
  · refine ⟨(G u).symm y, mem_iUnion.2 ⟨i, ?_, hk⟩, (hG u hu' _ ?_).1 (by simpa using hs)⟩
    all_goals rw [← hGh u, (G u).apply_symm_apply]; exact hy
  · rw [Scaffold.sheet_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [hGh] at hy0
    have hzu := (hG u hu' z hy0).1 hys
    have hsur : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => (f y, P.sign y)) z) := by
      by_contra hns
      exact huN ⟨z, ⟨Prod.ext hy0 (by simp [f, show S₂.disc z = 1 from hz.2]),
        S₂.transverse_edge z hz hy0, hns⟩, hzu⟩
    let L : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
        ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)))
    have h1 := surjective_mfderiv_clm_comp ((hf.prodMk_space P.contMDiff_sign z).mdifferentiableAt
      (by simp)) (L := L) (fun v => ⟨((v.1, v.2.2), v.2.1), rfl⟩) hsur
    set F : N → ℝ × ℝ × ℝ :=
      fun w => (P.height w, P.sign w, (S₂.disc ((G u).symm w)).im)
    have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ F :=
      hh.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space
        (Complex.imCLM.contMDiff.comp (S₂.contMDiff.comp (G u).symm.contMDiff)))
    have hev : (fun w => F (G u w)) =ᶠ[𝓝 z]
        (fun c => c + ((0 : ℝ), -u, (0 : ℝ))) ∘ fun w => L (f w, P.sign w) := by
      filter_upwards [(hG u hu' z hy0).2 hzu] with w hw
      simp [F, L, f, hGh, hw, sub_eq_add_neg]
    have h2 := ((hF (G u z)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      ((G u).mdifferentiable (by simp) z).hasMFDerivAt
    have h3 := (((hasFDerivAt_id (L (f z, P.sign z))).add_const ((0 : ℝ), -u, (0 : ℝ))
      ).hasMFDerivAt.comp z (((L.contDiff.contMDiff.comp (hf.prodMk_space P.contMDiff_sign)) z
      ).mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq hev
    intro v
    obtain ⟨w, hw⟩ := h1 v
    exact ⟨_, (DFunLike.congr_fun (hasMFDerivAt_unique h2 h3) w).trans hw⟩

end Scaffold

end Canon.Sutured

end
