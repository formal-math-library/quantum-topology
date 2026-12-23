import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CutEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.SheetDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.SignedLevel

/-!
# Cutting a competitor along a disc of the sheet

A circle of a competitor on a sheet that bounds a disc in the sheet lies off the edge, and the
innermost circle inside it gives a meridian chart with the sheet as middle plane. The competitor
cut there is a signed level of Euler characteristic two more that meets the sheet in fewer
components. At most one component of it is a sphere: two would come from one closed component of
positive Euler characteristic.

## Main results

* `Canon.Sutured.Piece.IsCompetitor.exists_crossingChart`
* `Canon.Sutured.Piece.IsCompetitor.exists_discCut`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {g : N → ℝ}

/-- A multiple by a non-zero constant keeps a point regular. -/
theorem mfderiv_const_mul_ne_zero {f : N → ℝ} {c : ℝ} (hc : c ≠ 0) {x : N}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) (hx : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => c * f y) x ≠ 0 := fun h => by
  refine hx (ContinuousLinearMap.ext fun v => ?_)
  have h1 := ((ContinuousLinearMap.mul ℝ ℝ c).hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv
  have h2 : c * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v) = 0 :=
    (DFunLike.congr_fun h1 v).symm.trans (DFunLike.congr_fun h v)
  exact (mul_eq_zero.1 h2).resolve_left hc

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A circle of a competitor in a sheet that bounds a disc there gives a meridian chart of the
competitor or of its negative, off the edge, with the sheet as middle plane. -/
theorem IsCompetitor.exists_crossingChart (hφ : P.IsSheet φ) (hg : P.IsCompetitor g)
    (htr : ∀ x ∈ P.sheet φ, g x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, g y)) x))
    {D : ℂ → N} (hD : IsDiscMap D) (hDs : MapsTo D (closedBall 0 1) (P.sheet φ))
    (hD0 : ∀ z ∈ sphere (0 : ℂ) 1, g (D z) = 0) :
    ∃ (σ : ℝ) (e : OpenPartialHomeomorph (ℂ × ℝ) N), (σ = 1 ∨ σ = -1) ∧
      Chartwise.IsMeridianChart (fun x => σ * g x) e ∧
      e.target ⊆ {x | 0 < P.height x ∧ 0 < (φ x).re} ∧
      ∀ p ∈ e.source, (φ (e p)).im = 0 ↔ p.2 = 0 := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  set F : N → ℝ := fun y => (φ y).im
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F := Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hre : IsOpen {x : N | 0 < (φ x).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)
  set O₀ : Set N := {x | 0 < (φ x).re} ∩ interior {x | F x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ 0}
  have hO₀ : IsOpen O₀ := hre.inter isOpen_interior
  have hsheet : ∀ x ∈ P.sheet φ, x ∈ O₀ ∧ F x = 0 := fun x hx => by
    refine ⟨⟨by simp [hx.2], mem_interior_iff_mem_nhds.2 ?_⟩, by simp [F, hx.2]⟩
    exact (eventually_mfderiv_ne_zero hF (hφ.regular x hx.1 hx.2)).mono fun y hy _ => hy
  have hdF : ∀ x ∈ O₀, F x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ 0 := fun x hx h =>
    interior_subset hx.2 h
  -- the circle misses the edge
  have hrim : ∀ z ∈ sphere (0 : ℂ) 1, 0 < P.height (D z) := fun z hz => by
    have hzc := sphere_subset_closedBall hz
    refine (hDs hzc).1.lt_of_ne' fun h0 => ?_
    obtain ⟨e, hxe, he⟩ := exists_tripleChart hF hg.contMDiff P.isCompactSide.contMDiff
      (hg.isSignedLevel.surjective_triple hφ h0 (hD0 z hz) (hDs hzc).2)
    have hDc : ContinuousOn D (sphere 0 1) := hD.continuousOn.mono sphere_subset_closedBall
    have himg := Chartwise.image_sphere_mem_nhds (a := fun u => P.height (D u)) hz
      (V := D ⁻¹' e.source) (hDc z hz (e.open_source.mem_nhds hxe))
      (P.continuous_height.comp_continuousOn (hDc.mono inter_subset_left))
      fun u hu v hv huv => hD.injOn (sphere_subset_closedBall hu.1)
        (sphere_subset_closedBall hv.1) (e.injOn hu.2 hv.2 (by
          rw [he _ hu.2, he _ hv.2, (hsheet _ (hDs (sphere_subset_closedBall hu.1))).2,
            (hsheet _ (hDs (sphere_subset_closedBall hv.1))).2, hD0 u hu.1, hD0 v hv.1]
          exact congrArg _ huv))
    simp only [h0] at himg
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 himg
    obtain ⟨u, hu, hu'⟩ := hball (show (-(ε / 2) : ℝ) ∈ ball (0 : ℝ) ε by
      rw [mem_ball_zero_iff, norm_neg, Real.norm_of_nonneg (half_pos hε).le]
      exact half_lt_self hε)
    have := (hDs (sphere_subset_closedBall hu.1)).1
    simp only at hu'
    linarith
  -- so the disc does
  have hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < P.height (D z) := fun z hz =>
    Chartwise.pos_of_levelDisc hO₀ hF hdF hD (fun w hw => hsheet _ (hDs hw))
      P.isCompactSide.contMDiff (fun w hw h0 => surjective_mfderiv_swap_pair
        (hF.mdifferentiableAt (by simp))
        (P.isCompactSide.contMDiff.mdifferentiableAt (by simp)) (hφ.transverse _ h0 (hDs hw).2))
      (fun w hw => (hDs hw).1) hrim hz
  obtain ⟨σ, e, hσ, he, htgt, hplane, -⟩ := Chartwise.exists_meridianChart_of_levelDisc
    (O := O₀ ∩ {x | 0 < P.height x}) (hO₀.inter (isOpen_lt continuous_const P.continuous_height))
    hF (fun x hx => hdF x hx.1) hg.contMDiff hD
    (fun z hz => ⟨⟨(hsheet _ (hDs hz)).1, hpos z hz⟩, (hsheet _ (hDs hz)).2⟩) hD0
    fun z hz => htr _ (hDs hz)
  exact ⟨σ, e, hσ, he, fun x hx => ⟨(htgt hx).2, (htgt hx).1.1⟩, hplane⟩

/-- **Cutting along a disc of the sheet.** A competitor transversal to a sheet with a circle that
bounds a disc in the sheet gives a signed level transversal to it, of Euler characteristic two
more, with fewer components on the sheet and at most one sphere component. -/
theorem IsCompetitor.exists_discCut (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hg : P.IsCompetitor g)
    (htr : ∀ x ∈ P.sheet φ, g x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, g y)) x))
    {D : ℂ → N} (hD : IsDiscMap D) (hDs : MapsTo D (closedBall 0 1) (P.sheet φ))
    (hD0 : ∀ z ∈ sphere (0 : ℂ) 1, g (D z) = 0) :
    ∃ k, P.IsSignedLevel k ∧
      (∀ x ∈ P.sheet φ, k x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, k y)) x)) ∧
      (connectedComponentIn (P.sheet φ ∩ k ⁻¹' {0}) '' (P.sheet φ ∩ k ⁻¹' {0})).ncard <
        (connectedComponentIn (P.sheet φ ∩ g ⁻¹' {0}) '' (P.sheet φ ∩ g ⁻¹' {0})).ncard ∧
      (∃ a, HasEulerChar ↥(P.side ∩ g ⁻¹' {0}) a ∧ HasEulerChar ↥(P.side ∩ k ⁻¹' {0}) (a + 2)) ∧
      ∀ x ∈ P.side ∩ k ⁻¹' {0}, ∀ y ∈ P.side ∩ k ⁻¹' {0},
        Nonempty (connectedComponentIn (P.side ∩ k ⁻¹' {0}) x ≃ₜ
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        Nonempty (connectedComponentIn (P.side ∩ k ⁻¹' {0}) y ≃ₜ
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        connectedComponentIn (P.side ∩ k ⁻¹' {0}) x =
          connectedComponentIn (P.side ∩ k ⁻¹' {0}) y := by
  obtain ⟨σ, e, hσ, he, htgt, hplane⟩ := hg.exists_crossingChart hφ htr hD hDs hD0
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨τ₀, hτ₀, hslab⟩ := Chartwise.exists_slab_subset e.open_source he.disc_subset
  set τ := τ₀ / 2
  have hτ : 0 < τ := half_pos hτ₀
  have hsrc : Chartwise.slab (2 * τ) ⊆ e.source := hslab _ (by simp [τ, mul_div_cancel₀])
  obtain ⟨k₀, hk₀, hchart, hoff, hev, hreg⟩ := he.exists_cutFunction
    (contMDiff_const.mul hg.contMDiff) hτ fun p hp => hsrc
      ⟨closedBall_subset_closedBall (by linarith) hp.1,
        Icc_subset_Icc (by linarith) (by linarith) hp.2⟩
  set k : N → ℝ := fun x => σ * k₀ x
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k := contMDiff_const.mul hk₀
  have hkz : ∀ x, k x = 0 ↔ k₀ x = 0 := fun x => by simp [k, hσ0]
  have hkev : ∀ x ∉ e.target, k =ᶠ[𝓝 x] g := fun x hx => (hev x hx).mono fun y hy => by
    show σ * k₀ y = g y
    rw [hy]
    show σ * (σ * g y) = g y
    rw [← mul_assoc, hσσ, one_mul]
  have hedge : ∀ x, P.height x = 0 → x ∉ e.target := fun x hx h => (htgt h).1.ne' hx
  have hdpair : ∀ (q : N → ℝ) (x : N), x ∉ e.target →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (q y, k y)) x =
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (q y, g y)) x := fun q x hx =>
    Filter.EventuallyEq.mfderiv_eq ((hkev x hx).mono fun y hy => by simp [hy])
  have hks : P.IsSignedLevel k :=
    { contMDiff := hk
      regular := fun x hx h0 => mfderiv_const_mul_ne_zero hσ0 (hk₀.mdifferentiableAt (by simp))
        (hreg x (fun hgx => mfderiv_const_mul_ne_zero hσ0 (hg.contMDiff.mdifferentiableAt (by simp))
          (hg.regular x hx ((mul_eq_zero.1 hgx).resolve_left hσ0))) ((hkz x).1 h0))
      transverse := fun x hx h0 => by
        rw [hdpair _ x (hedge x hx)]
        exact hg.transverse x hx ((hkev x (hedge x hx)).eq_of_nhds ▸ h0)
      zero_iff := fun x hx => by rw [(hkev x (hedge x hx)).eq_of_nhds]; exact hg.zero_iff x hx
      pos_iff := fun x hx => by rw [(hkev x (hedge x hx)).eq_of_nhds]; exact hg.pos_iff x hx }
  -- on the sheet the rim is lost
  set C := P.sheet φ ∩ g ⁻¹' {0}
  set C' := P.sheet φ ∩ k ⁻¹' {0}
  have hout : ∀ x ∈ P.sheet φ, k x = 0 → x ∉ e.target := fun x hx h0 hxt => by
    have hp := e.map_target hxt
    have h2 : (e.symm x).2 = 0 := (hplane _ hp).1 (by rw [e.right_inv hxt, hx.2]; simp)
    have h3 := (hchart _ hp).2.1 (by rw [e.right_inv hxt]; exact (hkz x).1 h0)
    rw [← Prod.mk.eta (p := e.symm x), h2] at h3
    exact (Chartwise.handleModel_neg _).ne h3
  have hC' : C' = C \ e.target := by
    ext x
    refine ⟨fun h => ?_, fun h => ⟨h.1.1, ?_⟩⟩
    · exact ⟨⟨h.1, show g x = 0 from (hkev x (hout x h.1 h.2)).eq_of_nhds.symm.trans h.2⟩,
        hout x h.1 h.2⟩
    · show k x = 0
      rw [(hkev x h.2).eq_of_nhds]
      exact h.1.2
  have hRc : IsCompact (e '' (sphere (0 : ℂ) 1 ×ˢ {(0 : ℝ)})) :=
    ((isCompact_sphere _ _).prod isCompact_singleton).image_of_continuousOn
      (e.continuousOn.mono fun p hp =>
        he.disc_subset ⟨sphere_subset_closedBall hp.1, hp.2⟩)
  have hC'C : Chartwise.IsClopenPart C' C := by
    refine ⟨hC' ▸ sdiff_subset, (hφ.isCompact_sheet.inter_right
      (isClosed_singleton.preimage hk.continuous)).isClosed, fun x hx => ?_⟩
    rw [hC'] at hx ⊢
    refine mem_of_superset (hRc.isClosed.isOpen_compl.mem_nhds ?_) fun y hy hyC =>
      ⟨hyC, fun hyt => hy ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact hx.2 (e.map_source (he.disc_subset ⟨sphere_subset_closedBall hp.1, hp.2⟩))
    · have hp := e.map_target hyt
      refine ⟨e.symm y, ⟨mem_sphere_zero_iff_norm.2 ((he.eq_zero_iff _ hp).1 ?_),
        (hplane _ hp).1 ?_⟩, e.right_inv hyt⟩
      · rw [e.right_inv hyt, show g y = 0 from hyC.2, mul_zero]
      · rw [e.right_inv hyt, hyC.1.2]
        simp
  have h10 : ((1 : ℂ), (0 : ℝ)) ∈ e.source := he.disc_subset ⟨by simp, rfl⟩
  have hpt : e (1, 0) ∈ C := by
    have ht := htgt (e.map_source h10)
    exact ⟨hφ.sheet_eq.superset ⟨ht.2, ht.1.le, (hplane _ h10).2 rfl⟩,
      (mul_eq_zero.1 ((he.eq_zero_iff _ h10).2 norm_one)).resolve_left hσ0⟩
  refine ⟨k, hks, fun x hx h0 => ?_, ncard_connectedComponentIn_lt hC'C
    (hg.isSignedLevel.finite_crossing hφ htr) hpt
    fun h => (hC' ▸ h : _ ∈ C \ e.target).2 (e.map_source h10), ?_⟩
  · rw [hdpair _ x (hout x hx h0)]
    exact htr x hx ((hkev x (hout x hx h0)).eq_of_nhds ▸ h0)
  -- the Euler characteristics
  set T := P.side ∩ g ⁻¹' {0}
  set T₁ := P.side ∩ k ⁻¹' {0}
  obtain ⟨U, V, hU, hV, huniv, hVt, hUeq, hTV, hTUV, hT₁V, K₁, K₂, hK₁, hK₂, hK⟩ :=
    he.exists_cutCover hτ hsrc (A := P.side) (k := k)
      (fun x hx => (htgt hx).1.le) (fun p hp => (hkz _).trans (hchart p hp).2)
      fun x hx => (hkz x).trans (hoff x hx).2
  have hsg : P.side ∩ (fun x => σ * g x) ⁻¹' {0} = T :=
    Set.ext fun x => and_congr_right fun _ => by simp [hσ0]
  rw [hsg] at hUeq hTV hTUV
  have hcov : ∀ A : Set N, A ⊆ U ∪ V := fun A => huniv ▸ subset_univ A
  have hUV : T₁ ∩ (U ∩ V) = T ∩ (U ∩ V) := by rw [← inter_assoc, hUeq, inter_assoc]
  have hlev := hg.isSignedLevel
  obtain ⟨a, ha⟩ := hlev.exists_hasEulerChar hN isOpen_univ (by simpa using hlev.isCompact)
  rw [inter_univ] at ha
  obtain ⟨u, v, hu, hv, hauv⟩ := ha.exists_split hU hV (hcov T) hTUV
  obtain rfl := hv.unique hTV
  refine ⟨⟨a, ha, ?_⟩, ?_⟩
  · rw [show a + 2 = u + 2 - 0 by omega]
    exact HasEulerChar.of_split hU hV (hcov _) (hUeq.symm ▸ hu) hT₁V (hUV.symm ▸ hTUV)
  intro x hx y hy ⟨ex⟩ ⟨ey⟩
  by_contra hne
  have hfin := hks.finite_components hN
  obtain ⟨Ox, hOx, hOxK⟩ :=
    exists_isOpen_inter_eq_connectedComponentIn hks.isCompact hfin x
  obtain ⟨Oy, hOy, hOyK⟩ :=
    exists_isOpen_inter_eq_connectedComponentIn hks.isCompact hfin y
  set Kx := connectedComponentIn T₁ x
  set Ky := connectedComponentIn T₁ y
  have hcl : ∀ w ∈ T₁, IsCompact (connectedComponentIn T₁ w) := fun w hw =>
    hks.isCompact.of_isClosed_subset (closure_subset_iff_isClosed.1
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hw))
        (closure_minimal (connectedComponentIn_subset _ _) hks.isCompact.isClosed)))
      (connectedComponentIn_subset _ _)
  -- every sphere component meets the discs
  have hmeet : ∀ w ∈ T₁, ∀ O : Set N, IsOpen O → T₁ ∩ O = connectedComponentIn T₁ w →
      (connectedComponentIn T₁ w ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      (connectedComponentIn T₁ w ∩ V).Nonempty := fun w hw O hO hOK ew => by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hsub : connectedComponentIn T₁ w ⊆ U := fun z hz =>
      ((hcov T₁) (connectedComponentIn_subset _ _ hz)).resolve_right fun h =>
        (hemp.subset ⟨hz, h⟩ : z ∈ (∅ : Set N))
    have heq : T ∩ (U ∩ O) = connectedComponentIn T₁ w := by
      rw [← inter_assoc, ← hUeq, inter_right_comm, hOK, inter_eq_left.2 hsub]
    have hpart := isClopenPart_inter (S := T) (hU.inter hO) (heq.symm ▸ hcl w hw)
    have hwK : w ∈ T ∩ (U ∩ O) := heq.symm ▸ mem_connectedComponentIn hw
    have h1 : connectedComponentIn T w = connectedComponentIn T₁ w := by
      rw [← hpart.connectedComponentIn_eq hwK, heq]
      exact (connectedComponentIn_subset _ _).antisymm (isPreconnected_connectedComponentIn
        |>.subset_connectedComponentIn (mem_connectedComponentIn hw) subset_rfl)
    exact (hg.not_sphere w hwK.1).false ((Homeomorph.setCongr h1).trans ew)
  have hmx := hmeet x hx Ox hOx hOxK ex
  have hmy := hmeet y hy Oy hOy hOyK ey
  have hholds : ∀ w, ∀ K, IsPreconnected K → K ⊆ T₁ →
      (connectedComponentIn T₁ w ∩ K).Nonempty → K ⊆ connectedComponentIn T₁ w := by
    rintro w K hKp hKT ⟨z, hzw, hzK⟩
    rw [connectedComponentIn_eq hzw]
    exact hKp.subset_connectedComponentIn hzK hKT
  have hK₁T : K₁ ⊆ T₁ := fun z hz => (hK.superset (.inl hz)).1
  have hK₂T : K₂ ⊆ T₁ := fun z hz => (hK.superset (.inr hz)).1
  have hdisj : Disjoint Kx Ky := disjoint_left.2 fun z h1 h2 =>
    hne ((connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm)
  have hVsub : T₁ ∩ V ⊆ Kx ∪ Ky := by
    obtain ⟨p, hpx, hpV⟩ := hmx
    obtain ⟨q, hqy, hqV⟩ := hmy
    have hp := hK.subset ⟨connectedComponentIn_subset _ _ hpx, hpV⟩
    have hq := hK.subset ⟨connectedComponentIn_subset _ _ hqy, hqV⟩
    rw [hK]
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact absurd (hholds x _ hK₁ hK₁T ⟨p, hpx, hp⟩ hq) (disjoint_right.1 hdisj hqy)
    · exact union_subset_union (hholds x _ hK₁ hK₁T ⟨p, hpx, hp⟩)
        (hholds y _ hK₂ hK₂T ⟨q, hqy, hq⟩)
    · exact union_subset ((hholds y _ hK₁ hK₁T ⟨q, hqy, hq⟩).trans subset_union_right)
        ((hholds x _ hK₂ hK₂T ⟨p, hpx, hp⟩).trans subset_union_left)
    · exact absurd (hholds x _ hK₂ hK₂T ⟨p, hpx, hp⟩ hq) (disjoint_right.1 hdisj hqy)
  obtain ⟨hx2, hxe⟩ := hks.sphere_component hN hx ex
  obtain ⟨hy2, hye⟩ := hks.sphere_component hN hy ey
  set S := T₁ ∩ (Ox ∪ Oy)
  have hSK : S = Kx ∪ Ky := by rw [← hOxK, ← hOyK, ← inter_union_distrib_left]
  have hS : HasEulerChar ↥S 4 := by
    have h1 : S ∩ Ox = Kx := by
      rw [show S ∩ Ox = T₁ ∩ ((Ox ∪ Oy) ∩ Ox) from inter_assoc _ _ _,
        inter_eq_right.2 subset_union_left, hOxK]
    have h2 : S ∩ Oy = Ky := by
      rw [show S ∩ Oy = T₁ ∩ ((Ox ∪ Oy) ∩ Oy) from inter_assoc _ _ _,
        inter_eq_right.2 subset_union_right, hOyK]
    have : IsEmpty ↥(S ∩ (Ox ∩ Oy)) := isEmpty_coe_sort.2 (eq_empty_of_forall_notMem fun z hz =>
      disjoint_left.1 hdisj (h1.subset ⟨hz.1, hz.2.1⟩) (h2.subset ⟨hz.1, hz.2.2⟩))
    rw [show (4 : ℤ) = 2 + 2 - 0 by norm_num]
    exact HasEulerChar.of_split hOx hOy inter_subset_right (h1.symm ▸ hx2) (h2.symm ▸ hy2)
      hasEulerChar_of_isEmpty
  have hSV : S ∩ V = T₁ ∩ V := Subset.antisymm (inter_subset_inter_left _ inter_subset_left)
    fun z hz => ⟨hSK ▸ hVsub hz, hz.2⟩
  have hSUV : S ∩ (U ∩ V) = T ∩ (U ∩ V) := by
    rw [← hUV, inter_comm U V, ← inter_assoc, hSV, inter_assoc]
  obtain ⟨u', v', hu', hv', huv⟩ := hS.exists_split hU hV (hcov S) (hSUV.symm ▸ hTUV)
  obtain rfl := hv'.unique (hSV.symm ▸ hT₁V)
  -- the closed part of the competitor that the two spheres come from
  set R := T ∩ (U ∩ (Kx ∪ Ky)ᶜ)
  set O : Set N := Rᶜ
  have hRT₁ : R = T₁ ∩ (Kx ∪ Ky)ᶜ := by
    refine Subset.antisymm (fun z hz => ⟨?_, hz.2.2⟩) fun z hz => ?_
    · exact (hUeq.superset ⟨hz.1, hz.2.1⟩).1
    · have hzU : z ∈ U := (hcov T₁ hz.1).resolve_right fun h => hz.2 (hVsub ⟨hz.1, h⟩)
      exact ⟨(hUeq.subset ⟨hz.1, hzU⟩).1, hzU, hz.2⟩
  have hRc' : IsCompact R := by
    rw [hRT₁, show T₁ ∩ (Kx ∪ Ky)ᶜ = T₁ ∩ (Ox ∪ Oy)ᶜ by
      rw [← hSK]; ext z; simp only [S, mem_inter_iff, mem_compl_iff]; tauto]
    exact hks.isCompact.inter_right (hOx.union hOy).isClosed_compl
  have hAc : IsCompact (T ∩ O) := by
    rw [show T ∩ O = T ∩ (U ∩ (Kx ∪ Ky)ᶜ)ᶜ by
      ext z; simp only [O, R, mem_inter_iff, mem_compl_iff]; tauto]
    exact hlev.isCompact.inter_right
      (hU.inter ((hcl x hx).union (hcl y hy)).isClosed.isOpen_compl).isClosed_compl
  have hAU : T ∩ O ∩ U = S ∩ U := by
    refine Subset.antisymm (fun z hz => ⟨?_, hz.2⟩) fun z hz => ⟨⟨?_, ?_⟩, hz.2⟩
    · rw [hSK]
      by_contra h
      exact hz.1.2 ⟨hz.1.1, hz.2, h⟩
    · exact (hUeq.subset ⟨hz.1.1, hz.2⟩).1
    · exact fun hR => hR.2.2 (hSK ▸ hz.1)
  have hAV : T ∩ O ∩ V = T ∩ V := by
    refine Subset.antisymm (inter_subset_inter_left _ inter_subset_left) fun z hz =>
      ⟨⟨hz.1, fun hR => ?_⟩, hz.2⟩
    exact (hRT₁ ▸ hR : z ∈ T₁ ∩ (Kx ∪ Ky)ᶜ).2
      (hVsub ⟨(hRT₁ ▸ hR : z ∈ T₁ ∩ (Kx ∪ Ky)ᶜ).1, hz.2⟩)
  have hA : HasEulerChar ↥(T ∩ O) (u' + 0 - 0) :=
    HasEulerChar.of_split hU hV (hcov _) (hAU.symm ▸ hu') (hAV.symm ▸ hTV)
      (by rw [inter_comm U V, ← inter_assoc, hAV, inter_assoc, inter_comm V U]; exact hTUV)
  have hle := hlev.hasEulerChar_le_zero hN hRc'.isClosed.isOpen_compl hAc (fun z hz h0 => ?_)
    (fun z hz => ⟨fun ez => ?_⟩) hA
  · omega
  · have hzU : z ∈ U := (hcov T hz.1).resolve_right fun h => hedge z h0 (hVt h)
    have hzS : z ∈ Kx ∪ Ky := hSK ▸ (hAU.subset ⟨hz, hzU⟩).1
    exact hzS.elim (fun h => hxe z h h0) fun h => hye z h h0
  · rw [(isClopenPart_inter hRc'.isClosed.isOpen_compl hAc).connectedComponentIn_eq hz] at ez
    exact (hg.not_sphere z hz.1).false ez

end Canon.Sutured.Piece

end
