import Canon.Other.Proofs.Lemmas.Analysis.MorseSard
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.Rotate
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CriticalOnLevel

/-!
# A shifted sheet is transverse to almost every small turn of the first

A sheet shifted by copies of the positive part crosses the first sheet, turned by almost any small
angle, transversally: inside the piece by the theorem of Morse and Sard on the sheet, and on the
edge because there it climbs along the fibres of the straight band, on which the first is constant.

## Main results

* `Canon.Sutured.Piece.IsStraight.exists_fibre`, `Canon.Sutured.Piece.mfderiv_curve_apply`
* `Canon.Sutured.Piece.IsShifted.exists_isTransversePair`
-/

noncomputable section

open Set Filter Function Topology Metric MeasureTheory
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ₀ φ : N → ℂ} {δ : ℝ} {o : N → ℝ} {k : ℕ}

/-- Through each point of a straight band runs a fibre: a curve in the edge along which the
suture function grows at unit speed and the map is constant. -/
theorem IsStraight.exists_fibre (hs : P.IsStraight φ₀ δ) {x : N} (hx : x ∈ P.edge)
    (ht : |P.sign x| ≤ δ) :
    ∃ γ : ℝ → N, γ 0 = x ∧ ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ ∧
      ∀ τ, P.sign x + τ ∈ Icc (-δ) δ →
        γ τ ∈ P.edge ∧ P.sign (γ τ) = P.sign x + τ ∧ φ₀ (γ τ) = φ₀ x := by
  obtain ⟨-, -, U, e, hU, hSU, he, hbij, hfib⟩ := hs
  obtain ⟨⟨x₀, t⟩, ⟨hx₀, htI⟩, rfl⟩ := hbij.surjOn ⟨hx, ht⟩
  obtain ⟨hst, hφt⟩ := hfib x₀ hx₀ t htI
  refine ⟨fun τ => e (x₀, t + τ), by simp, ?_, fun τ hτ => ?_⟩
  · have hin : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ fun τ : ℝ => (x₀, t + τ) :=
      contMDiff_const.prodMk (contMDiff_const.add contMDiff_id)
    exact he.comp_contMDiff hin fun τ => ⟨hSU hx₀, mem_univ _⟩
  · rw [hst] at hτ
    obtain ⟨h1, h2⟩ := hfib x₀ hx₀ _ hτ
    exact ⟨(hbij.mapsTo (mk_mem_prod hx₀ hτ)).1, by rw [h1, hst], h2.trans hφt.symm⟩

/-- The derivative of a function along a curve, read off on a set of times that has a unique
derivative at zero. -/
theorem mfderiv_curve_apply {γ : ℝ → N} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0)
    {f : N → ℝ} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (γ 0)) {g : ℝ → ℝ} {g' : ℝ} {s : Set ℝ}
    (hs : UniqueDiffWithinAt ℝ s 0) (h0 : (0 : ℝ) ∈ s) (hfg : ∀ τ ∈ s, f (γ τ) = g τ)
    (hg : HasDerivWithinAt g g' s 0) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (γ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ))) = g' := by
  have h1 : HasFDerivAt (fun τ => f (γ τ))
      ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (γ 0)).comp
        (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0)) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hf.hasMFDerivAt.comp (0 : ℝ) hγ.hasMFDerivAt)
  exact (hs.eq_deriv _ h1.hasDerivAt.hasDerivWithinAt (hg.congr hfg (hfg 0 h0)))

variable [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]

/-- Almost every small turn of the first sheet is transverse to a shifted sheet. -/
theorem IsShifted.exists_isTransversePair (hs : P.IsStraight φ₀ δ) (ho : P.IsSideChoice δ o)
    (hsh : P.IsShifted φ₀ δ o k φ) (hφ : P.IsSheet φ) (h₀ : P.IsSheet φ₀) {η₁ : ℝ} (hη₁ : 0 < η₁)
    (hη4 : η₁ ≤ 1 / 4) (hturn : ∀ η, |η| < η₁ → P.IsSheet (turnedMap φ₀ η)) :
    ∃ η ∈ Ioo 0 η₁, P.IsTransversePair φ (turnedMap φ₀ η) ∧
      ∀ x ∈ P.rim φ ∩ P.rim (turnedMap φ₀ η), |P.sign x| < δ := by
  classical
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨a, b, u, ha, hb, -, hφu, hue⟩ := hsh
  set G : N → ℝ := fun y => turn (φ₀ y)
  set W : Set N := φ₀ ⁻¹' Complex.slitPlane
  have hW : IsOpen W := Complex.isOpen_slitPlane.preimage h₀.contMDiff.continuous
  have hG : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ G W := fun y hy =>
    ((contDiffAt_turn hy).contMDiffAt.comp y (h₀.contMDiff y)).contMDiffWithinAt
  -- the values to avoid
  set Z₁ : Set ℝ := G '' {x | x ∈ W ∧ (φ x).im = 0 ∧ (∃ z : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x z ≠ (0 : ℝ)) ∧
    ∀ z : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x z = (0 : ℝ) →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x z = (0 : ℝ)}
  have hZ₁ : volume Z₁ = 0 :=
    volume_image_critical_onLevel_space_eq_zero hW hG hφ.contMDiff_im
  set crit : (ℝ → ℝ) → Set ℝ := fun c => c '' {t ∈ univ | fderiv ℝ c t = 0}
  set Z₂ : Set ℝ := ⋃ n : ℤ, ((fun t => (n : ℝ) - t) '' (crit a ∪ crit b))
  have hZ₂ : volume Z₂ = 0 := by
    refine measure_iUnion_null fun n => ?_
    rw [image_eq_preimage_of_inverse (f := fun t : ℝ => (n : ℝ) - t)
      (g := fun t : ℝ => (n : ℝ) - t) (fun t => by simp) (fun t => by simp),
      (Measure.measurePreserving_sub_left volume (n : ℝ)).measure_preimage]
    · exact measure_union_null (volume_image_critical_eq_zero isOpen_univ ha.contDiff.contDiffOn)
        (volume_image_critical_eq_zero isOpen_univ hb.contDiff.contDiffOn)
    · exact NullMeasurableSet.of_null (measure_union_null
        (volume_image_critical_eq_zero isOpen_univ ha.contDiff.contDiffOn)
        (volume_image_critical_eq_zero isOpen_univ hb.contDiff.contDiffOn))
  obtain ⟨η, hη, hη0⟩ : ∃ η ∈ Ioo 0 η₁, η ∉ Z₁ ∪ Z₂ := by
    by_contra! hall
    have := measure_mono_null (fun t ht => hall t ht) (measure_union_null hZ₁ hZ₂)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_zero] at this
    exact hη₁.not_ge this
  obtain ⟨hη0', hη1⟩ := hη
  have hηabs : |η| < η₁ := by rwa [abs_of_pos hη0']
  have hη4' : |η| < 1 / 4 := hηabs.trans_le hη4
  set ψ := turnedMap φ₀ η
  have hψ : P.IsSheet ψ := hturn η hηabs
  have him := fun x => (hφ.contMDiff_im x).mdifferentiableAt (n := ∞) (by simp)
  have himψ := fun x => (hψ.contMDiff_im x).mdifferentiableAt (n := ∞) (by simp)
  have hh := fun x => (P.isCompactSide.contMDiff x).mdifferentiableAt (n := ∞) (by simp)
  have hφ₀ : ∀ {x}, ψ x = 1 → G x = η ∧ x ∈ W := fun {x} hx => by
    have h := turnedMap_eq_one_iff.1 hx
    refine ⟨(show G x = _ from congrArg turn h).trans (turn_exp (by linarith)), ?_⟩
    show φ₀ x ∈ Complex.slitPlane
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun harg => ?_, by rw [h]; exact Circle.coe_ne_zero _⟩
    have h1 : turn (φ₀ x) = η := (congrArg turn h).trans (turn_exp (by linarith))
    rw [turn, harg] at h1
    have : π / (2 * π) = 1 / 2 := by field_simp
    linarith [abs_lt.1 hη4']
  -- on the common rim the shifted sheet climbs along the fibre
  have hedge : ∀ x ∈ P.rim φ ∩ P.rim ψ, |P.sign x| < δ ∧ ∃ v : EuclideanSpace ℝ (Fin 3),
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v) = 0 ∧
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x v) = 0 ∧
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x v) ≠ 0 := by
    rintro x ⟨⟨h0, h1⟩, -, h2⟩
    have hxe : x ∈ P.edge := h0
    obtain ⟨m, hm⟩ : ∃ m : ℤ, u x = m - η := by
      have h := hφu x (edge_subset_side hxe)
      rw [h1, turnedMap_eq_one_iff.1 h2, ← Circle.coe_mul, ← Circle.exp_add, eq_comm,
        Circle.coe_eq_one, Circle.exp_eq_one] at h
      obtain ⟨m, hm⟩ := h
      exact ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)⟩
    have hnint : ∀ n : ℤ, u x ≠ n := fun n hn => by
      have e : η = ((m - n : ℤ) : ℝ) := by push_cast; linarith
      rw [e] at hη0' hη1
      have hlo : (0 : ℤ) < m - n := by exact_mod_cast hη0'
      have hhi : ((m - n : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast at hη1 ⊢; linarith
      have := Int.cast_lt.1 hhi
      omega
    have ht : |P.sign x| < δ := by
      by_contra! hge
      rcases le_abs'.1 hge with hge | hge
      · refine hnint 0 ?_
        rw [hue x hxe, ha.eq_zero _ (by linarith [hs.1]), hb.eq_zero _ (by linarith)]
        simp
      · refine hnint k ?_
        rw [hue x hxe, ha.eq_natCast _ hge, hb.eq_natCast _ (by linarith [hs.1])]
        push_cast
        ring
    obtain ⟨γ, hγ0, hγc', hγ'⟩ := hs.exists_fibre hxe ht.le
    have hγd := (hγc' 0).mdifferentiableAt (n := ∞) (by simp)
    have hγ : ∀ᶠ τ in 𝓝 (0 : ℝ), γ τ ∈ P.edge ∧ P.sign (γ τ) = P.sign x + τ ∧
        φ₀ (γ τ) = φ₀ x := by
      obtain ⟨h1, h2⟩ := abs_lt.1 ht
      filter_upwards [Ioo_mem_nhds (show -δ - P.sign x < 0 by linarith)
        (show (0 : ℝ) < δ - P.sign x by linarith)] with τ hτ
      exact hγ' τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    -- the profile on the fibre
    obtain ⟨c, hc, hcd, hγu⟩ : ∃ c : ℝ → ℝ, c 0 = u x ∧
        (∃ c', HasDerivAt c c' 0 ∧ c' ≠ 0) ∧
        ∀ᶠ τ in 𝓝 (0 : ℝ), u (γ τ) = c τ := by
      have key : ∀ (q : ℝ → ℝ) (t₀ : ℝ), ContDiff ℝ ∞ q → crit q ⊆ crit a ∪ crit b →
          (∀ᶠ τ in 𝓝 (0 : ℝ), u (γ τ) = q (t₀ + τ)) →
          ∃ c : ℝ → ℝ, c 0 = u x ∧ (∃ c', HasDerivAt c c' 0 ∧ c' ≠ 0) ∧
            ∀ᶠ τ in 𝓝 (0 : ℝ), u (γ τ) = c τ := fun q t₀ hq hcq hev => by
        have hval : q t₀ = u x := by simpa [hγ0] using hev.self_of_nhds.symm
        refine ⟨fun τ => q (t₀ + τ), by simpa using hval, ⟨deriv q t₀, ?_, fun hd => ?_⟩, hev⟩
        · exact HasDerivAt.comp_const_add t₀ 0
            (by simpa using (hq.differentiable (by simp) t₀).hasDerivAt)
        · refine hη0 (Or.inr (mem_iUnion.2 ⟨m, u x, hcq ⟨t₀, ⟨mem_univ _, ?_⟩, hval⟩, ?_⟩))
          · exact ContinuousLinearMap.ext_ring (by simpa [fderiv_apply_one_eq_deriv] using hd)
          · show (m : ℝ) - u x = η
            linarith
      have hγc : Tendsto γ (𝓝 0) (𝓝 x) := hγ0 ▸ hγd.continuousAt.tendsto
      rcases ho.eventually_eq x hxe ht.le with hox | hox
      · refine key a (P.sign x) ha.contDiff subset_union_left ?_
        filter_upwards [hγ, hγc.eventually hox] with τ ⟨hτe, hτs, _⟩ hτo
        rw [hue _ hτe, hτo, hτs]; ring
      · refine key b (P.sign x + δ) hb.contDiff subset_union_right ?_
        filter_upwards [hγ, hγc.eventually hox] with τ ⟨hτe, hτs, _⟩ hτo
        rw [hue _ hτe, hτo, hτs]; ring_nf
    obtain ⟨c', hc', hc0⟩ := hcd
    refine ⟨ht, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ), ?_⟩
    subst hγ0
    have hcurve : ∀ {f : N → ℝ} {g : ℝ → ℝ} {g' : ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (γ 0) →
        (∀ᶠ τ in 𝓝 (0 : ℝ), f (γ τ) = g τ) → HasDerivAt g g' 0 →
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (γ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ))) = g' :=
      fun hf hfg hg => by
        obtain ⟨s, hs', hso, h0⟩ := _root_.eventually_nhds_iff.1 hfg
        exact mfderiv_curve_apply hγd hf (hso.uniqueDiffWithinAt h0) h0 hs' hg.hasDerivWithinAt
    refine ⟨?_, ?_, ?_⟩
    · exact hcurve (hh _) (hγ.mono fun τ h => h.1) (hasDerivAt_const 0 (0 : ℝ))
    · refine hcurve (himψ _) (hγ.mono fun τ h => ?_) (hasDerivAt_const 0 (ψ (γ 0)).im)
      show (turnedMap φ₀ η (γ τ)).im = (turnedMap φ₀ η (γ 0)).im
      rw [turnedMap, turnedMap, h.2.2]
    · rw [hcurve (him _) (g := fun τ => Real.sin (2 * π * (c τ + η)))
        (g' := Real.cos (2 * π * (c 0 + η)) * (2 * π * c')) ?_ ?_]
      · rw [hc, hm, sub_add_cancel, Real.cos_eq_one_iff _ |>.2 ⟨m, by ring⟩, one_mul]
        exact mul_ne_zero Real.two_pi_pos.ne' hc0
      · filter_upwards [hγ, hγu] with τ ⟨hτe, _, hτφ⟩ hτu
        show (φ (γ τ)).im = Real.sin (2 * π * (c τ + η))
        rw [hφu _ (edge_subset_side hτe), hτu, hτφ, turnedMap_eq_one_iff.1 h2, ← Circle.coe_mul,
          ← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
        ring_nf
      · exact (Real.hasDerivAt_sin _).comp 0 ((hc'.add_const η).const_mul (2 * π))
  refine ⟨η, ⟨hη0', hη1⟩, ⟨hφ, hψ, fun x hx p => ?_, fun x hx p => ?_⟩, fun x hx => (hedge x hx).1⟩
  · by_cases h0 : P.height x = 0
    · obtain ⟨-, v, -, hv2, hv3⟩ := hedge x ⟨⟨h0, hx.1.2⟩, h0, hx.2.2⟩
      obtain ⟨q₁, q₂⟩ := (show ℝ × ℝ from p)
      obtain ⟨z, hz⟩ := surjective_mfderiv_of_ne_zero (hψ.regular x hx.2.1 hx.2.2) (q₂ : ℝ)
      set I : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x
      set J : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x
      set z' : EuclideanSpace ℝ (Fin 3) := z
      refine ⟨z' + ((q₁ - I z') / I v) • v,
        (mfderiv_pair_apply (him x) (himψ x) _).trans (Prod.ext ?_ ?_)⟩
      · show I (z' + _) = q₁
        rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ (show I v ≠ 0 from hv3)]; ring
      · show J (z' + _) = q₂
        rw [map_add, map_smul, show J v = 0 from hv2, smul_zero, add_zero]
        exact hz
    · set I : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x
      set J : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x
      obtain ⟨hGx, hxW⟩ := hφ₀ hx.2.2
      have hJ : ∀ z : EuclideanSpace ℝ (Fin 3),
          J z = 2 * π * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x z) := fun z => by
        show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x z) = _
        rw [(hasMFDerivAt_im_turnedMap h₀.contMDiff hη4' hx.2.2).mfderiv]
        rfl
      obtain ⟨z, hz⟩ := surjective_mfderiv_of_ne_zero (hφ.regular x hx.1.1 hx.1.2)
        ((show ℝ × ℝ from p).1 : ℝ)
      obtain ⟨v, hv, hv'⟩ : ∃ v : EuclideanSpace ℝ (Fin 3), I v = 0 ∧ J v ≠ 0 := by
        by_contra! hall
        obtain ⟨z₁, hz₁⟩ := surjective_mfderiv_of_ne_zero (hφ.regular x hx.1.1 hx.1.2) (1 : ℝ)
        refine hη0 (Or.inl ⟨x, ⟨hxW, by simp [hx.1.2], ⟨z₁, fun h => ?_⟩, fun z hz => ?_⟩, hGx⟩)
        · exact one_ne_zero (α := ℝ) (hz₁.symm.trans h)
        · exact (mul_eq_zero.1 ((hJ z).symm.trans (hall z hz))).resolve_left Real.two_pi_pos.ne'
      set z' : EuclideanSpace ℝ (Fin 3) := z
      refine ⟨z' + (((show ℝ × ℝ from p).2 - J z') / J v) • v,
        (mfderiv_pair_apply (him x) (himψ x) _).trans (Prod.ext ?_ ?_)⟩
      · show I (z' + _) = _
        rw [map_add, map_smul, hv, smul_zero, add_zero]
        exact hz
      · show J (z' + _) = _
        rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv']; ring
  · obtain ⟨-, v, hv1, hv2, hv3⟩ := hedge x hx
    obtain ⟨⟨q₁, q₂⟩, q₃⟩ := (show (ℝ × ℝ) × ℝ from p)
    obtain ⟨z, hz⟩ := hψ.transverse x hx.2.1 hx.2.2 ((q₃, q₂) : ℝ × ℝ)
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 ((mfderiv_pair_apply (hh x) (himψ x) z).symm.trans hz)
    set I : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x
    set J : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x
    set H : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x
    set z' : EuclideanSpace ℝ (Fin 3) := z
    refine ⟨z' + ((q₁ - I z') / I v) • v, (mfderiv_pair_apply ((him x).prodMk_space (himψ x))
      (hh x) _).trans (Prod.ext ((mfderiv_pair_apply (him x) (himψ x) _).trans
        (Prod.ext ?_ ?_)) ?_)⟩
    · show I (z' + _) = q₁
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ (show I v ≠ 0 from hv3)]; ring
    · show J (z' + _) = q₂
      rw [map_add, map_smul, show J v = 0 from hv2, smul_zero, add_zero]
      exact e2
    · show H (z' + _) = q₃
      rw [map_add, map_smul, show H v = 0 from hv1, smul_zero, add_zero]
      exact e1

end Canon.Sutured.Piece
