import Mathlib.Analysis.Calculus.Deriv.Mul
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials


/-!
# A push into the films

A flow that raises the height near the edge at unit speed can be made to keep the suture function of
the cuts near sutures off the sheet, and near points of the rim off the sutures the function
`2 sign Im φ - (1 + Re φ) height`, which has the same zeros there off the sheet. So it pushes these
sutures and this rim into the films, the rim to the side on which `sign Im φ` is positive.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_push`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ}

/-- For a sheet, a push of the piece off its edge takes compact sets of sutures off the sheet into
the films and compact sets of the rim off the sutures, and what is beside them in the edge on the
side where `sign Im φ` is not negative, to the side where it is positive, the rim into the films. -/
theorem IsSheet.exists_push (hφ : P.IsSheet φ) {S R : Set N} (hS : IsCompact S)
    (hSs : S ⊆ P.sutures) (hS1 : ∀ x ∈ S, φ x ≠ 1) (hR : IsCompact R) (hRr : R ⊆ P.rim φ)
    (hR0 : ∀ x ∈ R, P.sign x ≠ 0) :
    ∃ Φ : ℝ × N → N, Continuous Φ ∧ (∀ x, Φ (0, x) = x) ∧ ∃ O : Set N, IsOpen O ∧ R ⊆ O ∧
      ∃ τ₀ > (0 : ℝ), ∀ t ∈ Ioc 0 τ₀, ∀ x ∈ P.side, 0 < P.height (Φ (t, x)) ∧
        (x ∈ S ∪ R → P.cutSign φ (Φ (t, x)) = 0) ∧
        (x ∈ O → x ∈ P.edge → 0 ≤ P.sign x * (φ x).im →
          0 < P.sign (Φ (t, x)) * (φ (Φ (t, x))).im) := by
  set h := P.height
  set F := P.cutSign φ
  set F₂ : N → ℝ := fun y => 2 * (P.sign y * (φ y).im) - (1 + (φ y).re) * h y
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := P.isCompactSide.contMDiff
  have hσ := P.contMDiff_sign
  have hi : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contMDiff.comp hφ.contMDiff
  have hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).re :=
    Complex.reCLM.contMDiff.comp hφ.contMDiff
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (cutGauge φ) := by
    have : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq (z - 1) := by
      simp only [Complex.normSq_eq_norm_sq]
      exact (contDiff_id.sub contDiff_const).norm_sq ℝ
    exact this.contMDiff.comp hφ.contMDiff
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F := (hg.mul hσ).sub (hh.mul hi)
  have hF₂ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F₂ :=
    (contMDiff_const.mul (hσ.mul hi)).sub ((contMDiff_const.add hr).mul hh)
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ y,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y := fun hf y => hf.mdifferentiableAt (by simp)
  let D : (N → ℝ) → ∀ y, TangentSpace (𝓡 3) y → ℝ := fun f y v =>
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y v
  -- both functions are independent of the height where they are to be kept
  have hindS : ∀ x ∈ S, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, F y)) x) := by
    intro x hx p
    obtain ⟨a, b⟩ := (show ℝ × ℝ from p)
    obtain ⟨h0, hs⟩ := hSs hx
    have hg0 : cutGauge φ x ≠ 0 := fun hg0 =>
      hS1 x hx (sub_eq_zero.1 (Complex.normSq_eq_zero.1 hg0))
    obtain ⟨v, hv⟩ := P.transverse x h0 (by rw [hs, abs_zero]; exact zero_le_one)
      (a, (b + (φ x).im * a) / cutGauge φ x)
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 ((mfderiv_pair_apply (hd hh x) (hd hσ x) v).symm.trans hv)
    obtain ⟨c, hc0, -, hc⟩ := exists_curve_hasDerivAt x v
    have key := (((hc _ (hd hg x)).mul (hc _ (hd hσ x))).sub
      ((hc _ (hd hh x)).mul (hc _ (hd hi x))))
    refine ⟨v, (mfderiv_pair_apply (hd hh x) (hd hF x) v).trans (Prod.ext e1 ?_)⟩
    have e : D F x v = D (cutGauge φ) x v * P.sign (c 0) + cutGauge φ (c 0) * D P.sign x v -
        (D h x v * (φ (c 0)).im + h (c 0) * D (fun y => (φ y).im) x v) :=
      (hc F (hd hF x)).unique key
    replace e1 : D h x v = a := e1
    replace e2 : D P.sign x v = (b + (φ x).im * a) / cutGauge φ x := e2
    show D F x v = b
    rw [e, hc0, e1, e2, show h x = 0 from h0, hs]
    field_simp
    ring
  have hindR : ∀ x ∈ R, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, F₂ y)) x) := by
    intro x hx p
    obtain ⟨a, b⟩ := (show ℝ × ℝ from p)
    obtain ⟨h0, h1⟩ := hRr hx
    obtain ⟨v, hv⟩ := hφ.transverse x h0 h1 (a, (b + 2 * a) / (2 * P.sign x))
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 ((mfderiv_pair_apply (hd hh x) (hd hi x) v).symm.trans hv)
    obtain ⟨c, hc0, -, hc⟩ := exists_curve_hasDerivAt x v
    have key := (((hc _ (hd hσ x)).mul (hc _ (hd hi x))).const_mul 2).sub
      (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hc _ (hd hr x))).mul (hc _ (hd hh x)))
    refine ⟨v, (mfderiv_pair_apply (hd hh x) (hd hF₂ x) v).trans (Prod.ext e1 ?_)⟩
    have e : D F₂ x v =
      2 * (D P.sign x v * (φ (c 0)).im + P.sign (c 0) * D (fun y => (φ y).im) x v) -
        ((0 + D (fun y => (φ y).re) x v) * h (c 0) + (1 + (φ (c 0)).re) * D h x v) :=
      (hc F₂ (hd hF₂ x)).unique key
    replace e1 : D h x v = a := e1
    replace e2 : D (fun y => (φ y).im) x v = (b + 2 * a) / (2 * P.sign x) := e2
    have := hR0 x hx
    show D F₂ x v = b
    rw [e, hc0, e1, e2, show h x = 0 from h0, h1, Complex.one_re, Complex.one_im]
    field_simp
    ring
  -- compact neighbourhoods of the two sets, apart
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  set WS : Set N :=
    interior {y | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, F y)) y)}
  set WR : Set N :=
    interior {y | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, F₂ y)) y)}
  have hRS : R ⊆ WR ∩ Sᶜ := fun x hx => ⟨mem_interior_iff_mem_nhds.2
    (eventually_surjective_mfderiv (hh.prodMk_space hF₂) (hindR x hx)),
    fun hxS => hR0 x hx (hSs hxS).2⟩
  obtain ⟨KR, hKR, hRKR, hKRW⟩ := exists_compact_between hR
    (isOpen_interior.inter hS.isClosed.isOpen_compl) hRS
  obtain ⟨KS, hKS, hSKS, hKSW⟩ := exists_compact_between hS
    (isOpen_interior.inter hKR.isClosed.isOpen_compl) fun x hx =>
    ⟨mem_interior_iff_mem_nhds.2
      (eventually_surjective_mfderiv (hh.prodMk_space hF) (hindS x hx)),
      fun hxK => (hKRW hxK).2 hx⟩
  let Q : (y : N) → Set (TangentSpace (𝓡 3) y) := fun y =>
    {v | D h y v = 1 ∧ (y ∈ KS → D F y v = 0) ∧ (y ∈ KR → D F₂ y v = 0)}
  have hQ : ∀ y, Convex ℝ (Q y) := by
    intro y v hv w hw s t _ _ hst
    have key : ∀ {f : N → ℝ} {e : ℝ}, D f y v = e → D f y w = e → D f y (s • v + t • w) = e :=
      fun {f e} h1 h2 => by
        simp only [D] at *
        rw [map_add, map_smul, map_smul, h1, h2]
        exact (add_smul s t e).symm.trans (by rw [hst, one_smul])
    exact ⟨key hv.1 hw.1, fun hy => key (hv.2.1 hy) (hw.2.1 hy),
      fun hy => key (hv.2.2 hy) (hw.2.2 hy)⟩
  have hpair : ∀ (G : N → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G → ∀ x,
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, G y)) x) →
      ∃ (U : Set N) (Y : (y : N) → TangentSpace (𝓡 3) y), IsOpen U ∧ x ∈ U ∧
        ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 3) N)) U ∧
        ∀ y ∈ U, D h y (Y y) = 1 ∧ D G y (Y y) = 0 := fun G hG x hx => by
    obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
      (hh.prodMk_space hG).contMDiffOn (mem_univ x) hx ((1 : ℝ), (0 : ℝ))
    exact ⟨U, Y, hU, hxU, hY, fun y hy => Prod.ext_iff.1
      ((mfderiv_pair_apply (hd hh y) (hd hG y) _).symm.trans (hYv y hy))⟩
  obtain ⟨G, X, V, hGf, hV, hEV, hX⟩ :=
    exists_flow_mem_of_local P.isCompact_edge Q hQ fun x hx => by
    by_cases hxS : x ∈ KS
    · obtain ⟨U, Y, hU, hxU, hY, hYv⟩ := hpair F hF x (interior_subset (hKSW hxS).1)
      exact ⟨U ∩ KRᶜ, Y, hU.inter hKR.isClosed.isOpen_compl, ⟨hxU, (hKSW hxS).2⟩,
        hY.mono inter_subset_left,
        fun y hy => ⟨(hYv y hy.1).1, fun _ => (hYv y hy.1).2, fun h' => absurd h' hy.2⟩⟩
    by_cases hxR : x ∈ KR
    · obtain ⟨U, Y, hU, hxU, hY, hYv⟩ := hpair F₂ hF₂ x (interior_subset (hKRW hxR).1)
      exact ⟨U ∩ KSᶜ, Y, hU.inter hKS.isClosed.isOpen_compl, ⟨hxU, hxS⟩,
        hY.mono inter_subset_left,
        fun y hy => ⟨(hYv y hy.1).1, fun h' => absurd h' hy.2, fun _ => (hYv y hy.1).2⟩⟩
    obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq_one isOpen_univ
      hh.contMDiffOn (mem_univ x) (P.isCompactSide.regular x hx)
    exact ⟨U ∩ (KS ∪ KR)ᶜ, Y, hU.inter (hKS.union hKR).isClosed.isOpen_compl,
      ⟨hxU, fun h' => h'.elim hxS hxR⟩, hY.mono inter_subset_left,
      fun y hy => ⟨hYv y hy.1, fun h' => absurd (.inl h') hy.2,
        fun h' => absurd (.inr h') hy.2⟩⟩
  obtain ⟨LE, hLE, hELE, hLEV⟩ := exists_compact_between P.isCompact_edge hV hEV
  set W₀ : Set N := interior KR ∩ V ∩ ({y | 0 < 1 + (φ y).re} ∩ {y | P.sign y ≠ 0})
  have hW₀ : IsOpen W₀ := (isOpen_interior.inter hV).inter ((isOpen_lt continuous_const
    (continuous_const.add hr.continuous)).inter (isOpen_ne_fun hσ.continuous continuous_const))
  obtain ⟨LR, hLR, hRLR, hLRO⟩ := exists_compact_between hR hW₀ fun x hx =>
    ⟨⟨hRKR hx, hEV (hRr hx).1⟩, by simp [(hRr hx).2], hR0 x hx⟩
  have hfar : IsCompact (P.side \ interior LE) := P.isCompact_side.diff isOpen_interior
  have hfar0 : P.side \ interior LE ⊆ {y | 0 < h y} := fun y hy =>
    lt_of_le_of_ne hy.1 fun h0 => hy.2 (hELE h0.symm)
  obtain ⟨τ₀, hτ₀, hτ⟩ := exists_pos_forall_abs_le
    ((eventually_forall_mem_flow hGf hLE hV hLEV).and <|
    (eventually_forall_mem_flow hGf hfar (isOpen_lt continuous_const hh.continuous) hfar0).and <|
    (eventually_forall_mem_flow hGf hS (isOpen_interior.inter hV)
      (fun x hx => ⟨hSKS hx, hEV (hSs hx).1⟩)).and <|
    eventually_forall_mem_flow hGf hLR hW₀ hLRO)
  have hbetw : ∀ {t r : ℝ}, t ∈ Ioc 0 τ₀ → r ∈ uIcc 0 t → |r| ≤ τ₀ := fun ht hr =>
    (abs_le_abs_of_mem_uIcc_zero hr).trans ((abs_of_pos ht.1).le.trans ht.2)
  refine ⟨fun p => G p.1 p.2, hGf.contMDiff.continuous, hGf.map_zero, interior LR,
    isOpen_interior, hRLR, τ₀, hτ₀, fun t ht x hx => ?_⟩
  have hup : x ∈ LE → h (G t x) = h x + t := fun hxL => by
    rw [hGf.apply_eq_add_mul hh (c := 1) fun r hr => (hX _ ((hτ r (hbetw ht hr)).1 x hxL)).1,
      one_mul]
  have hedge : x ∈ P.edge → h (G t x) = t := fun hxe => by
    rw [hup (interior_subset (hELE hxe)), show h x = 0 from hxe, zero_add]
  have hpos : 0 < h (G t x) := by
    by_cases hxL : x ∈ LE
    · rw [hup hxL]; exact add_pos_of_nonneg_of_pos hx ht.1
    · exact (hτ t (hbetw ht right_mem_uIcc)).2.1 x ⟨hx, fun h' => hxL (interior_subset h')⟩
  have hR₂ : x ∈ LR → F₂ (G t x) = F₂ x := fun hxR => by
    rw [hGf.apply_eq_add_mul hF₂ (c := 0) fun r hr => (hX _
      ((hτ r (hbetw ht hr)).2.2.2 x hxR).1.2).2.2
        (interior_subset ((hτ r (hbetw ht hr)).2.2.2 x hxR).1.1), zero_mul, add_zero]
  refine ⟨hpos, fun hxSR => ?_, fun hxO hxe hs => ?_⟩
  · rcases hxSR with hxS | hxR
    · show F (G t x) = 0
      rw [hGf.apply_eq_add_mul hF (c := 0) fun r hr => (hX _
        ((hτ r (hbetw ht hr)).2.2.1 x hxS).2).2.1
          (interior_subset ((hτ r (hbetw ht hr)).2.2.1 x hxS).1), zero_mul, add_zero]
      simp [F, cutSign, (hSs hxS).1, (hSs hxS).2]
    · have hxL := interior_subset (hRLR hxR)
      have e : F₂ (G t x) = 0 := by
        rw [hR₂ hxL]
        simp [F₂, h, (hRr hxR).1, (hRr hxR).2]
      have hre : 0 < 1 + (φ (G t x)).re := ((hτ t (hbetw ht right_mem_uIcc)).2.2.2 x hxL).2.1
      have hn : (φ (G t x)).re * (φ (G t x)).re + (φ (G t x)).im * (φ (G t x)).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one _ hpos.le, one_pow]
      refine (mul_eq_zero.1 (?_ : (1 + (φ (G t x)).re) * F (G t x) = 0)).resolve_left hre.ne'
      simp only [F, F₂, h, cutSign, cutGauge, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, sub_zero] at e ⊢
      linear_combination (φ (G t x)).im * e + P.sign (G t x) * ((φ (G t x)).re - 1) * hn
  · have hxL := interior_subset hxO
    have e := hR₂ hxL
    simp only [F₂, show h x = 0 from hxe, hedge hxe] at e
    have hre : 0 < 1 + (φ (G t x)).re := ((hτ t (hbetw ht right_mem_uIcc)).2.2.2 x hxL).2.1
    nlinarith [mul_pos hre ht.1]

end Canon.Sutured.Piece

end
