import Canon.Other.Proofs.Lemmas.Analysis.RegularParameter
import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.SwapChain
import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.EdgeSurface
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.SignedLevel

/-!
# Competitors transversal to a sheet

A competitor is transversal to a sheet at the edge, as the sheet is to the sutures. Lowered inside
the piece by a small value that is regular on the sheet, it is transversal to the sheet everywhere;
the flow of a field that raises it carries the new surface onto the old one.

## Main results

* `Canon.Sutured.eventually_surjective_mfderiv_sub_smul`
* `Canon.Sutured.exists_small_regularValue`
* `Canon.Sutured.Piece.IsCompetitor.exists_transverse`
-/

noncomputable section

open Set Metric Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

/-- A map with onto differential keeps it, near the point, when a small multiple of another is
taken away. -/
theorem eventually_surjective_mfderiv_sub_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {F₀ F₁ : N → V} (h₀ : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ F₀)
    (h₁ : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ F₁) {x : N}
    (hx : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) F₀ x)) :
    ∀ᶠ p : ℝ × N in 𝓝 (0, x),
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) (fun y => F₀ y - p.1 • F₁ y) p.2) := by
  set e := chartAt E3 x
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hsm : ∀ {F : N → V}, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ F →
      ContDiffOn ℝ ∞ (F ∘ e.symm) e.target := fun hF => contMDiffOn_iff_contDiffOn.1
    (hF.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)))
  have hcont : ∀ {F : N → V}, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ F →
      ContinuousAt (fun p : ℝ × N => fderiv ℝ (F ∘ e.symm) (e p.2)) ((0 : ℝ), x) := fun hF =>
    (((hsm hF).continuousOn_fderiv_of_isOpen e.open_target (by simp)).continuousAt
      (e.open_target.mem_nhds (e.map_source hxe))).comp_of_eq
      ((e.continuousAt hxe).comp continuousAt_snd) rfl
  have h := (hcont h₀).sub (continuousAt_fst.smul (hcont h₁))
  have h0 := (surjective_mfderiv_iff x hxe (h₀.mdifferentiableAt (by simp))).1 hx
  filter_upwards [h.eventually_mem ((isOpen_setOf_surjective (X := E3) (V := V)).mem_nhds
      (by simpa using h0)),
    continuousAt_snd.eventually_mem (e.open_source.mem_nhds hxe)] with p hp hpe
  refine (surjective_mfderiv_iff x hpe
    ((h₀.mdifferentiableAt (by simp)).sub ((h₁.mdifferentiableAt (by simp)).const_smul p.1))).2 ?_
  have hd : ∀ {F : N → V}, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ F →
      DifferentiableAt ℝ (F ∘ e.symm) (e p.2) := fun hF =>
    ((hsm hF).contDiffAt (e.open_target.mem_nhds (e.map_source hpe))).differentiableAt (by simp)
  show Surjective (fderiv ℝ (fun z => (F₀ ∘ e.symm) z - p.1 • (F₁ ∘ e.symm) z) (e p.2))
  rw [fderiv_fun_sub (g := fun z => p.1 • (F₁ ∘ e.symm) z) (hd h₀) ((hd h₁).const_smul p.1),
    fderiv_fun_const_smul (hd h₁)]
  exact hp

variable [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ} {g : N → ℝ}

omit [T2Space N] in
/-- Small regular values of a function on the regular part of a level. -/
theorem exists_small_regularValue {O : Set N} (hO : IsOpen O) {F : N → ℝ}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F)
    (hdF : ∀ x ∈ O, F x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ 0)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ Ioo (0 : ℝ) ε, ∀ x ∈ O, F x = 0 → g x = c →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, g y)) x) := by
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact E3 N
  let O' : Opens N := ⟨O, hO⟩
  have hval : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : O' → N) := contMDiff_subtype_val
  have hd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (q : N → V),
      ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ q → ∀ x : O',
      mfderiv (𝓡 3) 𝓘(ℝ, V) (fun y : O' => q y) x = mfderiv (𝓡 3) 𝓘(ℝ, V) q x := by
    intro V _ _ q hq x
    rw [show (fun y : O' => q y) = q ∘ Subtype.val from rfl,
      mfderiv_comp x (hq.mdifferentiableAt (by simp)) (hval.mdifferentiableAt (by simp)),
      mfderiv_subtypeVal_opens]
    exact ContinuousLinearMap.comp_id _
  let F' : O' → ℝ := fun y => F y
  obtain ⟨cs, hι⟩ := exists_isSurfaceIn_zeros (h := F') (hF.comp hval) fun x hx h =>
    hdF x x.2 hx ((hd F hF x).symm.trans h)
  have := hι.isManifold
  have : SecondCountableTopology O' := inferInstanceAs (SecondCountableTopology (O : Set N))
  have : SecondCountableTopology {x : O' // F' x = 0} :=
    IsInducing.subtypeVal.secondCountableTopology
  set f : {x : O' // F' x = 0} → ℝ := fun z => g z.1 * ε⁻¹
  have hgι : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun z : {x : O' // F' x = 0} => g z.1 :=
    (hg.comp hval).comp hι.contMDiff
  obtain ⟨t, ht, hreg⟩ := exists_regularValue (f := f) (hgι.mul contMDiff_const)
  refine ⟨t * ε, ⟨mul_pos ht.1 hε, mul_lt_of_lt_one_left hε ht.2⟩, fun x hx hFx hgx => ?_⟩
  set z : {x : O' // F' x = 0} := ⟨⟨x, hx⟩, hFx⟩
  obtain ⟨z₀, hz₀, hne⟩ := hreg z (by simp [f, z, hgx, hε.ne'])
  have hs : Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun w : {x : O' // F' x = 0} => g w.1) z) := by
    set e := chartAt (EuclideanSpace ℝ (Fin 2)) z₀
    refine Surjective.of_comp (g := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) e.symm (e z)) ?_
    have he : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) e.symm (e z) :=
      (mdifferentiable_chart z₀).symm.mdifferentiableAt (e.map_source hz₀)
    have hc := mfderiv_comp (e z) (g := fun w : {x : O' // F' x = 0} => g w.1)
      (by rw [e.left_inv hz₀]; exact hgι.mdifferentiableAt (by simp)) he
    rw [e.left_inv hz₀, mfderiv_eq_fderiv] at hc
    have hne' : fderiv ℝ ((fun w : {x : O' // F' x = 0} => g w.1) ∘ e.symm) (e z) ≠ 0 := fun h0 =>
      hne (by
        rw [show f ∘ e.symm = fun q => ((fun w : {x : O' // F' x = 0} => g w.1) ∘ e.symm) q * ε⁻¹
          from rfl, fderiv_mul_const (((contMDiffOn_iff_contDiffOn.1 (hgι.comp_contMDiffOn
            contMDiffOn_chart_symm)).contDiffAt
              (e.open_target.mem_nhds (e.map_source hz₀))).differentiableAt (by simp)), h0,
          smul_zero])
    intro r
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ ((fun w : {x : O' // F' x = 0} => g w.1) ∘ e.symm) (e z) v
        ≠ 0 := by
      by_contra! hall
      exact hne' (ContinuousLinearMap.ext hall)
    refine ⟨((show ℝ from r) /
      fderiv ℝ ((fun w : {x : O' // F' x = 0} => g w.1) ∘ e.symm) (e z) v) • v,
      (DFunLike.congr_fun hc _).symm.trans ?_⟩
    exact ((fderiv ℝ ((fun w : {x : O' // F' x = 0} => g w.1) ∘ e.symm) (e z)).map_smul _ v).trans
      (div_mul_cancel₀ (show ℝ from r) hv)
  have h2 := (hι.surjective_mfderiv_comp_iff (h := F') (z := z) (q := fun y : O' => g y)
    ((hF.comp hval).mdifferentiableAt (by simp)) (fun w => w.2)
    (fun h => hdF x hx hFx ((hd F hF _).symm.trans h))
    ((hg.comp hval).mdifferentiableAt (by simp))).1 hs
  rwa [show (fun y : O' => (F' y, g y)) = fun y : O' => (fun w => (F w, g w)) y from rfl,
    hd (fun w => (F w, g w)) (hF.prodMk_space hg)] at h2

/-- **Moving a competitor off tangency.** A competitor gives one of the same Euler characteristic
that is transversal to a given sheet. -/
theorem Piece.IsCompetitor.exists_transverse (hφ : P.IsSheet φ) (hg : P.IsCompetitor g) :
    ∃ g', P.IsCompetitor g' ∧
      eulerCharacteristic ↥(P.side ∩ g' ⁻¹' {0}) = eulerCharacteristic ↥(P.side ∩ g ⁻¹' {0}) ∧
      ∀ x ∈ P.sheet φ, g' x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, g' y)) x) := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace E3 N
  set F : N → ℝ := fun y => (φ y).im
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F := Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hgc := hg.contMDiff
  set S := {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, g y)) x)}
  set Bd := P.sheet φ ∩ g ⁻¹' {0} ∩ (interior S)ᶜ
  have hBd : IsCompact Bd := (hφ.isCompact_sheet.inter_right
    (isClosed_singleton.preimage hgc.continuous)).inter_right isOpen_interior.isClosed_compl
  -- at the edge there is no tangency
  have hBdpos : ∀ x ∈ Bd, 0 < P.height x := fun x hx => hx.1.1.1.lt_of_ne' fun h0 => by
    refine hx.2 (mem_interior_iff_mem_nhds.2 (eventually_surjective_mfderiv_prod hF hgc ?_))
    have h3 := hg.isSignedLevel.surjective_triple hφ h0 hx.1.2 hx.1.1.2
    have hc := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.hasMFDerivAt.comp x
      (((hF.prodMk_space hgc).prodMk_space P.isCompactSide.contMDiff).mdifferentiableAt
        (by simp)).hasMFDerivAt
    rw [show (fun y => (F y, g y)) = (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) ∘
      fun y => ((F y, g y), P.height y) from rfl, hc.mfderiv]
    exact Prod.fst_surjective.comp h3
  obtain ⟨β, hβ0, hβ1, hβI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    (isClosed_le P.continuous_height continuous_const) hBd.isClosed
    (disjoint_left.2 fun x (hx : P.height x ≤ 0) hx' => hx.not_gt (hBdpos x hx'))
  obtain ⟨V, hV, hBdV, hV1⟩ := eventually_nhdsSet_iff_exists.1 hβ1
  have hβc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (β : N → ℝ) := β.contMDiff
  have hβabs : ∀ y, |β y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [(hβI y).1], (hβI y).2⟩
  set T := P.side ∩ g ⁻¹' {0}
  obtain ⟨Φ, O, τ, hΦ, hΦ0, hadd, hO, hTO, -, hτ, hmove, hlip⟩ := exists_flow_tangent isOpen_univ
    hgc.contMDiffOn P.isCompactSide.contMDiff.contMDiffOn hg.isSignedLevel.isCompact (subset_univ T)
    (fun x hx => surjective_mfderiv_of_ne_zero (hg.regular x hx.1 hx.2))
    (fun x hx h0 => surjective_mfderiv_swap_pair (hgc.mdifferentiableAt (by simp))
      (P.isCompactSide.contMDiff.mdifferentiableAt (by simp)) (hg.transverse x h0 hx.2)) (1 : ℝ)
  obtain ⟨L, hL⟩ := hlip β hβc
  -- small parameters
  have hnear : ∀ {A : Set N} (Q : ℝ × N → Prop), IsCompact A →
      (∀ x ∈ A, g x = 0 → ∀ᶠ p in 𝓝 ((0 : ℝ), x), Q p) →
      ∀ᶠ c in 𝓝 (0 : ℝ), ∀ x ∈ A, g x - c * β x = 0 → Q (c, x) := fun {A} Q hA hQ =>
    hA.eventually_forall_of_forall_eventually fun x hx => by
      by_cases h0 : g x = 0
      · exact (hQ x hx h0).mono fun p hp _ => hp
      · filter_upwards [((hgc.continuous.comp continuous_snd).sub (continuous_fst.mul
          (hβc.continuous.comp continuous_snd))).continuousAt.eventually_ne
          (show g (((0 : ℝ), x) : ℝ × N).2 - (((0 : ℝ), x) : ℝ × N).1 * β x ≠ 0 by simpa using h0)]
          with p hp hp0
        exact absurd hp0 hp
  have e1 := hnear (fun p => p.2 ∈ O) P.isCompact_side fun x hx h0 =>
    continuousAt_snd.eventually_mem (hO.mem_nhds (hTO ⟨hx, h0⟩))
  have e2 := hnear
    (fun p => Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => g y - p.1 • β y) p.2))
    P.isCompact_side fun x hx h0 => eventually_surjective_mfderiv_sub_smul hgc hβc
      (surjective_mfderiv_of_ne_zero (hg.regular x hx h0))
  have e3 := hnear (fun p => p.2 ∈ V ∨ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => (F y, g y) - p.1 • ((0 : ℝ), β y)) p.2)) hφ.isCompact_sheet fun x hx h0 => by
    by_cases hxV : x ∈ V
    · exact (continuousAt_snd.eventually_mem (hV.mem_nhds hxV)).mono fun p hp => .inl hp
    · have hxS : x ∈ S := interior_subset (by
        by_contra h
        exact hxV (hBdV ⟨⟨hx, h0⟩, h⟩))
      exact (eventually_surjective_mfderiv_sub_smul (hF.prodMk_space hgc)
        (contMDiff_const.prodMk_space hβc) hxS).mono fun p hp => .inr hp
  obtain ⟨r, hr, hsmall⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and e3))
  set ε := min r (min τ (|L| + 1)⁻¹)
  have hε : 0 < ε := lt_min hr (lt_min hτ (by positivity))
  set W : Set N := {x | 0 < P.height x ∧ 0 < (φ x).re} ∩
    interior {x | F x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ 0}
  have hW : IsOpen W := ((isOpen_lt continuous_const P.continuous_height).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous))).inter
      isOpen_interior
  obtain ⟨c, ⟨hc0, hcε⟩, hcW⟩ := exists_small_regularValue hW hF
    (fun x hx => interior_subset hx.2) hgc hε
  obtain ⟨hcO, hcreg, hcsheet⟩ := hsmall (y := c) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc0]
    exact hcε.trans_le (min_le_left _ _))
  have hcτ : c ≤ τ := hcε.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcL : c * L < 1 := by
    have h1 : c * (|L| + 1) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity), one_div]
      exact hcε.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith [le_abs_self L]
  set g' : N → ℝ := fun y => g y - c * β y
  have hg's : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g' := hgc.sub (contMDiff_const.mul hβc)
  have hedge : ∀ y, P.height y = 0 → g' =ᶠ[𝓝 y] g := fun y hy =>
    (hβ0.filter_mono (nhds_le_nhdsSet (show y ∈ {b | P.height b ≤ 0} from hy.le))).mono
      fun z hz => by
      simp [g', hz]
  set T' := P.side ∩ g' ⁻¹' {0}
  have hT'c : IsCompact T' :=
    P.isCompact_side.inter_right (isClosed_singleton.preimage hg's.continuous)
  -- back along the flow
  set ρ : N → N := fun y => Φ (-g y) y
  have hT' : ∀ y ∈ T', y ∈ O ∧ g y = c * β y ∧ |g y| ≤ τ := fun y hy => by
    have h : g y - c * β y = 0 := hy.2
    have h' : g y = c * β y := by linarith
    refine ⟨hcO y hy.1 h, h', h' ▸ ?_⟩
    rw [abs_mul, abs_of_pos hc0]
    exact (mul_le_of_le_one_right hc0.le (hβabs y)).trans hcτ
  have hρ : BijOn ρ T' T := by
    refine ⟨fun y hy => ?_, fun y hy y' hy' he => ?_, fun x hx => ?_⟩
    · obtain ⟨hyO, -, hle⟩ := hT' y hy
      obtain ⟨-, hg0, hz, hp⟩ := hmove y hyO (-g y) (by rwa [abs_neg])
      refine ⟨?_, show g (Φ (-g y) y) = 0 by simpa using hg0⟩
      exact (show 0 ≤ P.height y from hy.1).eq_or_lt.elim (fun h => ((hz.2 h.symm).symm).le)
        fun h => (hp.2 h).le
    · have hback : ∀ z, Φ (g z) (ρ z) = z := fun z => by
        show Φ (g z) (Φ (-g z) z) = z
        rw [← hadd, add_neg_cancel, hΦ0]
      have h : |g y - g y'| ≤ c * L * |g y - g y'| := by
        calc |g y - g y'| = c * |β (Φ (g y) (ρ y)) - β (Φ (g y') (ρ y))| := by
              rw [hback y, he, hback y', (hT' y hy).2.1, (hT' y' hy').2.1, ← mul_sub, abs_mul,
                abs_of_pos hc0]
          _ ≤ c * L * |g y - g y'| := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (hL (ρ y) _ _) hc0.le
      have h0 : |g y - g y'| = 0 := by nlinarith [abs_nonneg (g y - g y')]
      rw [← hback y, ← hback y', he, sub_eq_zero.1 (abs_eq_zero.1 h0)]
    · have hcont : Continuous fun t : ℝ => t - c * β (Φ t x) := continuous_id.sub
        (continuous_const.mul (hβc.continuous.comp
          (hΦ.comp (continuous_id.prodMk continuous_const))))
      have hb : ∀ t, |c * β (Φ t x)| ≤ c := fun t => by
        rw [abs_mul, abs_of_pos hc0]
        exact mul_le_of_le_one_right hc0.le (hβabs _)
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (by linarith : -c ≤ c) hcont.continuousOn
        (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith [(abs_le.1 (hb (-c))).1],
          by linarith [(abs_le.1 (hb c)).2]⟩)
      obtain ⟨-, hg0, hz, hp⟩ := hmove x (hTO hx) t ((abs_le.2 ht).trans hcτ)
      have hgt : g (Φ t x) = t := by simpa [show g x = 0 from hx.2] using hg0
      refine ⟨Φ t x, ⟨?_, ?_⟩, ?_⟩
      · exact (show 0 ≤ P.height x from hx.1).eq_or_lt.elim (fun h => ((hz.2 h.symm).symm).le)
          fun h => (hp.2 h).le
      · show g (Φ t x) - c * β (Φ t x) = 0
        rw [hgt]
        exact ht0
      · show Φ (-g (Φ t x)) (Φ t x) = x
        rw [hgt, ← hadd, neg_add_cancel, hΦ0]
  have hρc : ContinuousOn ρ T' :=
    (hΦ.comp (hgc.continuous.neg.prodMk continuous_id)).continuousOn
  have : CompactSpace T' := isCompact_iff_compactSpace.1 hT'c
  let θ : T' ≃ₜ T := Continuous.homeoOfEquivCompactToT2 (f := hρ.equiv ρ)
    ((hρc.domRestrict.subtype_mk fun y => hρ.mapsTo y.2) : Continuous _)
  refine ⟨g', ⟨hg's, fun y hy h0 => ?_, fun y hy h0 => ?_, fun y hy => ?_, fun y hy => ?_,
    fun y hy => ⟨fun E => ?_⟩⟩, eulerCharacteristic_eq_of_homotopyEquiv θ.toHomotopyEquiv,
    fun y hy h0 => ?_⟩
  · intro hd
    have hs := hcreg y hy h0
    simp only [smul_eq_mul] at hs
    obtain ⟨v, hv⟩ := hs (1 : ℝ)
    rw [show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g' y = 0 from hd] at hv
    exact zero_ne_one (α := ℝ) hv
  · rw [Filter.EventuallyEq.mfderiv_eq ((hedge y hy).mono fun z hz =>
      show (P.height z, g' z) = (P.height z, g z) by rw [hz])]
    exact hg.transverse y hy ((hedge y hy).eq_of_nhds ▸ h0)
  · rw [(hedge y hy).eq_of_nhds]; exact hg.zero_iff y hy
  · rw [(hedge y hy).eq_of_nhds]; exact hg.pos_iff y hy
  · obtain ⟨E'⟩ := Chartwise.nonempty_homeomorph_connectedComponentIn hT'c hρc hρ hy
    exact (hg.not_sphere (ρ y) (hρ.mapsTo hy)).false (E'.symm.trans E)
  rcases hcsheet y hy h0 with hyV | hs
  · have hpos : 0 < P.height y := not_le.1 fun h => by
      have h1 : β y = 0 :=
        (hβ0.filter_mono (nhds_le_nhdsSet (show y ∈ {b | P.height b ≤ 0} from h))).self_of_nhds
      rw [show β y = 1 from hV1 y hyV] at h1
      exact one_ne_zero h1
    have hyW : y ∈ W := ⟨⟨hpos, by simp [hy.2]⟩, mem_interior_iff_mem_nhds.2
      ((eventually_mfderiv_ne_zero hF (hφ.regular y hy.1 hy.2)).mono fun z hz _ => hz)⟩
    have hFy : F y = 0 := by simp [F, hy.2]
    have hgy : g y = c := by
      have : g y - c * β y = 0 := h0
      rw [show β y = 1 from hV1 y hyV] at this
      linarith
    have heq : (fun z => (F z, g' z)) =ᶠ[𝓝 y] fun z => (F z, g z) - ((0 : ℝ), c) :=
      eventually_of_mem (hV.mem_nhds hyV) fun z hz => by simp [g', show β z = 1 from hV1 z hz]
    have hm := ((hasFDerivAt_id (F y, g y)).sub_const ((0 : ℝ), c)).hasMFDerivAt.comp y
      ((hF.prodMk_space hgc).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [heq.mfderiv_eq, show (fun z => (F z, g z) - ((0 : ℝ), c)) =
      (fun p => id p - ((0 : ℝ), c)) ∘ fun z => (F z, g z) from rfl, hm.mfderiv]
    exact hcW y hyW hFy hgy
  · have e : (fun z => (F z, g' z)) = fun z => (F z, g z) - c • ((0 : ℝ), β z) :=
      funext fun z => by simp [g']
    rw [e]
    exact hs

end Canon.Sutured

end
