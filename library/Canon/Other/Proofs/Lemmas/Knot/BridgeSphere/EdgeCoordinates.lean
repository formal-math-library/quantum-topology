import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.EdgeStraighten
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.LevelTwist

/-!
# Coordinates about an edge in which its two feet are apart

The straightened edge is twisted under its middle so that the lines that meet the lower ball are
none of those that meet the upper one.

## Main definitions

* `Canon.BridgeSphere.IsEdgeCoordinates`.

## Main results

* `Canon.BridgeSphere.exists_isEdgeCoordinates`.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Coordinates `Ψ` about the edge `A`, the identity on the radius `a`: along the lines with
direction in the open set `T` about the edge circle there is no knot and `F` never falls; it is
constant below `a` off `Nl` and above `a` off `Nu`, and these two are apart. -/
structure IsEdgeCoordinates (M : Knot) (φ : AmbientIsotopy) (F : E → ℝ) (σ τ : E) (A : Set E)
    (Ψ : AmbientIsotopy) (l a u : ℝ) (T Nl Nu : Set E) : Prop where
  bounds : 0 < l ∧ l < ‖φ.toFun 1 σ‖ ∧ ‖φ.toFun 1 σ‖ < a ∧ a < ‖φ.toFun 1 τ‖ ∧
    ‖φ.toFun 1 τ‖ < u
  norm : ∀ x, ‖Ψ.toFun 1 x‖ = ‖x‖
  anchor : ∀ x, ‖x‖ = a → Ψ.toFun 1 x = x
  isOpen : IsOpen T ∧ IsOpen Nl ∧ IsOpen Nu
  subset : edgeCircle φ A a ⊆ T
  knot : ∀ x ∈ T, ‖x‖ = 1 → ∀ r ∈ Icc l u, Ψ.toFun 1 (r • x) ∉ φ.toFun 1 '' range M.curve
  mono : ∀ x ∈ T, ‖x‖ = 1 → MonotoneOn (fun r => F (Ψ.toFun 1 (r • x))) (Icc l u)
  lower : ∀ x ∈ T, ‖x‖ = 1 → x ∉ Nl → ∀ r ∈ Icc l a, F (Ψ.toFun 1 (r • x)) = F (a • x)
  upper : ∀ x ∈ T, ‖x‖ = 1 → x ∉ Nu → ∀ r ∈ Icc a u, F (Ψ.toFun 1 (r • x)) = F (a • x)
  apart : IsCompact (closure Nu) ∧ Disjoint (closure Nl) (closure Nu)

variable {M : Knot} {φ : AmbientIsotopy} {σ τ : E} {A : Set E} {a : ℝ}

/-- The edge circle lies on the sphere and is compact, connected and isolated among the zeros of
the function of the placed sphere, which is regular there. -/
lemma edgeCircle_properties (h : IsPosition M φ) (he : IsEdge (radialHeight φ) σ τ A) {o : ℝ}
    (ho : o ≠ 0) (ha1 : ‖φ.toFun 1 σ‖ < a) (ha2 : a < ‖φ.toFun 1 τ‖) :
    IsCompact (edgeCircle φ A a) ∧ IsPreconnected (edgeCircle φ A a) ∧
      ∀ x ∈ edgeCircle φ A a, o * insideFun φ (a • x) = 0 ∧
        (∃ v, ⟪x, v⟫ = 0 ∧ fderiv ℝ (fun z => o * insideFun φ (a • z)) x v ≠ 0) ∧
        ∀ᶠ z in 𝓝 x, ‖z‖ = 1 → o * insideFun φ (a • z) = 0 → z ∈ edgeCircle φ A a := by
  have hgc := (contDiff_radialHeight φ).continuous
  have hφ : Continuous (φ.toFun 1) := (φ.smooth_at 1).continuous
  have ha : 0 < a := (norm_nonneg _).trans_lt ha1
  set B : Set E := {x ∈ A | ‖φ.toFun 1 x‖ ∈ ({a} : Set ℝ)} with hBdef
  have heq : edgeCircle φ A a = (fun x => a⁻¹ • φ.toFun 1 x) '' B := by
    ext x
    constructor
    · rintro ⟨hx, z, hz, e⟩
      refine ⟨z, ⟨hz, ?_⟩, by simp [e, smul_smul, ha.ne']⟩
      rw [mem_singleton_iff, e, norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos ha]
    · rintro ⟨z, ⟨hz, hza⟩, rfl⟩
      refine ⟨?_, z, hz, by simp [smul_smul, ha.ne']⟩
      rw [norm_smul, mem_singleton_iff.1 hza, norm_inv, Real.norm_eq_abs, abs_of_pos ha,
        inv_mul_cancel₀ ha.ne']
  have hBc : IsCompact B := by
    refine he.isCompact_closure.of_isClosed_subset ?_ fun x hx => subset_closure hx.1
    have : B = closure A ∩ {x | ‖φ.toFun 1 x‖ = a} := by
      ext x
      refine ⟨fun hx => ⟨subset_closure hx.1, hx.2⟩, fun ⟨hx, hxa⟩ => ⟨?_, hxa⟩⟩
      replace hxa : ‖φ.toFun 1 x‖ = a := hxa
      exact he.mem_of_mem_closure hx (pow_lt_pow_left₀ (hxa ▸ ha1) (norm_nonneg _) two_ne_zero)
        (pow_lt_pow_left₀ (hxa ▸ ha2) (norm_nonneg _) two_ne_zero)
    rw [this]
    exact isClosed_closure.inter (isClosed_eq hφ.norm continuous_const)
  refine ⟨heq ▸ hBc.image (hφ.const_smul a⁻¹), heq ▸ (he.isPreconnected_band h.ne_zero
    ordConnected_singleton).image _ (hφ.const_smul a⁻¹).continuousOn, ?_⟩
  rintro x ⟨hx, z, hz, hze⟩
  have hnot : z ∉ sphereCritical (radialHeight φ) := fun hc =>
    eq_empty_iff_forall_notMem.1 he.critical z ⟨hc, hz⟩
  obtain ⟨v, hv, hv'⟩ := exists_fderiv_insideFun_ne_zero (he.of_mem hz).1 hnot
  rw [hze] at hv hv'
  refine ⟨?_, ⟨v, by simpa [real_inner_smul_left, ha.ne'] using hv, ?_⟩, ?_⟩
  · rw [← hze, (insideFun_eq_zero_iff φ).2 ⟨z, by simpa using (he.of_mem hz).1, rfl⟩, mul_zero]
  · have hd : HasFDerivAt (fun z : E => o * insideFun φ (a • z))
        (o • (fderiv ℝ (insideFun φ) (a • x)).comp (a • ContinuousLinearMap.id ℝ E)) x :=
      (((contDiff_insideFun φ).differentiable (by simp) _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul a)).const_mul o
    rw [hd.fderiv]
    simp [ho, ha.ne', hv']
  · have hev : ∀ᶠ w in 𝓝 x, ‖φ.invFun 1 (a • w)‖ = 1 → φ.invFun 1 (a • w) ∈ A := by
      have ht : Tendsto (fun w : E => φ.invFun 1 (a • w)) (𝓝 x) (𝓝 z) := by
        have := ((φ.smooth_inv_at 1).continuous.comp (continuous_id.const_smul a)).tendsto x
        simpa [← hze, φ.left_inv, Function.comp_def] using this
      exact ht.eventually (he.eventually_mem hgc hz)
    filter_upwards [hev] with w hw hwn hw0
    obtain ⟨p, hp, hpe⟩ := (insideFun_eq_zero_iff φ).1 ((mul_eq_zero.1 hw0).resolve_left ho)
    rw [← hpe, φ.left_inv] at hw
    exact ⟨hwn, p, hw (by simpa using hp), hpe⟩

/-- An edge free of the knot, with the height rising at both ends into the side where `o` times
the function of the placed sphere is positive, has coordinates in which its feet are apart. -/
theorem exists_isEdgeCoordinates (h : IsPosition M φ) (he : IsEdge (radialHeight φ) σ τ A)
    (hσj : IsJoin (radialHeight φ) σ) (hτj : IsJoin (fun x => -radialHeight φ x) τ)
    (hfree : ∀ t, M.curve t ∉ closure A) {o : ℝ} (ho : o ≠ 0)
    (hσp : 0 < fderiv ℝ (fun z => o * insideFun φ z) (φ.toFun 1 σ) (φ.toFun 1 σ))
    (hτp : 0 < fderiv ℝ (fun z => o * insideFun φ z) (φ.toFun 1 τ) (φ.toFun 1 τ))
    (ha1 : ‖φ.toFun 1 σ‖ < a) (ha2 : a < ‖φ.toFun 1 τ‖) :
    ∃ Ψ l u T Nl Nu,
      IsEdgeCoordinates M φ (fun z => o * insideFun φ z) σ τ A Ψ l a u T Nl Nu := by
  obtain ⟨ψ, l, r₁, r₂, u, W, O, Kl, Ku, hs⟩ :=
    exists_isEdgeStraightened h he hσj hτj hfree ho hσp hτp ha1 ha2
  set F : E → ℝ := fun z => o * insideFun φ z
  set e := edgeCircle φ A a
  obtain ⟨hl, h1, h2, h3, h4, h5, h6⟩ := hs.bounds
  obtain ⟨hec, hep, hprop⟩ := edgeCircle_properties h he ho ha1 ha2
  have he1 : ∀ x ∈ e, ‖x‖ = 1 := fun x hx => hx.1
  set m₁ := (2 * r₁ + a) / 3 with hm₁
  set m₂ := (r₁ + 2 * a) / 3 with hm₂
  have hf : ContDiff ℝ ∞ fun z : E => o * insideFun φ (a • z) :=
    contDiff_const.mul ((contDiff_insideFun φ).comp (contDiff_id.const_smul a))
  obtain ⟨R, hRn, hRfix, hRkeep, g, hg, hgK⟩ := exists_levelTwist hf hec hep he1
    (fun x hx z hz => by rw [(hprop x hx).1, (hprop z hz).1]) (fun x hx => (hprop x hx).2.1)
    (fun x hx => (hprop x hx).2.2.mono fun z hz hn e' => hz hn (e'.trans (hprop x hx).1))
    hs.closed.1 hs.closed.2 hs.proper.2 hs.proper.1 hl (show m₁ < m₂ by linarith)
  have hRf : ∀ (x : E) (r : ℝ), m₂ ≤ r → ‖x‖ = 1 → 0 < r → R.toFun 1 (r • x) = r • x := fun x r hr hx hr0 =>
    hRfix 1 _ (by rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos hr0]; exact hr)
  have hR1 : ∀ (x : E) (r : ℝ), ‖x‖ = 1 → 0 < r → ‖r⁻¹ • R.toFun 1 (r • x)‖ = 1 := fun x r hx hr0 => by
    rw [norm_smul, hRn, norm_smul, hx, mul_one, norm_inv, inv_mul_cancel₀]
    exact norm_ne_zero_iff.2 hr0.ne'
  have hΨ : ∀ (x : E) (r : ℝ), 0 < r →
      (R.trans ψ).toFun 1 (r • x) = ψ.toFun 1 (r • (r⁻¹ • R.toFun 1 (r • x))) := fun x r hr0 => by
    rw [smul_inv_smul₀ hr0.ne']
    rfl
  have hcR : Continuous fun p : ℝ × E => R.toFun 1 (p.1 • p.2) :=
    (R.smooth_at 1).continuous.comp (continuous_fst.smul continuous_snd)
  -- the directions of the lower lines into the ball
  set Kl' : Set E := e ∩ (fun x => l⁻¹ • R.toFun 1 (l • x)) ⁻¹' Kl
  have hKl' : IsCompact Kl' := hec.inter_right (hs.closed.1.preimage
    (((R.smooth_at 1).continuous.comp (continuous_id.const_smul l)).const_smul l⁻¹))
  have hKu' : IsCompact (e ∩ Ku) := hec.inter_right hs.closed.2
  have hdisj : Disjoint Kl' (e ∩ Ku) := Set.disjoint_left.2 fun x hx hx' =>
    hgK x hx.1 hx'.2 (hg l ⟨le_rfl, by linarith⟩ x (he1 x hx.1) ▸ hx.2)
  obtain ⟨ε, hε, hεd⟩ := hdisj.exists_cthickenings hKl' hKu'.isClosed
  set Nl := thickening ε Kl'
  set Nu := thickening ε (e ∩ Ku)
  -- the conditions on a direction
  set S : Set E := {x | (∀ r ∈ Icc l u, (R.trans ψ).toFun 1 (r • x) ∈ W) ∧
    (∀ p ∈ Icc l u ×ˢ Icc m₁ a, ψ.toFun 1 (p.2 • (p.1⁻¹ • R.toFun 1 (p.1 • x))) ∈ O) ∧
    (x ∈ Nl ∨ ∀ r ∈ Icc l m₁, (R.trans ψ).toFun 1 (r • x) ∈ O) ∧
    (x ∈ Nu ∨ ∀ r ∈ Icc a u, (R.trans ψ).toFun 1 (r • x) ∈ O)}
  have hcΨ : Continuous fun p : E × ℝ => (R.trans ψ).toFun 1 (p.2 • p.1) :=
    ((R.trans ψ).smooth_at 1).continuous.comp (continuous_snd.smul continuous_fst)
  have hopen : ∀ {x : E} {J : Set ℝ} {V : Set E}, IsCompact J → IsOpen V →
      (∀ r ∈ J, (R.trans ψ).toFun 1 (r • x) ∈ V) →
      ∀ᶠ z in 𝓝 x, ∀ r ∈ J, (R.trans ψ).toFun 1 (r • z) ∈ V := fun {x J V} hJ hV hx =>
    hJ.eventually_forall_of_forall_eventually fun r hr =>
      hcΨ.continuousAt.eventually_mem (hV.mem_nhds (hx r hr))
  have heS : e ⊆ interior S := by
    intro x hx
    have hx1 := he1 x hx
    have hz : ∀ r : ℝ, 0 < r → r⁻¹ • R.toFun 1 (r • x) ∈ e := fun r hr => (hRkeep r x hr hx1).2 hx
    have hmidW : ∀ r ∈ Icc l u, (R.trans ψ).toFun 1 (r • x) ∈ W := fun r hr => by
      rw [hΨ x r (hl.trans_le hr.1)]
      rcases le_total r r₁ with hr1 | hr1
      · exact (hs.lower _ (hz r (hl.trans_le hr.1)) r ⟨hr.1, hr1⟩).1
      rcases le_total r r₂ with hr2 | hr2
      · exact (hs.middle _ (hz r (hl.trans_le hr.1)) r ⟨hr1, hr2⟩).2
      · exact (hs.upper _ (hz r (hl.trans_le hr.1)) r ⟨hr2, hr.2⟩).1
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [hopen isCompact_Icc hs.isOpen_W hmidW,
      (isCompact_Icc (a := l) (b := u)).prod (isCompact_Icc (a := m₁) (b := a))
        |>.eventually_forall_of_forall_eventually (x₀ := x)
          (P := fun (z : E) (p : ℝ × ℝ) => ψ.toFun 1 (p.2 • (p.1⁻¹ • R.toFun 1 (p.1 • z))) ∈ O)
          fun p hp => by
          refine ContinuousAt.eventually_mem ?_ (hs.isOpen_O.mem_nhds
            (hs.middle _ (hz p.1 (hl.trans_le hp.1.1)) p.2
              ⟨by linarith [hp.2.1], hp.2.2.trans h4.le⟩).1)
          exact (ψ.smooth_at 1).continuous.continuousAt.comp'
            ((continuous_snd.comp continuous_snd).continuousAt.smul
              (((continuous_fst.comp continuous_snd).continuousAt.inv₀
                (show ((x, p) : E × ℝ × ℝ).2.1 ≠ 0 from (hl.trans_le hp.1.1).ne')).smul
                (hcR.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)).continuousAt)),
      show ∀ᶠ z in 𝓝 x, z ∈ Nl ∨ ∀ r ∈ Icc l m₁, (R.trans ψ).toFun 1 (r • z) ∈ O by
        by_cases hK : x ∈ Kl'
        · exact (isOpen_thickening.eventually_mem (self_subset_thickening hε _ hK)).mono
            fun z hz => Or.inl hz
        refine (hopen isCompact_Icc hs.isOpen_O fun r hr => ?_).mono fun z hz => Or.inr hz
        rw [hΨ x r (hl.trans_le hr.1)]
        rcases le_total r r₁ with hr1 | hr1
        · refine (hs.lower _ (hz r (hl.trans_le hr.1)) r ⟨hr.1, hr1⟩).2 fun hk => hK ⟨hx, ?_⟩
          show l⁻¹ • R.toFun 1 (l • x) ∈ Kl
          rwa [hg l ⟨le_rfl, by linarith [hr.1, hr.2]⟩ x hx1, ← hg r hr x hx1]
        · exact (hs.middle _ (hz r (hl.trans_le hr.1)) r ⟨hr1, by linarith [hr.2]⟩).1,
      show ∀ᶠ z in 𝓝 x, z ∈ Nu ∨ ∀ r ∈ Icc a u, (R.trans ψ).toFun 1 (r • z) ∈ O by
        by_cases hK : x ∈ Ku
        · exact (isOpen_thickening.eventually_mem (self_subset_thickening hε (e ∩ Ku) ⟨hx, hK⟩)).mono
            fun z hz => Or.inl hz
        refine (hopen isCompact_Icc hs.isOpen_O fun r hr => ?_).mono fun z hz => Or.inr hz
        show ψ.toFun 1 (R.toFun 1 (r • x)) ∈ O
        rw [hRf x r (by linarith [hr.1]) hx1 (by linarith [hr.1])]
        rcases le_total r r₂ with hr2 | hr2
        · exact (hs.middle x hx r ⟨by linarith [hr.1], hr2⟩).1
        · exact (hs.upper x hx r ⟨hr2, hr.2⟩).2 hK] with z h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hS : ∀ x ∈ interior S, x ∈ S := fun x hx => interior_subset hx
  have hup : ∀ (x : E) (r : ℝ), ‖x‖ = 1 → a ≤ r → (R.trans ψ).toFun 1 (r • x) = ψ.toFun 1 (r • x) :=
    fun x r hx hr => by
      show ψ.toFun 1 (R.toFun 1 (r • x)) = _
      rw [hRf x r (by linarith) hx (by linarith)]
  -- the middle piece is constant
  have hmid : ∀ x ∈ S, ‖x‖ = 1 → ∀ r ∈ Icc m₁ a,
      F ((R.trans ψ).toFun 1 (r • x)) = F (a • x) := fun x hx hx1 r hr => by
    have hr0 : 0 < r := by linarith [hr.1]
    set z := r⁻¹ • R.toFun 1 (r • x)
    rw [hΨ x r hr0, hs.exact z (hR1 x r hx1 hr0) r ⟨by linarith [hr.1], by linarith [hr.2]⟩ a
      ⟨by linarith, by linarith⟩ hr.2 fun v hv =>
        hx.2.1 (r, v) ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, hr.1.trans hv.1, hv.2⟩,
      hs.anchor _ (by rw [norm_smul, hR1 x r hx1 hr0, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith)])]
    exact (hRkeep r x hr0 hx1).1
  have hlow : ∀ x, ‖x‖ = 1 → ∀ r ∈ Icc l m₁, (R.trans ψ).toFun 1 (r • x) = ψ.toFun 1 (r • g x) :=
    fun x hx r hr => by rw [hΨ x r (hl.trans_le hr.1), hg r hr x hx]
  have hgn : ∀ x, ‖x‖ = 1 → ‖g x‖ = 1 := fun x hx => by
    rw [← hg l ⟨le_rfl, by linarith⟩ x hx]
    exact hR1 x l hx hl
  refine ⟨R.trans ψ, l, u, interior S, Nl, Nu, ⟨hl, h1, ha1, ha2, h6⟩, fun x => ?_, fun x hx => ?_,
    ⟨isOpen_interior, isOpen_thickening, isOpen_thickening⟩, heS,
    fun x hx hx1 r hr => hs.knot _ ((hS x hx).1 r hr), fun x hx hx1 => ?_,
    fun x hx hx1 hxN r hr => ?_, fun x hx hx1 hxN r hr => ?_, ⟨?_, ?_⟩⟩
  · show ‖ψ.toFun 1 (R.toFun 1 x)‖ = ‖x‖
    rw [hs.norm, hRn]
  · show ψ.toFun 1 (R.toFun 1 x) = x
    rw [hRfix 1 x (by linarith), hs.anchor x hx]
  · intro p hp q hq hpq
    have key : ∀ p q, l ≤ p → q ≤ u → p ≤ q → (q ≤ m₁ ∨ a ≤ p ∨ m₁ ≤ p ∧ q ≤ a) →
        F ((R.trans ψ).toFun 1 (p • x)) ≤ F ((R.trans ψ).toFun 1 (q • x)) := by
      rintro p q hp hq hpq (hq' | hp' | ⟨hp', hq'⟩)
      · rw [hlow x hx1 p ⟨hp, hpq.trans hq'⟩, hlow x hx1 q ⟨hp.trans hpq, hq'⟩]
        refine hs.mono _ (hgn x hx1) p ⟨hp, hpq.trans hq⟩ q ⟨hp.trans hpq, hq⟩ hpq fun r hr => ?_
        rw [← hlow x hx1 r ⟨hp.trans hr.1, hr.2.trans hq'⟩]
        exact (hS x hx).1 r ⟨hp.trans hr.1, hr.2.trans hq⟩
      · rw [hup x p hx1 hp', hup x q hx1 (hp'.trans hpq)]
        refine hs.mono x hx1 p ⟨hp, hpq.trans hq⟩ q ⟨hp.trans hpq, hq⟩ hpq fun r hr => ?_
        rw [← hup x r hx1 (hp'.trans hr.1)]
        exact (hS x hx).1 r ⟨hp.trans hr.1, hr.2.trans hq⟩
      · rw [hmid x (hS x hx) hx1 p ⟨hp', hpq.trans hq'⟩,
          hmid x (hS x hx) hx1 q ⟨hp'.trans hpq, hq'⟩]
    show F _ ≤ F _
    have hp1 := hp.1
    have hq2 := hq.2
    rcases le_total q m₁ with hq1 | hq1
    · exact key p q hp1 hq2 hpq (Or.inl hq1)
    rcases le_total a p with hp2 | hp2
    · exact key p q hp1 hq2 hpq (Or.inr (Or.inl hp2))
    have h7 : F ((R.trans ψ).toFun 1 (p • x)) ≤ F ((R.trans ψ).toFun 1 (max p m₁ • x)) := by
      rcases le_total p m₁ with hpm | hpm
      · rw [max_eq_right hpm]
        exact key p m₁ hp1 (by linarith) hpm (Or.inl le_rfl)
      · rw [max_eq_left hpm]
    have h8 : F ((R.trans ψ).toFun 1 (min q a • x)) ≤ F ((R.trans ψ).toFun 1 (q • x)) := by
      rcases le_total a q with hqa | hqa
      · rw [min_eq_right hqa]
        exact key a q (by linarith) hq2 hqa (Or.inr (Or.inl le_rfl))
      · rw [min_eq_left hqa]
    refine h7.trans (le_trans ?_ h8)
    exact key (max p m₁) (min q a) (hp1.trans (le_max_left _ _)) ((min_le_left _ _).trans hq2)
      (max_le (le_min hpq hp2) (le_min hq1 (by linarith)))
      (Or.inr (Or.inr ⟨le_max_right _ _, min_le_right _ _⟩))
  · rcases le_total m₁ r with hr1 | hr1
    · exact hmid x (hS x hx) hx1 r ⟨hr1, hr.2⟩
    have hO := (hS x hx).2.2.1.resolve_left hxN
    rw [hlow x hx1 r ⟨hr.1, hr1⟩, hs.exact _ (hgn x hx1) r ⟨hr.1, by linarith [hr.2]⟩ m₁
      ⟨by linarith, by linarith⟩ hr1 fun v hv => by
        rw [← hlow x hx1 v ⟨hr.1.trans hv.1, hv.2⟩]
        exact hO v ⟨hr.1.trans hv.1, hv.2⟩,
      ← hlow x hx1 m₁ ⟨by linarith, le_rfl⟩]
    exact hmid x (hS x hx) hx1 m₁ ⟨le_rfl, by linarith⟩
  · have hO := (hS x hx).2.2.2.resolve_left hxN
    rw [hup x r hx1 hr.1, ← hs.exact x hx1 a ⟨by linarith, by linarith⟩ r
      ⟨by linarith [hr.1], hr.2⟩ hr.1 fun v hv => by
        rw [← hup x v hx1 hv.1]
        exact hO v ⟨hv.1, hv.2.trans hr.2⟩,
      hs.anchor _ (by rw [norm_smul, hx1, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)])]
  · exact hKu'.cthickening.of_isClosed_subset isClosed_closure
      (closure_thickening_subset_cthickening _ _)
  · exact hεd.mono (closure_thickening_subset_cthickening _ _)
      (closure_thickening_subset_cthickening _ _)

end Canon.BridgeSphere

end
