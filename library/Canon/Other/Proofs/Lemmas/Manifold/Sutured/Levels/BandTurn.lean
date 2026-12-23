import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.BandAngle
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.SameSets
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Turning the bands of a sheet towards another suture function

A sheet with a band rim has on the edge a turn, transversal at every stage, after which it is on
each band about a filled suture a function of the suture function of a piece with the same sets,
and has all its parallels of filled sutures as near to these as required.

## Main definitions

* `Canon.Sutured.turnedSign`

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_bandTurn`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- First `s` is stretched to `L s`, then interpolated to `L g`. -/
def turnedSign (L s g u : ℝ) : ℝ :=
  (1 + (L - 1) * Real.smoothTransition (2 * u)) *
    ((1 - Real.smoothTransition (2 * u - 1)) * s + Real.smoothTransition (2 * u - 1) * g)

theorem turnedSign_zero (L s g : ℝ) : turnedSign L s g 0 = s := by
  simp [turnedSign, Real.smoothTransition.zero_of_nonpos]

theorem turnedSign_one (L s g : ℝ) : turnedSign L s g 1 = L * g := by
  norm_num [turnedSign, Real.smoothTransition.one_of_one_le]

theorem contDiff_turnedSign (L : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => turnedSign L p.1 p.2.1 p.2.2 := by
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Real.smoothTransition (2 * p.2.2 - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul h2).sub contDiff_const)
  exact (contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul h2)))).mul (((contDiff_const.sub hw).mul contDiff_fst).add
      (hw.mul (contDiff_fst.comp contDiff_snd)))

theorem turnedSign_neg (L s g u : ℝ) : turnedSign L (-s) (-g) u = -turnedSign L s g u := by
  simp only [turnedSign]
  ring

/-- The second phase starts after the stretch is complete. -/
theorem turnedSign_eq (L s g : ℝ) {u : ℝ} (hu : 0 < Real.smoothTransition (2 * u - 1)) :
    turnedSign L s g u = L * ((1 - Real.smoothTransition (2 * u - 1)) * s +
      Real.smoothTransition (2 * u - 1) * g) := by
  have h : 1 ≤ 2 * u := by
    by_contra! h
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)] at hu
    exact lt_irrefl _ hu
  rw [turnedSign, Real.smoothTransition.one_of_one_le h]
  ring

variable {L s g u c : ℝ}

theorem one_le_stretch (hL : 1 ≤ L) : 1 ≤ 1 + (L - 1) * Real.smoothTransition (2 * u) :=
  le_add_of_nonneg_right (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))

theorem le_turnedSign (hL : 1 ≤ L) (hc : 0 ≤ c) (hs : c ≤ s) (hg : c ≤ L * g) :
    c ≤ turnedSign L s g u := by
  rcases (Real.smoothTransition.nonneg (2 * u - 1)).eq_or_lt with hw | hw
  · rw [turnedSign, ← hw, sub_zero, one_mul, zero_mul, add_zero]
    exact hs.trans (le_mul_of_one_le_left (hc.trans hs) (one_le_stretch hL))
  · rw [turnedSign_eq L s g hw]
    nlinarith [mul_le_mul_of_nonneg_left hg hw.le,
      mul_le_mul_of_nonneg_left (hs.trans (le_mul_of_one_le_left (hc.trans hs) hL))
        (sub_nonneg.2 (Real.smoothTransition.le_one (2 * u - 1)))]

/-- Where both functions are far from zero on one side so is the interpolation. -/
theorem abs_turnedSign_ge (hL : 1 ≤ L) (hc : 0 ≤ c) (hs : c ≤ |s|) (hg : c ≤ L * |g|)
    (hsg : 0 < s ↔ 0 < g) (hsg0 : s = 0 ↔ g = 0) :
    c ≤ |turnedSign L s g u| ∧ 0 ≤ s * turnedSign L s g u := by
  rcases lt_trichotomy 0 s with h | h | h
  · rw [abs_of_pos h] at hs
    rw [abs_of_pos (hsg.1 h)] at hg
    have h0 := le_turnedSign (u := u) hL le_rfl h.le (mul_nonneg (by linarith) (hsg.1 h).le)
    exact ⟨(le_turnedSign hL hc hs hg).trans (le_abs_self _), mul_nonneg h.le h0⟩
  · subst h
    rw [hsg0.1 rfl, abs_zero, mul_zero] at hg
    exact ⟨hg.trans (abs_nonneg _), by simp⟩
  · have hg' : g < 0 := lt_of_le_of_ne (not_lt.1 fun h' => (hsg.2 h').not_gt h) fun h' =>
      h.ne (hsg0.2 h')
    rw [abs_of_neg h] at hs
    rw [abs_of_neg hg'] at hg
    have h0 := le_turnedSign (u := u) hL le_rfl (neg_nonneg.2 h.le)
      (mul_nonneg (by linarith) (neg_nonneg.2 hg'.le))
    have h1 := le_turnedSign (u := u) hL hc hs hg
    rw [turnedSign_neg] at h0 h1
    exact ⟨h1.trans (neg_le_abs _), mul_nonneg_of_nonpos_of_nonpos h.le (by linarith)⟩

/-- The derivative of the interpolation along a line is positive if both rise. -/
theorem hasDerivAt_turnedSign {a b : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) (hL : 1 ≤ L) (ha' : 0 < a')
    (hb' : 0 < Real.smoothTransition (2 * u - 1) → 0 < b') :
    ∃ d, HasDerivAt (fun t => turnedSign L (a t) (b t) u) d t ∧ 0 < d := by
  refine ⟨_, ((ha.const_mul _).add (hb.const_mul _)).const_mul _, mul_pos
    (zero_lt_one.trans_le (one_le_stretch hL)) ?_⟩
  rcases (Real.smoothTransition.nonneg (2 * u - 1)).eq_or_lt with hw | hw
  · rw [← hw]; simpa using ha'
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _)) ha'.le) (mul_pos hw (hb' hw))

/-- Mixing two angles from one free side gives a free angle. -/
private theorem exp_mix_ne_one {θ : ℝ → ℝ} {δ δ₁ : ℝ} (hcont : ContinuousOn θ (Icc (-δ) δ))
    (hδ₁ : 0 < δ₁) (hfree : ∀ t, δ₁ ≤ |t| → |t| ≤ δ → Circle.exp (θ t) ≠ 1) {p q c : ℝ}
    (hp : δ₁ ≤ |p|) (hp' : |p| ≤ δ) (hq : δ₁ ≤ |q|) (hq' : |q| ≤ δ) (hpq : 0 ≤ p * q)
    (hc : c ∈ Icc (0 : ℝ) 1) : Circle.exp ((1 - c) * θ p + c * θ q) ≠ 1 := by
  have hmem : (1 - c) * θ p + c * θ q ∈ uIcc (θ p) (θ q) := by
    rw [mem_uIcc]
    rcases le_total (θ p) (θ q) with h | h
    · exact .inl ⟨by nlinarith [mul_le_mul_of_nonneg_left h hc.1],
        by nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 hc.2)]⟩
    · exact .inr ⟨by nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 hc.2)],
        by nlinarith [mul_le_mul_of_nonneg_left h hc.1]⟩
  have hsub : uIcc p q ⊆ Icc (-δ) δ := uIcc_subset_Icc (abs_le.1 hp') (abs_le.1 hq')
  obtain ⟨t, ht, hte⟩ := intermediate_value_uIcc (hcont.mono hsub) hmem
  rw [← hte]
  refine hfree t ?_ (abs_le.2 (hsub ht))
  rcases mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases le_total 0 t with ht0 | ht0
  all_goals
    first
      | rw [abs_of_nonneg ht0] | rw [abs_of_nonpos ht0]
    rcases le_total 0 p with hp0 | hp0 <;> rcases le_total 0 q with hq0 | hq0
    all_goals
      first
        | rw [abs_of_nonneg hp0] at hp | rw [abs_of_nonpos hp0] at hp
      first
        | rw [abs_of_nonneg hq0] at hq | rw [abs_of_nonpos hq0] at hq
      nlinarith

/-- A closed part of a closed set with closed rest holds the components of its points. -/
private theorem component_eq_of_closed_part {X : Type*} [TopologicalSpace X] {A R : Set X} {y : X}
    (hA : IsClosed A) (hAR : A ⊆ R) (hR : IsClosed (R \ A)) (hy : y ∈ A) :
    connectedComponentIn R y = connectedComponentIn A y := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono y hAR)
  have hsub : connectedComponentIn R y ⊆ A := fun z hz => by_contra fun hzA => by
    obtain ⟨w, -, hw, hw'⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn A
      (R \ A) hA hR (fun w hw => (em (w ∈ A)).imp id fun h =>
        ⟨connectedComponentIn_subset _ _ hw, h⟩)
      ⟨y, mem_connectedComponentIn (hAR hy), hy⟩
      ⟨z, hz, connectedComponentIn_subset _ _ hz, hzA⟩
    exact hw'.2 hw
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (hAR hy)) hsub

namespace Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P Q : Piece N} {φ : N → ℂ}

/-- A turn on the edge, transversal at every stage, takes a sheet with a band rim to one which on
the bands of some width is a function of the suture function of a piece with the same sets, rising
where it is one, and has all parallels of filled sutures in a given open set about them. -/
theorem IsSheet.exists_bandTurn (hφ : P.IsSheet φ) (hPQ : P.HasSameSets Q)
    (hb : P.HasBandRim φ) :
    ∃ δ₁ > (0 : ℝ), ∀ O, IsOpen O → P.filled ⊆ O → ∃ (D : ℝ × N → ℝ) (L : ℝ), 0 < L ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ D ∧ (∀ x, D (0, x) = 0) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x, P.height x = 0 →
        φ x * (Circle.exp (D (u, x)) : ℂ) = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
          (fun y => (P.height y, (φ y * (Circle.exp (D (u, y)) : ℂ)).im)) x) ∧
        (P.sign x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (P.height y, P.sign y, (φ y * (Circle.exp (D (u, y)) : ℂ)).im)) x))) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.filled, φ x * (Circle.exp (D (u, x)) : ℂ) ≠ 1) ∧
      (∀ ψ : N → ℂ, (∀ x ∈ P.edge, ψ x = φ x * (Circle.exp (D (1, x)) : ℂ)) →
        ∀ y, P.IsParallelToFilled ψ y → y ∈ O) ∧
      ∀ x₀ ∈ P.filled, ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ (∀ c, f c = 1 → 0 < (deriv f c).im) ∧
        ∀ y ∈ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ δ₁} x₀,
          φ y * (Circle.exp (D (1, y)) : ℂ) = f (L * Q.sign y) := by
  classical
  have hh := P.isCompactSide.contMDiff
  obtain ⟨δ, hδ, hδ1, hband, hpar⟩ := hb
  have hfin : Finite P.filledCircles := P.finite_filledCircles.to_subtype
  have := Fintype.ofFinite P.filledCircles
  -- the bands, their angles, a width off which nothing is one
  have hpt : ∀ i : P.filledCircles, ∃ x ∈ P.filled, connectedComponentIn P.filled x = i.1 :=
    fun i => i.2
  choose xp hxp hxc using hpt
  choose θ hmono hcont hl hr heq using fun i => hband (xp i) (hxp i)
  set C : P.filledCircles → Set N := fun i =>
    connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ δ} (xp i)
  obtain ⟨δ₁, hfree, hδ₁, hδ₁δ⟩ : ∃ δ₁, (∀ i, ∀ t, δ₁ ≤ |t| → |t| ≤ δ →
      Circle.exp (θ i t) ≠ 1) ∧ 0 < δ₁ ∧ δ₁ < δ := by
    have hev : ∀ i, ∀ᶠ d in 𝓝[<] δ, ∀ t, d ≤ |t| → |t| ≤ δ → Circle.exp (θ i t) ≠ 1 := fun i => by
      set Z := {t ∈ Icc (-δ) δ | Circle.exp (θ i t) = 1}
      have hZ : IsClosed Z := ((Circle.exp.continuous.comp_continuousOn
        (hcont i)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton)
      have hZ' : IsClosed (abs '' Z) :=
        ((isCompact_Icc.of_isClosed_subset hZ fun t ht => ht.1).image continuous_abs).isClosed
      have hδZ : δ ∉ abs '' Z := by
        rintro ⟨t, ⟨-, ht⟩, htd⟩
        rcases eq_or_eq_neg_of_abs_eq htd with h | h <;> subst h
        exacts [hr i ht, hl i ht]
      obtain ⟨ε, hε, hεZ⟩ := Metric.mem_nhds_iff.1 (hZ'.isOpen_compl.mem_nhds hδZ)
      filter_upwards [Ioo_mem_nhdsLT (sub_lt_self δ hε)] with d hd t ht ht' h1
      exact hεZ (show |t| ∈ Metric.ball δ ε by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hd.1])
        ⟨t, ⟨abs_le.1 ht', h1⟩, rfl⟩
    exact ((eventually_all.2 hev).and (eventually_nhdsWithin_iff.2
      ((lt_mem_nhds hδ).mono fun d hd (hd' : d < δ) => (⟨hd, hd'⟩ : 0 < d ∧ d < δ)))).exists
  refine ⟨δ₁, hδ₁, fun O hO hfO => ?_⟩
  obtain ⟨δ₂, h12, h2₀⟩ := exists_between hδ₁δ
  obtain ⟨δ', h1', h'2⟩ := exists_between h12
  obtain ⟨δ₃, h23, h3⟩ := exists_between h2₀
  have hδ₂ : 0 < δ₂ := hδ₁.trans h12
  have hangle := fun i => hφ.exists_bandAngle (P.filled_subset (hxp i)) hδ hδ1 (hmono i) (hcont i)
    (heq i)
  set θ' : P.filledCircles → ℝ → ℝ := fun i t => θ i (bandClamp δ₂ δ₃ t)
  have hθ's : ∀ i, ContDiff ℝ ∞ (θ' i) := fun i => contDiff_iff_contDiffAt.2 fun t => by
    obtain ⟨ha, hb⟩ := bandClamp_mem (s := t) hδ₂ h23
    exact ((hangle i).1.contDiffAt (Ioo_mem_nhds (by linarith) (by linarith))).comp t
      (contDiff_bandClamp δ₂ δ₃).contDiffAt
  have hθ'eq : ∀ i t, |t| ≤ δ₂ → θ' i t = θ i t := fun i t ht => by
    simp only [θ', bandClamp_of_le hδ₂ h23 ht]
  have hθ'lt : ∀ i t, Circle.exp (θ' i t) = 1 → |t| < δ₁ := fun i t h => by
    by_contra! ht
    obtain ⟨ha, hb, -⟩ := abs_bandClamp hδ₂ h23 h12.le ht
    exact hfree i _ ha (hb.trans h3.le) h
  have hθ'pos : ∀ i t, Circle.exp (θ' i t) = 1 → 0 < deriv (θ' i) t := fun i t h => by
    have ht := hθ'lt i t h
    have hloc : θ' i =ᶠ[𝓝 t] θ i := by
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (ht.trans h12))] with a ha
        using hθ'eq i a ha.le
    rw [hloc.deriv_eq]
    exact (hangle i).2 t (abs_lt.1 (ht.trans hδ₁δ)) (by rwa [← hθ'eq i t (ht.trans h12).le])
  -- the components
  have hsig : ∀ x ∈ P.edge, (0 < P.sign x ↔ 0 < Q.sign x) ∧ (P.sign x = 0 ↔ Q.sign x = 0) :=
    fun x hx => ⟨(hPQ.sign_pos_iff hx).symm, (hPQ.sign_eq_zero_iff hx).symm⟩
  have hCe : ∀ i, C i ⊆ {z ∈ P.edge | |P.sign z| ≤ δ} := fun i => connectedComponentIn_subset _ _
  have hC0 : ∀ i, C i ∩ {z | P.sign z = 0} = connectedComponentIn P.filled (xp i) := fun i => by
    have h := connectedComponentIn_band_eq_inter (P.filled_subset (hxp i)) le_rfl hδ.le hδ1
    rw [show {z ∈ P.edge | |P.sign z| ≤ 0} = P.sutures from
      Set.ext fun z => and_congr_right fun _ => abs_nonpos_iff] at h
    rw [connectedComponentIn_filled (hxp i), h]
    simp only [abs_nonpos_iff, C]
  have hCi : ∀ i j x, x ∈ C i → x ∈ C j → i = j := fun i j x hi hj => by
    have hij : C i = C j := (connectedComponentIn_eq hi).trans (connectedComponentIn_eq hj).symm
    exact Subtype.ext ((hxc i).symm.trans (((hC0 i).symm.trans (by rw [hij])).trans
      ((hC0 j).trans (hxc j))))
  have hCf : ∀ i x, x ∈ C i → P.sign x = 0 → x ∈ P.filled := fun i x hx h =>
    connectedComponentIn_subset _ _ ((hC0 i).le ⟨hx, h⟩)
  have hfC : ∀ x₀ ∈ P.filled, ∃ i, connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ δ} x₀ = C i :=
    fun x₀ hx₀ => by
    refine ⟨⟨_, mem_image_of_mem _ hx₀⟩, (connectedComponentIn_eq ?_).symm⟩
    have h : x₀ ∈ connectedComponentIn P.filled (xp ⟨_, mem_image_of_mem _ hx₀⟩) := by
      rw [hxc]; exact mem_connectedComponentIn hx₀
    exact ((hC0 _).ge h).1
  have hCclosed : ∀ i, IsClosed (C i) := fun i => by
    have hF : IsClosed {z ∈ P.edge | |P.sign z| ≤ δ} :=
      P.isCompact_edge.isClosed.inter (isClosed_le P.continuous_sign.abs continuous_const)
    simp only [C]
    rw [connectedComponentIn_eq_image (F := {z ∈ P.edge | |P.sign z| ≤ δ})
      ⟨(P.filled_subset (hxp i)).1, by rw [(P.filled_subset (hxp i)).2, abs_zero]; exact hδ.le⟩]
    exact hF.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  -- the cut-offs
  have hcut : ∀ i, ∃ k : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k ∧ (∀ x, k x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ P.edge, k x ≠ 0 → x ∈ C i ∧ |P.sign x| < δ₂) ∧
      ∀ x ∈ C i, |P.sign x| ≤ δ' → k x = 1 := fun i => by
    obtain ⟨U, hU, hUC⟩ := isOpen_induced_iff.1 (isOpen_band_diff_ends (P := P) (xp i) δ)
    have hclosed : IsClosed (P.edge \ (C i ∩ {z | |P.sign z| < δ₂})) := by
      convert P.isCompact_edge.isClosed.inter
        (hU.inter (isOpen_lt P.continuous_sign.abs continuous_const
          (g := fun _ => δ₂))).isClosed_compl
        using 1
      ext z
      refine ⟨fun ⟨hz, hn⟩ => ⟨hz, fun ⟨h1, h2⟩ => hn
        ⟨((Set.ext_iff.1 hUC ⟨z, hz⟩).1 h1).1, h2⟩⟩, fun ⟨hz, hn⟩ => ⟨hz, fun ⟨h1, h2⟩ => hn
        ⟨(Set.ext_iff.1 hUC ⟨z, hz⟩).2 ⟨h1, lt_trans (show |P.sign z| < δ₂ from h2) h2₀⟩, h2⟩⟩⟩
    obtain ⟨k, hk0, hk1, hk⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤) hclosed
      ((hCclosed i).inter (isClosed_le P.continuous_sign.abs (continuous_const (y := δ'))))
      (disjoint_left.2 fun z hz hz' => hz.2
        ⟨hz'.1, lt_of_le_of_lt (show |P.sign z| ≤ δ' from hz'.2) h'2⟩)
    exact ⟨k, k.contMDiff, hk, fun x hx hne => by_contra fun h => hne (hk0 ⟨hx, h⟩),
      fun x hx hxs => hk1 ⟨hx, hxs⟩⟩
  choose k hks hk01 hksupp hk1 using hcut
  -- a field up the bands and the stretch
  obtain ⟨X, Kc, V, hX, hKc, hX0, hV, hBV, -, hXG⟩ :=
    exists_field_mfderiv_eq isOpen_univ (hh.prodMk_space P.contMDiff_sign).contMDiffOn
      (P.isCompact_edge.inter_right
        (isClosed_le P.continuous_sign.abs (continuous_const (y := (1 : ℝ)))))
      (subset_univ _) (fun x hx => P.transverse x hx.1 hx.2) ((0, 1) : ℝ × ℝ)
  have hXhs : ∀ x ∈ V, mvfderiv (𝓡 3) P.height x (X x) = 0 ∧
      mvfderiv (𝓡 3) P.sign x (X x) = 1 := fun x hx => by
    have h := (mfderiv_pair_apply ((hh x).mdifferentiableAt (by simp))
      ((P.contMDiff_sign x).mdifferentiableAt (by simp)) (X x)).symm.trans (hXG x hx)
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  set Ω := V ∩ (fun x => mvfderiv (𝓡 3) Q.sign x (X x)) ⁻¹' Ioi 0
  have hΩ : IsOpen Ω := (continuousOn_mfderiv_apply hV Q.contMDiff_sign.contMDiffOn
    hX.contMDiffOn).isOpen_inter_preimage hV isOpen_Ioi
  have hsutΩ : ∀ x, P.height x = 0 → P.sign x = 0 → x ∈ Ω := fun x hx hs => by
    have hxV : x ∈ V := hBV ⟨hx, by
      show |P.sign x| ≤ 1
      rw [hs, abs_zero]; exact zero_le_one⟩
    refine ⟨hxV, show (0 : ℝ) < mvfderiv (𝓡 3) Q.sign x (X x) from
      lt_of_le_of_ne ?_ fun h0 => ?_⟩
    · exact mfderiv_nonneg_of_signs hh P.contMDiff_sign Q.contMDiff_sign hX hKc hX0 hV hxV hXG
        (fun y hy hpos => ((hsig y (hy.trans hx)).1.1 hpos).le) hs ((hsig x hx).2.1 hs)
    · have hQ : x ∈ Q.sutures := ⟨(hPQ.height_eq_zero_iff x).2 hx, (hsig x hx).2.1 hs⟩
      have h := hPQ.symm.mfderiv_sign_eq_zero hQ
        (hPQ.mfderiv_height_eq_zero hx (hXhs x hxV).1) h0.symm
      rw [(hXhs x hxV).2] at h
      exact one_ne_zero h
  set Bd := {z ∈ P.edge | |P.sign z| ≤ δ}
  have hBd : IsCompact Bd :=
    P.isCompact_edge.inter_right (isClosed_le P.continuous_sign.abs continuous_const)
  set Kb := Bd ∩ ({z | δ₁ ≤ |P.sign z|} ∪ Ωᶜ) ∪ (⋃ i, C i) ∩ Oᶜ
  have hKb : IsCompact Kb := (hBd.inter_right
    ((isClosed_le continuous_const P.continuous_sign.abs).union hΩ.isClosed_compl)).union
    (hBd.of_isClosed_subset ((isClosed_iUnion_of_finite hCclosed).inter hO.isClosed_compl)
      fun z hz => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hz.1
        exact hCe i hi)
  obtain ⟨m, hm, hmK⟩ : ∃ m > (0 : ℝ), ∀ z ∈ Kb, m ≤ |Q.sign z| ∧ m ≤ |P.sign z| := by
    rcases Kb.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z hz => absurd hz (he ▸ notMem_empty z)⟩
    obtain ⟨z, hz, hmin⟩ := hKb.exists_isMinOn hne
      (Q.continuous_sign.abs.min P.continuous_sign.abs).continuousOn
    have hK0 : z ∈ P.edge ∧ P.sign z ≠ 0 := by
      rcases hz with ⟨hzB, hz⟩ | ⟨hzC, hzO⟩
      · refine ⟨hzB.1, fun hs => ?_⟩
        rcases hz with hz | hz
        · rw [mem_ofPred_eq, hs, abs_zero] at hz
          linarith
        · exact hz (hsutΩ z hzB.1 hs)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hzC
        exact ⟨(hCe i hi).1, fun hs => hzO (hfO (hCf i z hi hs))⟩
    exact ⟨min |Q.sign z| |P.sign z|, lt_min (abs_pos.2 fun hg => hK0.2 ((hsig z hK0.1).2.2 hg))
      (abs_pos.2 hK0.2), fun w hw => le_min_iff.1 (isMinOn_iff.1 hmin w hw)⟩
  obtain ⟨L, hL1, hLm⟩ : ∃ L, 1 ≤ L ∧ δ₁ < L * m :=
    ⟨max 1 (δ₁ / m + 1), le_max_left _ _, by
      have := mul_le_mul_of_nonneg_right (le_max_right 1 (δ₁ / m + 1)) hm.le
      rw [add_mul, div_mul_cancel₀ _ hm.ne', one_mul] at this
      linarith⟩
  -- the turn
  set τ : ℝ → N → ℝ := fun u x => turnedSign L (P.sign x) (Q.sign x) u
  set D : ℝ × N → ℝ := fun p =>
    ∑ i, k i p.2 * (θ' i (τ p.1 p.2) - θ' i (P.sign p.2))
  have hτs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => τ p.1 p.2 :=
    (contDiff_turnedSign L).contMDiff.comp ((P.contMDiff_sign.comp contMDiff_snd).prodMk_space
      ((Q.contMDiff_sign.comp contMDiff_snd).prodMk_space contMDiff_fst))
  have hD : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ D :=
    contMDiff_finsetSum fun i _ => ((hks i).comp contMDiff_snd).mul
      (((hθ's i).contMDiff.comp hτs).sub
        ((hθ's i).contMDiff.comp (P.contMDiff_sign.comp contMDiff_snd)))
  have hD0 : ∀ x, D (0, x) = 0 := fun x => Finset.sum_eq_zero fun i _ => by
    simp [τ, turnedSign_zero]
  have hDeq : ∀ u i x, x ∈ C i → D (u, x) = k i x * (θ' i (τ u x) - θ' i (P.sign x)) :=
    fun u i x hx => Finset.sum_eq_single i (fun j _ hj => by
      rw [show k j x = 0 from by_contra fun h => hj (hCi j i x (hksupp j x (hCe i hx).1 h).1 hx),
        zero_mul]) (by simp)
  -- on a band a stage is one only well inside, where it is the angle of the interpolation
  have hzero : ∀ u, ∀ i, ∀ x ∈ C i, φ x * (Circle.exp (D (u, x)) : ℂ) = 1 →
      |P.sign x| < δ₁ ∧ Circle.exp (θ' i (τ u x)) = 1 := fun u i x hx h1 => by
    have hxe := (hCe i hx).1
    have hxs := (hCe i hx).2
    rw [heq i x hx, ← Circle.coe_mul, ← Circle.exp_add, Circle.coe_eq_one, hDeq u i x hx] at h1
    have hlt : |P.sign x| < δ₁ := by
      by_contra! hge
      by_cases hk : k i x = 0
      · rw [hk, zero_mul, add_zero] at h1
        exact hfree i _ hge hxs h1
      have hs2 := (hksupp i x hxe hk).2
      have hxK : x ∈ Kb := .inl ⟨⟨hxe, hxs⟩, .inl hge⟩
      obtain ⟨hsg, hsg0⟩ := hsig x hxe
      obtain ⟨h5, h6⟩ := abs_turnedSign_ge (u := u) hL1 hδ₁.le hge
        (hLm.le.trans (mul_le_mul_of_nonneg_left (hmK x hxK).1 (by linarith))) hsg hsg0
      obtain ⟨h7, h8, h9⟩ := abs_bandClamp hδ₂ h23 h12.le h5
      rw [hθ'eq i _ hs2.le, show θ i (P.sign x) + k i x * (θ' i (τ u x) - θ i (P.sign x)) =
        (1 - k i x) * θ i (P.sign x) + k i x * θ' i (τ u x) by ring] at h1
      refine exp_mix_ne_one (hcont i) hδ₁ (hfree i) hge hxs h7 (h8.trans h3.le) ?_ (hk01 i x) h1
      have hτ0 : τ u x ≠ 0 := fun h => by
        simp only [τ] at h
        rw [h, abs_zero] at h5
        linarith
      have h69 := mul_nonneg h9 h6
      rw [show bandClamp δ₂ δ₃ (τ u x) * τ u x * (P.sign x * turnedSign L (P.sign x) (Q.sign x) u) =
        P.sign x * bandClamp δ₂ δ₃ (τ u x) * (τ u x * τ u x) by simp only [τ]; ring] at h69
      exact nonneg_of_mul_nonneg_left h69 (mul_self_pos.2 hτ0)
    refine ⟨hlt, ?_⟩
    rwa [hk1 i x hx (hlt.le.trans h1'.le), one_mul, hθ'eq i _ (hlt.le.trans h12.le),
      add_sub_cancel] at h1
  have hD1 : ∀ u i x, x ∈ C i → |P.sign x| ≤ δ' →
      φ x * (Circle.exp (D (u, x)) : ℂ) = (Circle.exp (θ' i (τ u x)) : ℂ) := fun u i x hx hxs => by
    rw [heq i x hx, ← Circle.coe_mul, ← Circle.exp_add, hDeq u i x hx, hk1 i x hx hxs, one_mul,
      hθ'eq i _ (hxs.trans h'2.le), add_sub_cancel]
  refine ⟨D, L, zero_lt_one.trans_le hL1, hD, hD0, fun u _ x hx h1 => ?_, fun u _ x hx => ?_,
    fun ψ hψ y hy => ?_, fun x₀ hx₀ => ?_⟩
  · -- transversality
    have hnew : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y * (Circle.exp (D (u, y)) : ℂ)).im := by
      have hF : ContDiff ℝ ∞ fun p : ℂ × ℝ => (p.1 * Complex.exp (p.2 * Complex.I)).im :=
        Complex.imCLM.contDiff.comp (contDiff_fst.mul
          ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp)
      exact (hF.contMDiff.comp (hφ.contMDiff.prodMk_space
        (hD.comp ((contMDiff_const (c := u)).prodMk contMDiff_id)))).congr fun y => by
          simp [Circle.coe_exp]
    have hnd := (hnew x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hhd := (hh x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hsd := (P.contMDiff_sign x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hφd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x :=
      ((Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff) x).mdifferentiableAt (by simp)
    by_cases hk : ∀ i, k i x = 0
    · -- the turn is stationary there
      have hDx : D (u, x) = 0 := Finset.sum_eq_zero fun i _ => by simp [hk i]
      have hx1 : φ x = 1 := by simpa [hDx] using h1
      have hsame : ∀ v, mvfderiv (𝓡 3) (fun y => (φ y * (Circle.exp (D (u, y)) : ℂ)).im) x v =
          mvfderiv (𝓡 3) (fun y => (φ y).im) x v := fun v => by
        obtain ⟨γ, hγ0, -, hγ₀⟩ := exists_curve_hasDerivAt x v
        have hγ : ∀ f : N → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x →
            HasDerivAt (f ∘ γ) (mvfderiv (𝓡 3) f x v) 0 := hγ₀
        have hDγ : HasDerivAt (fun t => D (u, γ t)) 0 0 := by
          have hterm : ∀ i, HasDerivAt
              (fun t => k i (γ t) * (θ' i (τ u (γ t)) - θ' i (P.sign (γ t)))) 0 0 := fun i => by
            have hki := hγ _ ((hks i x).mdifferentiableAt (by simp))
            have hmin : IsLocalMin (k i ∘ γ) 0 := Eventually.of_forall fun t => by
              simp only [comp_apply, hγ0, hk i]
              exact (hk01 i _).1
            have hG := hγ (fun y => θ' i (τ u y) - θ' i (P.sign y))
              (((((hθ's i).contMDiff.comp hτs).comp (contMDiff_const.prodMk contMDiff_id)).sub
                ((hθ's i).contMDiff.comp P.contMDiff_sign)) x |>.mdifferentiableAt (by simp))
            refine (hki.mul hG).congr_deriv ?_
            rw [hmin.hasDerivAt_eq_zero hki]
            simp only [comp_apply, hγ0, hk i]
            exact (congrArg₂ (· + ·) (zero_mul _) (zero_mul _)).trans (add_zero _)
          simpa [D] using HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
        have hre := hγ (fun y => (φ y).re)
          (((Complex.reCLM.contDiff.contMDiff.comp hφ.contMDiff) x).mdifferentiableAt (by simp))
        have him := hγ _ hφd
        have hnewγ := hγ _ hnd
        have hfun : ((fun y => (φ y * (Circle.exp (D (u, y)) : ℂ)).im) ∘ γ) = fun t =>
            ((fun y => (φ y).im) ∘ γ) t * Real.cos (D (u, γ t)) +
              ((fun y => (φ y).re) ∘ γ) t * Real.sin (D (u, γ t)) := funext fun t => by
          simp [Circle.coe_exp, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
            Complex.exp_ofReal_mul_I_im]
          ring
        have key := hnewγ.unique (((him.mul hDγ.cos).add (hre.mul hDγ.sin)).congr_of_eventuallyEq
          (Eq.eventuallyEq hfun))
        refine key.trans ?_
        simp [hγ0, hDx, hx1]
      refine ⟨?_, fun hs => ?_⟩
      · rintro ⟨a, b⟩
        obtain ⟨v, hv⟩ := hφ.transverse x hx hx1 (a, b)
        have hv' := (mfderiv_pair_apply hhd hφd v).symm.trans hv
        have hva : mvfderiv (𝓡 3) P.height x v = a := congrArg Prod.fst hv'
        have hvb : mvfderiv (𝓡 3) (fun y => (φ y).im) x v = b := congrArg Prod.snd hv'
        exact ⟨v, (mfderiv_pair_apply hhd hnd v).trans (Prod.ext hva ((hsame v).trans hvb))⟩
      · rintro ⟨a, c, b⟩
        obtain ⟨v, hv⟩ := hφ.transverse_sutures x hx hs hx1 (a, c, b)
        have hv' := (mfderiv_pair_apply hhd (hsd.prodMk_space hφd) v).symm.trans hv
        have hva : mvfderiv (𝓡 3) P.height x v = a := congrArg Prod.fst hv'
        have hv2 := (mfderiv_pair_apply hsd hφd v).symm.trans (congrArg Prod.snd hv')
        have hvc : mvfderiv (𝓡 3) P.sign x v = c := congrArg Prod.fst hv2
        have hvb : mvfderiv (𝓡 3) (fun y => (φ y).im) x v = b := congrArg Prod.snd hv2
        exact ⟨v, (mfderiv_pair_apply hhd (hsd.prodMk_space hnd) v).trans (Prod.ext hva
          ((mfderiv_pair_apply hsd hnd v).trans (Prod.ext hvc ((hsame v).trans hvb))))⟩
    · push Not at hk
      obtain ⟨i, hi⟩ := hk
      have hxC := (hksupp i x hx hi).1
      obtain ⟨hlt, hT⟩ := hzero u i x hxC h1
      have hs0 : P.sign x ≠ 0 := fun hs => by
        refine hφ.ne_one_of_filled x (hCf i x hxC hs) ?_
        rw [heq i x hxC, hs, Circle.coe_eq_one]
        simpa [τ, turnedSign, hs, (hsig x hx).2.1 hs, hθ'eq i 0 (by simpa using hδ₂.le)] using hT
      refine ⟨?_, fun hs => absurd hs hs0⟩
      have hxV : x ∈ V := hBV ⟨hx, ((hCe i hxC).2.trans hδ1)⟩
      -- near the point the stage is the sine of the new angle on the edge
      have hS : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => Real.sin (θ' i (τ u y)) :=
        (Real.contDiff_sin.comp (hθ's i)).contMDiff.comp
          (hτs.comp (contMDiff_const.prodMk contMDiff_id))
      have hev : ∀ᶠ z in 𝓝 x, P.height z = 0 →
          (φ z * (Circle.exp (D (u, z)) : ℂ)).im - Real.sin (θ' i (τ u z)) = 0 := by
        obtain ⟨U, hU, hUC⟩ := isOpen_induced_iff.1 (isOpen_band_diff_ends (P := P) (xp i) δ)
        have hxU : x ∈ U := (Set.ext_iff.1 hUC ⟨x, hx⟩).2 ⟨hxC, hlt.trans hδ₁δ⟩
        filter_upwards [hU.mem_nhds hxU, P.continuous_sign.abs.continuousAt.eventually
          (gt_mem_nhds (show |P.sign x| < δ' from hlt.trans h1'))] with z hzU hzs hz
        rw [hD1 u i z ((Set.ext_iff.1 hUC ⟨z, hz⟩).1 hzU).1 hzs.le, Circle.coe_exp,
          Complex.exp_ofReal_mul_I_im, sub_self]
      obtain ⟨γ, hγ0, -, hγ₀⟩ := exists_curve_hasDerivAt x (X x)
      have hγ : ∀ f : N → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x →
          HasDerivAt (f ∘ γ) (mvfderiv (𝓡 3) f x (X x)) 0 := hγ₀
      have hsγ := (hγ _ hsd).congr_deriv (hXhs x hxV).2
      have hgγ := hγ _ ((Q.contMDiff_sign x).mdifferentiableAt (by simp))
      obtain ⟨d, hd, hdpos⟩ := hasDerivAt_turnedSign (u := u) hsγ hgγ hL1 one_pos fun hw => by
        have hxΩ : x ∈ Ω := by
          by_contra hxΩ
          have hxK : x ∈ Kb := .inl ⟨⟨hx, (hCe i hxC).2⟩, .inr hxΩ⟩
          have hlt' := hθ'lt i _ hT
          simp only [τ, turnedSign_eq L _ _ hw] at hlt'
          obtain ⟨hsg, hsg0⟩ := hsig x hx
          have hL0 : 0 < L := zero_lt_one.trans_le hL1
          obtain ⟨hmg, hms⟩ := hmK x hxK
          obtain ⟨h5, -⟩ := abs_turnedSign_ge (u := u) (le_refl (1 : ℝ)) (mul_nonneg hL0.le hm.le)
            (s := L * P.sign x) (g := L * Q.sign x) (c := L * m)
            (by rw [abs_mul, abs_of_pos hL0]; exact mul_le_mul_of_nonneg_left hms hL0.le)
            (by rw [one_mul, abs_mul, abs_of_pos hL0]; exact mul_le_mul_of_nonneg_left hmg hL0.le)
            (by rw [mul_pos_iff_of_pos_left hL0, mul_pos_iff_of_pos_left hL0]; exact hsg)
            (by simpa [hL0.ne'] using hsg0)
          rw [turnedSign_eq 1 _ _ hw] at h5
          rw [show L * ((1 - Real.smoothTransition (2 * u - 1)) * P.sign x +
              Real.smoothTransition (2 * u - 1) * Q.sign x) =
            1 * ((1 - Real.smoothTransition (2 * u - 1)) * (L * P.sign x) +
              Real.smoothTransition (2 * u - 1) * (L * Q.sign x)) by ring] at hlt'
          linarith
        exact hxΩ.2
      have hdiff := mfderiv_eq_zero_of_zeros
        (g := fun z => (φ z * (Circle.exp (D (u, z)) : ℂ)).im - Real.sin (θ' i (τ u z))) hh
        (hnew.sub hS) hev hx (P.isCompactSide.regular x hx) (hXhs x hxV).1
      have h1' := (hγ _ (((hnew.sub hS) x).mdifferentiableAt (by simp))).congr_deriv hdiff
      have h2' := hγ _ hnd
      have h3' : HasDerivAt (fun t => Real.sin (θ' i (τ u (γ t))))
          (Real.cos (θ' i (τ u (γ 0))) * (deriv (θ' i) (τ u (γ 0)) * d)) 0 :=
        ((((hθ's i).differentiable (by simp)) _).hasDerivAt.comp 0 hd).sin
      have key := h1'.unique (h2'.sub h3')
      rw [hγ0] at key
      have hcos : Real.cos (θ' i (τ u x)) = 1 := by
        have := congrArg (fun z : Circle => (z : ℂ).re) hT
        simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using this
      rw [hcos, one_mul] at key
      refine surjective_mfderiv_pair hhd hnd (P.isCompactSide.regular x hx) (hXhs x hxV).1
        (show mvfderiv (𝓡 3) (fun y => (φ y * (Circle.exp (D (u, y)) : ℂ)).im) x (X x) ≠ 0 from
          ne_of_gt ?_)
      have : 0 < deriv (θ' i) (τ u x) * d := mul_pos (hθ'pos i _ hT) hdpos
      linarith
  · -- the filled sutures
    intro h1
    obtain ⟨i, hi⟩ := hfC x hx
    have hxC : x ∈ C i := hi ▸ mem_connectedComponentIn
      ⟨(P.filled_subset hx).1, by rw [(P.filled_subset hx).2, abs_zero]; exact hδ.le⟩
    refine hφ.ne_one_of_filled x hx ?_
    rw [hDeq u i x hxC, show τ u x = P.sign x by
      simp [τ, turnedSign, show P.sign x = 0 from (P.filled_subset hx).2,
        (hsig x (P.filled_subset hx).1).2.1 (P.filled_subset hx).2], sub_self, mul_zero] at h1
    simpa using h1
  · -- parallels
    by_contra hyO
    have hout : ∀ x ∈ P.edge, x ∉ (⋃ i, C i) → ψ x = φ x := fun x hx hn => by
      rw [hψ x hx, show D (1, x) = 0 from Finset.sum_eq_zero fun i _ => by
        rw [show k i x = 0 from by_contra fun h => hn (mem_iUnion.2 ⟨i, (hksupp i x hx h).1⟩),
          zero_mul]]
      simp
    have hsmall : ∀ i, ∀ x ∈ C i, (φ x = 1 ∨ ψ x = 1) → |P.sign x| < δ₁ := fun i x hx h => by
      rcases h with h | h
      · exact (hzero 0 i x hx (by rw [hD0]; simpa using h)).1
      · exact (hzero 1 i x hx ((hψ x (hCe i hx).1).symm.trans h)).1
    have hyU : y ∉ ⋃ i, C i := fun hyU => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hyU
      obtain ⟨-, hT⟩ := hzero 1 i y hi ((hψ y hy.1.1).symm.trans hy.1.2)
      have h := hθ'lt i _ hT
      simp only [τ, turnedSign_one, abs_mul, abs_of_pos (zero_lt_one.trans_le hL1)] at h
      nlinarith [(hmK y (.inr ⟨hyU, hyO⟩)).1]
    choose U hU hUC using fun i => isOpen_induced_iff.1 (isOpen_band_diff_ends (P := P) (xp i) δ)
    have hopen : ∀ χ : N → ℂ, Continuous χ → (∀ i, ∀ x ∈ C i, χ x = 1 → |P.sign x| < δ₁) →
        IsClosed (P.rim χ \ ⋃ i, C i) ∧ IsClosed (P.rim χ ∩ ⋃ i, C i) := fun χ hχ hsm => by
      have hR : IsClosed (P.rim χ) :=
        (isClosed_eq P.continuous_height continuous_const).inter (isClosed_eq hχ continuous_const)
      refine ⟨?_, hR.inter (isClosed_iUnion_of_finite hCclosed)⟩
      convert hR.inter (isOpen_iUnion hU).isClosed_compl using 1
      ext x
      refine ⟨fun ⟨hxr, hn⟩ => ⟨hxr, fun h => hn ?_⟩, fun ⟨hxr, hn⟩ => ⟨hxr, fun h => hn ?_⟩⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨i, ((Set.ext_iff.1 (hUC i) ⟨x, hxr.1⟩).1 hi).1⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨i, (Set.ext_iff.1 (hUC i) ⟨x, hxr.1⟩).2
          ⟨hi, (hsm i x hi hxr.2).trans hδ₁δ⟩⟩
    have hAeq : P.rim ψ \ ⋃ i, C i = P.rim φ \ ⋃ i, C i := Set.ext fun x =>
      ⟨fun ⟨h, hn⟩ => ⟨⟨h.1, (hout x h.1 hn).symm.trans h.2⟩, hn⟩,
        fun ⟨h, hn⟩ => ⟨⟨h.1, (hout x h.1 hn).trans h.2⟩, hn⟩⟩
    have hψ' : IsClosed (P.rim ψ) := by
      obtain ⟨χ, hχ, hχe⟩ : ∃ χ : N → ℂ, Continuous χ ∧ EqOn ψ χ P.edge :=
        ⟨_, (hφ.contMDiff.continuous.mul (continuous_subtype_val.comp (Circle.exp.continuous.comp
          (hD.continuous.comp (continuous_const.prodMk continuous_id))))), hψ⟩
      rw [show P.rim ψ = P.rim χ from Set.ext fun x => and_congr_right fun h => by rw [hχe h]]
      exact (isClosed_eq P.continuous_height continuous_const).inter
        (isClosed_eq hχ continuous_const)
    obtain ⟨hA, hAc⟩ := hopen φ hφ.contMDiff.continuous fun i x hx h => hsmall i x hx (.inl h)
    have hyA : y ∈ P.rim φ \ ⋃ i, C i := hAeq ▸ ⟨hy.1, hyU⟩
    have hcomp : connectedComponentIn (P.rim ψ) y = connectedComponentIn (P.rim φ) y := by
      rw [component_eq_of_closed_part hA sdiff_subset (by rwa [Set.sdiff_sdiff_right_self]) hyA,
        component_eq_of_closed_part (A := P.rim φ \ ⋃ i, C i) hA (hAeq ▸ sdiff_subset) (by
          rw [← hAeq, Set.sdiff_sdiff_right_self]
          exact hψ'.inter (isClosed_iUnion_of_finite hCclosed)) hyA]
    obtain ⟨hyr, c, hc, hci, hcm, hc0, hc1, hcs⟩ := hy
    obtain ⟨x₀, hx₀, hy0⟩ := hpar y ⟨hyA.1, c, hc, hci, hcm, hc0.trans hcomp, hc1, hcs⟩
    obtain ⟨i, hi⟩ := hfC x₀ hx₀
    exact hyU (mem_iUnion.2 ⟨i, hi ▸ hy0⟩)
  · -- the values
    obtain ⟨i, hi⟩ := hfC x₀ hx₀
    refine ⟨fun t => Circle.exp (θ' i t), ?_, fun t ht => ?_, fun y hy => ?_⟩
    · simp only [Circle.coe_exp]
      exact ((Complex.ofRealCLM.contDiff.comp (hθ's i)).mul contDiff_const).cexp
    · have h : HasDerivAt (fun t => (Circle.exp (θ' i t) : ℂ))
          (Complex.exp (θ' i t * Complex.I) * (deriv (θ' i) t * Complex.I)) t := by
        simp only [Circle.coe_exp]
        exact (((((hθ's i).differentiable (by simp)) t).hasDerivAt.ofReal_comp).mul_const _).cexp
      rw [h.deriv]
      simp only [Circle.coe_exp] at ht
      simpa [ht] using hθ'pos i t (Circle.ext (by simpa [Circle.coe_exp] using ht))
    · rw [connectedComponentIn_band_eq_inter (P.filled_subset hx₀) hδ₁.le hδ₁δ.le hδ1, hi] at hy
      rw [hD1 1 i y hy.1 ((show |P.sign y| ≤ δ₁ from hy.2).trans h1'.le)]
      simp [τ, turnedSign_one]

end Piece

end Canon.Sutured

end
