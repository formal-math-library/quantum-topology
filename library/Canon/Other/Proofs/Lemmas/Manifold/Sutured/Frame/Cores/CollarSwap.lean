import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.CollarSwap.Stage
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.Gap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.Swap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscSuperset

/-!
# A body is left by the sheet inside a collar of it

Let an incompressible sheet have a lift about a body and lead from its edge out of it to the edge
of the piece, and let on some component of the body off the sheet no class of the body die. Then,
inside a collar outside the body, the sheet is swapped for one that misses the body. The collar
retracts to the body along lines which on one component off the new sheet stay off it, and from
no other component end at a given point of the edge.

Route: trivial circles of the sheet on the edge are swapped away in narrow bands, so that every
component of the edge off the sheet keeps a point with a line off it; then the lift is swapped for
its value on the given component, which is a gap value, and such a point in its gap is the given
one. The points whose lines to the body miss the sheet are open and closed off it, as the lines
cross the sheet or lie in it.

## Main results

* `Canon.Sutured.Piece.IsBody.exists_collar_swap`
-/

noncomputable section

open Set Metric Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {P : Piece SphereThree} {φ : SphereThree → ℂ} {k θ : SphereThree → ℝ} {a δ : ℝ}
  {Φ : ℝ → SphereThree → SphereThree} {X : (x : SphereThree) → TangentSpace (𝓡 3) x}

/-- Lines that cross a sheet off the body or lie in it below each crossing: on the component off
the sheet of a point of the edge with a line off it, the retraction along lines stays off it, and
no other component ends there. -/
private theorem lines_off_sheet {φ' : SphereThree → ℂ} {θ' : SphereThree → ℝ} (hk : Continuous k)
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ') (hφ : Continuous φ')
    (hΦ : Continuous fun p : ℝ × SphereThree => Φ p.1 p.2) (h0 : ∀ x, Φ 0 x = x)
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hint : ∀ x, IsMIntegralCurve (fun s => Φ s x) X)
    (hheight : ∀ x, k x ∈ Icc (-a) 0 → ∀ s, k x + s ∈ Icc (-a) 0 → k (Φ s x) = k x + s)
    (hlift : ∀ x, -a ≤ k x → φ' x = Complex.exp (θ' x * Complex.I))
    (hbody : ∀ x, 0 ≤ k x → φ' x ≠ 1)
    (hcross : ∀ x, k x ∈ Ioc (-a) 0 → φ' x = 1 →
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ' x (X x)) ≠ 0 ∨ ∀ᶠ s in 𝓝[<] 0, φ' (Φ s x) = 1)
    (ha : 0 < a) {y : SphereThree} (hy : k y = 0) (hline : ∀ s ∈ Icc (-a) 0, φ' (Φ s y) ≠ 1)
    {x : SphereThree} (hx : -a ≤ k x) :
    let E := connectedComponentIn {z | -a ≤ k z ∧ φ' z ≠ 1} y
    (x ∈ E → ∀ t ∈ Icc (0 : ℝ) 1, φ' (Φ (t * max 0 (-k x)) x) ≠ 1) ∧
      (x ∉ E → Φ (1 * max 0 (-k x)) x ≠ y) := by
  intro E
  set S := {z | -a ≤ k z ∧ φ' z ≠ 1}
  set G : SphereThree → ℝ → SphereThree := fun z t => Φ (t * max 0 (-k z)) z
  have hG : Continuous fun p : SphereThree × ℝ => G p.1 p.2 :=
    hΦ.comp ((continuous_snd.mul (continuous_const.max (hk.comp continuous_fst).neg)).prodMk
      continuous_fst)
  have hyS : y ∈ S := ⟨by rw [hy]; linarith, by
    simpa [h0] using hline 0 ⟨by linarith, le_rfl⟩⟩
  set Clean := {z | ∀ t ∈ Icc (0 : ℝ) 1, φ' (G z t) ≠ 1}
  have hopen : IsOpen Clean := isOpen_iff_eventually.2 fun z hz =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      (hφ.comp hG).continuousAt.eventually_ne (hz t ht)
  have hEsub : E ⊆ Clean := by
    by_contra hne
    obtain ⟨z, hzE, hzC⟩ := not_subset.1 hne
    -- the points of the set with a hit are open in it
    have hev : ∀ z ∈ S \ Clean, ∀ᶠ w in 𝓝 z, w ∈ S → w ∉ Clean := by
      rintro z ⟨⟨hza, hz1⟩, hzC⟩
      simp only [Clean, mem_ofPred_eq, not_forall, not_not] at hzC
      set T := Icc (0 : ℝ) 1 ∩ {t | φ' (G z t) = 1}
      have hTc : IsCompact T := isCompact_Icc.inter_right (isClosed_eq
        (hφ.comp (hG.comp (continuous_const.prodMk continuous_id))) continuous_const)
      obtain ⟨t, ht1, ht2⟩ := hzC
      obtain ⟨t₀, ⟨ht₀, h1⟩, hmin⟩ := hTc.exists_isLeast ⟨t, ht1, ht2⟩
      set u := max 0 (-k z)
      have hu : 0 < u := by
        refine (le_max_left _ _).lt_of_ne fun h => hz1 ?_
        simpa [G, u, ← h, h0] using h1
      have hkz : k z < 0 := lt_of_not_ge fun h => hu.ne' (max_eq_left (by linarith))
      have hu' : u = -k z := max_eq_right (by linarith)
      have ht0 : 0 < t₀ := ht₀.1.lt_of_ne fun h => hz1 (by simpa [G, ← h, h0] using h1)
      set p := G z t₀
      have hkp : k p = k z + t₀ * u := hheight z ⟨hza, hkz.le⟩ _
        ⟨by nlinarith [ht₀.1], by nlinarith [ht₀.2]⟩
      have hp0 : k p < 0 := lt_of_not_ge fun h => hbody p h h1
      have hpa : -a < k p := by nlinarith
      have hpmem : k p ∈ Ioc (-a) 0 := ⟨hpa, hp0.le⟩
      rcases hcross p hpmem h1 with hd | hev
      · -- a crossing stays
        obtain ⟨n, hn⟩ := (exp_mul_I_eq_one_iff_turn _).1 ((hlift p hpa.le).symm.trans h1)
        set D := (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ' (Φ 0 p) (X (Φ 0 p)))
        replace hd : D ≠ 0 := by
          have key : ∀ v, v = p → (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ' v (X v)) ≠ 0 := by
            rintro v rfl
            exact hd
          exact key _ (h0 p)
        have hder : HasDerivAt (fun s => θ' (Φ s p)) D 0 :=
          hasDerivAt_comp_integralCurve (hint p) ((hθ (Φ 0 p)).mdifferentiableAt (by simp))
        have hsl := (hasDerivAt_iff_tendsto_slope.1 hder).eventually
          ((isOpen_lt continuous_const (continuous_id.mul continuous_const)).mem_nhds
            (show 0 < D * D from mul_self_pos.2 hd) : ∀ᶠ r in 𝓝 D, 0 < r * D)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hsl
        obtain ⟨r, hr, hsl⟩ := hsl
        set ε := min (r / 2) (min (t₀ * u) (-k p / 2))
        have hε : 0 < ε := lt_min (half_pos hr) (lt_min (mul_pos ht0 hu) (by linarith))
        have hεr : ε < r := (min_le_left _ _).trans_lt (half_lt_self hr)
        have hval : ∀ s, |s| = ε → 0 < s * D * (θ' (Φ s p) - 2 * π * n) := fun s hs => by
          have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
          have h2 := hsl (y := s) (by simpa [dist_zero_right, hs] using hεr) hs0
          rw [slope_def_field] at h2
          simp only [h0, sub_zero, hn] at h2
          have : 0 < s * s := mul_self_pos.2 hs0
          calc (0 : ℝ) < s * s * ((θ' (Φ s p) - 2 * π * n) / s * D) := mul_pos this h2
            _ = s * D * (θ' (Φ s p) - 2 * π * n) := by field_simp
        have hA := hval (-ε) (by rw [abs_neg, abs_of_pos hε])
        have hB := hval ε (abs_of_pos hε)
        set q : ℝ → SphereThree → ℝ := fun s w => D * (θ' (Φ (t₀ * u + s) w) - 2 * π * n)
        have hq : Continuous fun a : ℝ × SphereThree => q a.1 a.2 :=
          continuous_const.mul ((hθ.continuous.comp (hΦ.comp
            (((continuous_const.add continuous_fst)).prodMk continuous_snd))).sub continuous_const)
        have hqz : ∀ s, q s z = D * (θ' (Φ s p) - 2 * π * n) := fun s => by
          simp only [q, p, G, u, ← hadd, add_comm s]
        have hq1 : q (-ε) z < 0 := by rw [hqz]; nlinarith
        have hq2 : 0 < q ε z := by rw [hqz]; nlinarith
        have hεk : k z < -(t₀ * u + ε) := by
          linarith [(min_le_right (r / 2) _).trans (min_le_right (t₀ * u) (-k p / 2))]
        have hεu : ε ≤ t₀ * u := (min_le_right (r / 2) _).trans (min_le_left _ _)
        filter_upwards [(hq.comp (continuous_const.prodMk continuous_id)).continuousAt.eventually
            (eventually_lt_nhds hq1), (hq.comp (continuous_const.prodMk continuous_id)
            ).continuousAt.eventually (eventually_gt_nhds hq2),
          hk.continuousAt.eventually (eventually_lt_nhds hεk)] with w hw1 hw2 hw3 hwS hwC
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (show -ε ≤ ε by linarith)
          (hq.comp (continuous_id.prodMk continuous_const)).continuousOn
          (show (0 : ℝ) ∈ Icc (q (-ε) w) (q ε w) from ⟨hw1.le, hw2.le⟩)
        have hθs : θ' (Φ (t₀ * u + s) w) = 2 * π * n :=
          sub_eq_zero.1 ((mul_eq_zero.1 hs0).resolve_left hd)
        have hr0 : 0 ≤ t₀ * u + s := by linarith [hs.1]
        have hrw : t₀ * u + s ≤ -k w := by linarith [hs.2, hw3]
        have hwu : max 0 (-k w) = -k w := max_eq_right (hr0.trans hrw)
        have hwpos : 0 < -k w := by linarith [hw3, mul_pos ht0 hu]
        refine hwC ((t₀ * u + s) / -k w) ⟨div_nonneg hr0 hwpos.le, (div_le_one hwpos).2 hrw⟩ ?_
        simp only [G, hwu, div_mul_cancel₀ _ hwpos.ne']
        rw [hlift _ ?_]
        · exact (exp_mul_I_eq_one_iff_turn _).2 ⟨n, hθs⟩
        · rw [hheight w ⟨hwS.1, by linarith⟩ _ ⟨by linarith [hwS.1], by linarith⟩]
          linarith [hwS.1]
      · -- below a point held by its line lies a hit
        exfalso
        obtain ⟨s, hs, hs1, hs2⟩ := (hev.and
          (Ioo_mem_nhdsLT (show -(t₀ * u) < (0 : ℝ) by nlinarith))).exists
        have hmem : t₀ + s / u ∈ T := by
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rw [show t₀ + s / u = (t₀ * u + s) / u by field_simp]
            exact div_nonneg (by linarith) hu.le
          · linarith [div_neg_of_neg_of_pos hs2 hu, ht₀.2]
          · show φ' (Φ ((t₀ + s / u) * u) z) = 1
            rw [show (t₀ + s / u) * u = s + t₀ * u by field_simp; ring, hadd]
            exact hs
        linarith [hmin hmem, div_neg_of_neg_of_pos hs2 hu]
    obtain ⟨w, hw, hw1, hw2⟩ := isPreconnected_connectedComponentIn Clean
      {w | ∀ᶠ v in 𝓝 w, v ∈ S → v ∉ Clean} hopen isOpen_setOfPred_eventually_nhds
      (fun w hw => (em (w ∈ Clean)).imp id fun h =>
        hev w ⟨connectedComponentIn_subset _ _ hw, h⟩)
      ⟨y, mem_connectedComponentIn hyS, fun t _ => by simpa [G, hy, h0] using hyS.2⟩
      ⟨z, hzE, hev z ⟨connectedComponentIn_subset _ _ hzE, hzC⟩⟩
    exact hw2.self_of_nhds (connectedComponentIn_subset _ _ hw) hw1
  refine ⟨fun hxE t ht => hEsub hxE t ht, fun hxE he => hxE ?_⟩
  rw [one_mul] at he
  rcases le_total 0 (k x) with h | h
  · rw [max_eq_left (by linarith), h0] at he
    exact he ▸ mem_connectedComponentIn hyS
  rw [max_eq_right (by linarith)] at he
  set J := (fun s => Φ s y) '' Icc (k x) 0
  have hxJ : x ∈ J := ⟨k x, ⟨le_rfl, h⟩, by
    show Φ (k x) y = x
    rw [← he, ← hadd, add_neg_cancel, h0]⟩
  refine (isPreconnected_Icc.image _
    (hΦ.comp (continuous_id.prodMk continuous_const)).continuousOn).subset_connectedComponentIn
    ⟨0, ⟨h, le_rfl⟩, h0 y⟩ ?_ hxJ
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨?_, hline s ⟨by linarith [hs.1], hs.2⟩⟩
  show -a ≤ k (Φ s y)
  rw [hheight y (by rw [hy]; exact ⟨by linarith, le_rfl⟩) s
    (by rw [hy, zero_add]; exact ⟨by linarith [hs.1], hs.2⟩), hy, zero_add]
  linarith [hs.1]

/-- **The collar swap.** A body at which some component off the sheet carries all classes is left
by the sheet inside a collar of it. -/
theorem Piece.IsBody.exists_collar_swap (hk : P.IsBody k) (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    (hfree : ∀ x ∈ P.sheet φ, IsEmpty (connectedComponentIn (P.sheet φ) x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) {a : ℝ} (ha : 0 < a)
    (haP : {x | -a ≤ k x} ⊆ {x | 0 < P.height x})
    (hlift : ∀ x, -a ≤ k x → φ x = Complex.exp (θ x * Complex.I))
    (hreg : ∀ x, k x ∈ Icc (-a) 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0)
    (htr : ∀ x, k x ∈ Icc (-a) 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, θ y)) x))
    (houter : ∀ x, k x = 0 → φ x = 1 →
      (connectedComponentIn (P.sheet φ ∩ {y | k y ≤ 0}) x ∩ P.edge).Nonempty)
    {x₀ : SphereThree} (hx₀ : 0 ≤ k x₀) (hx₀φ : φ x₀ ≠ 1)
    (hnot : ¬ IsLowered k (connectedComponentIn {y | 0 ≤ k y ∧ φ y ≠ 1} x₀)) :
    ∃ φ', P.IsSheet φ' ∧ P.MeetsEdge φ' ∧
      (∀ x ∈ P.sheet φ', IsEmpty (connectedComponentIn (P.sheet φ') x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      eulerCharacteristic (P.sheet φ) ≤ eulerCharacteristic (P.sheet φ') ∧
      (∃ θ' : SphereThree → ℝ, ContinuousOn θ' P.side ∧
        ∀ x ∈ P.side, Complex.exp (θ' x * Complex.I) * φ x = φ' x) ∧
      (∀ x, k x ≤ -a → φ' x = φ x) ∧ (∀ x, 0 ≤ k x → φ' x ≠ 1) ∧
      ∃ (H : ℝ × SphereThree → SphereThree) (y : SphereThree), k y = 0 ∧
        ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ {x | -a ≤ k x}) ∧
        MapsTo H (Icc (0 : ℝ) 1 ×ˢ {x | -a ≤ k x}) {x | -a ≤ k x} ∧
        (∀ x, -a ≤ k x →
          H (0, x) = x ∧ 0 ≤ k (H (1, x)) ∧ (k x ≤ 0 → k (H (1, x)) = 0)) ∧
        (∀ x, 0 ≤ k x → ∀ t ∈ Icc (0 : ℝ) 1, H (t, x) = x) ∧
        ∀ x, -a ≤ k x → φ' x ≠ 1 →
          let E := connectedComponentIn {z | -a ≤ k z ∧ φ' z ≠ 1} y
          (x ∈ E → ∀ t ∈ Icc (0 : ℝ) 1, φ' (H (t, x)) ≠ 1) ∧ (x ∉ E → H (1, x) ≠ y) := by
  classical
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hks : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k := hk.isCompactSide.contMDiff
  have hkc := hks.continuous
  -- lines across the whole band
  have hmid : ∀ x, |k x + a / 2| ≤ a / 2 → k x ∈ Icc (-a) 0 := fun x hx => by
    rw [abs_le] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hkd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k x := fun x => (hks x).mdifferentiableAt hd0
  have hθd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) θ x := fun x => (hθ x).mdifferentiableAt hd0
  have hsd : ∀ x v, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => k y + a / 2) x v) =
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x v) := fun x v =>
    DFunLike.congr_fun (((hasFDerivAt_id (k x)).add_const (a / 2)).hasMFDerivAt.comp x
      (hkd x).hasMFDerivAt).mfderiv v
  obtain ⟨δw, hδw, η₀, hη₀, M₀, Φ, X, hw⟩ := exists_isEdgeLines (k := fun x => k x + a / 2)
    (hks.add contMDiff_const) hθ
    (a := a) (b := a / 2) (by linarith) (by linarith)
    (isClosed_le (hkc.add continuous_const).abs continuous_const).isCompact
    (fun x hx h0 => hreg x (hmid x hx) (ContinuousLinearMap.ext fun v =>
      (hsd x v).symm.trans (DFunLike.congr_fun h0 v)))
    fun x hx hs p => by
      obtain ⟨j, hj⟩ := sin_eq_zero_iff.1 hs
      have h1 : φ x = 1 := (hlift x (hmid x hx).1).trans
        ((exp_mul_I_eq_one_iff_turn _).2 ⟨j, by linarith⟩)
      obtain ⟨v, hv, hv'⟩ := exists_mfderiv_pair (hkd x) (hθd x) (htr x (hmid x hx) h1)
        (show ℝ × ℝ from p).1 (show ℝ × ℝ from p).2
      exact ⟨v, (mfderiv_pair_apply ((hks.add contMDiff_const x).mdifferentiableAt hd0) (hθd x)
        v).trans (Prod.ext ((hsd x v).trans hv) hv')⟩
  have hin : ∀ {r : ℝ}, r ∈ Icc (-a) 0 → |r + a / 2| ≤ δw := fun {r} hr =>
    abs_le.2 ⟨by linarith [hr.1, hδw.1], by linarith [hr.2, hδw.1]⟩
  have hheight : ∀ x, k x ∈ Icc (-a) 0 → ∀ s, k x + s ∈ Icc (-a) 0 → k (Φ s x) = k x + s :=
    fun x hx s hs => by
      linarith [show k (Φ s x) + a / 2 = k x + a / 2 + s from
        hw.height x s (hin hx) (by rw [add_right_comm]; exact hin hs)]
  have hturnline : ∀ x, k x ∈ Icc (-a) 0 → ∀ s, k x + s ∈ Icc (-a) 0 → φ x = 1 → φ (Φ s x) = 1 :=
    fun x hx s hs h1 => by
      obtain ⟨j, hj⟩ := (exp_mul_I_eq_one_iff_turn _).1 ((hlift x hx.1).symm.trans h1)
      rw [hlift _ (by rw [hheight x hx s hs]; exact hs.1)]
      exact (exp_mul_I_eq_one_iff_turn _).2
        ⟨j, hw.turn x s j (hin hx) (by rw [add_right_comm]; exact hin hs) hj⟩
  set δ₀ := δw - a / 2 with hδ₀e
  have hδ₀ : δ₀ ∈ Ioo 0 a := ⟨by linarith [hδw.1, hδ₀e], by linarith [hδw.2, hδ₀e]⟩
  have hl₀ : IsEdgeLines k θ δ₀ η₀ M₀ Φ X :=
    hw.shift hks hθ (by rw [abs_of_pos (half_pos ha)]; simp [δ₀])
  have hz : (0 : ℝ) ∈ Icc (-a) 0 := ⟨by linarith, le_rfl⟩
  -- the first stage
  have h₀ : IsCollarStage P φ k a Φ X φ θ δ₀ := by
    refine ⟨hφ, hθ, hδ₀, ⟨η₀, hη₀, M₀, hl₀⟩, hlift, fun x _ => rfl,
      ⟨fun _ => 0, continuous_const, fun x => by simp⟩, ⟨Homeomorph.refl _, fun x _ => rfl⟩,
      fun x _ h => h, fun x _ _ => Eventually.of_forall fun y _ h => h, houter,
      fun x hx h1 => Or.inr ?_, fun x hx h1 => ⟨x, mem_connectedComponentIn ⟨hx, h1⟩, ?_⟩⟩
    · filter_upwards [Ioo_mem_nhdsLT (show -a - k x < (0 : ℝ) by linarith [hx.1])] with s hs
      exact hturnline x ⟨hx.1.le, hx.2⟩ s
        ⟨by linarith [hs.1], by linarith [hs.2, hx.2]⟩ h1
    · intro s hs hs1
      refine h1 ?_
      have hks' : k (Φ s x) = s := by
        rw [hheight x (by rw [hx]; exact hz) s (by rw [hx, zero_add]; exact hs), hx, zero_add]
      have := hturnline (Φ s x) (by rw [hks']; exact hs) (-s)
        (by rw [hks', add_neg_cancel]; exact hz) hs1
      rwa [← hw.map_add, neg_add_cancel, hw.map_zero] at this
  have hband₀ : {x | -δ₀ ≤ k x} ⊆ {x | 0 < P.height x} := fun x (hx : -δ₀ ≤ k x) =>
    haP (show -a ≤ k x by linarith [hδ₀.2])
  obtain ⟨φm, θm, δm, hst, hclean⟩ := h₀.exists_clean hk haP
    (fun p hp s hs => by
      rw [hheight p (by rw [hp]; exact hz) s (by rw [hp, zero_add]; exact hs), hp, zero_add])
    fun g hg hgE hgS => hφ.exists_sheetDisc hinc hks hθ hl₀ hη₀.le hδ₀.1 hband₀
      (fun x hx => hlift x (by linarith [hδ₀.2])) houter hg hgE hgS
  obtain ⟨ηm, hηm, Mm, hlm⟩ := hst.lines
  have hmm := hst.meetsEdge haP hm
  have hfreem := hst.sphereFree hfree
  have hbandm : {x | -δm ≤ k x} ⊆ {x | 0 < P.height x} := fun x (hx : -δm ≤ k x) =>
    haP (show -a ≤ k x by linarith [hst.width.2])
  obtain ⟨bm, hbm, hbme⟩ := hst.exists_angle
  -- the retraction and the conclusion from a last sheet
  have finish : ∀ (φ' : SphereThree → ℂ) (θ' : SphereThree → ℝ) (y : SphereThree),
      P.IsSheet φ' → P.MeetsEdge φ' →
      (∀ x ∈ P.sheet φ', IsEmpty (connectedComponentIn (P.sheet φ') x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
      eulerCharacteristic (P.sheet φ) ≤ eulerCharacteristic (P.sheet φ') →
      (∃ b : SphereThree → ℝ, Continuous b ∧
        ∀ x, Complex.exp (b x * Complex.I) * φ x = φ' x) →
      (∀ x, k x ≤ -a → φ' x = φ x) → (∀ x, 0 ≤ k x → φ' x ≠ 1) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ' →
      (∀ x, -a ≤ k x → φ' x = Complex.exp (θ' x * Complex.I)) →
      (∀ x, k x ∈ Ioc (-a) 0 → φ' x = 1 →
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ' x (X x)) ≠ 0 ∨
          ∀ᶠ s in 𝓝[<] 0, φ' (Φ s x) = 1) →
      k y = 0 → (∀ s ∈ Icc (-a) 0, φ' (Φ s y) ≠ 1) →
      ∃ φ', P.IsSheet φ' ∧ P.MeetsEdge φ' ∧
        (∀ x ∈ P.sheet φ', IsEmpty (connectedComponentIn (P.sheet φ') x ≃ₜ
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
        eulerCharacteristic (P.sheet φ) ≤ eulerCharacteristic (P.sheet φ') ∧
        (∃ θ' : SphereThree → ℝ, ContinuousOn θ' P.side ∧
          ∀ x ∈ P.side, Complex.exp (θ' x * Complex.I) * φ x = φ' x) ∧
        (∀ x, k x ≤ -a → φ' x = φ x) ∧ (∀ x, 0 ≤ k x → φ' x ≠ 1) ∧
        ∃ (H : ℝ × SphereThree → SphereThree) (y : SphereThree), k y = 0 ∧
          ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ {x | -a ≤ k x}) ∧
          MapsTo H (Icc (0 : ℝ) 1 ×ˢ {x | -a ≤ k x}) {x | -a ≤ k x} ∧
          (∀ x, -a ≤ k x →
            H (0, x) = x ∧ 0 ≤ k (H (1, x)) ∧ (k x ≤ 0 → k (H (1, x)) = 0)) ∧
          (∀ x, 0 ≤ k x → ∀ t ∈ Icc (0 : ℝ) 1, H (t, x) = x) ∧
          ∀ x, -a ≤ k x → φ' x ≠ 1 →
            let E := connectedComponentIn {z | -a ≤ k z ∧ φ' z ≠ 1} y
            (x ∈ E → ∀ t ∈ Icc (0 : ℝ) 1, φ' (H (t, x)) ≠ 1) ∧ (x ∉ E → H (1, x) ≠ y) := by
    intro φ' θ' y hs hme hfr hχ hb hbelow hbody hθ' hlift' hcross hy hyline
    have hfix : ∀ x, 0 ≤ k x → ∀ t : ℝ, Φ (t * max 0 (-k x)) x = x := fun x hx t => by
      rw [max_eq_left (show -k x ≤ 0 by linarith), mul_zero, hw.map_zero]
    have hline : ∀ x, -a ≤ k x → k x ≤ 0 → ∀ t ∈ Icc (0 : ℝ) 1,
        k (Φ (t * max 0 (-k x)) x) = (1 - t) * k x := fun x hx hx0 t ht => by
      rw [max_eq_right (show 0 ≤ -k x by linarith), hheight x ⟨hx, hx0⟩ _
        ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩]
      ring
    obtain ⟨b, hb, hbe⟩ := hb
    refine ⟨φ', hs, hme, hfr, hχ, ⟨b, hb.continuousOn, fun x _ => hbe x⟩, hbelow, hbody,
      fun p => Φ (p.1 * max 0 (-k p.2)) p.2, y, hy,
      (hw.continuous.comp ((continuous_fst.mul (continuous_const.max
        (hkc.comp continuous_snd).neg)).prodMk continuous_snd)).continuousOn,
      fun p hp => ?_, fun x hx => ⟨by simp [hw.map_zero], ?_, fun h => ?_⟩,
      fun x hx t _ => hfix x hx t, fun x hx _ => lines_off_sheet hkc hθ' hs.contMDiff.continuous
        hw.continuous hw.map_zero hw.map_add hw.integral hheight hlift' hbody hcross ha hy hyline
        hx⟩
    · obtain ⟨ht, hx⟩ := hp
      rcases le_total 0 (k p.2) with h | h
      · show -a ≤ k (Φ (p.1 * max 0 (-k p.2)) p.2)
        rw [hfix _ h]
        exact hx
      · show -a ≤ k (Φ (p.1 * max 0 (-k p.2)) p.2)
        rw [hline _ hx h _ ht]
        nlinarith [ht.1, ht.2, show -a ≤ k p.2 from hx]
    · rcases le_total 0 (k x) with h | h
      · show 0 ≤ k (Φ (1 * max 0 (-k x)) x)
        rw [hfix _ h]
        exact h
      · show 0 ≤ k (Φ (1 * max 0 (-k x)) x)
        rw [hline _ hx h 1 ⟨zero_le_one, le_rfl⟩]
        simp
    · show k (Φ (1 * max 0 (-k x)) x) = 0
      rw [hline _ hx h 1 ⟨zero_le_one, le_rfl⟩]
      simp
  obtain ⟨p₀, hp₀⟩ := hk.isConnected_edge.nonempty
  by_cases hbody : ∀ x, 0 ≤ k x → φm x ≠ 1
  · obtain ⟨y, hyC, hyline⟩ :=
      hst.clean p₀ hp₀ (hbody p₀ (show 0 ≤ k p₀ by rw [show k p₀ = 0 from hp₀]))
    exact finish φm θm y hst.isSheet hmm hfreem hst.eulerCharacteristic_eq.ge hst.exists_angle
      hst.below hbody hst.contMDiff hst.lift hst.crossing (connectedComponentIn_subset _ _ hyC).1
      hyline
  push Not at hbody
  obtain ⟨x₁, hx₁, hx₁m⟩ := hbody
  obtain ⟨hC, hA⟩ := hlm.isCompact_hasArcs_edge hηm.le hst.width.1.le hks hst.contMDiff hbandm
    fun x hx => hst.lift x (by linarith [hst.width.2])
  obtain ⟨w, hwC, hw0⟩ := hst.meets_edge_body hk haP hm hx₁ hx₁m
  have hw1 : φm w = 1 := (connectedComponentIn_subset _ _ hwC).2
  have hns : IsEmpty ({x | k x = 0} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨fun e => by
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      simplyConnectedSpace_sphere (by simp)
    have : SimplyConnectedSpace ↥{x | k x = 0} := e.toHomotopyEquiv.simplyConnectedSpace
    obtain ⟨γ, hγi, -, hγC⟩ := hA.exists_circle_mem hC (p := w)
      ⟨hw0, le_of_lt (show 0 < P.height w from hk.subset (le_of_eq hw0.symm)), hw1⟩
    let g : ℂ → ↥{x | k x = 0} := fun z => if hz : z ∈ Submonoid.unitSphere ℂ then
      ⟨γ ⟨z, hz⟩, (hγC ⟨_, rfl⟩).1⟩ else ⟨w, hw0⟩
    have hg : ∀ z (hz : z ∈ sphere (0 : ℂ) 1), (g z : SphereThree) = γ ⟨z, hz⟩ := fun z hz => by
      simp only [g, dif_pos (show z ∈ Submonoid.unitSphere ℂ from hz)]
    obtain ⟨F, hF, hFg⟩ := exists_continuousOn_closedBall_eqOn_sphere (γ := g) <|
      IsInducing.subtypeVal.continuousOn_iff.2 <| by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (γ.continuous.comp
          (continuous_subtype_val.subtype_mk fun z : sphere (0 : ℂ) 1 => z.2)).congr
          fun z => (hg z z.2).symm
    refine hclean (fun z => (F z : SphereThree)) (continuous_subtype_val.comp_continuousOn hF)
      (fun z _ => (F z).2) (fun z hz z' hz' he => ?_) fun z hz => ?_
    · simp only at he
      rw [hFg hz, hFg hz', hg z hz, hg z' hz'] at he
      exact congrArg Subtype.val (hγi he)
    · show (F z : SphereThree) ∈ P.sheet φm
      rw [hFg hz, hg z hz]
      exact (hγC ⟨_, rfl⟩).2⟩
  -- the gap value
  set t := θm x₀
  have hlow : ∀ {x}, 0 ≤ k x → -a ≤ k x := fun h => by linarith
  have hx₀m : φm x₀ ≠ 1 := fun h1 => hx₀φ (hst.inside x₀ hx₀ h1)
  have ht : ∀ n : ℤ, t ≠ 2 * π * n := fun n hn =>
    hx₀m ((hst.mem_sheet_iff (hlow hx₀)).2 ⟨n, hn⟩)
  have hnotm : ¬ IsLowered k (connectedComponentIn {y | 0 ≤ k y ∧ φm y ≠ 1} x₀) :=
    fun ⟨g, hg, hl, hno⟩ => hnot ⟨g, hg, hl.mono (connectedComponentIn_mono x₀
      fun y hy => ⟨hy.1, fun h1 => hy.2 (hst.inside y hy.1 h1)⟩), hno⟩
  have htr0 : ∀ x, k x = 0 → φm x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, θm y)) x) := fun x hx h1 => by
    obtain ⟨j, hj⟩ := (hst.mem_sheet_iff (by rw [hx]; linarith)).1 h1
    exact hlm.transverse_turn hηm.le (by rw [hx, abs_zero]; exact hst.width.1.le) hj
  have hmeet : ∀ x, 0 ≤ k x → φm x = 1 →
      (connectedComponentIn {y | 0 ≤ k y ∧ φm y = 1} x ∩ {y | k y = 0}).Nonempty :=
    fun x hx h1 => hst.meets_edge_body hk haP hm hx h1
  have hgap : ∀ {s : ℝ}, |s| = 1 → ∀ {n : ℤ}, s * (2 * π * n) < s * t →
      ¬ IsUpperLevel k θm s (2 * π * n) := fun {s} hs {n} hn =>
    hk.not_isUpperLevel hns hst.isSheet hst.contMDiff ha hst.lift htr0 hclean hmeet hx₀ hx₀m hnotm
      hs hn
  -- a point of the edge in the gap
  have hbeyond : ∀ (s : ℝ), |s| = 1 → ∀ n : ℤ, s * (2 * π * n) < s * t →
      (∀ p, k p = 0 → s * θm p ≤ s * (2 * π * n)) → False := by
    intro s hs n hn hall
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs
    have hnone : ∀ p, k p = 0 → θm p ≠ 2 * π * n := fun p hp he => by
      obtain ⟨W, hW, hpW, -, hhalf⟩ := hlm.exists_halves hηm.le hks hst.contMDiff (p := p)
        (by rw [hp, abs_zero]; exact hst.width.1.le) he univ_mem
      set T : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ {r | s * (2 * π * n) < s * r}
      have hT : Convex ℝ T := (convex_singleton 0).prod
        (convex_halfSpace_gt (LinearMap.lsmul ℝ ℝ s).isLinear _)
      have hcl : (k p, θm p) ∈ closure T := by
        rw [closure_prod_eq, closure_singleton]
        refine ⟨hp, mem_closure_iff_frequently.2 ?_⟩
        rw [he]
        rcases lt_or_gt_of_ne hs0 with h | h
        · exact ((Eventually.frequently (self_mem_nhdsWithin :
            ∀ᶠ r in 𝓝[<] (2 * π * (n : ℝ)), r ∈ Iio (2 * π * (n : ℝ)))).mono fun r hr =>
            show s * (2 * π * n) < s * r from mul_lt_mul_of_neg_left hr h).filter_mono
              nhdsWithin_le_nhds
        · exact ((Eventually.frequently (self_mem_nhdsWithin :
            ∀ᶠ r in 𝓝[>] (2 * π * (n : ℝ)), r ∈ Ioi (2 * π * (n : ℝ)))).mono fun r hr =>
            show s * (2 * π * n) < s * r from mul_lt_mul_of_pos_left hr h).filter_mono
              nhdsWithin_le_nhds
      obtain ⟨z, -, hz0, hzT⟩ := closure_nonempty_iff.1 ⟨p, (hhalf T hT hcl).2⟩
      exact (hall z hz0).not_gt hzT
    obtain ⟨z, hz, hzc⟩ := hk.isConnected.isPreconnected.intermediate_value
      (show p₀ ∈ {x | 0 ≤ k x} from le_of_eq (show k p₀ = 0 from hp₀).symm) hx₀
      (continuous_const.mul hst.contMDiff.continuous).continuousOn ⟨hall p₀ hp₀, hn.le⟩
    have hzθ : θm z = 2 * π * n := mul_left_cancel₀ hs0 hzc
    have hz1 : φm z = 1 := (hst.mem_sheet_iff (hlow hz)).2 ⟨n, hzθ⟩
    obtain ⟨u, hu, hu0⟩ := hmeet z hz hz1
    have hsub := connectedComponentIn_subset {y | 0 ≤ k y ∧ φm y = 1} z
    obtain ⟨j, hj⟩ := exists_eq_turn isPreconnected_connectedComponentIn
      hst.contMDiff.continuous.continuousOn
      (fun y hy => (hst.mem_sheet_iff (hlow (hsub hy).1)).1 (hsub hy).2)
    have := hj z (mem_connectedComponentIn (show z ∈ {y | 0 ≤ k y ∧ φm y = 1} from ⟨hz, hz1⟩))
    exact hnone u hu0 ((hj u hu).trans (this.symm.trans hzθ))
  obtain ⟨q, hq0, hq1, hqside⟩ : ∃ q, k q = 0 ∧ φm q ≠ 1 ∧
      ∀ n : ℤ, t < 2 * π * n ↔ θm q < 2 * π * n := by
    set n₀ : ℤ := ⌊t / (2 * π)⌋
    have hlo : 2 * π * n₀ < t := lt_of_le_of_ne
      (by rw [← le_div_iff₀' two_pi_pos]; exact Int.floor_le _) (ht n₀).symm
    have hhi : t < 2 * π * (n₀ + 1 : ℤ) := by
      rw [← div_lt_iff₀' two_pi_pos]
      push_cast
      exact Int.lt_floor_add_one _
    obtain ⟨q, hq, hqI⟩ : ∃ q, k q = 0 ∧ θm q ∈ Ioo (2 * π * n₀) (2 * π * (n₀ + 1 : ℤ)) := by
      by_contra! hno
      have hor : ∀ p, k p = 0 → θm p ≤ 2 * π * n₀ ∨ 2 * π * (n₀ + 1 : ℤ) ≤ θm p := fun p hp =>
        or_iff_not_imp_left.2 fun h => not_lt.1 fun h' => hno p hp ⟨not_le.1 h, h'⟩
      rcases hor p₀ hp₀ with h | h
      · refine hbeyond 1 abs_one n₀ (by simpa using hlo) fun p hp => ?_
        rw [one_mul, one_mul]
        refine (hor p hp).resolve_right fun h' => ?_
        obtain ⟨z, hz, hzt⟩ := hk.isConnected_edge.isPreconnected.intermediate_value hp₀ hp
          hst.contMDiff.continuous.continuousOn ⟨h.trans hlo.le, hhi.le.trans h'⟩
        exact hno z hz (hzt ▸ ⟨hlo, hhi⟩)
      · refine hbeyond (-1) (by simp) (n₀ + 1) (by simpa using hhi) fun p hp => ?_
        simp only [neg_one_mul, neg_le_neg_iff]
        refine (hor p hp).resolve_left fun h' => ?_
        obtain ⟨z, hz, hzt⟩ := hk.isConnected_edge.isPreconnected.intermediate_value hp hp₀
          hst.contMDiff.continuous.continuousOn ⟨h'.trans hlo.le, hhi.le.trans h⟩
        exact hno z hz (hzt ▸ ⟨hlo, hhi⟩)
    refine ⟨q, hq, fun h1 => ?_, fun n => ?_⟩
    · obtain ⟨j, hj⟩ := (hst.mem_sheet_iff (hlow hq.ge)).1 h1
      rw [hj] at hqI
      have h2 : n₀ < j := by exact_mod_cast (mul_lt_mul_iff_right₀ two_pi_pos).1 hqI.1
      have h3 : j < n₀ + 1 := by exact_mod_cast (mul_lt_mul_iff_right₀ two_pi_pos).1 hqI.2
      omega
    rcases le_or_gt n n₀ with hn | hn
    · have : (n : ℝ) ≤ n₀ := by exact_mod_cast hn
      constructor <;> intro <;> nlinarith [pi_pos, hqI.1]
    · have : ((n₀ + 1 : ℤ) : ℝ) ≤ n := by exact_mod_cast hn
      constructor <;> intro <;> nlinarith [pi_pos, hqI.2]
  obtain ⟨y, hyC, hyline⟩ := hst.clean q hq0 hq1
  have hCsub := connectedComponentIn_subset ({y | k y = 0} ∩ {y | φm y ≠ 1}) q
  have hy0 : k y = 0 := (hCsub hyC).1
  have hyside : ∀ n : ℤ, t < 2 * π * n ↔ θm y < 2 * π * n := fun n => by
    refine (hqside n).trans ?_
    by_contra hne
    obtain ⟨z, hz, hzn⟩ : ∃ z ∈ connectedComponentIn ({y | k y = 0} ∩ {y | φm y ≠ 1}) q,
        θm z = 2 * π * n := by
      have hqC := mem_connectedComponentIn (show q ∈ {y | k y = 0} ∩ {y | φm y ≠ 1} from ⟨hq0, hq1⟩)
      by_cases h : θm q < 2 * π * n
      · exact isPreconnected_connectedComponentIn.intermediate_value hqC hyC
          hst.contMDiff.continuous.continuousOn ⟨h.le, not_lt.1 fun h' => hne (iff_of_true h h')⟩
      · exact isPreconnected_connectedComponentIn.intermediate_value hyC hqC
          hst.contMDiff.continuous.continuousOn
          ⟨(not_not.1 fun h' => hne (iff_of_false h h')).le, not_lt.1 h⟩
    exact (hCsub hz).2 ((hst.mem_sheet_iff (hlow (hCsub hz).1.ge)).2 ⟨n, hzn⟩)
  obtain ⟨δ', hδ', ρ, hρ, hρ01, hρ0, hρ1, φ', hφ', hnew, hold, hcr, hreach, hfr', hχ⟩ :=
    hk.exists_swap hst.isSheet hfreem hst.contMDiff hlm hst.width hηm haP hst.lift hclean hy0 hyside
      ht (fun n hn => hgap abs_one (by simpa using hn))
      (fun n hn => hgap (by simp) (by simpa using hn))
  set θ' := swapAngle ρ k θm t
  have hbody' : ∀ x, 0 ≤ k x → φ' x ≠ 1 := fun x hx h1 => by
    obtain ⟨j, hj⟩ := (exp_mul_I_eq_one_iff_turn _).1 ((hnew x (hlow hx)).symm.trans h1)
    simp only [θ', swapAngle, hρ1 _ hx, sub_self, zero_mul, add_zero] at hj
    exact ht j hj
  have hme : P.MeetsEdge φ' := by
    intro x hx
    obtain ⟨z, hzC, hzk⟩ := hreach x hx
    obtain ⟨hzh, hz1⟩ := connectedComponentIn_subset _ _ hzC
    have hzS : z ∈ P.sheet φm := ⟨hzh, (hold z hzk).symm.trans hz1⟩
    set C := connectedComponentIn (P.sheet φm) z
    have hCS := connectedComponentIn_subset (P.sheet φm) z
    have hCc : IsCompact C := by
      have : CompactSpace ↥(P.sheet φm) :=
        isCompact_iff_compactSpace.1 hst.isSheet.isCompact_sheet
      rw [show C = _ from connectedComponentIn_eq_image hzS]
      exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
    have hz0 : k z ≤ 0 := by linarith [hδ'.1, show k z ≤ -δ' from hzk]
    obtain ⟨e, heC, he⟩ := hmm z hzS
    -- the sheet outside the body leads from the point to the edge of the piece
    obtain ⟨U, hU, hzU, heU, hUS⟩ : ∃ U, IsPreconnected U ∧ z ∈ U ∧ (U ∩ P.edge).Nonempty ∧
        U ⊆ P.sheet φm ∩ {y | k y ≤ 0} := by
      by_cases hsub : C ⊆ {y | k y ≤ 0}
      · exact ⟨C, isPreconnected_connectedComponentIn, mem_connectedComponentIn hzS, ⟨e, heC, he⟩,
          fun y hy => ⟨hCS hy, hsub hy⟩⟩
      obtain ⟨u, hu, huf⟩ := connectedComponentIn_inter_frontier_nonempty
        isPreconnected_connectedComponentIn hCc (isClosed_le hkc continuous_const)
        (mem_connectedComponentIn hzS) hz0 hsub
      have hu0 : k u = 0 := frontier_le_subset_eq hkc continuous_const huf
      have huS := hCS (connectedComponentIn_subset _ _ hu).1
      obtain ⟨e', he'C, he'⟩ := hst.outer u hu0 huS.2
      exact ⟨connectedComponentIn (C ∩ {y | k y ≤ 0}) z ∪
          connectedComponentIn (P.sheet φm ∩ {y | k y ≤ 0}) u,
        isPreconnected_connectedComponentIn.union u hu
          (mem_connectedComponentIn ⟨huS, hu0.le⟩) isPreconnected_connectedComponentIn,
        .inl (mem_connectedComponentIn ⟨mem_connectedComponentIn hzS, hz0⟩),
        ⟨e', .inr he'C, he'⟩, union_subset
          (fun y hy => ⟨hCS (connectedComponentIn_subset _ _ hy).1,
            (connectedComponentIn_subset (C ∩ {y | k y ≤ 0}) _ hy).2⟩)
          (connectedComponentIn_subset _ _)⟩
    obtain ⟨e', he'U, he'⟩ := heU
    obtain ⟨R, hR, hRfix, -, hRS⟩ := hlm.exists_retreat (P := P) hkc hbandm
      (fun x hx => hst.lift x (by linarith [hst.width.2])) (d := δ') ⟨hδ'.1.le, hδ'.2⟩
    have hRU : R '' U ⊆ P.sheet φ' := by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨hRv, hRk⟩ := hRS v (hUS hv).1 (hUS hv).2
      exact ⟨hRv.1, (hold _ hRk).trans hRv.2⟩
    have he'k : k e' ≤ -δ' := le_of_not_gt fun hlt => (show 0 < P.height e' from
      haP (show -a ≤ k e' by linarith [hδ'.2, hst.width.2])).ne' he'
    refine ⟨e', ?_, he'⟩
    rw [connectedComponentIn_eq hzC]
    exact (hU.image R hR.continuousOn).subset_connectedComponentIn ⟨z, hzU, hRfix z hzk⟩ hRU
      ⟨e', he'U, hRfix e' he'k⟩
  have hρd : deriv ρ (-δ') = 0 := by
    refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => ?_)
    rw [hρ0 _ le_rfl]
    exact (hρ01 s).1
  refine finish φ' θ' y hφ' hme hfr' (hst.eulerCharacteristic_eq.ge.trans hχ)
    ⟨fun x => ρ (k x) * (t - θm x) + bm x, ((hρ.continuous.comp hkc).mul
      (continuous_const.sub hst.contMDiff.continuous)).add hbm, fun x => ?_⟩
    (fun x hx => ?_) hbody' (contMDiff_swapAngle hρ hks hst.contMDiff t) hnew
    (fun x hx h1 => ?_) hy0 fun s hs h1 => ?_
  · push_cast
    rw [add_mul, Complex.exp_add, mul_assoc, hbme x]
    rcases le_total (k x) (-δ') with h | h
    · simp [hρ0 _ h, hold x h]
    · have hxa : -a ≤ k x := by linarith [hδ'.2, hst.width.2]
      rw [hst.lift x hxa, hnew x hxa, ← Complex.exp_add]
      congr 1
      simp only [θ', swapAngle]
      push_cast
      ring
  · rw [hold x (by linarith [hδ'.2, hst.width.2]), hst.below x hx]
  · rcases lt_or_ge (-δ') (k x) with hgt | hle
    · exact .inl (hcr x ⟨hgt, hx.2⟩ h1)
    rcases hst.crossing x hx ((hold x hle).symm.trans h1) with hd | hev
    · left
      rw [mfderiv_swapAngle_apply hρ (hkd x) ((hst.contMDiff x).mdifferentiableAt hd0)]
      rcases hle.lt_or_eq with hlt | heq
      · have : deriv ρ (k x) = 0 := by
          rw [EventuallyEq.deriv_eq ((eventually_lt_nhds hlt).mono fun r hr => hρ0 r hr.le),
            deriv_const]
        rw [hρ0 _ hle, this]
        exact fun h => hd (by linarith)
      · rw [heq, hρ0 (-δ') le_rfl, hρd]
        exact fun h => hd (by linarith)
    · right
      filter_upwards [hev, Ioo_mem_nhdsLT (show -a - k x < (0 : ℝ) by linarith [hx.1])]
        with s hs hsI
      refine (hold _ ?_).trans hs
      rw [hheight x ⟨hx.1.le, hx.2⟩ s ⟨by linarith [hsI.1], by linarith [hsI.2, hx.2]⟩]
      linarith [hsI.2]
  · -- the line of `y` stays in the gap
    have hks' : k (Φ s y) = s := by
      rw [hheight y (by rw [hy0]; exact hz) s (by rw [hy0, zero_add]; exact hs), hy0, zero_add]
    obtain ⟨j, hj⟩ := (exp_mul_I_eq_one_iff_turn _).1
      ((hnew _ (by rw [hks']; exact hs.1)).symm.trans h1)
    have hno : ∀ r ∈ Icc (-a) 0, ∀ i : ℤ, θm (Φ r y) ≠ 2 * π * i := fun r hr i hi =>
      hyline r hr ((hst.mem_sheet_iff (by
        rw [hheight y (by rw [hy0]; exact hz) r (by rw [hy0, zero_add]; exact hr), hy0, zero_add]
        exact hr.1)).2 ⟨i, hi⟩)
    have hcont : Continuous fun r => θm (Φ r y) :=
      hst.contMDiff.continuous.comp (hw.continuous.comp (continuous_id.prodMk continuous_const))
    have hr01 := hρ01 (k (Φ s y))
    simp only [θ', swapAngle] at hj
    rcases lt_or_gt_of_ne (ht j) with hlt | hgt
    · have hy1 : θm (Φ 0 y) < 2 * π * j := by rw [hw.map_zero]; exact (hyside j).1 hlt
      have hs1 : θm (Φ s y) < 2 * π * j := by
        by_contra! hge
        obtain ⟨r, hr, he⟩ := intermediate_value_Icc' hs.2 hcont.continuousOn
          (show 2 * π * j ∈ Icc (θm (Φ 0 y)) (θm (Φ s y)) from ⟨hy1.le, hge⟩)
        exact hno r ⟨hs.1.trans hr.1, hr.2⟩ j he
      rcases hr01.1.eq_or_lt with h | h
      · rw [← h] at hj
        linarith
      · nlinarith [mul_pos h (sub_pos.2 hlt),
          mul_nonneg (sub_nonneg.2 hr01.2) (sub_pos.2 hs1).le]
    · have hy1 : 2 * π * j < θm (Φ 0 y) := by
        rw [hw.map_zero]
        exact lt_of_le_of_ne (not_lt.1 fun h => hgt.not_gt ((hyside j).2 h))
          (fun h => hno 0 hz j (by rw [hw.map_zero]; exact h.symm))
      have hs1 : 2 * π * j < θm (Φ s y) := by
        by_contra! hge
        obtain ⟨r, hr, he⟩ := intermediate_value_Icc hs.2 hcont.continuousOn
          (show 2 * π * j ∈ Icc (θm (Φ s y)) (θm (Φ 0 y)) from ⟨hge, hy1.le⟩)
        exact hno r ⟨hs.1.trans hr.1, hr.2⟩ j he
      rcases hr01.1.eq_or_lt with h | h
      · rw [← h] at hj
        linarith
      · nlinarith [mul_pos h (sub_pos.2 hgt),
          mul_nonneg (sub_nonneg.2 hr01.2) (sub_pos.2 hs1).le]


end Canon.Sutured

end
