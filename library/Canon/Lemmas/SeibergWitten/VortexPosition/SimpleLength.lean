/-
The length of solutions near a simple holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.MomentLimit
import Canon.Lemmas.SeibergWitten.VortexPosition.NearAxis
import Canon.Lemmas.SeibergWitten.VortexPosition.SheetLength

/-!
# The length near simple sheets

The zeros of two sequences of solutions of the Seiberg-Witten equations converge to a holomorphic
curve of multiplicity one, and they are near the same surfaces. Then the spinors have nearly the
same length near this curve: in lengths in which the solutions converge, it is the length of the
radial vortex at the distance from the surface.

## Main result

* `SeibergWitten.VortexPosition.tendsto_norm_sub_norm_of_tendstoAxisChart`
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold MeasureTheory Metric Set
open SeibergWitten.LargeField SeibergWitten.VortexLine FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

open VortexSurface (IsReebFrame leftMul)

/-- The least length of vectors with a given second coordinate. -/
private theorem exists_isLeast {B : ℂ × ℂ →L[ℝ] ℍ[ℝ]} {K : ℝ} (hB : ∀ x, ‖x‖ ≤ K * ‖B x‖) (c : ℂ) :
    ∃ d, 0 ≤ d ∧ ∀ L : ℂ × ℂ →L[ℝ] ℂ × ℂ, (∀ x, ‖B (L x)‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) →
      IsLeast {s | ∃ x : ℂ × ℂ, (L x).2 = c ∧ s = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2} (d ^ 2) := by
  have hK : 0 < K := by
    have h1 := hB (1, 0)
    have h2 : ‖((1 : ℂ), (0 : ℂ))‖ = 1 := by simp
    rw [h2] at h1
    exact pos_of_mul_pos_left (one_pos.trans_le h1) (norm_nonneg _)
  have h1 : Tendsto (fun t : ℂ => ‖B (t, c)‖) (cocompact ℂ) atTop := by
    refine tendsto_atTop_mono (fun t => ?_) (tendsto_norm_cocompact_atTop.atTop_div_const hK)
    rw [div_le_iff₀' hK]
    exact (norm_fst_le (t, c)).trans (hB (t, c))
  obtain ⟨t, ht⟩ := (show Continuous fun t : ℂ => ‖B (t, c)‖ by fun_prop).exists_forall_le h1
  refine ⟨‖B (t, c)‖, norm_nonneg _, fun L hL => ⟨?_, ?_⟩⟩
  · have h2 : Function.Injective L := (injective_iff_map_eq_zero _).2 fun x hx => by
      have h3 := hL x
      rw [hx, map_zero, norm_zero] at h3
      have h4 : ‖x.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖]
      have h5 : ‖x.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖]
      exact Prod.ext (by simpa using h4) (by simpa using h5)
    obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective (f := L.toLinearMap) h2 (t, c)
    replace hx : L x = (t, c) := hx
    exact ⟨x, by rw [hx], by rw [← hL, hx]⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [← hL, show L x = ((L x).1, c) from Prod.ext rfl hx]
    gcongr
    exact ht _

/-- Properties that hold for small numbers hold for a sequence that tends to zero. -/
private theorem exists_tendsto_zero {P : ℝ → ℕ → Prop} (hP : ∀ a b n, a ≤ b → P a n → P b n)
    (h : ∀ η > 0, ∀ᶠ n in atTop, P η n) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop, P (η n) n := by
  let S (n : ℕ) : Set ℝ := {η | 0 < η ∧ P η n}
  have hS (n : ℕ) : BddBelow (S n) := ⟨0, fun η hη => hη.1.le⟩
  refine ⟨fun n => sInf (S n) + 1 / (n + 1), Metric.tendsto_nhds.2 fun ε hε => ?_, ?_⟩
  · filter_upwards [h (ε / 2) (half_pos hε), (tendsto_one_div_add_atTop_nhds_zero_nat
      (𝕜 := ℝ)).eventually_lt_const (half_pos hε)] with n h1 h2
    have h3 : sInf (S n) ≤ ε / 2 := csInf_le (hS n) ⟨half_pos hε, h1⟩
    have h4 : 0 ≤ sInf (S n) := Real.sInf_nonneg fun η hη => hη.1.le
    have h5 : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
    rw [dist_zero_right, Real.norm_of_nonneg (by linarith)]
    linarith
  · filter_upwards [h 1 one_pos] with n h1
    obtain ⟨η, hη, h2⟩ := Real.lt_sInf_add_pos (s := S n) ⟨1, one_pos, h1⟩
      (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
    exact hP _ _ _ h2.le hη.2

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb

/-- The length in small coordinates is that of the radial vortex. -/
private theorem eventually_tendsto_norm_sub {o : Manifold.Orientation (𝓡 3) Y}
    {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsReebFrame o he α v) {N : ℕ}
    {κ : Y → EuclideanSpace ℝ (Fin N)}
    (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
      ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
    {E K : ℝ} {r a : ℕ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y} {Z : ℕ → Set (ℝ × Y)}
    {Z' Ω : Set (ℝ × Y)} {c : ℕ → (ℂ → ℝ × Y) → ℤ} {m : ℝ × Y → ℕ} (hr : Tendsto r atTop atTop)
    (hz : ∀ n, IsThickPath he u v b E (r n) (z n))
    (hc : ∀ n, IsDiscCount (smallSet he u v (z n)) (c n) ∧
      ∃ τ, IsWindingForm he u v (z n) τ ∧ IsCountingForm (smallSet he u v (z n)) (c n) τ)
    (hΩ : IsOpen Ω) (hm : ∀ p ∈ Ω, (p ∈ Z' → m p = 1) ∧ (p ∉ Z' → m p = 0))
    (hlim : TendstoCurve α (leftMul he v) Ω (fun n => smallSet he u v (z n)) c a m)
    {Ψ : ℕ → ℂ × ℂ → ℝ × Y} {Ψ' : ℂ × ℂ → ℝ × Y} {J : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (h' : IsAxisChart he v K Z' Ψ' J')
    (h : ∀ᶠ n in atTop, IsAxisChart he v K (Z n) (Ψ n) (J n))
    (hΨ : ∀ p ∈ ball (0 : ℂ × ℂ) 2, Tendsto (fun n => Ψ n p) atTop (𝓝 (Ψ' p))) (h0 : Ψ' 0 ∈ Ω)
    (h1 : ∀ η > 0, ∀ᶠ n in atTop, ∀ p ∈ Ω, alphaPath he u v (z n) (p.1 + a n) p.2 = 0 →
      ∃ q ∈ Z n, dist (p.1, κ p.2) (q.1, κ q.2) ≤ η / √(r n)) {f : ℂ → ℝ}
    (hf : VortexLine.IsProfile (1 / 2) f) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (x : ℕ → ℂ × ℂ) (d : ℕ → ℝ), Tendsto x atTop (𝓝 0) →
      (∀ᶠ n in atTop, 0 ≤ d n ∧ ∀ L : ℂ × ℂ →L[ℝ] ℂ × ℂ,
        (∀ y, ‖boxQuaternion he (fun p => Ψ n (s • p)) ((x n).1, 0) (L y)‖ ^ 2 =
          ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) →
        IsLeast {t | ∃ y : ℂ × ℂ, (L y).2 = √(r n) * (x n).2 ∧ t = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2}
          (d n ^ 2)) →
      Tendsto (fun n => ‖alphaPath he u v (z n) ((Ψ n (s • x n)).1 + a n) (Ψ n (s • x n)).2‖ -
        d n * Real.exp (f (d n))) atTop (𝓝 0) := by
  have hr2 : Tendsto (fun n => √(r n)) atTop atTop := Real.tendsto_sqrt_atTop.comp hr
  -- the distances of the zeros from the surfaces
  obtain ⟨η, hη, hηP⟩ := exists_tendsto_zero (P := fun η n => 0 < r n ∧ ∀ p ∈ Ω,
    alphaPath he u v (z n) (p.1 + a n) p.2 = 0 → ∃ q ∈ Z n,
      dist (p.1, κ p.2) (q.1, κ q.2) ≤ η / √(r n)) (fun η η' n hη h2 => ⟨h2.1, fun p hp hp0 => by
        obtain ⟨q, hq, hpq⟩ := h2.2 p hp hp0
        exact ⟨q, hq, hpq.trans (by gcongr)⟩⟩) fun η hη => (hr.eventually_gt_atTop 0).and (h1 η hη)
  obtain ⟨C, hC⟩ := exists_eventually_norm_snd_le hκ h' h hΨ (hη.div_atTop hr2)
  have hδ : Tendsto (fun n => 1 / √(r n)) atTop (𝓝 0) := hr2.const_div_atTop 1
  filter_upwards [eventually_exists_isNearAxis hdir hn hv hv1 hb hα hκ (B := 1) hr hz hc hΩ hm hlim
    h' h hΨ h0 hδ (by
      filter_upwards [hr.eventually_gt_atTop 0] with n hn
      have h2 : 0 < √(r n) := Real.sqrt_pos.2 hn
      refine ⟨by positivity, ?_⟩
      rw [one_mul, one_div_mul_cancel h2.ne'])
    (fun Q _ hQ => (h1 1 one_pos).mono fun n hn p hp => hn p (hQ hp)),
    Ioo_mem_nhdsGT one_half_pos] with s hs hs1 x d hx hd
  obtain ⟨K', C', hs⟩ := hs
  obtain ⟨C₁, hC₁, hzero⟩ := exists_exists_eq_zero K'
  have hδ' : Tendsto (fun n => C' * (1 / √(r n))) atTop (𝓝 0) := by simpa using hδ.const_mul C'
  have hδC : ∀ᶠ n in atTop, C₁ * (C' * (1 / √(r n))) ≤ 1 := by
    have h2 := hδ'.const_mul C₁
    rw [mul_zero] at h2
    exact h2.eventually_le_const one_pos
  have hx1 : ∀ᶠ n in atTop, ‖x n‖ < 1 / 2 := by
    have h2 := hx.norm
    rw [norm_zero] at h2
    exact h2.eventually_lt_const one_half_pos
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hs.and (hd.and ((hr.eventually_ge_atTop C₁).and
    (hδC.and (hx1.and (hηP.and (hC 1 one_lt_two)))))))
  have hk' : Tendsto (fun n => n + k) atTop atTop := tendsto_add_atTop_nat k
  choose hs hd hrC hδC hx1 hηP hC using fun n => hk (n + k) le_add_self
  choose w A L hw hL hJ hδr hwA ht using hs
  have hrr (n : ℕ) : 2 * (1 / 2) * √(r (n + k)) ^ 2 = r (n + k) := by
    rw [Real.sq_sqrt (hηP n).1.le]
    ring
  have hx2 (n : ℕ) : ‖(x (n + k)).1‖ < 1 / 2 ∧ ‖(x (n + k)).2‖ < 1 / 2 :=
    ⟨(norm_fst_le _).trans_lt (hx1 n), (norm_snd_le _).trans_lt (hx1 n)⟩
  have hzz (n : ℕ) : ∃ y, w n ((x (n + k)).1, y) = 0 ∧
      √(r (n + k)) * ‖y‖ ≤ C * η (n + k) / s := by
    have hr0 : 0 < √(r (n + k)) := Real.sqrt_pos.2 (hηP n).1
    obtain ⟨y, hy, hy0⟩ := hzero _ _ _ _ _ (hrC n) (hδC n) (hJ n) (hwA n) (x (n + k)).1
      (mem_ball_zero_iff.2 ((hx2 n).1.trans one_half_lt_one))
    rw [mem_ball_zero_iff] at hy
    have h2 : ‖((x (n + k)).1, y)‖ < 1 := max_lt ((hx2 n).1.trans one_half_lt_one) hy
    obtain ⟨h3, h4⟩ := hw n ((x (n + k)).1, y) (mem_ball_zero_iff.2 (h2.trans one_lt_two))
    rw [hy0, norm_zero, eq_comm, norm_eq_zero] at h4
    obtain ⟨q, hq, hpq⟩ := (hηP n).2 _ h3 h4
    have h5 := hC n (s • ((x (n + k)).1, y)) (mem_closedBall_zero_iff.2 (by
      rw [norm_smul, Real.norm_of_nonneg hs1.1.le]
      nlinarith [hs1.1, hs1.2, norm_nonneg ((x (n + k)).1, y)])) q hq hpq
    rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg hs1.1.le, ← mul_div_assoc,
      le_div_iff₀ hr0] at h5
    refine ⟨y, hy0, ?_⟩
    rw [le_div_iff₀ hs1.1]
    linarith
  have hη' : Tendsto (fun n => C * η (n + k) / s) atTop (𝓝 0) := by
    simpa using ((hη.comp hk').const_mul C).div_const s
  have key := tendsto_norm_sub_of_zeros (κ := 1 / 2) (ρ := fun n => √(r (n + k)))
    (J := fun n p => J (n + k) (s • p)) (δ := fun n => C' * (1 / √(r (n + k)))) (L := L)
    one_half_pos (hr2.comp hk') hJ (fun n ζ x hζ => (hL n ζ x hζ).1)
    (fun n => by rw [hrr]; exact hwA n) (fun n => by rw [hrr]; exact ht n) (hδ'.comp hk') hδr hf
    (ζ := fun n => (x (n + k)).1) (z := fun n => (x (n + k)).2)
    (fun n => ⟨(hx2 n).1.le, (hx2 n).2.le.trans one_half_lt_one.le⟩)
    (fun ε hε => (hη'.eventually_le_const hε).mono fun n hn => by
      obtain ⟨y, hy, hyn⟩ := hzz n
      exact ⟨y, hy, hyn.trans hn⟩)
    (d := fun n => d (n + k)) fun n => ⟨(hd n).1, (hd n).2 _ fun y => (hL n _ y (by
      linarith [(hx2 n).1])).2⟩
  refine (tendsto_add_atTop_iff_nat k).1 (key.congr fun n => ?_)
  rw [Prod.mk.eta, (hw n (x (n + k)) (mem_ball_zero_iff.2 (by linarith [hx1 n]))).2]

/-- **Near simple sheets** two solutions whose zeros are near the same surfaces have nearly the same
length. -/
theorem tendsto_norm_sub_norm_of_tendstoAxisChart {o : Manifold.Orientation (𝓡 3) Y}
    {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsReebFrame o he α v) {N : ℕ}
    {κ : Y → EuclideanSpace ℝ (Fin N)}
    (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
      ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
    {E : ℝ} {r : ℕ → ℝ} {a : Fin 2 → ℕ → ℝ} {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y}
    {Z : ℕ → Set (ℝ × Y)} {Z' Ω : Set (ℝ × Y)} {c : Fin 2 → ℕ → (ℂ → ℝ × Y) → ℤ} {m : ℝ × Y → ℕ}
    (hr : Tendsto r atTop atTop) (hz : ∀ j n, IsThickPath he u v b E (r n) (z j n))
    (hc : ∀ j n, IsDiscCount (smallSet he u v (z j n)) (c j n) ∧
      ∃ τ, IsWindingForm he u v (z j n) τ ∧ IsCountingForm (smallSet he u v (z j n)) (c j n) τ)
    (hΩ : IsOpen Ω) (hm : ∀ p ∈ Ω, (p ∈ Z' → m p = 1) ∧ (p ∉ Z' → m p = 0))
    (hlim : ∀ j, TendstoCurve α (leftMul he v) Ω (fun n => smallSet he u v (z j n)) (c j) (a j) m)
    {Ψ : ℕ → ℂ × ℂ → ℝ × Y} {Ψ' : ℂ × ℂ → ℝ × Y} (hΨ : TendstoAxisChart he v Z Z' Ψ Ψ')
    (h0 : Ψ' 0 ∈ Ω)
    (h1 : ∀ j, ∀ η > 0, ∀ᶠ n in atTop, ∀ p ∈ Ω,
      alphaPath he u v (z j n) (p.1 + a j n) p.2 = 0 →
        ∃ q ∈ Z n, dist (p.1, κ p.2) (q.1, κ q.2) ≤ η / √(r n))
    {p : ℕ → ℝ × Y} (hp : Tendsto p atTop (𝓝 (Ψ' 0))) :
    Tendsto (fun n => ‖alphaPath he u v (z 0 n) ((p n).1 + a 0 n) (p n).2‖ -
      ‖alphaPath he u v (z 1 n) ((p n).1 + a 1 n) (p n).2‖) atTop (𝓝 0) := by
  obtain ⟨K, J, J', h', h, hlimΨ⟩ := hΨ
  obtain ⟨f, hf⟩ := VortexLine.exists_isProfile one_half_pos
  have key (j : Fin 2) := eventually_tendsto_norm_sub hdir hn hv hv1 hb hα hκ hr (hz j) (hc j) hΩ hm
    (hlim j) h' h hlimΨ h0 (h1 j) hf
  obtain ⟨s, key, hs, hs1⟩ := ((eventually_all.2 key).and (Ioo_mem_nhdsGT one_pos)).exists
  -- the points in small coordinates
  obtain ⟨h2, h3⟩ := tendsto_invFunOn_axisChart h' h hlimΨ (mem_ball_self two_pos)
  have hp' : Tendsto (fun n => (n, p n)) atTop (atTop ×ˢ 𝓝 (Ψ' 0)) := tendsto_id.prodMk hp
  let x (n : ℕ) : ℂ × ℂ := s⁻¹ • Function.invFunOn (Ψ n) (ball 0 2) (p n)
  have hx : Tendsto x atTop (𝓝 0) := by simpa using (h3.comp hp').const_smul s⁻¹
  have hxp : ∀ᶠ n in atTop, Ψ n (s • x n) = p n := (hp'.eventually h2).mono fun n hn => by
    simp only [x, smul_inv_smul₀ hs.ne']
    exact Function.invFunOn_eq hn
  obtain ⟨d, hd⟩ := Filter.Eventually.choice <| by
    filter_upwards [h, hx.eventually_mem (ball_mem_nhds 0 two_pos)] with n hn hx
    exact exists_isLeast ((hn.comp_smul_zero hs hs1.le).1.norm_le ((x n).1, 0) (by
      simpa using (norm_fst_le (x n)).trans_lt (mem_ball_zero_iff.1 hx))) (√(r n) * (x n).2)
  have h4 := (key 0 x d hx hd).sub (key 1 x d hx hd)
  rw [sub_zero] at h4
  refine h4.congr' (hxp.mono fun n hn => ?_)
  rw [hn]
  ring

end SeibergWitten.VortexPosition
