/-
The length of solutions near the multiple points of a rigid current.
-/
import Canon.Lemmas.EmbeddedContact.Flat.TamedFrame
import Canon.Lemmas.EmbeddedContact.Nearby.RigidWeight
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowChange
import Canon.Lemmas.SeibergWitten.VortexPosition.CurrentTube
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatLine
import Canon.Lemmas.SeibergWitten.VortexPosition.LongerTube
import Canon.Lemmas.SeibergWitten.VortexPosition.RigidTube
import Canon.Lemmas.SeibergWitten.VortexPosition.RootsNear
import Canon.Lemmas.SeibergWitten.VortexPosition.SheetLipschitz
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeDistance
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeLength
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebForm
import Canon.Lemmas.SeibergWitten.VortexSurface.ShortOrbits
import Canon.Lemmas.SeibergWitten.VortexPosition.LaterTube

/-!
# The length near multiple points

The zeros of two sequences of solutions of the Seiberg-Witten equations are near the same rigid
current. Near a closed orbit whose multiplicity is greater than one at an end of the current the
zeros of both are near the same sheets. So both have nearly the same length there.

## Main results

* `SeibergWitten.VortexPosition.exists_forall_hasRootsNear`: the zeros are near the sheets.
* `SeibergWitten.VortexPosition.tendsto_norm_sub_norm_of_one_lt`: **the length near orbits with
  multiplicities**.
-/

open Complex EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Filter Manifold MeasureTheory
open Metric MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

open VortexEnd (IsSheets)
open VortexSurface (IsFlatPath IsReebFrame leftMul orbitSpinor)

/-- Points near an orbit, in flat coordinates. -/
private theorem exists_flatBox_eq_of_tendsto {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {T : LinearTube e} (ν : ℝ)
    {N : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)}
    (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
      ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
    {p : ℕ → ℝ × Y} {y : Y} (hy : y ∈ T.orbit) (hp : Tendsto (fun n => (p n).2) atTop (𝓝 y)) :
    ∃ c : ℕ → ℂ, (∀ n, (c n).re = (p n).1) ∧ ∀ ε > 0, ∀ᶠ n in atTop, ∃ x : ℂ, ‖x‖ ≤ ε ∧
      T.flatBox ν (c n, x) = p n := by
  obtain ⟨⟨t, w⟩, rfl, rfl⟩ := hy
  obtain ⟨M, hM, h1⟩ := LinearTube.exists_flatBox_eq hκ he T ν T.radius_pos
  have h2 (n : ℕ) : ∃ c : ℂ, c.re = (p n).1 ∧ (dist (κ (T (t, 0))) (κ (p n).2) ≤ 1 / M →
      ∃ x : ℂ, ‖x‖ ≤ M * dist (κ (T (t, 0))) (κ (p n).2) ∧ T.flatBox ν (c, x) = p n) := by
    by_cases h : dist (κ (T (t, 0))) (κ (p n).2) ≤ 1 / M
    · have h3 : T.flatBox ν ((p n).1 + t * I, 0) = ((p n).1, T (t, 0)) := by
        simp [LinearTube.flatBox]
      have h4 := h1 ((p n).1 + t * I) 0 (p n) (by simp)
      simp only [h3, Prod.dist_eq, dist_self, dist_nonneg, sup_of_le_right, sub_zero] at h4
      obtain ⟨c, x, h5, -, h6⟩ := h4 h
      exact ⟨c, congrArg Prod.fst h5, fun _ => ⟨x, h6, h5⟩⟩
    · exact ⟨(p n).1, by simp, fun h' => (h h').elim⟩
  choose c hc h2 using h2
  refine ⟨c, hc, fun ε hε => ?_⟩
  have h3 : Tendsto (fun n => dist (κ (T (t, 0))) (κ (p n).2)) atTop (𝓝 0) := by
    have h4 := tendsto_const_nhds (x := κ (T (t, 0)))|>.dist
      ((hκ.1.continuous.tendsto _).comp hp)
    rwa [dist_self] at h4
  filter_upwards [h3.eventually_le_const (one_div_pos.2 hM),
    h3.eventually_le_const (div_pos hε hM)] with n h4 h5
  obtain ⟨x, h6, h7⟩ := h2 n h4
  exact ⟨x, h6.trans ((le_div_iff₀' hM).1 h5), h7⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ : ℝ} {ι : Type}
  {T : ι → LinearTube (P.frame 0)} {d : OrientationData α J}
  (hα : Manifold3.IsContactForm o α) (hn : Manifold3.IsNondegenerateReeb α)
  (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁) (hJ : IsRegularStructure α J)
  (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T) (k : Fin R.card)

include hα hP hL in
/-- In a tube the current consists of sheets of the surface and of the orbit. -/
theorem eq_zero_or_mem_image_of_currentWeight_ne_zero {i : ι} {ν : ℝ} {b x : ℂ}
    (hx : ‖x‖ < (T i).radius)
    (h0 : currentWeight (R.current k).toCurrent ((T i).flatBox ν (b, x)) ≠ 0) :
    x = 0 ∨ (T i).flatBox ν (b, x) ∈ (R.current k).graphCurve.image := by
  have hF : IsReebFrame o (P.isLocalFrameOn 0) α' v := hP.isReebFrame
  rw [RigidCurrent.toCurrent, currentWeight_add, currentWeight_cylinderCurrent] at h0
  by_cases h1 : currentWeight (.single (R.current k).graphCurve.image 1)
      ((T i).flatBox ν (b, x)) = 0
  · left
    rw [h1, zero_add] at h0
    obtain ⟨D, hD, hxD⟩ := cylinderWeight_ne_zero_iff.1 h0
    have h2 := ((R.current k).rest_le hF.isContactForm (isTamedStructure_leftMul hF) D).1
    obtain ⟨l, rfl⟩ := hP.exists_orbit_eq_of_mem hα (R.upper k).1.2.1.1 ((R.upper k).2.trans hL)
      (Finsupp.mem_support_iff.2 fun h3 => Finsupp.mem_support_iff.1 hD (by omega) : D ∈ _)
    have h3 : ‖exp (ν * b.im * I) * x‖ < (T i).radius := by
      rwa [LinearTube.norm_exp_mul_snd ν (b, x)]
    obtain ⟨p, hp, h4⟩ := hxD
    have h5 : ‖p.2‖ < (T l).radius := by
      rw [(hp : p.2 = 0), norm_zero]
      exact (T l).radius_pos
    obtain rfl : i = l := by
      by_contra hil
      exact disjoint_left.1 (hP.isFlatBelow.disjoint hil) ⟨_, h3, rfl⟩ ⟨p, h5, h4⟩
    have h6 := (((T i).eq_iff _ _ h5 h3).1 h4).1
    rw [(hp : p.2 = 0)] at h6
    simpa using h6.symm
  · obtain ⟨S, hS, hxS⟩ := currentWeight_ne_zero_iff.1 h1
    exact .inr (Finset.mem_singleton.1 (Finsupp.support_single_subset hS) ▸ hxS)

variable {N : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))

include hα hP hL hκ in
/-- **Points of a tube near the current** are near the orbit or the sheets of the surface. -/
theorem exists_norm_sub_le_of_dist_le {i : ι} {ν τ φ S S' d : ℝ} {l : ℕ} {f : Fin l → ℂ → ℂ}
    (hτ : 0 < τ) (hf : IsSheets τ φ S f) (σ : ℤˣ)
    (hZ : ∀ b x : ℂ, S < b.re → ‖x‖ < (T i).radius / 2 →
      (T i).flatBox ν ((σ : ℤ) * b, x) ∈ (R.current k).graphCurve.image → ∃ j, x = f j b)
    (hS : S < S') (hd : d < (T i).radius / 2) : ∃ M ε, 0 < M ∧ 0 < ε ∧ ∀ (b x : ℂ) (q : ℝ × Y),
      S' ≤ b.re → ‖x‖ ≤ d → currentWeight (R.current k).toCurrent q ≠ 0 →
        let p := (T i).flatBox ν ((σ : ℤ) * b, x)
        let δ := dist (p.1, κ p.2) (q.1, κ q.2)
        δ ≤ ε → ‖x‖ ≤ M * δ ∨ ∃ j, ‖x - f j b‖ ≤ M * δ := by
  have hσ : ((σ : ℤ) : ℂ) * (σ : ℤ) = 1 ∧ ‖((σ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hd' : d < (T i).radius := by linarith [(T i).radius_pos]
  obtain ⟨M₀, hM₀, h1⟩ := LinearTube.exists_flatBox_eq hκ (P.isLocalFrameOn 0) (T i) ν hd'
  obtain ⟨M₁, h2⟩ := (exists_norm_sub_le_of_isSheets hτ hf).1 ((S + S') / 2) (by linarith)
  have h3 : 0 < min 1 (min ((S' - S) / 2) (((T i).radius / 2 - d) / 2)) :=
    lt_min one_pos (lt_min (by linarith) (by linarith))
  refine ⟨M₀ * (1 + |M₁|), min 1 (min ((S' - S) / 2) (((T i).radius / 2 - d) / 2)) / M₀,
    by positivity, by positivity, fun b x q hb hx hq hδ => ?_⟩
  set δ := dist (((T i).flatBox ν ((σ : ℤ) * b, x)).1, κ ((T i).flatBox ν ((σ : ℤ) * b, x)).2)
    (q.1, κ q.2)
  rw [le_div_iff₀' hM₀, le_min_iff, le_min_iff] at hδ
  obtain ⟨h4, h5, h6⟩ := hδ
  obtain ⟨b', x', hqx, hb', hx'⟩ := h1 _ x q hx ((le_div_iff₀' hM₀).2 h4)
  change _ ≤ M₀ * δ at hb' hx'
  obtain ⟨c, rfl⟩ : ∃ c, b' = (σ : ℤ) * c := ⟨(σ : ℤ) * b', by rw [← mul_assoc, hσ.1, one_mul]⟩
  rw [← mul_sub, norm_mul, hσ.2, one_mul] at hb'
  have h7 := (abs_re_le_norm (c - b)).trans (hb'.trans h5)
  rw [sub_re, abs_le] at h7
  have h8 := norm_add_le (x' - x) x
  rw [sub_add_cancel] at h8
  have h9 : 0 ≤ M₀ * δ := (norm_nonneg _).trans hx'
  have h10 : M₀ * (1 + |M₁|) * δ = M₀ * δ + |M₁| * (M₀ * δ) := by ring
  have h11 := mul_nonneg (abs_nonneg M₁) h9
  refine (eq_zero_or_mem_image_of_currentWeight_ne_zero hα hP hL R k
    (by linarith [(T i).radius_pos]) (hqx ▸ hq)).imp (fun h0 => ?_) fun h0 => ?_
  · rw [h0, zero_sub, norm_neg] at hx'
    linarith
  · obtain ⟨j, rfl⟩ := hZ c x' (by linarith) (by linarith) h0
    refine ⟨j, ?_⟩
    have h12 := norm_sub_le_norm_sub_add_norm_sub x (f j c) (f j b)
    rw [norm_sub_rev x (f j c)] at h12
    have h13 := h2 j c b (by linarith) (by linarith)
    have h14 : M₁ * ‖c - b‖ ≤ |M₁| * (M₀ * δ) :=
      mul_le_mul (le_abs_self _) hb' (norm_nonneg _) (abs_nonneg _)
    linarith

variable [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] {E : ℝ} {r : ℕ → ℝ}
  {a : Fin 2 → ℕ → ℝ} {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y}

include hP in
/-- Two solutions with the same zeros in a tube, near the orbit. -/
private theorem tendsto_of_flatBox (hr : Tendsto r atTop atTop)
    (hz : ∀ j n, IsThickPath (P.isLocalFrameOn 0) (P.datum 0).field v 0 E (r n) (z j n)) {i : ι}
    {ν : ℝ} (hν : ∀ t, (T i).rotation t = ν ∧ (T i).shear t = 0) {ρ : ℝ}
    (hρ : ρ ∈ Ioo 0 (T i).radius) {m : ℕ} {c : ℕ → ℂ} {y : ℕ → ℂ → Fin m → ℂ}
    (hy : ∀ η > 0, ∀ᶠ n in atTop, ∀ ζ ∈ ball (0 : ℂ) ρ, (∀ i, ‖y n ζ i - y n 0 i‖ ≤ η * ‖ζ‖) ∧
      ∀ j, HasRootsNear (fun x => lineCoordinate (P.isLocalFrameOn 0) (P.datum 0).field v (z j n)
        ((T i).flatBox ν) (fun _ => orbitSpinor 1) (c n + ζ + a j n, x)) ρ (η / √(r n)) (y n ζ))
    {p : ℕ → ℝ × Y} (hp : ∀ᶠ n in atTop, ∃ x, ‖x‖ ≤ ρ / 4 ∧ (T i).flatBox ν (c n, x) = p n) :
    Tendsto (fun n =>
      ‖alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z 0 n) ((p n).1 + a 0 n) (p n).2‖ -
      ‖alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z 1 n) ((p n).1 + a 1 n) (p n).2‖)
      atTop (𝓝 0) := by
  have hF : IsReebFrame o (P.isLocalFrameOn 0) α' v := hP.isReebFrame
  have hdir := contMDiff_direction (P.isLocalFrameOn 0) (P.datum 0).field
    (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero
  have hn1 (q : Y) := dotProduct_direction_self (P.isLocalFrameOn 0) (P.datum 0).field
    ((P.datum 0).field_ne_zero q)
  have h1 (n : ℕ) : ∃ x : ℂ, ‖x‖ ≤ ρ / 4 ∧ ((∃ x, ‖x‖ ≤ ρ / 4 ∧ (T i).flatBox ν (c n, x) = p n) →
      (T i).flatBox ν (c n, x) = p n) := by
    by_cases h : ∃ x, ‖x‖ ≤ ρ / 4 ∧ (T i).flatBox ν (c n, x) = p n
    · obtain ⟨x, hx, h⟩ := h
      exact ⟨x, hx, fun _ => h⟩
    · exact ⟨0, by rw [norm_zero]; linarith [hρ.1], fun h' => (h h').elim⟩
  choose x hx hxp using h1
  have h2 := tendsto_norm_sub_norm_of_flatBox hdir hn1 hF.contMDiff hF.dotProduct_self
    contMDiff_const (hP.isAdapted i) hν hr (z := fun j n t => z j n (t + a j n))
    (fun j n => (hz j n).comp_add_const (a j n)) hρ (c := c) (y := y) (fun η hη => ?_) hx
  · refine h2.congr' ?_
    filter_upwards [hp] with n hn
    rw [← hxp n hn]
    rfl
  · filter_upwards [hy η hη] with n hn ζ hζ
    refine ⟨(hn ζ hζ).1, fun j => ?_⟩
    convert (hn ζ hζ).2 j using 2 with x
    exact lineCoordinate_flatBox_comp_add _ _ _ _ _

variable [Fintype ι] (h : ∀ j, HasThickLimit (P.isLocalFrameOn 0) (P.datum 0).field v 0 α' E r (a j)
    (z j) (R.upper k).1.1 (R.lower k).1.1 (R.current k).toCurrent)
  (h1 : ∀ j, ∀ η > 0, ∀ᶠ n in atTop, ∀ p : ℝ × Y,
    alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z j n) (p.1 + a j n) p.2 = 0 →
      ∃ q, currentWeight (R.current k).toCurrent q ≠ 0 ∧
        dist (p.1, κ p.2) (q.1, κ q.2) ≤ η / √(r n))

include hα hn hP hL hJ h hκ h1

omit hn hJ [Fintype ι] in
/-- The zeros of the solutions in a tube with many sheets. -/
theorem exists_forall_hasRootsNear {i : ι} {ν S : ℝ} {q q' : ℕ} {as : Fin q → ℂ → ℂ}
    {as' : Fin q' → ℂ → ℂ} (hν : ∀ t, (T i).rotation t = ν ∧ (T i).shear t = 0)
    (hs : IsStableTube (T i).period (ν * (T i).period) S ((R.current k).rest (T i).orbit) as as')
    (hZ : ∀ b x : ℂ, S < b.re → ‖x‖ < (T i).radius / 2 →
      ((T i).flatBox ν (b, x) ∈ (R.current k).graphCurve.image ↔ ∃ j, x = as j b) ∧
      ((T i).flatBox ν (-b, x) ∈ (R.current k).graphCurve.image ↔ ∃ j, x = as' j b)) (j : Fin 2) :
    ∃ S' ρ : ℝ, S < S' ∧ 0 < ρ ∧ ρ < (T i).radius ∧ ∀ η > 0, ∀ᶠ n in atTop,
      let w (b x : ℂ) := lineCoordinate (P.isLocalFrameOn 0) (P.datum 0).field v (z j n)
        ((T i).flatBox ν) (fun _ => orbitSpinor 1) (b + a j n, x)
      (∀ b : ℂ, S' < b.re →
        HasRootsNear (w b) ρ (η / √(r n))
          (Fin.append (0 : Fin ((R.current k).rest (T i).orbit) → ℂ) (as · b)) ∧
        HasRootsNear (w (-b)) ρ (η / √(r n))
          (Fin.append (0 : Fin ((R.current k).rest (T i).orbit) → ℂ) (as' · b))) ∧
      ((R.current k).rest (T i).orbit ≠ 0 → ∀ b : ℂ, |b.re| < S + 1 →
        HasRootsNear (w b) ρ (η / √(r n)) (0 : Fin ((R.current k).rest (T i).orbit) → ℂ)) := by
  have hF : IsReebFrame o (P.isLocalFrameOn 0) α' v := hP.isReebFrame
  have hn1 (q : Y) := dotProduct_direction_self (P.isLocalFrameOn 0) (P.datum 0).field
    ((P.datum 0).field_ne_zero q)
  have hT := hP.isAdapted i
  have hr := (h 0).tendsto_atTop
  obtain ⟨S', d, d₀, C, hS', hd₀, hd, hdr, h2⟩ :=
    exists_tube_hasRootsNear hα hP hL R k (h j) hν hs hZ
  obtain ⟨M, ε, hM, hε, h3⟩ := exists_norm_sub_le_of_dist_le hα hP hL R k hκ hs.pos hs.isSheets 1
    (fun b x hb hx h0 => (hZ b x hb hx).1.1 (by simpa using h0)) hS' hdr
  obtain ⟨M', ε', hM', hε', h3'⟩ := exists_norm_sub_le_of_dist_le hα hP hL R k hκ hs.pos
    hs.isSheets_neg (-1) (fun b x hb hx h0 => (hZ b x hb hx).2.1 (by simpa using h0)) hS' hdr
  refine ⟨S', d₀, hS', hd₀, by linarith, fun η hη => ?_⟩
  have h4 (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, c / √(r n) ≤ ε :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hr)).eventually_le_const hε
  have hθ : 0 < η / (2 * (|C| + 1) * (M + M')) := by positivity
  set θ := η / (2 * (|C| + 1) * (M + M')) with hθ'
  filter_upwards [h2, h1 j θ hθ, h4 θ hε, h4 θ hε', h4 ((M + M') * θ) hd₀, h4 (2 / η) one_pos,
    hr.eventually_gt_atTop 0] with n h5 h6 h7 h8 h9 h10 h11
  have hrn : 0 < √(r n) := Real.sqrt_pos.2 h11
  rw [mul_div_assoc] at h9
  have h12 : C * ((M + M') * (θ / √(r n))) ≤ η / 2 / √(r n) := by
    have h17 : C * ((M + M') * (θ / √(r n))) = C / (|C| + 1) * (η / 2 / √(r n)) := by
      rw [hθ']
      field_simp
    rw [h17]
    exact mul_le_of_le_one_left (by positivity)
      ((div_le_one (by positivity)).2 (by linarith [le_abs_self C]))
  have h13 : 1 / r n ≤ η / 2 / √(r n) := by
    rw [div_le_div_iff₀ h11 hrn, one_mul]
    rw [div_le_one hrn, div_le_iff₀ hη] at h10
    nlinarith [Real.mul_self_sqrt h11.le]
  have h14 : η / √(r n) = η / 2 / √(r n) + η / 2 / √(r n) := by ring
  have h15 : 0 ≤ η / 2 / √(r n) := by positivity
  -- the zeros are near the sheets
  have h16 {b x : ℂ} (hx : ‖x‖ < d) (h0 : lineCoordinate (P.isLocalFrameOn 0) (P.datum 0).field v
      (z j n) ((T i).flatBox ν) (fun _ => orbitSpinor 1) (b + a j n, x) = 0) :=
    h6 ((T i).flatBox ν (b, x)) (by
      rwa [← norm_eq_zero, norm_lineCoordinate_flatBox hn1 hF.dotProduct_self hT (z j n)
        (hx.trans (by linarith)), norm_eq_zero, flatBox_add_ofReal] at h0)
  have h17 {m s t : ℝ} (hm : 0 ≤ m) (hmM : m ≤ M + M') (ht : t ≤ θ / √(r n)) (hs : s ≤ m * t) :
      s ≤ (M + M') * (θ / √(r n)) :=
    hs.trans ((mul_le_mul_of_nonneg_left ht hm).trans (mul_le_mul_of_nonneg_right hmM
      (by positivity)))
  obtain ⟨h20, h21⟩ := h5 ((M + M') * (θ / √(r n))) (by positivity) fun b x hb _ hx => by
    constructor
    · intro h0
      obtain ⟨q, hq, hpq⟩ := h16 hx h0
      have h18 := h3 b x q hb.le hx.le hq
      simp only [Units.val_one, Int.cast_one, one_mul] at h18
      exact (h18 (hpq.trans h7)).imp (fun h => (h17 hM.le (by linarith) hpq h).trans h9)
        (.imp fun _ => h17 hM.le (by linarith) hpq)
    · intro h0
      obtain ⟨q, hq, hpq⟩ := h16 hx h0
      have h18 := h3' b x q hb.le hx.le hq
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h18
      exact (h18 (hpq.trans h8)).imp (fun h => (h17 hM'.le (by linarith) hpq h).trans h9)
        (.imp fun _ => h17 hM'.le (by linarith) hpq)
  exact ⟨fun b hb => ⟨(h20 b hb).1.mono hd.le (by linarith), (h20 b hb).2.mono hd.le
    (by linarith)⟩, fun h0 b hb => (h21 h0 b (by linarith)).mono le_rfl (by linarith)⟩

/-- **The lengths near an orbit** with a multiplicity. -/
theorem tendsto_norm_sub_norm_of_one_lt
    (hz : ∀ j n, IsThickPath (P.isLocalFrameOn 0) (P.datum 0).field v 0 E (r n) (z j n)) {i : ι}
    (hi : 1 < (R.upper k).1.1 (T i).orbit ∨ 1 < (R.lower k).1.1 (T i).orbit) {p : ℕ → ℝ × Y}
    {y : Y} (hy : y ∈ (T i).orbit) (hp : Tendsto (fun n => (p n).2) atTop (𝓝 y))
    (ht : ((R.current k).rest (T i).orbit ≠ 0 ∧ ∃ M, ∀ n, |(p n).1| ≤ M) ∨
      Tendsto (fun n => (p n).1) atTop atTop ∨ Tendsto (fun n => (p n).1) atTop atBot) :
    Tendsto (fun n =>
      ‖alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z 0 n) ((p n).1 + a 0 n) (p n).2‖ -
      ‖alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z 1 n) ((p n).1 + a 1 n) (p n).2‖)
      atTop (𝓝 0) := by
  have hr := (h 0).tendsto_atTop
  obtain ⟨ν, S, q, q', as, as', hν, hs, -, -, hZ⟩ := exists_isStableTube hα hn hP hL hJ R k hi
  obtain ⟨c, hc, hcp⟩ := exists_flatBox_eq_of_tendsto (P.isLocalFrameOn 0) ν hκ hy hp
  let w (j : Fin 2) (n : ℕ) (b x : ℂ) : ℂ := lineCoordinate (P.isLocalFrameOn 0) (P.datum 0).field v
    (z j n) ((T i).flatBox ν) (fun _ => orbitSpinor 1) (b + a j n, x)
  -- the zeros of both solutions
  have h2 (S₁ : ℝ) (hS₁ : S ≤ S₁) : ∃ S' ρ : ℝ, ρ ≤ 1 ∧ ρ ∈ Ioo 0 (T i).radius ∧ ∀ j, ∀ η > 0,
      ∀ᶠ n in atTop, (∀ b : ℂ, S' < b.re →
        HasRootsNear (w j n b) ρ (η / √(r n))
          (Fin.append (0 : Fin ((R.current k).rest (T i).orbit) → ℂ) (as · b)) ∧
        HasRootsNear (w j n (-b)) ρ (η / √(r n))
          (Fin.append (0 : Fin ((R.current k).rest (T i).orbit) → ℂ) (as' · b))) ∧
      ((R.current k).rest (T i).orbit ≠ 0 → ∀ b : ℂ, |b.re| < S₁ + 1 →
        HasRootsNear (w j n b) ρ (η / √(r n))
          (0 : Fin ((R.current k).rest (T i).orbit) → ℂ)) := by
    choose S' ρ h3 h4 h5 h6 using exists_forall_hasRootsNear hα hP hL R k hκ h h1 hν (hs.mono hS₁)
      fun b x hb => hZ b x (hS₁.trans_lt hb)
    refine ⟨max (S' 0) (S' 1), min 1 (min (ρ 0) (ρ 1)), min_le_left _ _,
      ⟨lt_min one_pos (lt_min (h4 0) (h4 1)), (min_le_right _ _).trans_lt
        ((min_le_left _ _).trans_lt (h5 0))⟩, fun j η hη => ?_⟩
    have h7 : S' j ≤ max (S' 0) (S' 1) ∧ min 1 (min (ρ 0) (ρ 1)) ≤ ρ j := by
      fin_cases j <;> simp
    filter_upwards [h6 j η hη] with n h8
    exact ⟨fun b hb => ⟨(h8.1 b (h7.1.trans_lt hb)).1.mono h7.2 le_rfl,
      (h8.1 b (h7.1.trans_lt hb)).2.mono h7.2 le_rfl⟩,
        fun h0 b hb => (h8.2 h0 b hb).mono h7.2 le_rfl⟩
  -- far out
  have h3 {l : ℕ} {f : Fin l → ℂ → ℂ} {S' ρ : ℝ} (hρ : ρ ∈ Ioo 0 (T i).radius) (σ : ℤˣ)
      (hf : ∀ η > 0, ∃ S', ∀ i b b', S' ≤ b.re → S' ≤ b'.re → ‖f i b - f i b'‖ ≤ η * ‖b - b'‖)
      (hw : ∀ j, ∀ η > 0, ∀ᶠ n in atTop, ∀ b : ℂ, S' < b.re →
        HasRootsNear (w j n ((σ : ℤ) * b)) ρ (η / √(r n))
          (Fin.append (0 : Fin ((R.current k).rest (T i).orbit) → ℂ) (f · b)))
      (ht : Tendsto (fun n => ((σ : ℤ) : ℝ) * (p n).1) atTop atTop) : Tendsto (fun n =>
      ‖alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z 0 n) ((p n).1 + a 0 n) (p n).2‖ -
      ‖alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z 1 n) ((p n).1 + a 1 n) (p n).2‖)
      atTop (𝓝 0) := by
    have h4 : ((σ : ℤ) : ℂ) = ((σ : ℤ) : ℝ) ∧ ‖((σ : ℤ) : ℂ)‖ = 1 ∧
        ((σ : ℤ) : ℂ) * (σ : ℤ) = 1 ∧ |((σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    refine tendsto_of_flatBox hP hr hz hν hρ
      (y := fun n ζ => Fin.append (0 : Fin ((R.current k).rest (T i).orbit) → ℂ)
        (f · ((σ : ℤ) * (c n + ζ)))) (fun η hη => ?_) (hcp _ (by linarith [hρ.1]))
    obtain ⟨S₂, h5⟩ := hf η hη
    filter_upwards [eventually_all.2 fun j => hw j η hη,
      ht.eventually_ge_atTop (max S' S₂ + ρ)] with n h6 h7 ζ hζ
    have h8 {ζ : ℂ} (hζ : ζ ∈ ball 0 ρ) : max S' S₂ < ((σ : ℤ) * (c n + ζ)).re := by
      have h9 := (abs_re_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ)
      have h10 := neg_abs_le (((σ : ℤ) : ℝ) * ζ.re)
      rw [abs_mul, h4.2.2.2, one_mul] at h10
      rw [h4.1, re_ofReal_mul, add_re, hc, mul_add]
      linarith
    constructor
    · intro i
      induction i using Fin.addCases with
      | left i => simp; positivity
      | right i =>
        have h9 := h5 i _ _ ((le_max_right _ _).trans (h8 hζ).le)
          ((le_max_right _ _).trans (h8 (mem_ball_self hρ.1)).le)
        rw [← mul_sub, norm_mul, h4.2.1, one_mul, add_sub_add_left_eq_sub, sub_zero] at h9
        simpa only [Fin.append_right] using h9
    · intro j
      have h9 := h6 j _ ((le_max_left _ _).trans_lt (h8 hζ))
      rwa [← mul_assoc, h4.2.2.1, one_mul] at h9
  rcases ht with ⟨h0, M, hM⟩ | ht | ht
  · obtain ⟨S', ρ, hρ1, hρ, h4⟩ := h2 (max S M) (le_max_left _ _)
    refine tendsto_of_flatBox hP hr hz hν hρ (m := (R.current k).rest (T i).orbit)
      (y := fun _ _ => 0) (fun η hη => ?_) (hcp _ (by linarith [hρ.1]))
    filter_upwards [eventually_all.2 fun j => h4 j η hη] with n h5 ζ hζ
    refine ⟨fun i => by simp; positivity, fun j => (h5 j).2 h0 _ ?_⟩
    have h6 := (abs_re_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ)
    have h7 := abs_add_le (p n).1 ζ.re
    rw [add_re, hc]
    linarith [hM n, le_max_right S M]
  · obtain ⟨S', ρ, hρ1, hρ, h4⟩ := h2 S le_rfl
    exact h3 hρ 1 (fun η hη => ((exists_norm_sub_le_of_isSheets hs.pos hs.isSheets).2 η hη).imp
      fun _ h => h.2) (fun j η hη => (h4 j η hη).mono fun n h5 b hb => by simpa using (h5.1 b hb).1)
      (by simpa using ht)
  · obtain ⟨S', ρ, hρ1, hρ, h4⟩ := h2 S le_rfl
    exact h3 hρ (-1) (fun η hη => ((exists_norm_sub_le_of_isSheets hs.pos hs.isSheets_neg).2 η
      hη).imp fun _ h => h.2) (fun j η hη => (h4 j η hη).mono fun n h5 b hb => by
        simpa using (h5.1 b hb).2) (by simpa using ht)

end SeibergWitten.VortexPosition
