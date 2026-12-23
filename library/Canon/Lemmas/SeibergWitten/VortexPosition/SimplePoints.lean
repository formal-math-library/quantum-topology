/-
The length of solutions near the simple points of a rigid current.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.RigidWeight
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OrbitCylinders
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Semicontinuity
import Canon.Lemmas.SeibergWitten.VortexPosition.CurrentChart
import Canon.Lemmas.SeibergWitten.VortexPosition.EndChart
import Canon.Lemmas.SeibergWitten.VortexPosition.SimpleLength
import Canon.Lemmas.SeibergWitten.VortexPosition.ThickLimit

/-!
# The length near simple points

The zeros of two sequences of solutions of the Seiberg-Witten equations are near the same rigid
current. Then both have nearly the same length near the points where the current has multiplicity
one, and near the closed orbits of multiplicity one at its ends.

## Main results

* `SeibergWitten.VortexPosition.tendsto_norm_sub_norm_of_currentWeight_eq_one`: near simple points.
* `SeibergWitten.VortexPosition.tendsto_norm_sub_norm_of_orbit_eq_one`: near simple ends.
-/

open Complex EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Filter Manifold MeasureTheory
open Metric MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

/-- Convergence to a weighted curve holds on each smaller set. -/
theorem EmbeddedContact.TendstoCurve.mono {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {X : M → ℝ × FarFloer.Taubes.Space →L[ℝ] ℝ × FarFloer.Taubes.Space}
    {Ω Ω' : Set (ℝ × M)} {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} {a : ℕ → ℝ}
    {m : ℝ × M → ℕ} (h : TendstoCurve α X Ω Z c a m) (hΩ : Ω' ⊆ Ω) :
    TendstoCurve α X Ω' Z c a m where
  eventually_notMem K hK hKΩ := h.eventually_notMem K hK (hKΩ.trans hΩ)
  eventually_eq φ D hφ hD hDΩ := h.eventually_eq φ D hφ hD fun _ hp => hΩ (hDΩ hp)

namespace SeibergWitten.VortexPosition

open VortexSurface (IsFlatPath IsReebFrame leftMul)

/-- Neighbourhoods in the product of the line with a compact space, by distances. -/
theorem exists_forall_dist_lt_mem {Y F : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [PseudoMetricSpace F] [T2Space F] {κ : Y → F} (hκ : Continuous κ) (hi : Function.Injective κ)
    {x : ℝ × Y} {U : Set (ℝ × Y)} (hU : U ∈ 𝓝 x) :
    ∃ ε > 0, ∀ q : ℝ × Y, dist (x.1, κ x.2) (q.1, κ q.2) < ε → q ∈ U := by
  have h1 : Topology.IsEmbedding fun q : ℝ × Y => (q.1, κ q.2) :=
    Topology.IsEmbedding.id.prodMap (hκ.isClosedEmbedding hi).isEmbedding
  rw [h1.isInducing.nhds_eq_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 hV
  exact ⟨ε, hε, fun q hq => hVU (h2 (by rwa [Metric.mem_ball, dist_comm]))⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ : ℝ} {ι : Type}
  {T : ι → LinearTube (P.frame 0)} {d : OrientationData α J}
  (hP : IsFlatPath P o α α' v L₁ T) (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T)
  (k : Fin R.card) [MeasurableSpace Y] [BorelSpace Y] {E : ℝ} {r : ℕ → ℝ} {a : Fin 2 → ℕ → ℝ}
  {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y}
  (h : ∀ j, HasThickLimit (P.isLocalFrameOn 0) (P.datum 0).field v 0 α' E r (a j) (z j)
    (R.upper k).1.1 (R.lower k).1.1 (R.current k).toCurrent)
  (hz : ∀ j n, IsThickPath (P.isLocalFrameOn 0) (P.datum 0).field v 0 E (r n) (z j n)) {N : ℕ}
  {κ : Y → EuclideanSpace ℝ (Fin N)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
  (h1 : ∀ j, ∀ η > 0, ∀ᶠ n in atTop, ∀ p : ℝ × Y,
    alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z j n) (p.1 + a j n) p.2 = 0 →
      ∃ q, currentWeight (R.current k).toCurrent q ≠ 0 ∧
        dist (p.1, κ p.2) (q.1, κ q.2) ≤ η / √(r n))

include hP h hz hκ h1

/-- **The lengths near a simple point** of the current. -/
theorem tendsto_norm_sub_norm_of_currentWeight_eq_one {p : ℕ → ℝ × Y} {x : ℝ × Y}
    (hp : Tendsto p atTop (𝓝 x)) (hx : currentWeight (R.current k).toCurrent x = 1) :
    Tendsto (fun n =>
      ‖alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z 0 n) ((p n).1 + a 0 n) (p n).2‖ -
      ‖alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z 1 n) ((p n).1 + a 1 n) (p n).2‖)
      atTop (𝓝 0) := by
  have hF : IsReebFrame o (P.isLocalFrameOn 0) α' v := hP.isReebFrame
  have hdir := contMDiff_direction (P.isLocalFrameOn 0) (P.datum 0).field
    (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero
  have hn1 (q : Y) := dotProduct_direction_self (P.isLocalFrameOn 0) (P.datum 0).field
    ((P.datum 0).field_ne_zero q)
  have hr := (h 0).tendsto_atTop
  have hκι : Continuous fun q : ℝ × Y => (q.1, κ q.2) :=
    continuous_fst.prodMk (hκ.1.continuous.comp continuous_snd)
  obtain ⟨K, Ψ, J', rfl, hΨ⟩ := exists_isAxisChart_simplePart hP R k hx
  choose c hc hb using fun j => (h j).exists_isBrokenLimit
  obtain ⟨ε, hε, hεU⟩ := exists_forall_dist_lt_mem hκ.1.continuous hκ.2.1
    (((hb 0).isTamedCurrent 0).eventually_currentWeight_le hF.isContactForm (Ψ 0))
  let Ω : Set (ℝ × Y) := {q | dist ((Ψ 0).1, κ (Ψ 0).2) (q.1, κ q.2) < ε / 2}
  have hΩ (q : ℝ × Y) (hq : dist ((Ψ 0).1, κ (Ψ 0).2) (q.1, κ q.2) < ε) :
      currentWeight (R.current k).toCurrent q ≤ 1 := le_of_le_of_eq (hεU q hq) hx
  refine tendsto_norm_sub_norm_of_tendstoAxisChart hdir hn1 hF.contMDiff hF.dotProduct_self
    contMDiff_const hF hκ hr hz hc (Ω := Ω)
    (isOpen_lt (continuous_const.dist hκι) continuous_const)
    (m := currentWeight (R.current k).toCurrent) (Z' := simplePart (R.current k).toCurrent)
    (Z := fun _ => simplePart (R.current k).toCurrent)
    (fun q hq => ⟨id, fun hq' => ?_⟩) (fun j => ((hb j).tendstoCurve 0).mono (subset_univ _))
    ⟨K, fun _ => J', J', hΨ, .of_forall fun _ => hΨ, fun _ _ => tendsto_const_nhds⟩ ?_ ?_ hp
  · have h2 := hΩ q (lt_trans hq (half_lt_self hε))
    have h3 : currentWeight (R.current k).toCurrent q ≠ 1 := hq'
    omega
  · simp [Ω, hε]
  · intro j η hη
    have h2 : ∀ᶠ n in atTop, η / √(r n) < ε / 2 :=
      (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hr)).eventually_lt_const
        (half_pos hε)
    filter_upwards [h1 j η hη, h2] with n h2 h3 q hq hq0
    obtain ⟨q', hq', h4⟩ := h2 q hq0
    refine ⟨q', ?_, h4⟩
    have h5 := hΩ q' ((dist_triangle _ (q.1, κ q.2) _).trans_lt (by
      have : dist ((Ψ 0).1, κ (Ψ 0).2) (q.1, κ q.2) < ε / 2 := hq
      linarith))
    show currentWeight (R.current k).toCurrent q' = 1
    omega

/-- **The lengths near a simple end** of the current. -/
theorem tendsto_norm_sub_norm_of_orbit_eq_one (hα : Manifold3.IsContactForm o α) (hL : L < L₁)
    {σ : ℤˣ} {i : ι}
    (hi : (if σ = 1 then (R.upper k).1.1 else (R.lower k).1.1) (T i).orbit = 1) {p : ℕ → ℝ × Y}
    {y : Y} (hy : y ∈ (T i).orbit) (hp : Tendsto (fun n => (p n).2) atTop (𝓝 y))
    (ht : Tendsto (fun n => ((σ : ℤ) : ℝ) * (p n).1) atTop atTop) :
    Tendsto (fun n =>
      ‖alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z 0 n) ((p n).1 + a 0 n) (p n).2‖ -
      ‖alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z 1 n) ((p n).1 + a 1 n) (p n).2‖)
      atTop (𝓝 0) := by
  have hF : IsReebFrame o (P.isLocalFrameOn 0) α' v := hP.isReebFrame
  have hα' := hF.isContactForm
  have hdir := contMDiff_direction (P.isLocalFrameOn 0) (P.datum 0).field
    (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero
  have hn1 (q : Y) := dotProduct_direction_self (P.isLocalFrameOn 0) (P.datum 0).field
    ((P.datum 0).field_ne_zero q)
  have hr := (h 0).tendsto_atTop
  have hκι : Continuous fun q : ℝ × Y => (q.1, κ q.2) :=
    continuous_fst.prodMk (hκ.1.continuous.comp continuous_snd)
  choose c hc hb using fun j => (h j).exists_isBrokenLimit
  obtain ⟨hu, hl⟩ := ((hb 0).isTamedCurrent 0).isOrbitSet
  set q₀ : Set Y →₀ ℕ := if σ = 1 then (R.upper k).1.1 else (R.lower k).1.1 with hq₀
  have hq : Manifold3.IsOrbitSet α' q₀ := by
    rw [hq₀]
    split_ifs
    exacts [hu, hl]
  have hC : (T i).orbit ∈ Manifold3.reebOrbits α' :=
    hq _ (Finsupp.mem_support_iff.2 (by rw [hi]; simp))
  have hlim (j : Fin 2) : TendstoCurve α' (leftMul (P.isLocalFrameOn 0) v) univ
      (fun n => smallSet (P.isLocalFrameOn 0) (P.datum 0).field v (z j n)) (c j)
      (fun n => (p n).1 + a j n) (cylinderWeight q₀) := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · refine (hb j).tendstoCurve_between id _ 1 strictMono_id (fun i _ => ?_) (by simp)
      simpa using ht
    · refine (hb j).tendstoCurve_between id _ 0 strictMono_id (by simp) (fun i _ => ?_)
      simpa using ht
  obtain ⟨ε, hε, hεU⟩ := exists_forall_dist_lt_mem (x := ((0 : ℝ), y)) hκ.1.continuous hκ.2.1
    (continuous_snd.continuousAt.eventually (eventually_mem_of_mem_reebOrbits hα'
      (S := ↑(q₀.support ∪ (R.current k).rest.support)) (Finset.finite_toSet _) (fun D hD => by
        rcases Finset.mem_union.1 hD with hD | hD
        exacts [hq D hD, (R.current k).isOrbitSet_rest hα' D hD]) hC hy))
  obtain ⟨Ψ, Ψ', hΨ0, hΨ⟩ := exists_tendstoAxisChart_simplePart hα hP hL R k hi ht
    (p := ((0 : ℝ), y)) hy
  let Ω : Set (ℝ × Y) := {q | dist ((0 : ℝ), κ y) (q.1, κ q.2) < ε / 2}
  have key := tendsto_norm_sub_norm_of_tendstoAxisChart hdir hn1 hF.contMDiff hF.dotProduct_self
    contMDiff_const hF hκ hr hz hc (Ω := Ω)
    (isOpen_lt (continuous_const.dist hκι) continuous_const) (fun q hq' => ?_)
    (fun j => (hlim j).mono (subset_univ _)) hΨ (by simp [hΨ0, Ω, hε]) ?_
    (p := fun n => ((0 : ℝ), (p n).2)) (hΨ0 ▸ tendsto_const_nhds.prodMk_nhds hp)
  · simpa using key
  · have h2 := hεU q (lt_trans hq' (half_lt_self hε))
    constructor
    · intro h3
      rw [cylinderWeight_eq hα' hq hC h3.2, hi]
    · intro h3
      by_contra h4
      obtain ⟨D, hD, h5⟩ := cylinderWeight_ne_zero_iff.1 h4
      exact h3 ⟨mem_univ _, h2 D (Finset.mem_union_left _ hD) h5 ▸ h5⟩
  · intro j η hη
    have h2 : ∀ᶠ n in atTop, η / √(r n) < ε / 2 :=
      (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hr)).eventually_lt_const
        (half_pos hε)
    filter_upwards [h1 j η hη, h2] with n h2 h3 q hq hq0
    obtain ⟨q', hq', h4⟩ := h2 (raise (p n).1 q) (by rwa [raise, add_assoc])
    have h5 : dist (q.1, κ q.2) ((raise (-(p n).1) q').1, κ (raise (-(p n).1) q').2) =
        dist ((raise (p n).1 q).1, κ (raise (p n).1 q).2) (q'.1, κ q'.2) := by
      simp only [raise, Prod.dist_eq, Real.dist_eq]
      congr 2
      ring
    refine ⟨raise (-(p n).1) q', ?_, h5.trans_le h4⟩
    have h6 := hεU (raise (-(p n).1) q') ((dist_triangle _ (q.1, κ q.2) _).trans_lt (by
      have : dist ((0 : ℝ), κ y) (q.1, κ q.2) < ε / 2 := hq
      linarith))
    show currentWeight (R.current k).toCurrent (raise (p n).1 (raise (-(p n).1) q')) = 1
    rw [raise_raise_neg]
    by_contra h7
    obtain ⟨D, hD, h8, h9⟩ := (R.current k).exists_mem_of_one_lt hα' (x := q') (by omega)
    have h10 := h6 D (Finset.mem_union_right _ hD) h8
    have h11 := (R.current k).rest_le hα' (isTamedStructure_leftMul hF) D
    rw [h10] at h9 h11
    rw [hq₀] at hi
    split_ifs at hi <;> omega

end SeibergWitten.VortexPosition
