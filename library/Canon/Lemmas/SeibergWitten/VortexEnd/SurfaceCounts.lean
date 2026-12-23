/-
The number of zeros of solutions of the Seiberg-Witten equations across a rigid surface.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.DiscCount
import Canon.Lemmas.SeibergWitten.VortexEnd.LineChart
import Canon.Lemmas.SeibergWitten.VortexEnd.LineDegree
import Canon.Lemmas.SeibergWitten.VortexEnd.OrbitWinding
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatInverse

/-!
# The number of zeros across a rigid surface

The zeros of solutions tend to a rigid surface. Each point of the surface is joined to a zero of the
field or to the only sheet at an end of a tube. So the zeros count one across the surface.

## Main result

* `SeibergWitten.VortexEnd.StillSet.IsRigidSurface.countsOneOver`
-/

open Complex EmbeddedContact.Ends Filter Manifold Metric FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexPosition
open SeibergWitten.VortexSurface
open SeibergWitten.MovingPath (CountsOneOver HaveBoundsOver IsSteadySurface IsUnitSection discCount)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} [Finite J] [Finite ι] {N : StillSet he u J}
  {χ : J → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e}
  {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]} {q : ℕ} {b : Fin q → ℝ → ℝ}
  {η : Fin q → Y → Fin 3 → ℝ} (hR : N.IsRigidSurface χ v T k m m' ν V Z σ b η)
  (h : N.HasSurface v μ T k m m' ν V Z a a' σ) {O C : Set Y} (hC : IsCompact C) (hCO : C ⊆ O)
  (hNO : ∀ j, (N.chart j).toFun '' (N.chart j).region ⊆ O) (hTO : ∀ i, (T i).image (T i).radius ⊆ O)
  (hVC : ∀ p ∈ N.surface V Z, p.2 ∈ C)
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
  {W : ℕ → ℝ → Y → Fin 3 → ℝ}
  (hW : ∀ n t i (p : ℝ × ℂ), ‖p.2‖ < (T i).radius → W n t (T i p) = r n • ![1, 0, 0]) {M : ℕ}
  {κ : Y → EuclideanSpace ℝ (Fin M)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin M)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin M)) κ y))
  {σ' : ℝ → Y → ℍ[ℝ]} (hσ : ∀ η > 0, ∃ δ > 0, ∀ t y, ‖σ' t y‖ < δ →
    ∃ q : ℝ × Y, dist (t, κ y) (q.1, κ q.2) ≤ η ∧ (q ∈ N.surface V Z ∨
      q.2 ∈ N.domain ∧ N.field q.2 = 0 ∨ ∃ i s, k i ≠ 0 ∧ T i (s, 0) = q.2))
  {d' : ℤˣ → Y → Fin 3 → ℝ} {L : ℤˣ → Set Y}
  (hS : IsSteadySurface he (N.unitField v) (N.surface V Z) (O ∩ N.offZeros T) d' L) {E : ℝ}
  {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y} {j : Fin 2}
  (hz : HasZeroLimitOver he u O E r W σ' (z j))
  (hz' : HaveBoundsOver he u r W (N.unitField v) (O ∩ {y | y ∈ N.domain → N.field y ≠ 0}) z)

include hR h hC hCO hNO hTO hVC hdir hn hr hW hκ hσ hS hz hz'

/-- **The zeros of solutions count one** across the surface, if at the ends they have the winding
numbers of the surface in the tubes. -/
theorem StillSet.IsRigidSurface.countsOneOver (hN : N.IsSlow (1 / 10))
    (hm : ∀ i (ς : ℤˣ), ∃ s ∈ Ioo 0 (T i).radius, ∀ᶠ n in atTop, ∃ᶠ t : ℝ in atTop,
      HasWinding (fun x => tubeSection he u (T i) (ν i)
        (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2))
          (((ς : ℤ) * t : ℝ), s * exp (2 * Real.pi * x * I))) 1 (if ς = 1 then m' i else m i)) :
    CountsOneOver he u r W (N.unitField v) (N.surface V Z) (O ∩ N.offZeros T) (z j) := by
  have hz₀ : HaveBoundsOver he u r W (N.unitField v) (O ∩ N.offZeros T) z :=
    fun A hA hAO => hz' A hA fun y hy => ⟨(hAO hy).1, (hAO hy).2.1⟩
  have h0 (A : Set Y) (hA : IsCompact A) (hAO : A ⊆ O ∩ N.offZeros T) (η : ℝ) (hη : 0 < η) :=
    StillSet.eventually_isNearOver hn hr hκ hσ hz hz' hS.isOpen hA hAO hη
  have hN' (j : J) : {y ∈ (N.chart j).toFun '' (N.chart j).region | N.field y ≠ 0} ⊆
      O ∩ N.offZeros T := fun y hy => ⟨hNO j hy.1, fun _ => hy.2, fun i t h1 =>
    disjoint_left.1 (h.disjoint_domain i)
      (.inr (.inr (mem_iUnion.2 ⟨j, image_mono subset_closure hy.1⟩)))
        ⟨(t, 0), by simpa using (T i).radius_pos, h1⟩⟩
  -- near the zeros of the field
  choose s α c R hs hα hc hR0 hball hrate hlen using hR.exists_length_eq
  have h1 (j : J) (x : ℝ) (hx : x ∈ Ioo 0 (R j)) : 0 < (N.chart j).length (s j * x) ∧
      (N.chart j).length (-s j * x) < 0 := by
    have h2 : |s j * x| < R j := by
      rcases hs j with h2 | h2 <;> simpa [h2, abs_of_pos hx.1] using hx.2
    have h3 : 0 < α j * (c j * x ^ 3) := mul_pos (hα j) (mul_pos (hc j) (pow_pos hx.1 3))
    rw [neg_mul, hlen j _ h2, hlen j _ (by rwa [abs_neg])]
    constructor <;> rcases hs j with h4 | h4 <;> rw [h4] <;> linarith
  have h2 (j' : J) := h.exists_discCount_eq_one (Y := Y) hN hdir hn hκ hr (hN' j') hz₀ j h0
    (hball j' (mem_ball_self (hR0 j'))) (hs j') (hR0 j') (h1 j')
  choose x hx K A hA hAO h2 using h2
  -- in the tubes
  have h3 (p : ι × ℤˣ) : ∃ ε > 0, ∃ S : ℝ, ∀ s : ℝ, S ≤ s → ∃ (K : ℝ) (A : Set Y), IsCompact A ∧
      A ⊆ O ∩ N.offZeros T ∧ ∀ᶠ n in atTop,
        (if p.2 = 1 then (m p.1, m' p.1) else (m' p.1, m p.1)) = (k p.1, k p.1 + 1) →
          ∀ y ∈ (T p.1).image ε, ((p.2 : ℤ) * s, y) ∈ N.surface V Z →
            ∃ Ψ J' q, Ψ 0 = ((p.2 : ℤ) * s, y) ∧
              MovingPath.IsAxisChart he (N.unitField v) K (N.surface V Z) Ψ J' ∧
              MapsTo Ψ (ball 0 2) (univ ×ˢ A) ∧ IsUnitSection he u (W n) Ψ q ∧
                discCount he u (r n) (W n) (z j n) Ψ q = 1 := by
    by_cases hp : (if p.2 = 1 then (m p.1, m' p.1) else (m' p.1, m p.1)) = (k p.1, k p.1 + 1)
    · simp only [hp, true_imp_iff]
      exact hR.exists_discCount_tube h hTO hdir hn hr hW hκ hσ hS hz hz' hp (hm p.1)
    · exact ⟨1, one_pos, 0, fun _ _ => ⟨0, ∅, isCompact_empty, empty_subset _,
        .of_forall fun _ h => (hp h).elim⟩⟩
  choose ε hε S h3 using h3
  obtain ⟨ε₀, hε₁, hε₀⟩ : ∃ ε₀ : ℝ, (∀ p, ε₀ ≤ ε p) ∧ 0 < ε₀ := by
    have h4 : ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ), ∀ p, ε₀ ≤ ε p := eventually_all.2 fun p =>
      (eventually_le_nhds (hε p)).filter_mono nhdsWithin_le_nhds
    exact (h4.and self_mem_nhdsWithin).exists
  obtain ⟨S₀, hS₀⟩ := (finite_range S).bddAbove
  obtain ⟨S₁, h4⟩ := hR.exists_isPreconnected ε₀ hε₀
  choose K' A' hA' hA'O h3 using fun p =>
    h3 p (max S₀ S₁) ((hS₀ (mem_range_self p)).trans (le_max_left _ _))
  obtain ⟨K₀, hK₀⟩ := (finite_range K).bddAbove
  obtain ⟨K₁, hK₁⟩ := (finite_range K').bddAbove
  have h5 (j : J) (t : ℝ) (ht : t ∈ Ioc 0 1) : (t * (s j * x j), 0) ∈ (N.chart j).region ∧
      0 < (N.chart j).length (t * (s j * x j)) := by
    have h6 : t * x j ∈ Ioo 0 (R j) := ⟨mul_pos ht.1 (hx j).1,
      (mul_le_of_le_one_left (hx j).1.le ht.2).trans_lt (hx j).2⟩
    rw [mul_left_comm]
    refine ⟨hball j ?_, (h1 j _ h6).1⟩
    have h7 : |s j * (t * x j)| < R j := by
      rcases hs j with h7 | h7 <;> simpa [h7, abs_of_pos h6.1] using h6.2
    simpa [Prod.norm_def, hR0 j] using h7
  refine MovingPath.countsOneOver_of_isPreconnected hdir hn hκ hr hz₀ hS j h0
    (B := {p | (∃ j t, (t, (N.chart j).toFun (s j * x j, 0)) = p) ∨ ∃ (i : ι) (ς : ℤˣ),
      (if ς = 1 then (m i, m' i) else (m' i, m i)) = (k i, k i + 1) ∧
        ∃ y ∈ (T i).image ε₀, ((ς : ℤ) * max S₀ S₁, y) = p ∧ p ∈ N.surface V Z})
    (K₀ := max K₀ K₁) ((isCompact_iUnion hA).union (isCompact_iUnion hA'))
    (union_subset (iUnion_subset hAO) (iUnion_subset hA'O)) ?_ fun A hA hAO => ?_
  · filter_upwards [eventually_all.2 h2, eventually_all.2 h3] with n h6 h7
    rintro _ (⟨j, t, rfl⟩ | ⟨i, ς, hς, y, hy, rfl, hyZ⟩)
    · obtain ⟨Ψ, J', q, h8, h9, h10, h11⟩ := h6 j t
      exact ⟨Ψ, J', q, h8, h9.of_le ((hK₀ (mem_range_self j)).trans (le_max_left _ _)),
        h10.mono_right (prod_mono subset_rfl ((subset_iUnion A j).trans subset_union_left)), h11⟩
    · obtain ⟨Ψ, J', q, h8, h9, h10, h11⟩ := h7 (i, ς) hς y
        (image_mono (fun p hp => lt_of_lt_of_le hp (hε₁ (i, ς))) hy) hyZ
      exact ⟨Ψ, J', q, h8, h9.of_le ((hK₁ (mem_range_self (i, ς))).trans (le_max_right _ _)),
        h10.mono_right (prod_mono subset_rfl ((subset_iUnion A' (i, ς)).trans
          subset_union_right)), h11⟩
  · obtain ⟨A₁, hA₁O, hA₁, h6⟩ := h4 _ _ (le_max_right _ _) h5 A hA (hAO.trans inter_subset_right)
    refine ⟨C ∩ A₁, hC.inter hA₁, inter_subset_inter hCO hA₁O, fun p hp hpA => ?_⟩
    obtain ⟨B, hB, hB', hpB, h6⟩ := h6 p hp hpA
    have hBC : B ⊆ N.surface V Z ∩ univ ×ˢ (C ∩ A₁) := fun q hq =>
      ⟨(hB hq).1, mem_univ _, hVC q (hB hq).1, (hB hq).2.2⟩
    obtain ⟨j, t, h7⟩ | ⟨i, ς, hς, y, hy, h7⟩ := h6
    · exact ⟨B, hBC, hB', hpB, _, h7, .inl ⟨j, t, rfl⟩⟩
    · exact ⟨B, hBC, hB', hpB, _, h7, .inr ⟨i, ς, hς, y, hy, rfl, (hB h7).1⟩⟩

end SeibergWitten.VortexEnd
