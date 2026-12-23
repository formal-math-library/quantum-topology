/-
The signed count of the crossings of the two strands of a thin band.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.StrandRegular
import Canon.Lemmas.Reidemeister.PlaneLines
import Canon.Lemmas.Skein.MarkedReidemeister.ParamSum

/-!
# The crossings of the two strands of a thin band

Let `b` be a family of bands realising the marked diagram `D`, and consider the two strands of
the `i`-th band at the levels `w ℓ 0` and `w ℓ 1`, for small `w ≠ 0`.

* `Diagram.MarkedDiagram.exists_strand_vertex_track`: over every ordered pair of parameters of a
  vertex of the `i`-th curve of `D` the first strand crosses the second exactly once, and the
  sign of this crossing in any marked shadow of the two strands is the sign of the vertex.
* `Diagram.MarkedDiagram.eventually_mixedTait_strand`: the signed count of the crossings of the
  two strands, in any marked shadow, is `2 k²` times the Tait number of the `i`-th curve of `D`,
  where `k` is the number of turns of the strands: `2` for an annulus, `8` for a Möbius band.
  Indeed each of the two strands runs `k` times along each of the two branches at a vertex.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Diagram.MarkedDiagram

open Skein Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {n : ℕ} {D : MarkedDiagram J F n} {o : Manifold.Orientation I M}
  {p : M → F} {sec : F → M} {b : Fin n → ℝ × ℝ → M}

/-- **The crossing of the two strands over a vertex, with its sign.**  Let `σ₀`, `τ₀` be the two
parameters of a vertex of the `i`-th curve of `D`.  There are functions `X`, `Y` of the
thickness, continuous at `0` with `X 0 = σ₀` and `Y 0 = τ₀`, such that for small thickness `w`
the first strand at the parameter `X w` and the second strand at the parameter `Y w` have the
same shadow, these are the only such parameters near `(σ₀, τ₀)`, and in every marked shadow of
the two strands the marked corner at this crossing is bounded by two half-branches ahead or by
two half-branches behind exactly if the marked corner of `D` at the vertex is. -/
theorem exists_strand_vertex_track (hp : IsFibred o p) (hps : IsSectioned I J p sec)
    (hb : IsRealizationBand D o p b) (i : Fin n) (ℓ : Fin 2 → ℝ) {σ₀ τ₀ : ℝ}
    (hst : D i σ₀ = D i τ₀) (hne : ¬ SameParam i i σ₀ τ₀) :
    ∃ X Y : ℝ → ℝ, X 0 = σ₀ ∧ Y 0 = τ₀ ∧ ContinuousAt X 0 ∧ ContinuousAt Y 0 ∧
      (∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, σ₀, τ₀),
        p (b i (z.2.1, z.1 * ℓ 0)) = p (b i (z.2.2, z.1 * ℓ 1)) →
          z.2.1 = X z.1 ∧ z.2.2 = Y z.1) ∧
      ∀ᶠ w in 𝓝 (0 : ℝ), p (b i (X w, w * ℓ 0)) = p (b i (Y w, w * ℓ 1)) ∧
        ∀ D' : MarkedDiagram J F 2,
          D'.IsMarkedShadow o p (fun k s => b i (turns b i * s, w * ℓ k)) →
          IsCoreSystem I (fun k s => b i (turns b i * (2 * Real.pi * s), w * ℓ k)) →
          ((D'.IsAhead 0 (X w / turns b i) ↔ D'.IsAhead 1 (Y w / turns b i)) ↔
            (D.IsAhead i σ₀ ↔ D.IsAhead i τ₀)) := by
  obtain ⟨X, Y, hX, hY, cX, cY, hev, huniq⟩ := exists_strand_track hp hps hb i ℓ hst hne 0 1
  obtain ⟨e, ψ, hψ, hsrc⟩ := hp (b i (σ₀, 0)) (hb.1.2.2.2.2 i σ₀ 0 (by simp))
  rw [hb.2.1] at hsrc
  have hT : (0 : ℝ) < turns b i := by exact_mod_cast turns_pos b i
  refine ⟨X, Y, hX, hY, cX, cY, huniq, ?_⟩
  have ht : Tendsto (fun w : ℝ => ((w, X w, Y w) : ℝ × ℝ × ℝ)) (𝓝 0) (𝓝 (0, σ₀, τ₀)) := by
    have h1 : ContinuousAt (fun w : ℝ => ((w, X w, Y w) : ℝ × ℝ × ℝ)) 0 :=
      continuousAt_id.prodMk (cX.prodMk cY)
    have h2 : Tendsto (fun w : ℝ => ((w, X w, Y w) : ℝ × ℝ × ℝ)) (𝓝 0) (𝓝 ((0 : ℝ), X 0, Y 0)) :=
      h1
    rwa [hX, hY] at h2
  filter_upwards [hev, ht.eventually (eventually_strand_sign hps hb hψ i ℓ hst hne hsrc 0 1)]
    with w hcross hsg
  refine ⟨hcross, fun D' hD' hcore => ?_⟩
  have hTs : (turns b i : ℝ) * (X w / turns b i) = X w := mul_div_cancel₀ _ hT.ne'
  have hTt : (turns b i : ℝ) * (Y w / turns b i) = Y w := mul_div_cancel₀ _ hT.ne'
  have hcurve : ∀ k u, D' k u = p (b i (turns b i * u, w * ℓ k)) := fun k u => (hD'.1 k u).symm
  have hst' : D' 0 (X w / turns b i) = D' 1 (Y w / turns b i) := by
    rw [hcurve, hcurve, hTs, hTt]
    exact hcross
  have hne' : ¬ SameParam (0 : Fin 2) 1 (X w / turns b i) (Y w / turns b i) := fun h =>
    absurd h.1 (by decide)
  have hsrc' : D' 0 (X w / turns b i) ∈ e.source := by
    rw [hcurve, hTs]
    exact hsg.1
  have rule := hD'.isAhead_iff_isAhead_iff hcore hψ hst' hne' hsrc'
  have hder : ∀ (k : Fin 2) (x : ℝ), deriv (fun u => e (D' k u)) (x / turns b i) =
      (turns b i : ℝ) • deriv (fun σ => e (p (b i (σ, w * ℓ k)))) x := by
    intro k x
    have h1 : (fun u => e (D' k u)) =
        fun u => (fun σ => e (p (b i (σ, w * ℓ k)))) (turns b i * u) :=
      funext fun u => by rw [hcurve]
    rw [h1]
    have h2 := deriv_comp_mul_left (turns b i : ℝ) (fun σ => e (p (b i (σ, w * ℓ k))))
      (x / turns b i)
    rw [mul_div_cancel₀ _ hT.ne'] at h2
    exact h2
  rw [hder 0, hder 1, Reidemeister.planeDet_smul_left, Reidemeister.planeDet_smul_right] at rule
  simp only [hTs, hTt] at rule
  have hD := hb.isMarkedShadow.isAhead_iff_isAhead_iff
    (isCoreSystem_of_isTwistedBandFamily hb.1) hψ hst hne hsrc
  rw [rule, hD, ← hsg.2.2]
  have hrw : ∀ d h : ℝ, (turns b i : ℝ) * ((turns b i : ℝ) * d) * h =
      (turns b i : ℝ) ^ 2 * (d * h) := fun d h => by ring
  rw [hrw]
  exact mul_pos_iff_of_pos_left (by positivity)

/-! ### The count -/

/-- A marked diagram has a parameter which, modulo `2π`, is not a parameter of a vertex of its
`i`-th curve with itself. -/
theorem exists_forall_vertexPairs_ne [T2Space F] (D : MarkedDiagram J F n) (i : Fin n) :
    ∃ a : ℝ, ∀ q ∈ D.vertexPairs i i, ∀ m : ℤ,
      q.1 ≠ a + m * (2 * Real.pi) ∧ q.2 ≠ a + m * (2 * Real.pi) := by
  have hpi := Real.two_pi_pos
  have hfin : (Prod.fst '' (D.vertexPairs i i ∩
      Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi))).Finite :=
    (D.finite_vertexPairs_inter i i 0 (2 * Real.pi) 0 (2 * Real.pi)).image _
  obtain ⟨a, ha, haS⟩ := ((Ico_infinite hpi).sdiff hfin).nonempty
  have ha' : a ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := by rwa [zero_add]
  have key : ∀ q ∈ D.vertexPairs i i, ∀ m : ℤ, q.1 ≠ a + m * (2 * Real.pi) := by
    intro q hq m hqm
    apply haS
    have h1 := D.mem_vertexPairs_toIcoMod hq 0 0
    have h2 : toIcoMod hpi 0 q.1 = a := by
      rw [hqm, ← zsmul_eq_mul, toIcoMod_add_zsmul]
      exact (toIcoMod_eq_self hpi).2 ha'
    have h3 := toIcoMod_mem_Ico hpi 0 q.2
    rw [zero_add] at h3
    exact ⟨(toIcoMod hpi 0 q.1, toIcoMod hpi 0 q.2),
      ⟨h1, ⟨h2 ▸ ⟨ha.1, ha.2.le⟩, ⟨h3.1, h3.2.le⟩⟩⟩, h2⟩
  exact ⟨a, fun q hq m => ⟨key q hq m, key q.swap (D.swap_mem_vertexPairs hq) m⟩⟩

/-- **The crossings of the two strands of a thin band.**  For every small thickness `w ≠ 0`, in
every marked shadow of the two strands of the `i`-th band at the levels `w ℓ 0` and `w ℓ 1` the
signed count of the crossings of the two strands is `2 k²` times the Tait number of the `i`-th
curve of `D`, where `k` is the number of turns of the strands. -/
theorem eventually_mixedTait_strand [T2Space F] (hp : IsFibred o p)
    (hps : IsSectioned I J p sec) (hb : IsRealizationBand D o p b) (i : Fin n)
    {ℓ : Fin 2 → ℝ} (h0 : ∀ k, ℓ k ≠ 0) (hne : |ℓ 0| ≠ |ℓ 1|) :
    ∀ᶠ w in 𝓝 (0 : ℝ), w ≠ 0 → ∀ D' : MarkedDiagram J F 2,
      D'.IsMarkedShadow o p (fun k s => b i (turns b i * s, w * ℓ k)) →
      D'.mixedTait 0 1 = 2 * (turns b i : ℤ) ^ 2 * D.tait i := by
  classical
  have hT : (0 : ℝ) < turns b i := by exact_mod_cast turns_pos b i
  have hpi := Real.two_pi_pos
  obtain ⟨a, ha⟩ := D.exists_forall_vertexPairs_ne i
  set c : ℝ := a + turns b i * (2 * Real.pi) with hc
  have hVfin : (D.vertexPairs i i ∩ Icc a c ×ˢ Icc a c).Finite :=
    D.finite_vertexPairs_inter i i a c a c
  -- no vertex on the boundary of the square
  have hVo : ∀ v ∈ D.vertexPairs i i ∩ Icc a c ×ˢ Icc a c, v ∈ Ioo a c ×ˢ Ioo a c := by
    rintro v ⟨hv, hv1, hv2⟩
    have h1 := ha v hv 0
    have h2 := ha v hv (turns b i)
    simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_natCast] at h1 h2
    exact ⟨⟨lt_of_le_of_ne hv1.1 (Ne.symm h1.1), lt_of_le_of_ne hv1.2 h2.1⟩,
      ⟨lt_of_le_of_ne hv2.1 (Ne.symm h1.2), lt_of_le_of_ne hv2.2 h2.2⟩⟩
  -- the crossing over each pair of parameters of a vertex
  have hdata : ∀ v : ℝ × ℝ, ∃ X Y : ℝ → ℝ, v ∈ D.vertexPairs i i →
      X 0 = v.1 ∧ Y 0 = v.2 ∧ ContinuousAt X 0 ∧ ContinuousAt Y 0 ∧
      (∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, v.1, v.2),
        p (b i (z.2.1, z.1 * ℓ 0)) = p (b i (z.2.2, z.1 * ℓ 1)) →
          z.2.1 = X z.1 ∧ z.2.2 = Y z.1) ∧
      ∀ᶠ w in 𝓝 (0 : ℝ), p (b i (X w, w * ℓ 0)) = p (b i (Y w, w * ℓ 1)) ∧
        ∀ D' : MarkedDiagram J F 2,
          D'.IsMarkedShadow o p (fun k s => b i (turns b i * s, w * ℓ k)) →
          IsCoreSystem I (fun k s => b i (turns b i * (2 * Real.pi * s), w * ℓ k)) →
          ((D'.IsAhead 0 (X w / turns b i) ↔ D'.IsAhead 1 (Y w / turns b i)) ↔
            (D.IsAhead i v.1 ↔ D.IsAhead i v.2)) := by
    intro v
    by_cases hv : v ∈ D.vertexPairs i i
    · obtain ⟨X, Y, h⟩ := exists_strand_vertex_track hp hps hb i ℓ hv.1 hv.2
      exact ⟨X, Y, fun _ => h⟩
    · exact ⟨fun _ => 0, fun _ => 0, fun h => absurd h hv⟩
  choose X Y hXY using hdata
  -- properties of the finitely many crossings for small thickness
  have hE1 : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ v ∈ D.vertexPairs i i ∩ Icc a c ×ˢ Icc a c,
      p (b i (X v w, w * ℓ 0)) = p (b i (Y v w, w * ℓ 1)) ∧
        ∀ D' : MarkedDiagram J F 2,
          D'.IsMarkedShadow o p (fun k s => b i (turns b i * s, w * ℓ k)) →
          IsCoreSystem I (fun k s => b i (turns b i * (2 * Real.pi * s), w * ℓ k)) →
          ((D'.IsAhead 0 (X v w / turns b i) ↔ D'.IsAhead 1 (Y v w / turns b i)) ↔
            (D.IsAhead i v.1 ↔ D.IsAhead i v.2)) :=
    (eventually_all_finite hVfin).2 fun v hv => (hXY v hv.1).2.2.2.2.2
  have hE2 : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ v ∈ D.vertexPairs i i ∩ Icc a c ×ˢ Icc a c,
      (X v w, Y v w) ∈ Ioo a c ×ˢ Ioo a c := by
    refine (eventually_all_finite hVfin).2 fun v hv => ?_
    obtain ⟨hX0, hY0, cX, cY, -, -⟩ := hXY v hv.1
    have hcont : ContinuousAt (fun w : ℝ => (X v w, Y v w)) 0 := cX.prodMk cY
    have hmem : (fun w : ℝ => (X v w, Y v w)) 0 ∈ Ioo a c ×ˢ Ioo a c := by
      simp only [hX0, hY0]
      exact hVo v hv
    exact hcont.preimage_mem_nhds ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem)
  have hE4 : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ q ∈ (D.vertexPairs i i ∩ Icc a c ×ˢ Icc a c) ×ˢ
      (D.vertexPairs i i ∩ Icc a c ×ˢ Icc a c), q.1 ≠ q.2 →
      (X q.1 w, Y q.1 w) ≠ (X q.2 w, Y q.2 w) := by
    refine (eventually_all_finite (hVfin.prod hVfin)).2 fun q hq => ?_
    by_cases hqq : q.1 = q.2
    · exact Eventually.of_forall fun w h => absurd hqq h
    obtain ⟨hX0, hY0, cX, cY, -, -⟩ := hXY q.1 hq.1.1
    obtain ⟨hX0', hY0', cX', cY', -, -⟩ := hXY q.2 hq.2.1
    have hcont : ContinuousAt
        (fun w : ℝ => ((X q.1 w, Y q.1 w), (X q.2 w, Y q.2 w))) 0 :=
      (cX.prodMk cY).prodMk (cX'.prodMk cY')
    have hopen : IsOpen {x : (ℝ × ℝ) × (ℝ × ℝ) | x.1 ≠ x.2} :=
      isOpen_ne_fun continuous_fst continuous_snd
    have hmem : (fun w : ℝ => ((X q.1 w, Y q.1 w), (X q.2 w, Y q.2 w))) 0 ∈
        {x : (ℝ × ℝ) × (ℝ × ℝ) | x.1 ≠ x.2} := by
      simp only [hX0, hY0, hX0', hY0']
      exact hqq
    filter_upwards [hcont.preimage_mem_nhds (hopen.mem_nhds hmem)] with w hw _
    exact hw
  -- every crossing of the two strands in the square is one of these
  have hS : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ y ∈ Icc a c ×ˢ Icc a c, w ≠ 0 →
      p (b i (y.1, w * ℓ 0)) = p (b i (y.2, w * ℓ 1)) →
      ∃ v ∈ D.vertexPairs i i ∩ Icc a c ×ˢ Icc a c, y = (X v w, Y v w) := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun w y => w ≠ 0 →
        p (b i (y.1, w * ℓ 0)) = p (b i (y.2, w * ℓ 1)) →
        ∃ v ∈ D.vertexPairs i i ∩ Icc a c ×ˢ Icc a c, y = (X v w, Y v w)) fun y hy => ?_
    by_cases hst : D i y.1 = D i y.2
    swap
    · have hne' : p (b i (y.1, 0)) ≠ p (b i (y.2, 0)) := by rw [hb.2.1, hb.2.1]; exact hst
      filter_upwards [eventually_shadow_strand_ne hps hb.1 i ℓ hne'] with z hz _ hcr
      exact absurd hcr (hz 0 1)
    by_cases hsame : SameParam i i y.1 y.2
    · filter_upwards [eventually_same_of_sameParam hp hps hb i h0 hne hsame] with z hz hw hcr
      exact absurd (hz 0 1 hw hcr).1 (by decide)
    · filter_upwards [(hXY y ⟨hst, hsame⟩).2.2.2.2.1] with z hz _ hcr
      exact ⟨y, ⟨⟨hst, hsame⟩, hy⟩, Prod.ext (hz hcr).1 (hz hcr).2⟩
  filter_upwards [hE1, hE2, hE4, hS,
    eventually_abs_mul_le_one ℓ] with w h1 h2 h4 hSw hlev hw D' hD'
  have hcore : IsCoreSystem I (fun k s => b i (turns b i * (2 * Real.pi * s), w * ℓ k)) :=
    hb.1.isCoreSystem_levelStrand i (ℓ := fun k => w * ℓ k)
      (fun k => mul_ne_zero hw (h0 k)) hlev (by
        rw [abs_mul, abs_mul]
        intro h
        exact hne (mul_left_cancel₀ (abs_ne_zero.2 hw) h))
  have hcurve : ∀ k u, D' k u = p (b i (turns b i * u, w * ℓ k)) := fun k u => (hD'.1 k u).symm
  have hTdiv : ∀ x : ℝ, (turns b i : ℝ) * (x / turns b i) = x := fun x =>
    mul_div_cancel₀ _ hT.ne'
  have hcdiv : c / turns b i = a / turns b i + 2 * Real.pi := by
    rw [hc]
    field_simp
  -- the bijection between the pairs of parameters
  have hbij : BijOn (fun v : ℝ × ℝ => (X v w / turns b i, Y v w / turns b i))
      (D.vertexPairs i i ∩ Icc a c ×ˢ Icc a c)
      (D'.vertexPairs 0 1 ∩ Ico (a / turns b i) (a / turns b i + 2 * Real.pi) ×ˢ
        Ico (a / turns b i) (a / turns b i + 2 * Real.pi)) := by
    refine ⟨fun v hv => ?_, fun v hv v' hv' hvv => ?_, fun q hq => ?_⟩
    · obtain ⟨⟨hx1, hx2⟩, hy1, hy2⟩ := h2 v hv
      refine ⟨⟨?_, fun h => absurd h.1 (by decide)⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · show D' 0 (X v w / turns b i) = D' 1 (Y v w / turns b i)
        rw [hcurve, hcurve, hTdiv, hTdiv]
        exact (h1 v hv).1
      · exact div_le_div_of_nonneg_right hx1.le hT.le
      · rw [← hcdiv]
        exact div_lt_div_of_pos_right hx2 hT
      · exact div_le_div_of_nonneg_right hy1.le hT.le
      · rw [← hcdiv]
        exact div_lt_div_of_pos_right hy2 hT
    · by_contra hne'
      have h3 := h4 (v, v') ⟨hv, hv'⟩ hne'
      apply h3
      have e1 : X v w / turns b i = X v' w / turns b i := congrArg Prod.fst hvv
      have e2 : Y v w / turns b i = Y v' w / turns b i := congrArg Prod.snd hvv
      rw [div_left_inj' hT.ne'] at e1 e2
      exact Prod.ext e1 e2
    · obtain ⟨⟨hq1, -⟩, ⟨hs1, hs2⟩, ht1, ht2⟩ := hq
      have hq1' : D' 0 q.1 = D' 1 q.2 := hq1
      rw [hcurve, hcurve] at hq1'
      have hmem : ((turns b i : ℝ) * q.1, (turns b i : ℝ) * q.2) ∈ Icc a c ×ˢ Icc a c := by
        rw [← hcdiv] at hs2 ht2
        rw [div_le_iff₀ hT] at hs1 ht1
        rw [lt_div_iff₀ hT] at hs2 ht2
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith
      obtain ⟨v, hv, hvq⟩ := hSw _ hmem hw hq1'
      refine ⟨v, hv, ?_⟩
      have e1 : (turns b i : ℝ) * q.1 = X v w := congrArg Prod.fst hvq
      have e2 : (turns b i : ℝ) * q.2 = Y v w := congrArg Prod.snd hvq
      show (X v w / turns b i, Y v w / turns b i) = q
      rw [← e1, ← e2, mul_div_cancel_left₀ _ hT.ne', mul_div_cancel_left₀ _ hT.ne']
  have hsign : ∀ v ∈ D.vertexPairs i i ∩ Icc a c ×ˢ Icc a c,
      D.vertexSign i i v = D'.vertexSign 0 1 (X v w / turns b i, Y v w / turns b i) := by
    intro v hv
    unfold vertexSign
    exact if_congr ((h1 v hv).2 D' hD' hcore).symm rfl rfl
  have hset : D.vertexPairs i i ∩ Icc a c ×ˢ Icc a c =
      D.vertexPairs i i ∩ Ico a (a + turns b i * (2 * Real.pi)) ×ˢ
        Ico a (a + turns b i * (2 * Real.pi)) := by
    ext v
    constructor
    · intro hv
      obtain ⟨h5, h6⟩ := hVo v hv
      exact ⟨hv.1, ⟨h5.1.le, h5.2⟩, h6.1.le, h6.2⟩
    · rintro ⟨hv, h5, h6⟩
      exact ⟨hv, ⟨h5.1, h5.2.le⟩, h6.1, h6.2.le⟩
  rw [D'.mixedTait_eq_finsum (by decide : (0 : Fin 2) ≠ 1) (a / turns b i) (a / turns b i),
    ← finsum_mem_eq_of_bijOn _ hbij hsign, hset, D.finsum_vertexSign_tiling i i a a (turns b i),
    ← D.two_mul_tait_eq_finsum i a a]
  ring

end Diagram.MarkedDiagram
