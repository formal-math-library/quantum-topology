/-
The signed number of triple points near an isolated one at nearby times.
-/
import Canon.Lemmas.SurfaceKnot.DoubleLine
import Canon.Lemmas.SurfaceKnot.Colouring
import Canon.Lemmas.Analysis.SignCount

/-!
# Triple points near an isolated triple point

Near an isolated triple point, two of whose sheets cross transversely, the triple points of a
nearby time are the zeros of the side of the third sheet along the curve of crossing of the two.
Hence, where they are transverse, their signs add up to the same number at all nearby times.

## Main results

* `SurfaceKnot.Family.exists_signedCount`: the signed count is constant.
-/

noncomputable section

open scoped RealInnerProductSpace
open Set Filter Topology

namespace SurfaceKnot

/-- A number closer to a non-zero one than its size has the same sign. -/
theorem sign_eq_of_dist_lt_abs {x y : ℝ} (h : dist x y < |y|) :
    SignType.sign x = SignType.sign y := by
  rw [Real.dist_eq, abs_lt] at h
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy] at h
    rw [sign_pos (by linarith : (0 : ℝ) < x), sign_pos (by linarith : (0 : ℝ) < y)]
  · rw [abs_of_nonpos hy] at h
    rw [sign_neg (by linarith : x < 0), sign_neg (by linarith : y < 0)]

theorem det₃_smul (a b c : E3) (x y z : ℝ) :
    det₃ (x • a) (y • b) (z • c) = x * y * z * det₃ a b c := by
  simp [det₃, Matrix.det_fin_three]
  ring

theorem det₃_reverse (a b c : E3) : det₃ c b a = -det₃ a b c := by
  simp [det₃, Matrix.det_fin_three]
  ring

theorem det₃_cross₃ (a b : E3) : det₃ a b (cross₃ b a) = -⟪cross₃ b a, cross₃ b a⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [det₃, Matrix.det_fin_three, cross₃, cross_apply]
  ring

/-- A vector orthogonal to two vectors pairs with all others in proportion to the determinant. -/
theorem det₃_mul_inner {a b c ξ v : E3} (ha : ⟪a, v⟫ = 0) (hb : ⟪b, v⟫ = 0) :
    det₃ a b ξ * ⟪c, v⟫ = det₃ a b c * ⟪ξ, v⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three] at ha hb
  simp [det₃, Matrix.det_fin_three, PiLp.inner_apply, Fin.sum_univ_three]
  linear_combination (c 0 * (b 1 * ξ 2 - b 2 * ξ 1) - c 1 * (b 0 * ξ 2 - b 2 * ξ 0) +
      c 2 * (b 0 * ξ 1 - b 1 * ξ 0)) * ha -
    (c 0 * (a 1 * ξ 2 - a 2 * ξ 1) - c 1 * (a 0 * ξ 2 - a 2 * ξ 0) +
      c 2 * (a 0 * ξ 1 - a 1 * ξ 0)) * hb

@[fun_prop]
theorem continuous_det₃ {T : Type*} [TopologicalSpace T] {a b c : T → E3} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) : Continuous fun p => det₃ (a p) (b p) (c p) := by
  have h : ∀ {f : T → E3}, Continuous f → ∀ i : Fin 3, Continuous fun p => f p i := fun hf i =>
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp hf
  simp only [det₃, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  have := h ha; have := h hb; have := h hc
  fun_prop

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} {e : Family A} {t : ℝ}

/-- The sign of a determinant of two normals and a vector is the same at nearby times and
points. -/
theorem eventually_det₃_normal_neg {a b : M} {ξ : E3}
    (h : det₃ (e.normal t a) (e.normal t b) ξ < 0) :
    ∀ᶠ p : ℝ × M × M in 𝓝 (t, a, b), det₃ (e.normal p.1 p.2.1) (e.normal p.1 p.2.2) ξ < 0 := by
  obtain ⟨ca, hca, hna⟩ := e.exists_normal_eq_smul (A.mem_source a) t
  obtain ⟨cb, hcb, hnb⟩ := e.exists_normal_eq_smul (A.mem_source b) t
  rw [hna, hnb, ← one_smul ℝ ξ, det₃_smul] at h
  have hN : ∀ (d : M), ContinuousAt (fun p : ℝ × M => e.chartNormal d (p.1, A.chart d p.2))
      (t, d) := fun d => ContinuousAt.comp (g := e.chartNormal d)
    (f := fun p : ℝ × M => (p.1, A.chart d p.2))
    ((e.continuousOn_chartNormal d).continuousAt ((isOpen_univ.prod (A.chart d).open_target).mem_nhds
      ⟨mem_univ _, (A.chart d).map_source (A.mem_source d)⟩))
    (continuousAt_fst.prodMk
      (ContinuousAt.comp' (g := A.chart d) ((A.chart d).continuousAt (A.mem_source d))
        continuousAt_snd))
  have hc : ContinuousAt (fun p : ℝ × M × M => det₃ (e.chartNormal a (p.1, A.chart a p.2.1))
      (e.chartNormal b (p.1, A.chart b p.2.2)) ξ) (t, a, b) :=
    ContinuousAt.comp (g := fun z : E3 × E3 => det₃ z.1 z.2 ξ)
      (f := fun p : ℝ × M × M => (e.chartNormal a (p.1, A.chart a p.2.1),
        e.chartNormal b (p.1, A.chart b p.2.2))) (Continuous.continuousAt (by fun_prop))
      (((hN a).comp_of_eq (f := fun p : ℝ × M × M => (p.1, p.2.1))
        (continuous_fst.prodMk continuous_snd.fst).continuousAt rfl).prodMk
        ((hN b).comp_of_eq (f := fun p : ℝ × M × M => (p.1, p.2.2))
          (continuous_fst.prodMk continuous_snd.snd).continuousAt rfl))
  have h0 : det₃ (e.chartNormal a (t, A.chart a a)) (e.chartNormal b (t, A.chart b b)) ξ < 0 := by
    by_contra hcon
    exact h.not_ge (mul_nonneg (by positivity) (not_lt.1 hcon))
  filter_upwards [hc.eventually_lt continuousAt_const h0,
    (continuous_snd.fst.tendsto (t, a, b)) ((A.chart a).open_source.mem_nhds (A.mem_source a)),
    (continuous_snd.snd.tendsto (t, a, b)) ((A.chart b).open_source.mem_nhds (A.mem_source b))]
    with p hp hpa hpb
  obtain ⟨c, hc', hn⟩ := e.exists_normal_eq_smul hpa p.1
  obtain ⟨c', hc'', hn'⟩ := e.exists_normal_eq_smul hpb p.1
  rw [hn, hn', ← one_smul ℝ ξ, det₃_smul]
  exact mul_neg_of_pos_of_neg (by positivity) hp

variable [CompactSpace M] [T2Space M]

/-- **The signed count of triple points.**  Near an isolated triple point, two of whose sheets are
transverse, the signs of the triple points of a nearby time, if these are all transverse, add up
to a constant, which is the sign of the triple point if it is transverse itself. -/
theorem exists_signedCount {s : Fin 3 → M} (hs : s ∈ e.triples t)
    (himm : ∀ i, e.IsImmersedAt t (s i))
    (hcross : cross₃ (e.normal t (s 1)) (e.normal t (s 0)) ≠ 0)
    (hiso : ∀ᶠ p in 𝓝 s, p ∈ e.triples t → p = s) :
    ∃ U ∈ 𝓝 s, ∃ N : ℤ,
      (det₃ (e.normal t (s 2)) (e.normal t (s 1)) (e.normal t (s 0)) ≠ 0 →
        N = e.tripleSign t s) ∧
      ∀ V ∈ 𝓝 s, V ⊆ U → ∀ᶠ τ in 𝓝 t,
        (∀ p ∈ e.triples τ ∩ V, det₃ (e.normal τ (p 2)) (e.normal τ (p 1)) (e.normal τ (p 0)) ≠ 0) →
          (e.triples τ ∩ V).Finite ∧ ∑ᶠ p ∈ e.triples τ ∩ V, e.tripleSign τ p = N := by
  classical
  obtain ⟨⟨hsinj, hshadow⟩, hl01, hl12⟩ := hs
  set x₀ := e.shadow t (s 0) with hx₀
  have hsh : ∀ i, e.shadow t (s i) = x₀ := fun i => hshadow i 0
  let S : ∀ i, e.SheetData t (s i) := fun i => e.sheetData t (himm i)
  set ξ := cross₃ (e.normal t (s 1)) (e.normal t (s 0)) with hξ
  have hdet : det₃ (e.normal t (s 0)) (e.normal t (s 1)) ξ < 0 := by
    rw [det₃_cross₃, neg_lt_zero]
    exact real_inner_self_pos.2 hcross
  obtain ⟨L⟩ := exists_doubleLine (S 0) (S 1) (hsh 1) hdet.ne
  set u₀ := ⟪ξ, x₀⟫ with hu₀
  set f : ℝ × ℝ → ℝ := fun q => (S 2).side (q.1, L.point q) with hf
  set P : ℝ × ℝ → Fin 3 → M := fun q i => (S i).point (q.1, L.point q) with hP
  have hL : Tendsto (fun q => (q.1, L.point q)) (𝓝 (t, u₀)) (𝓝 (t, x₀)) := by
    have h := (continuousAt_fst.prodMk L.point_continuous.self_of_nhds).tendsto
    rwa [L.point_self] at h
  have hbase : ∀ i, (t, e.shadow t (s i)) = (t, x₀) := fun i => by rw [hsh i]
  have hPlim : Tendsto P (𝓝 (t, u₀)) (𝓝 s) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have h := (S i).point_continuous.tendsto
    rw [(S i).point_self, hbase i] at h
    exact h.comp hL
  have hP₀ : P (t, u₀) = s := funext fun i => by
    show (S i).point (t, L.point (t, u₀)) = s i
    rw [L.point_self, ← hx₀, ← hsh i]
    exact (S i).point_self
  -- near the base, zeros of `f` are triple points
  have hzero : ∀ᶠ q in 𝓝 (t, u₀), f q = 0 →
      P q ∈ e.triples q.1 ∧ ∀ i, e.shadow q.1 (P q i) = L.point q := by
    have hlev : ∀ i, ∀ᶠ q in 𝓝 (t, u₀), (S i).side (q.1, L.point q) = 0 →
        e.shadow q.1 (P q i) = L.point q ∧
          e.level q.1 (P q i) = (S i).sheetLevel (q.1, L.point q) := fun i => by
      have h := (S i).eventually_shadow
      rw [hbase i] at h
      exact hL.eventually h
    have hord : ∀ i j, e.level t (s i) < e.level t (s j) → ∀ᶠ q in 𝓝 (t, u₀),
        (S i).sheetLevel (q.1, L.point q) < (S j).sheetLevel (q.1, L.point q) := fun i j hij => by
      have hi := (S i).sheetLevel_continuous.self_of_nhds
      have hj := (S j).sheetLevel_continuous.self_of_nhds
      rw [hbase i] at hi
      rw [hbase j] at hj
      have hi0 := (S i).sheetLevel_self
      have hj0 := (S j).sheetLevel_self
      rw [hbase i] at hi0
      rw [hbase j] at hj0
      exact hL.eventually (hi.eventually_lt hj (by rw [hi0, hj0]; exact hij))
    filter_upwards [eventually_all.2 hlev, hord 0 1 hl01, hord 1 2 hl12, L.eventually_point]
      with q hq h01 h12 hpt h2
    have hall : ∀ i, (S i).side (q.1, L.point q) = 0 := fun i => by
      fin_cases i
      exacts [hpt.1, hpt.2.1, h2]
    have hl : ∀ i, e.level q.1 (P q i) = (S i).sheetLevel (q.1, L.point q) :=
      fun i => (hq i (hall i)).2
    have hmono : StrictMono fun i => e.level q.1 (P q i) := by
      refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      fin_cases i
      · show e.level q.1 (P q 0) < e.level q.1 (P q 1)
        rw [hl, hl]; exact h01
      · show e.level q.1 (P q 1) < e.level q.1 (P q 2)
        rw [hl, hl]; exact h12
    refine ⟨⟨⟨fun i j h => hmono.injective (congrArg (e.level q.1) h), fun i j => ?_⟩,
      hmono (show (0 : Fin 3) < 1 by decide), hmono (show (1 : Fin 3) < 2 by decide)⟩,
      fun i => (hq i (hall i)).1⟩
    rw [(hq i (hall i)).1, (hq j (hall j)).1]
  -- near the base, triple points come from zeros of `f`
  have hu : Tendsto (fun z : ℝ × (Fin 3 → M) => (z.1, ⟪ξ, e.shadow z.1 (z.2 0)⟫)) (𝓝 (t, s))
      (𝓝 (t, u₀)) := by
    have h1 : Continuous fun z : ℝ × (Fin 3 → M) => e.shadow z.1 (z.2 0) :=
      e.continuous_shadow.comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))
    exact (continuous_fst.prodMk (continuous_const.inner h1)).tendsto (t, s)
  have hrev : ∀ᶠ z : ℝ × (Fin 3 → M) in 𝓝 (t, s), z.2 ∈ e.triples z.1 →
      f (z.1, ⟪ξ, e.shadow z.1 (z.2 0)⟫) = 0 ∧
        P (z.1, ⟪ξ, e.shadow z.1 (z.2 0)⟫) = z.2 := by
    have hpt : ∀ i, ∀ᶠ z : ℝ × (Fin 3 → M) in 𝓝 (t, s),
        (S i).point (z.1, e.shadow z.1 (z.2 i)) = z.2 i ∧
          (S i).side (z.1, e.shadow z.1 (z.2 i)) = 0 := fun i =>
      (((continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)).tendsto
        (t, s)).eventually (S i).eventually_point).mono fun z hz => ⟨hz.1, hz.2.1⟩
    have huniq : ∀ᶠ z : ℝ × (Fin 3 → M) in 𝓝 (t, s),
        (S 0).side (z.1, e.shadow z.1 (z.2 0)) = 0 → (S 1).side (z.1, e.shadow z.1 (z.2 0)) = 0 →
          L.point (z.1, ⟪ξ, e.shadow z.1 (z.2 0)⟫) = e.shadow z.1 (z.2 0) :=
      ((continuous_fst.prodMk (e.continuous_shadow.comp
        (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)))).tendsto
          (t, s)).eventually L.eventually_unique
    filter_upwards [eventually_all.2 hpt, huniq] with z hz hz' htr
    have hsame : ∀ i, e.shadow z.1 (z.2 i) = e.shadow z.1 (z.2 0) := fun i => htr.1.2 i 0
    have hside : ∀ i, (S i).side (z.1, e.shadow z.1 (z.2 0)) = 0 := fun i => hsame i ▸ (hz i).2
    refine ⟨?_, funext fun i => ?_⟩
    · show (S 2).side _ = 0
      rw [hz' (hside 0) (hside 1)]; exact hside 2
    · show (S i).point _ = _
      rw [hz' (hside 0) (hside 1), ← hsame i]; exact (hz i).1
  -- at a zero the sign of `f` changes as the sign of the triple point says
  have hsign : ∀ᶠ q in 𝓝 (t, u₀), f q = 0 →
      det₃ (e.normal q.1 (P q 2)) (e.normal q.1 (P q 1)) (e.normal q.1 (P q 0)) ≠ 0 →
        e.tripleSign q.1 (P q) ≠ 0 ∧
        (∀ᶠ v in 𝓝[>] q.2, (SignType.sign (f (q.1, v)) : ℤ) = e.tripleSign q.1 (P q)) ∧
        ∀ᶠ v in 𝓝[<] q.2, (SignType.sign (f (q.1, v)) : ℤ) = -e.tripleSign q.1 (P q) := by
    have hP2 : Tendsto (fun q => (q.1, P q 2)) (𝓝 (t, u₀)) (𝓝 (t, s 2)) :=
      (continuous_fst.tendsto (t, u₀)).prodMk_nhds (tendsto_pi_nhds.1 hPlim 2)
    have hP01 : Tendsto (fun q => (q.1, P q 0, P q 1)) (𝓝 (t, u₀)) (𝓝 (t, s 0, s 1)) :=
      (continuous_fst.tendsto (t, u₀)).prodMk_nhds
        ((tendsto_pi_nhds.1 hPlim 0).prodMk_nhds (tendsto_pi_nhds.1 hPlim 1))
    filter_upwards [hP2.eventually ((S 2).eventually_agree (himm 2)),
      hP2.eventually (eventually_isImmersedAt_prod (himm 2)),
      hP01.eventually (eventually_det₃_normal_neg hdet),
      L.eventually_hasDerivAt (hsh 1) (himm 0) (himm 1)
        ((eventually_det₃_normal_neg hdet).mono fun p hp => hp.ne),
      hzero, L.point_continuous] with ⟨τ, u⟩ hag him2 hneg ⟨v, hv, hva, hvb, hvξ⟩ hz hcont hf0 hne
    obtain ⟨S'⟩ := e.exists_sheetData him2
    obtain ⟨D, c, hc, hD, hDη⟩ := S'.side_deriv
    have hq2 : e.shadow τ (P (τ, u) 2) = L.point (τ, u) := (hz hf0).2 2
    have hg : HasDerivAt (fun w => S'.side (τ, L.point (τ, w)))
        (c * ⟪e.normal τ (P (τ, u) 2), v⟫) u := by
      rw [← hDη v]
      rw [hq2] at hD
      exact hD.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_const u τ).prodMk hv)
    set n := fun i => e.normal τ (P (τ, u) i)
    have hkey : det₃ (n 0) (n 1) ξ * ⟪n 2, v⟫ = -det₃ (n 2) (n 1) (n 0) := by
      rw [det₃_mul_inner hva hvb, hvξ, mul_one, det₃_reverse]
    have hw : SignType.sign (c * ⟪n 2, v⟫) = SignType.sign (det₃ (n 2) (n 1) (n 0)) := by
      have h2 : det₃ (n 2) (n 1) (n 0) = (-det₃ (n 0) (n 1) ξ / c) * (c * ⟪n 2, v⟫) := by
        field_simp
        linarith
      have hneg' : 0 < -det₃ (n 0) (n 1) ξ := neg_pos.2 hneg
      rw [h2, sign_mul (-det₃ (n 0) (n 1) ξ / c), sign_pos (div_pos hneg' hc), one_mul]
    have hg0 : S'.side (τ, L.point (τ, u)) = 0 := by rw [← hq2]; exact S'.side_self
    have hL' : Tendsto (fun w => L.point (τ, w)) (𝓝 u) (𝓝 (e.shadow τ (P (τ, u) 2))) := by
      rw [hq2]; exact hv.continuousAt
    have heq : ∀ᶠ w in 𝓝 u, SignType.sign (f (τ, w)) =
        SignType.sign (S'.side (τ, L.point (τ, w))) :=
      (hL'.eventually (hag S')).mono fun w hw => hw.symm
    have hne' : c * ⟪n 2, v⟫ ≠ 0 := fun h0 => by
      rw [h0, sign_zero, eq_comm, sign_eq_zero_iff] at hw
      exact hne hw
    refine ⟨?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hne with h | h <;> simp [tripleSign, sign_neg, sign_pos, h]
    all_goals
      have hslope := hasDerivAt_iff_tendsto_slope.1 hg
    · filter_upwards [nhdsWithin_le_nhds heq, self_mem_nhdsWithin,
        (hslope.mono_left (nhdsWithin_mono u fun w hw => ne_of_gt hw)).eventually
          (Metric.ball_mem_nhds _ (abs_pos.2 hne'))] with w hw1 hw2 hw3
      have hs : SignType.sign (slope (fun w => S'.side (τ, L.point (τ, w))) u w) =
          SignType.sign (c * ⟪n 2, v⟫) := sign_eq_of_dist_lt_abs hw3
      rw [slope_def_field, hg0, sub_zero, div_eq_mul_inv, sign_mul,
        sign_pos (inv_pos.2 (sub_pos.2 hw2)), mul_one, hw] at hs
      rw [hw1, hs]
      rfl
    · filter_upwards [nhdsWithin_le_nhds heq, self_mem_nhdsWithin,
        (hslope.mono_left (nhdsWithin_mono u fun w hw => ne_of_lt hw)).eventually
          (Metric.ball_mem_nhds _ (abs_pos.2 hne'))] with w hw1 hw2 hw3
      have hs : SignType.sign (slope (fun w => S'.side (τ, L.point (τ, w))) u w) =
          SignType.sign (c * ⟪n 2, v⟫) := sign_eq_of_dist_lt_abs hw3
      rw [slope_def_field, hg0, sub_zero, div_eq_mul_inv, sign_mul,
        sign_neg (inv_lt_zero.2 (sub_neg.2 hw2)), hw, mul_neg, mul_one, neg_eq_iff_eq_neg] at hs
      rw [hw1, hs, SignType.coe_neg]
      rfl
  -- the window
  have hfc : ∀ᶠ q in 𝓝 (t, u₀), ContinuousAt f q := by
    have h := (S 2).side_continuous
    rw [hbase 2] at h
    filter_upwards [hL.eventually h, L.point_continuous] with q hq hq'
    exact ContinuousAt.comp hq (continuousAt_fst.prodMk hq')
  have hf₀ : ∀ᶠ u in 𝓝 u₀, f (t, u) = 0 → u = u₀ := by
    have hin : Tendsto (fun u : ℝ => (t, u)) (𝓝 u₀) (𝓝 (t, u₀)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hin.eventually hzero, hin.eventually L.eventually_point,
      (hPlim.comp hin).eventually hiso] with u hu1 hu2 hu3 hu0
    obtain ⟨htr, hs'⟩ := hu1 hu0
    have := hu3 htr
    rw [← hu2.2.2, ← hs' 0]
    show ⟪ξ, e.shadow t ((P ∘ fun u => (t, u)) u 0)⟫ = u₀
    rw [this]
  obtain ⟨η₀, hη₀, hall⟩ := Metric.eventually_nhds_iff.1 ((hzero.and hsign).and
    (hfc.and (L.eventually_point.mono fun q hq => hq.2.2)))
  obtain ⟨η₁, hη₁, hiso₁⟩ := Metric.eventually_nhds_iff.1 hf₀
  set η := min η₀ η₁ / 2 with hηdef
  have hη : 0 < η := half_pos (lt_min hη₀ hη₁)
  have hηle : η < η₀ ∧ η < η₁ := by
    constructor <;> linarith [min_le_left η₀ η₁, min_le_right η₀ η₁, lt_min hη₀ hη₁]
  have hwin : ∀ τ u, |τ - t| < η → u ∈ Icc (u₀ - η) (u₀ + η) → ((f (τ, u) = 0 →
      P (τ, u) ∈ e.triples τ ∧ ∀ i, e.shadow τ (P (τ, u) i) = L.point (τ, u)) ∧
      (f (τ, u) = 0 → det₃ (e.normal τ (P (τ, u) 2)) (e.normal τ (P (τ, u) 1))
          (e.normal τ (P (τ, u) 0)) ≠ 0 →
        e.tripleSign τ (P (τ, u)) ≠ 0 ∧
        (∀ᶠ v in 𝓝[>] u, (SignType.sign (f (τ, v)) : ℤ) = e.tripleSign τ (P (τ, u))) ∧
        ∀ᶠ v in 𝓝[<] u, (SignType.sign (f (τ, v)) : ℤ) = -e.tripleSign τ (P (τ, u)))) ∧
      ContinuousAt f (τ, u) ∧ ⟪ξ, L.point (τ, u)⟫ = u := fun τ u hτ hu => @hall (τ, u) (by
    rw [Prod.dist_eq]
    simp only [Real.dist_eq, max_lt_iff]
    exact ⟨by linarith, abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩)
  have hends : ∀ u ∈ Icc (u₀ - η) (u₀ + η), u ≠ u₀ → f (t, u) ≠ 0 := fun u hu hne h0 =>
    hne (hiso₁ (by rw [Real.dist_eq]; exact abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩) h0)
  have hfa : f (t, u₀ - η) ≠ 0 := hends _ ⟨le_rfl, by linarith⟩ (by linarith)
  have hfb : f (t, u₀ + η) ≠ 0 := hends _ ⟨by linarith, le_rfl⟩ (by linarith)
  have hendsign : ∀ u ∈ ({u₀ - η, u₀ + η} : Set ℝ), ∀ᶠ τ in 𝓝 t,
      SignType.sign (f (τ, u)) = SignType.sign (f (t, u)) := by
    intro u hu
    have hu' : u ∈ Icc (u₀ - η) (u₀ + η) := by rcases hu with rfl | rfl <;> constructor <;> linarith
    have hne : f (t, u) ≠ 0 := by rcases hu with rfl | rfl <;> assumption
    have hc : ContinuousAt (fun τ => f (τ, u)) t :=
      ContinuousAt.comp (g := f) (f := fun τ : ℝ => (τ, u)) (hwin t u (by simpa using hη) hu').2.1
        (continuousAt_id.prodMk continuousAt_const)
    exact (hc.eventually (Metric.ball_mem_nhds _ (abs_pos.2 hne))).mono
      fun τ hτ => sign_eq_of_dist_lt_abs hτ
  obtain ⟨T, hT, W, hW, hTW⟩ := Filter.eventually_prod_iff.1 (nhds_prod_eq (x := t) (y := s) ▸
    (hrev.and (hu.eventually (Metric.ball_mem_nhds (t, u₀) hη))))
  let U : Set (Fin 3 → M) := {p | W p} ∩ {p | p ∈ e.triples t → p = s}
  have hU : U ∈ 𝓝 s := inter_mem hW hiso
  set N := ((SignType.sign (f (t, u₀ + η)) : ℤ) - (SignType.sign (f (t, u₀ - η)) : ℤ)) / 2
  have main : ∀ V ∈ 𝓝 s, V ⊆ U → ∀ᶠ τ in 𝓝 t,
      (∀ p ∈ e.triples τ ∩ V, det₃ (e.normal τ (p 2)) (e.normal τ (p 1)) (e.normal τ (p 0)) ≠ 0) →
        (e.triples τ ∩ V).Finite ∧ ∑ᶠ p ∈ e.triples τ ∩ V, e.tripleSign τ p = N := by
    intro V hV hVU
    have hinV : ∀ᶠ τ in 𝓝 t, ∀ u ∈ Icc (u₀ - η) (u₀ + η), f (τ, u) = 0 → P (τ, u) ∈ V := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
      rcases eq_or_ne u u₀ with rfl | hne
      · exact Filter.mem_of_superset (hPlim hV) fun q hq _ => hq
      · exact ((hwin t u (by simpa using hη) hu).2.1.eventually_ne (hends u hu hne)).mono
          fun q hq h0 => absurd h0 hq
    filter_upwards [hinV, hT, hendsign _ (Or.inl rfl), hendsign _ (Or.inr rfl),
      Metric.ball_mem_nhds t hη] with τ hτV hτT hea heb hτ hdetV
    have hτ' : |τ - t| < η := hτ
    obtain ⟨Z, hZ, hsum⟩ := exists_finset_zeros_sum_sign (f := fun u => f (τ, u))
      (show u₀ - η ≤ u₀ + η by linarith)
      (fun u hu => (ContinuousAt.comp (g := f) (f := fun u : ℝ => (τ, u)) (hwin τ u hτ' hu).2.1
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
      (fun h0 => hfa (by rw [← sign_eq_zero_iff, ← hea, h0, sign_zero]))
      (fun h0 => hfb (by rw [← sign_eq_zero_iff, ← heb, h0, sign_zero]))
      (fun u => e.tripleSign τ (P (τ, u))) fun u hu h0 =>
        (hwin τ u hτ' (Ioo_subset_Icc_self hu)).1.2 h0 (hdetV _
          ⟨((hwin τ u hτ' (Ioo_subset_Icc_self hu)).1.1 h0).1,
            hτV u (Ioo_subset_Icc_self hu) h0⟩)
    have himage : e.triples τ ∩ V = (fun u => P (τ, u)) '' (Z : Set ℝ) := by
      refine Set.ext fun p => ⟨fun ⟨hp, hpV⟩ => ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := hTW hτT (hVU hpV).1
        obtain ⟨hf0, hPp⟩ := h1 hp
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h2
        exact ⟨_, (hZ _).2 ⟨⟨by linarith [(abs_lt.1 h2.2).1], by linarith [(abs_lt.1 h2.2).2]⟩,
          hf0⟩, hPp⟩
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨hu, h0⟩ := (hZ u).1 hu
        exact ⟨((hwin τ u hτ' hu).1.1 h0).1, hτV u hu h0⟩
    have hinj : InjOn (fun u => P (τ, u)) (Z : Set ℝ) := by
      intro u hu u' hu' h
      obtain ⟨hu, h0⟩ := (hZ u).1 hu
      obtain ⟨hu', h0'⟩ := (hZ u').1 hu'
      have h2 := ((hwin τ u hτ' hu).1.1 h0)
      have h3 := ((hwin τ u' hτ' hu').1.1 h0')
      have hpt : ∀ w ∈ Icc (u₀ - η) (u₀ + η), f (τ, w) = 0 → ⟪ξ, L.point (τ, w)⟫ = w :=
        fun w hw _ => (hwin τ w hτ' hw).2.2
      rw [← hpt u hu h0, ← hpt u' hu' h0', ← h2.2 0, ← h3.2 0]
      exact congrArg (fun p : Fin 3 → M => ⟪ξ, e.shadow τ (p 0)⟫) h
    refine ⟨himage ▸ (Z.finite_toSet.image _), ?_⟩
    rw [himage, finsum_mem_image hinj, finsum_mem_coe_finset]
    rw [hea, heb] at hsum
    omega
  refine ⟨U, hU, N, fun hne => ?_, main⟩
  have hsingle : e.triples t ∩ U = {s} := Set.ext fun p => ⟨fun ⟨hp, hpU⟩ => hpU.2 hp,
    fun h => h ▸ ⟨⟨⟨hsinj, hshadow⟩, hl01, hl12⟩, mem_of_mem_nhds hU⟩⟩
  obtain ⟨-, h⟩ := (main U hU Subset.rfl).self_of_nhds (by
    rw [hsingle]; rintro p rfl; exact hne)
  rw [hsingle, finsum_mem_singleton] at h
  exact h.symm

end Family

end SurfaceKnot
