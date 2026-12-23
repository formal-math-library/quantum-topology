/-
Lifts of the cusp discs to the universal cover, along the fans of lifted corners.
-/
import Canon.Lemmas.Skein.RogerYang.Poisson.CuspDiscs
import Canon.Lemmas.Teichmuller.Penner.FanAngle
import Canon.Lemmas.FareySet.IsotopyInvariance

/-!
# Lifts along fans

Over a cusp disc lies a half-plane of logarithms.  Its lift runs into one cusp and crosses the
lifted corners there one after the other: the line of the angle of the `i`-th radius lifts into
the first side of the `i`-th corner of the fan.

## Main statements

* `Skein.RogerYang.Poisson.sideLift_eq`: consecutive corners of a fan share the lift of their side.
* `Skein.RogerYang.Poisson.IsCuspDiscs.exists_fan_lift`: the lift of the half-plane.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FareySet FareySet.IdealTriangulation Surface

noncomputable section

namespace Skein.RogerYang.Poisson

section SideLift

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G X] [SimplyConnectedSpace X] {pr : X → S}
  {cusp : C → Filter X} {E : Type*} {T : FareySet.IdealTriangulation G pr cusp E} {n : ℕ}
  {T₁ : Surface.IdealTriangulation S (Fin n) E} {π : C × C × C → Fin n × Fin 3}

/-- A point of the triangle on the side `k` is the point of that side with its coordinate at the
second end. -/
theorem eq_sideArc {z : idealTriangle} {k : Fin 3} {t : Ioo (0 : ℝ) 1}
    (h2 : (z : Fin 3 → ℝ) (k + 2) = 0) (h1 : (z : Fin 3 → ℝ) (k + 1) = t) : z = sideArc k t := by
  have hs := idealTriangle_sum z.2 k
  refine Subtype.ext (funext fun j => ?_)
  rcases eq_or_eq_add_one_or_eq_add_two k j with rfl | rfl | rfl <;>
    simp [sideArc, sideAt] <;> linarith

/-- The path `ℓ` is a lift of the first side of the corner `q` which runs from the cusp `v` to
the cusp `x`. -/
def IsSideLift (T₁ : Surface.IdealTriangulation S (Fin n) E) (pr : X → S) (cusp : C → Filter X)
    (q : Fin n × Fin 3) (v x : C) (ℓ : Ioo (0 : ℝ) 1 → X) : Prop :=
  Continuous ℓ ∧ (∀ t, pr (ℓ t) = T₁.faceMap q.1 (sideArc q.2 t)) ∧
    Tendsto ℓ (comap Subtype.val (𝓝 0)) (cusp v) ∧ Tendsto ℓ (comap Subtype.val (𝓝 1)) (cusp x)

include T in
/-- Two lifts of one arc which run between the same two cusps are one. -/
theorem lift_unique {v x : C} (hvx : v ≠ x) {ℓ ℓ' : Ioo (0 : ℝ) 1 → X} (hc : Continuous ℓ)
    (hc' : Continuous ℓ') (he : ∀ t, pr (ℓ t) = pr (ℓ' t))
    (h0 : Tendsto ℓ (comap Subtype.val (𝓝 0)) (cusp v))
    (h0' : Tendsto ℓ' (comap Subtype.val (𝓝 0)) (cusp v))
    (h1 : Tendsto ℓ (comap Subtype.val (𝓝 1)) (cusp x))
    (h1' : Tendsto ℓ' (comap Subtype.val (𝓝 1)) (cusp x)) : ℓ = ℓ' := by
  have hq := T.isQuotientCoveringMap
  have := hq.toContinuousConstSMul
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  set t₀ : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  obtain ⟨a, ha⟩ : ∃ a : G, a • ℓ' t₀ = ℓ t₀ := MulAction.mem_orbit_iff.1
    (hq.apply_eq_iff_mem_orbit.1 (he t₀))
  have hsm : ∀ e : X, pr (a • e) = pr e := fun e =>
    hq.apply_eq_iff_mem_orbit.2 (MulAction.mem_orbit e a)
  have heq : ℓ = fun t => a • ℓ' t := hq.isCoveringMap.eq_of_comp_eq hc
    (hc'.const_smul a) (funext fun t => by simp [hsm, he]) t₀ ha.symm
  have hfix : ∀ {c : C} {l : Filter (Ioo (0 : ℝ) 1)} [l.NeBot], Tendsto ℓ l (cusp c) →
      Tendsto ℓ' l (cusp c) → a • c = c := fun {c l} _ h h' => by
    by_contra hne
    have h2 : Tendsto ℓ l (cusp (a • c)) := by
      rw [heq, ← T.map_smul_cusp]
      exact tendsto_map.comp h'
    exact h2.not_tendsto (T.disjoint_cusp (a • c) c hne) h
  have := neBot_comap_zero
  have := neBot_comap_one
  rw [heq, T.eq_one_of_smul_eq a v x hvx (hfix h0 h0') (hfix h1 h1')]
  simp

variable (hπ : IsCornerMap G T.label T₁.side π)

include hπ in
/-- **Consecutive corners share the lift of their side.**  The lift of a face over the second side
of a corner, run backwards, lifts the first side of the next corner. -/
theorem sideLift_eq {v a b c : C} (h : IsCorner T.label v a b) (h' : IsCorner T.label v b c)
    {L : idealTriangle → X} (hLc : Continuous L)
    (hLp : ∀ z, pr (L z) = T₁.faceMap (π (v, a, b)).1 z)
    (hLv : Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (π (v, a, b)).2) (𝓝 1))
      (cusp v))
    (hLb : Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, a, b)).2 + 2)) (𝓝 1))
      (cusp b))
    {ℓ : Ioo (0 : ℝ) 1 → X} (hℓ : IsSideLift T₁ pr cusp (π (v, b, c)) v b ℓ) :
    ℓ = fun t : Ioo (0 : ℝ) 1 => L (sideArc ((π (v, a, b)).2 + 2)
      ⟨1 - (t : ℝ), by constructor <;> linarith [t.2.1, t.2.2]⟩) := by
  set σ : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1 :=
    fun t => ⟨1 - (t : ℝ), by constructor <;> linarith [t.2.1, t.2.2]⟩
  have hσc : Continuous σ := by fun_prop
  obtain ⟨hc, hp, h0, h1⟩ := hℓ
  obtain ⟨hne, hside⟩ := Teichmuller.cornerGlued_of_isCorner hπ.label_eq hπ.rotate hπ.eq_iff h h'
  set f := (π (v, a, b)).1
  set k := (π (v, a, b)).2
  set g := (π (v, b, c)).1
  set l := (π (v, b, c)).2
  have hglue : ∀ t : Ioo (0 : ℝ) 1,
      T₁.faceMap g (sideArc l t) = T₁.faceMap f (sideArc (k + 2) (σ t)) := fun t => by
    refine congrArg T₁.toHomeomorph (IdealRealization.mk_eq_mk_of_glued
      ⟨l, k + 2, hne, hside, ?_, ?_, ?_, ?_⟩)
    all_goals simp [sideArc, sideAt, σ]
  have hswap : ∀ r : ℝ, Tendsto σ (comap Subtype.val (𝓝 r)) (comap Subtype.val (𝓝 (1 - r))) :=
    fun r => tendsto_comap_iff.2 ((tendsto_const_nhds.sub tendsto_id).comp tendsto_comap)
  refine lift_unique (T := T) h'.ne_fst_snd hc (hLc.comp ((continuous_sideArc _).comp hσc))
    (fun t => by rw [hp, hglue]; exact (hLp _).symm) h0 ?_ h1 ?_
  · refine (hLv.comp ?_).comp ((tendsto_comap_iff.2 ((tendsto_comap.const_sub (1 : ℝ))))
      : Tendsto σ (comap Subtype.val (𝓝 0)) (comap Subtype.val (𝓝 (1 - 0))))
    have e := tendsto_sideArc_one (k + 2)
    rw [show k + 2 + 1 = k by omega] at e
    simpa using e
  · refine (hLb.comp ?_).comp (hswap 1)
    simpa using tendsto_sideArc_zero (k + 2)

end SideLift

variable {X : Type*} [TopologicalSpace X] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] [MulAction G X] [SimplyConnectedSpace X] {E : Type*} {n : ℕ}

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar]

/-- The point of the half-plane of logarithms over the angle `θ` at the distance `r`. -/
def logPoint (r θ : ℝ) : ℂ :=
  (Real.log r : ℂ) + (θ : ℂ) * Complex.I

theorem exp_logPoint {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    Complex.exp (logPoint r θ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [logPoint, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]

theorem logPoint_re (r θ : ℝ) : (logPoint r θ).re = Real.log r := by
  simp [logPoint]

/-- The discs leave every compact subset of the surface towards their centres. -/
theorem IsCuspDiscs.tendsto_cocompact [T2Space Sbar] {U : TopologicalSpace.Opens Sbar}
    {o : Manifold.Orientation (𝓡 2) Sbar} {T₁ : Surface.IdealTriangulation U (Fin n) E}
    {D : Fin n × Fin 3 → ℂ → Sbar} {ξ : Fin n × Fin 3 → ℝ × ℝ → idealTriangle}
    (hD : IsCuspDiscs o T₁ D ξ) (q : Fin n × Fin 3) {Λ : ℂ → U}
    (hΛ : ∀ z : ℂ, z.re < 0 → (Λ z : Sbar) = D q (Complex.exp z)) :
    Tendsto Λ (comap Complex.re atBot) (cocompact U) := by
  refine hasBasis_cocompact.tendsto_right_iff.2 fun K hK => ?_
  have h1 : Tendsto (fun z : ℂ => D q (Complex.exp z)) (comap Complex.re atBot) (𝓝 (D q 0)) :=
    ((hD.continuousOn q).continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).tendsto.comp
      Complex.tendsto_exp_comap_re_atBot
  have h2 : (Subtype.val '' K)ᶜ ∈ 𝓝 (D q 0) := (hK.image continuous_subtype_val).isClosed
    |>.isOpen_compl.mem_nhds fun ⟨y, _, hy⟩ => hD.centre_notMem q (hy ▸ y.2)
  filter_upwards [h1 h2, preimage_mem_comap (Iio_mem_atBot 0)] with z hz (hre : z.re < 0)
  exact fun hK => hz ⟨_, hK, hΛ z hre⟩

variable {U : TopologicalSpace.Opens Sbar} {pr : X → U}
  {cusp : C → Filter X} {T : FareySet.IdealTriangulation G pr cusp E}
  {T₁ : Surface.IdealTriangulation U (Fin n) E} {π : C × C × C → Fin n × Fin 3}
  {o : Manifold.Orientation (𝓡 2) Sbar}
  {D : Fin n × Fin 3 → ℂ → Sbar} {ξ : Fin n × Fin 3 → ℝ × ℝ → idealTriangle}

/-- Turning `i` times: the discs of the iterates are the disc turned. -/
theorem IsCuspDiscs.turn_iterate (hD : IsCuspDiscs o T₁ D ξ) (p : Fin n × Fin 3)
    (hper : 0 < Function.minimalPeriod (Teichmuller.cornerSucc T₁) p) (i : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    D ((Teichmuller.cornerSucc T₁)^[i] p) z = D p (Complex.exp
      (((2 * Real.pi * i / Function.minimalPeriod (Teichmuller.cornerSucc T₁) p : ℝ) : ℂ) *
        Complex.I) * z) := by
  induction i generalizing z with
  | zero => simp
  | succ i ih =>
    have hp : p ∈ Function.periodicPts (Teichmuller.cornerSucc T₁) :=
      Function.minimalPeriod_pos_iff_mem_periodicPts.1 hper
    rw [Function.iterate_succ_apply', hD.turn _ z hz, Function.minimalPeriod_apply_iterate hp,
      ih (by simpa [mem_ball_zero_iff, Complex.norm_exp] using hz), ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring_nf

variable (hL : HasFaceLifts pr cusp T.label T₁ π) (hπ : IsCornerMap G T.label T₁.side π)
  (hinn : ∀ i, T.IsInnerEdge i)

include hL hπ hinn in
/-- **The lift of a cusp disc along a fan.** -/
theorem IsCuspDiscs.exists_fan_lift [T2Space Sbar] (hD : IsCuspDiscs o T₁ D ξ) {v x y : C}
    (hc : IsCorner T.label v x y)
    (hper : 0 < Function.minimalPeriod (Teichmuller.cornerSucc T₁) (π (v, x, y))) :
    ∃ (w : ℕ → C) (Λ : ℂ → X) (ℓ : ℕ → Ioo (0 : ℝ) 1 → X), w 0 = x ∧
      (∀ i, IsCorner T.label v (w i) (w (i + 1))) ∧
      (∀ i, π (v, w i, w (i + 1)) = (Teichmuller.cornerSucc T₁)^[i] (π (v, x, y))) ∧
      (∀ i, IsSideLift T₁ pr cusp ((Teichmuller.cornerSucc T₁)^[i] (π (v, x, y))) v (w i) (ℓ i)) ∧
      ContinuousOn Λ {z | z.re < 0} ∧
      (∀ z : ℂ, z.re < 0 → (pr (Λ z) : Sbar) = D (π (v, x, y)) (Complex.exp z)) ∧
      Tendsto Λ (comap Complex.re atBot) (cusp v) ∧
      ∀ (i : ℕ) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1), Λ (logPoint r (2 * Real.pi * i /
          Function.minimalPeriod (Teichmuller.cornerSucc T₁) (π (v, x, y)))) =
        ℓ i ⟨r / 4, by constructor <;> linarith [hr.1, hr.2]⟩ := by
  set succ := Teichmuller.cornerSucc T₁
  set p := π (v, x, y) with hp
  set m := Function.minimalPeriod succ p
  obtain ⟨w, hw0, -, hw, hwπ⟩ :=
    Teichmuller.exists_corner_fan hπ.label_eq hπ.rotate hπ.eq_iff hinn hc
  choose L hLc hLp hLv hLx hLy using fun i => hL v (w i) (w (i + 1)) (hw i)
  simp only [hwπ] at hLp hLv hLx hLy
  set q : ℕ → Fin n × Fin 3 := fun i => succ^[i] p
  set ℓ : ℕ → Ioo (0 : ℝ) 1 → X := fun i t => L i (sideArc (q i).2 t) with hℓdef
  have hℓ : ∀ i, IsSideLift T₁ pr cusp (q i) v (w i) (ℓ i) := fun i =>
    ⟨(hLc i).comp (continuous_sideArc _), fun t => hLp i _,
      (hLv i).comp (tendsto_sideArc_zero _), (hLx i).comp (tendsto_sideArc_one _)⟩
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 hper
  -- the lift of the half-plane
  have hq := T.isQuotientCoveringMap
  set H : Set ℂ := {z | z.re < 0}
  have hmemD : ∀ z ∈ H, D p (Complex.exp z) ∈ U := fun z hz =>
    hD.mem p _ (by rw [mem_ball_zero_iff, Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hz)
      (Complex.exp_ne_zero z)
  set ψ : ℂ → ℂ := fun z => ⟨-Real.exp z.re, z.im⟩ with hψdef
  have hψ : ∀ z, ψ z ∈ H := fun z => neg_neg_iff_pos.2 (Real.exp_pos _)
  have hψc : Continuous ψ :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((Real.continuous_exp.comp Complex.continuous_re).neg.prodMk Complex.continuous_im)
  set τ : ℂ → ℂ := fun z => ⟨Real.log (-z.re), z.im⟩ with hτdef
  have hψτ : ∀ z ∈ H, ψ (τ z) = z := fun z (hz : z.re < 0) => by
    apply Complex.ext
    · simp only [hψdef, hτdef]
      rw [Real.exp_log (neg_pos.2 hz), neg_neg]
    · rfl
  let F : C(ℂ, U) := ⟨fun z => ⟨D p (Complex.exp (ψ z)), hmemD _ (hψ z)⟩,
    ((hD.continuousOn p).comp_continuous (Complex.continuous_exp.comp hψc) fun z => by
      rw [mem_ball_zero_iff, Function.comp_apply, Complex.norm_exp]
      exact Real.exp_lt_one_iff.2 (hψ z)).subtype_mk _⟩
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  set z₀ := logPoint (1 / 2) 0 with hz₀def
  have hz₀ : z₀ ∈ H := by
    change z₀.re < 0
    rw [hz₀def, logPoint_re]
    exact Real.log_neg (by norm_num) (by norm_num)
  have hfirst : ∀ (i : ℕ) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1),
      (pr (ℓ i ⟨r / 4, by constructor <;> linarith [hr.1, hr.2]⟩) : Sbar) =
        D p (Complex.exp (logPoint r (2 * Real.pi * i / m))) := fun i r hr => by
    have e := hD.apply_sector (q i) r hr 0 ⟨le_rfl, zero_le_one⟩
    have hξ : ξ (q i) (r, 0) =
        sideArc (q i).2 ⟨r / 4, by constructor <;> linarith [hr.1, hr.2]⟩ := by
      obtain ⟨h1, h2⟩ := hD.sector_start (q i) r hr
      exact eq_sideArc h2 h1
    rw [hξ] at e
    rw [exp_logPoint hr.1, mul_comm (r : ℂ), ← hD.turn_iterate p hper i (by
      simpa [abs_of_pos hr.1] using hr.2), hℓdef]
    simp only [hLp]
    simpa using e.symm
  obtain ⟨Λ₀, ⟨hΛ₀0, hΛ₀p⟩, -⟩ := hq.isCoveringMap.existsUnique_continuousMap_lifts F (τ z₀)
    (ℓ 0 ⟨1 / 2 / 4, by norm_num⟩) (Subtype.ext (by
      rw [hfirst 0 (1 / 2) h12]
      change _ = D p (Complex.exp (ψ (τ z₀)))
      rw [hψτ z₀ hz₀, hz₀def]
      simp))
  set Λ : ℂ → X := fun z => Λ₀ (τ z)
  have hτc : ContinuousOn τ H := by
    refine Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (ContinuousOn.prodMk ?_
      Complex.continuous_im.continuousOn)
    exact Complex.continuous_re.neg.continuousOn.log fun z (hz : z.re < 0) => (neg_pos.2 hz).ne'
  have hΛc : ContinuousOn Λ H := Λ₀.continuous.comp_continuousOn hτc
  have hΛp : ∀ z, z.re < 0 → (pr (Λ z) : Sbar) = D p (Complex.exp z) := fun z hz => by
    change (pr (Λ₀ (τ z)) : Sbar) = _
    rw [show pr (Λ₀ (τ z)) = F (τ z) from congrFun hΛ₀p (τ z)]
    simp [F, hψτ z hz]
  -- line after line, sector after sector
  have hline : ∀ (i : ℕ) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1), Λ (logPoint r (2 * Real.pi * i / m)) =
      ℓ i ⟨r / 4, by constructor <;> linarith [hr.1, hr.2]⟩ := by
    have hlog : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ θ, (logPoint r θ).re < 0 := fun r hr θ => by
      rw [logPoint_re]
      exact Real.log_neg hr.1 hr.2
    have hcont : ∀ θ : ℝ → ℝ, Continuous θ → ContinuousOn
        (fun z : ℝ × ℝ => logPoint z.1 (θ z.2)) (Ioo (0 : ℝ) 1 ×ˢ univ) := fun θ hθ => by
      refine ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_fst.log fun z hz => hz.1.1.ne'))).add ?_
      exact ((Complex.continuous_ofReal.comp (hθ.comp continuous_snd)).mul
        continuous_const).continuousOn
    intro i
    induction i with
    | zero =>
      have hh : ∀ r : Ioo (0 : ℝ) 1, ((r : ℝ) / 4) ∈ Ioo (0 : ℝ) 1 := fun r =>
        ⟨by linarith [r.2.1], by linarith [r.2.2]⟩
      have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
      have heq : (fun r : Ioo (0 : ℝ) 1 => Λ (logPoint r (2 * Real.pi * (0 : ℕ) / m))) =
          fun r : Ioo (0 : ℝ) 1 => ℓ 0 ⟨(r : ℝ) / 4, hh r⟩ := by
        refine hq.isCoveringMap.eq_of_comp_eq (hΛc.comp_continuous ?_ fun r => hlog r r.2 _)
          ((hℓ 0).1.comp (by fun_prop)) (funext fun r => Subtype.ext ?_) ⟨1 / 2, h12⟩ ?_
        · exact (hcont (fun _ => 2 * Real.pi * (0 : ℕ) / m) continuous_const).comp_continuous
            (f := fun r : Ioo (0 : ℝ) 1 => ((r : ℝ), (0 : ℝ))) (by fun_prop)
            fun r => ⟨r.2, trivial⟩
        · simp only [Function.comp_apply]
          rw [hΛp _ (hlog r r.2 _), hfirst 0 r r.2]
        · simpa [Λ, hz₀def] using hΛ₀0
      exact fun r hr => congrFun heq ⟨r, hr⟩
    | succ i ih =>
      intro r hr
      set θ : ℝ → ℝ := fun u => 2 * Real.pi * (i + u) / m
      have hsec : EqOn (fun z : ℝ × ℝ => Λ (logPoint z.1 (θ z.2))) (fun z => L i (ξ (q i) z))
          (Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
        refine hq.isCoveringMap.eqOn_of_comp_eqOn (isPreconnected_Ioo.prod isPreconnected_Icc)
          (hΛc.comp ((hcont θ (by fun_prop)).mono (prod_mono le_rfl (subset_univ _)))
            fun z hz => hlog _ hz.1 _)
          ((hLc i).comp_continuousOn (hD.continuousOn_sector _)) (fun z hz => Subtype.ext ?_)
          (mk_mem_prod h12 (left_mem_Icc.2 zero_le_one)) ?_
        · simp only [Function.comp_apply, hLp]
          rw [hΛp _ (hlog _ hz.1 _), ← hD.apply_sector (q i) z.1 hz.1 z.2 hz.2,
            hD.turn_iterate p hper i (by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz.1.1]
              exact hz.1.2), exp_logPoint hz.1.1,
            Function.minimalPeriod_apply_iterate
              (Function.minimalPeriod_pos_iff_mem_periodicPts.1 hper)]
          rw [mul_left_comm, ← Complex.exp_add]
          congr 3
          simp only [θ, m]
          push_cast
          ring
        · have e := ih (1 / 2) h12
          simp only [θ, add_zero]
          rw [e, hℓdef]
          obtain ⟨h1, h2⟩ := hD.sector_start (q i) (1 / 2) h12
          exact (congrArg (L i) (eq_sideArc (t := ⟨1 / 2 / 4, by norm_num⟩) h2 h1)).symm
      have e := hsec (mk_mem_prod hr (right_mem_Icc.2 zero_le_one))
      simp only [θ] at e
      push_cast
      rw [e]
      have hshare := sideLift_eq hπ (hw i) (hw (i + 1)) (hLc i)
        (fun z => by rw [hwπ]; exact hLp i z)
        (by rw [hwπ]; exact hLv i) (by rw [hwπ]; exact hLy i)
        (by rw [hwπ]; exact hℓ (i + 1))
      rw [congrFun hshare]
      simp only [hwπ]
      obtain ⟨h1, h2⟩ := hD.sector_end (q i) r hr
      have hs := idealTriangle_sum (ξ (q i) (r, 1)).2 (q i).2
      refine congrArg (L i) (eq_sideArc ?_ ?_)
      · rw [show (q i).2 + 2 + 2 = (q i).2 + 1 by omega]
        exact h1
      · rw [show (q i).2 + 2 + 1 = (q i).2 by omega]
        change _ = 1 - r / 4
        linarith
  refine ⟨w, Λ, ℓ, hw0, hw, hwπ, hℓ, hΛc, hΛp, ?_, hline⟩
  -- the cusp
  have hlim : Tendsto (fun z => pr (Λ z)) (comap Complex.re atBot) (cocompact U) :=
    hD.tendsto_cocompact p hΛp
  have : (comap Complex.re atBot).NeBot := comap_neBot fun s hs =>
    let ⟨a, ha⟩ := Filter.nonempty_of_mem hs
    ⟨a, by simpa using ha⟩
  obtain ⟨c, hcle⟩ := T.exists_le_cusp (map Λ (comap Complex.re atBot)) inferInstance
    (tendsto_map'_iff.2 hlim) (fun A hA => by
      obtain ⟨s, hs, hsub⟩ := mem_comap.1 (mem_map.1 hA)
      obtain ⟨a, ha⟩ := mem_atBot_sets.1 hs
      refine ⟨Λ '' {z : ℂ | z.re < min a 0}, ?_, ?_, ?_⟩
      · exact image_mem_map (preimage_mem_comap (Iio_mem_atBot _))
      · rintro _ ⟨z, hz, rfl⟩
        exact hsub (ha _ (le_of_lt (lt_of_lt_of_le hz (min_le_left _ _))))
      · exact (convex_halfSpace_re_lt _).isPreconnected.image Λ
          (hΛc.mono fun z (hz : z.re < min a 0) => lt_of_lt_of_le hz (min_le_right _ _)))
  suffices c = v from this ▸ hcle
  by_contra hne
  -- along the first line the lift runs into the cusp of the corner
  have := neBot_comap_zero
  set g : Ioo (0 : ℝ) 1 → ℂ := fun r => logPoint r (2 * Real.pi * (0 : ℕ) / m)
  have hg : Tendsto g (comap Subtype.val (𝓝 0)) (comap Complex.re atBot) := by
    refine tendsto_comap_iff.2 ?_
    simp only [Function.comp_def, g, logPoint_re]
    refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_comap, Eventually.of_forall fun r => r.2.1⟩)
  set s : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1 :=
    fun r => ⟨(r : ℝ) / 4, by constructor <;> linarith [r.2.1, r.2.2]⟩
  have hs : Tendsto s (comap Subtype.val (𝓝 0)) (comap Subtype.val (𝓝 0)) := by
    refine tendsto_comap_iff.2 ?_
    simpa [s, Function.comp_def] using
      ((tendsto_id (x := 𝓝 (0 : ℝ))).div_const (4 : ℝ)).comp
        (tendsto_comap (f := (Subtype.val : Ioo (0 : ℝ) 1 → ℝ)))
  have e : Λ ∘ g = ℓ 0 ∘ s := funext fun r => hline 0 r r.2
  have h1 := (show Tendsto Λ (comap Complex.re atBot) (cusp c) from hcle).comp hg
  rw [e] at h1
  exact h1.not_tendsto (T.disjoint_cusp c v hne) ((hℓ 0).2.2.1.comp hs)

end Skein.RogerYang.Poisson
