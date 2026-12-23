import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Levels

/-!
# Transport for Kähler potentials

Along a path in the base of a tame family, and for a Kähler potential that depends on parameters,
there are flows of the whole space that carry members to members and follow the rescaled transport
of the potential on a sublevel set which is compact over the path.  They multiply the one-form of
the potential by `exp (-σ t)`, up to differentials.

## Main definitions and results

* `KahlerPotential.IsEvolution`: the flows and their properties.
* `KahlerPotential.exists_isEvolution`: they exist.
* `KahlerPotential.IsEvolution.exists_primitive`: they are exact.
-/

open EmbeddedKahler Function Set Filter Topology SeidelSmith SeidelSmith.Transport
open scoped ContDiff InnerProductSpace

noncomputable section

namespace KahlerPotential

/-- A curve that stays at zero as soon as it is there does so on an interval. -/
theorem eqOn_zero_of_hasDerivAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ℝ → W}
    (hg : Continuous g) {J : Set ℝ} (hJ : IsPreconnected J)
    (h : ∀ t ∈ J, g t = 0 → ∀ᶠ s in 𝓝 t, HasDerivAt g 0 s) {r s : ℝ} (hr : r ∈ J) (h0 : g r = 0)
    (hs : s ∈ J) : g s = 0 := by
  have hint : ∀ t ∈ J, g t = 0 → t ∈ interior {t | g t = 0} := fun t ht h1 => by
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h t ht h1)
    refine mem_interior.2 ⟨Metric.ball t ε, fun x hx => ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hε⟩
    exact (Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t ε).isPreconnected
      (fun x hx => (hb x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hb x hx).deriv) hx (Metric.mem_ball_self hε)).trans h1
  change s ∈ {t | g t = 0}
  exact interior_subset (hJ.subset_left_of_subset_union (u := interior {t | g t = 0})
    (v := {t | g t ≠ 0}) isOpen_interior (isOpen_ne_fun hg continuous_const)
    (disjoint_left.2 fun t h1 h2 => h2 (interior_subset h1 : t ∈ {t | g t = 0}))
    (fun t ht => (eq_or_ne (g t) 0).imp (hint t ht) id) ⟨r, hr, hint r hr h0⟩ hs)

variable {B W : Type*} {E Q : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- For parameters `q` in `S` and times `r`, `s` in `J` the map `φ q r s` is the transport from the
time `r` to the time `s` along the path `b (q, ·)` of the base, for the potential `Φ q` and with the
rescaling `σ q`, as long as the potential is at most `a`.  It is a smooth family of diffeomorphisms
of the whole space that carry members to members. -/
structure IsEvolution (G : B × E → W) (b : Q × ℝ → B) (Φ : Q → E → ℝ) (σ : Q → ℝ) (a : ℝ)
    (S : Set Q) (J : Set ℝ) (φ : Q → ℝ → ℝ → E → E) : Prop where
  contDiff : ContDiff ℝ ∞ fun p : Q × ℝ × ℝ × E => φ p.1 p.2.1 p.2.2.1 p.2.2.2
  self : ∀ q r y, φ q r r y = y
  comp : ∀ q r s t y, φ q s t (φ q r s y) = φ q r t y
  mem : ∀ q ∈ S, ∀ r ∈ J, ∀ s ∈ J, ∀ y ∈ level G (b (q, r)), φ q r s y ∈ level G (b (q, s))
  velocity : ∀ q ∈ S, ∀ r ∈ J, ∀ s ∈ J, ∀ y ∈ level G (b (q, r)), Φ q (φ q r s y) ≤ a →
    ∀ v, slope G (b (q, s), φ q r s y) v = 0 →
      kahlerForm (Φ q) (φ q r s y) (deriv (fun t => φ q r t y) s) v +
        σ q * liouvilleForm (Φ q) (φ q r s y) v = 0
  unique : ∀ q ∈ S, ∀ r s, Icc r s ⊆ J → ∀ u,
    IsTransportLine (Φ q) (fun t => level G (b (q, t))) (σ q) u (Icc r s) →
      (∀ t ∈ Icc r s, Φ q (u t) ≤ a) → ∀ t ∈ Icc r s, u t = φ q r t (u r)

section Smooth

variable {G : B × E → W} {b : Q × ℝ → B} {Φ : Q → E → ℝ} {σ : Q → ℝ} {a : ℝ} {S : Set Q} {J : Set ℝ}
  {φ : Q → ℝ → ℝ → E → E} (hφ : IsEvolution G b Φ σ a S J φ) (q : Q) (r s : ℝ)
include hφ
omit [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem IsEvolution.hasDerivAt (y : E) :
    HasDerivAt (fun t => φ q r t y) (deriv (fun t => φ q r t y) s) s :=
  ((hφ.contDiff.comp (f := fun t : ℝ => (q, r, t, y)) (by fun_prop)).differentiable (by simp)
    s).hasDerivAt

theorem IsEvolution.differentiable : Differentiable ℝ (φ q r s) :=
  (hφ.contDiff.comp (f := fun y : E => (q, r, s, y)) (by fun_prop)).differentiable (by simp)

end Smooth

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] [FiniteDimensional ℝ B]
  [FiniteDimensional ℝ Q] {G : B × E → W} {O : Set B} {b : Q × ℝ → B} {Φ : Q → E → ℝ} {σ : Q → ℝ}
  {a : ℝ} {S : Set Q} {J : Set ℝ}

/-- **The field of the transport.**  There is a smooth field of linear growth that keeps the
equation of the family near its members over the path and is the field of the rescaled transport
where the potential is at most `a`. -/
theorem exists_transportField (h : IsTameFamily G O) (hb : ContDiff ℝ ∞ b) (hσ : ContDiff ℝ ∞ σ)
    (hΦ : ContDiff ℝ ∞ (uncurry Φ)) (hpos : ∀ q ∈ S, IsKahlerPotential (Φ q)) (hS : IsCompact S)
    (hJ : IsCompact J) (hbO : ∀ q ∈ S, ∀ s ∈ J, b (q, s) ∈ O)
    (hc : IsCompact {p : Q × E | p.1 ∈ S ∧ Φ p.1 p.2 ≤ a}) :
    ∃ (X : (Q × ℝ) × E → E) (N : Set (B × E)) (C : Q × ℝ → ℝ), ContDiff ℝ ∞ X ∧ IsOpen N ∧
      Continuous C ∧ (∀ p y, ‖X (p, y)‖ ≤ C p * (1 + ‖y‖)) ∧
      (∀ q ∈ S, ∀ s ∈ J, ∀ y ∈ level G (b (q, s)), (b (q, s), y) ∈ N) ∧
      (∀ p y, (b p, y) ∈ N → fderiv ℝ G (b p, y) (fderiv ℝ b p (0, 1), X (p, y)) = 0) ∧
      ∀ q ∈ S, ∀ s ∈ J, ∀ y ∈ level G (b (q, s)), Φ q y ≤ a → ∀ v, slope G (b (q, s), y) v = 0 →
        kahlerForm (Φ q) y (X ((q, s), y)) v + σ q * liouvilleForm (Φ q) y v = 0 := by
  have hK : IsCompact (b '' S ×ˢ J) := (hS.prod hJ).image hb.continuous
  have hKO : b '' S ×ˢ J ⊆ O := image_subset_iff.2 fun p hp => hbO _ hp.1 _ hp.2
  obtain ⟨Λ, Z, N, C, hL, hC, hΛ, -, hN⟩ := h.exists_isLift hK hKO
  obtain ⟨η, Ω, hη, hΩ, hηΦ, -, hΩΦ⟩ := exists_contDiff_kahlerForm hΦ
  have hdb : ContDiff ℝ ∞ fun p : Q × ℝ => fderiv ℝ b p (0, 1) :=
    (hb.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hbp : ContDiff ℝ ∞ fun p : (Q × ℝ) × E => (b p.1, p.2) :=
    (hb.comp contDiff_fst).prodMk contDiff_snd
  have hqp : ContDiff ℝ ∞ fun p : (Q × ℝ) × E => (p.1.1, p.2) :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  let X₀ : (Q × ℝ) × E → E := fun p => Λ (b p.1, p.2) (fderiv ℝ b p.1 (0, 1))
  have hX₀ : ContDiff ℝ ∞ X₀ := (hL.contDiff_lift.comp hbp).clm_apply (hdb.comp contDiff_fst)
  -- the field in the fibres that corrects the lift
  have hT := isCompact_sublevel h.contDiff.continuous hb.continuous hJ hc
  obtain ⟨U, R, hU, hTU, hR, hRU⟩ := exists_fibreField
    (A := fun p : (Q × ℝ) × E => slope G (b p.1, p.2)) (Ω := fun p => Ω (p.1.1, p.2))
    (ℓ := fun p => Ω (p.1.1, p.2) (X₀ p) + σ p.1.1 • η (p.1.1, p.2))
    ((contDiff_slope h.contDiff h.differentiable).comp hbp) (hΩ.comp hqp)
    (((hΩ.comp hqp).clm_apply hX₀).add
      ((hσ.comp (contDiff_fst.comp contDiff_fst)).smul (hη.comp hqp)))
    (fun p (hp : p ∈ {p : (Q × ℝ) × E | (p.1.1 ∈ S ∧ Φ p.1.1 p.2 ≤ a) ∧ p.1.2 ∈ J ∧
      p.2 ∈ level G (b p.1)}) => h.surjective _ (hbO _ hp.1.1 _ hp.2.1) _ hp.2.2)
    fun p hp v _ hv => by
      rw [hΩΦ]
      exact (hpos _ hp.1.1).pos _ _ hv
  obtain ⟨χ, hχ, hχc, hχU, hχ1⟩ := exists_cutoff hU hT hTU
  have hχR : ContDiff ℝ ∞ fun p => χ p • R p := contDiff_smul_of_tsupport_subset hU hχ hχU hR
  obtain ⟨M, hM⟩ := hχR.continuous.bounded_above_of_compact_support hχc.smul_right
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨fun p => X₀ p - χ p • R p, N, fun p => C * ‖fderiv ℝ b p (0, 1)‖ + M, hX₀.sub hχR,
    hL.isOpen, by fun_prop, fun p y => ?_,
    fun q hq s hs => hN _ (mem_image_of_mem b (mk_mem_prod hq hs)), fun p y hp => ?_,
    fun q hq s hs y hy hya v hv => ?_⟩
  · have h1 := ((Λ (b p, y)).le_opNorm (fderiv ℝ b p (0, 1))).trans
      (mul_le_mul_of_nonneg_right (hΛ (b p, y)) (norm_nonneg _))
    refine (norm_sub_le _ _).trans ((add_le_add h1 (hM (p, y))).trans ?_)
    nlinarith [norm_nonneg y]
  · have h1 : slope G (b p, y) (χ (p, y) • R (p, y)) = 0 := by
      by_cases hq : (p, y) ∈ U
      · rw [← Complex.coe_smul, map_smul, (hRU _ hq).1, smul_zero]
      · rw [image_eq_zero_of_notMem_tsupport fun h1 => hq (hχU h1), zero_smul, map_zero]
    have h2 : ((fderiv ℝ b p (0, 1), X₀ (p, y) - χ (p, y) • R (p, y)) : B × E) =
      (fderiv ℝ b p (0, 1), X₀ (p, y)) - (0, χ (p, y) • R (p, y)) := by simp
    rw [h2, map_sub, fderiv_inr h.contDiff h.differentiable, h1, sub_zero]
    exact hL.fderiv_lift _ hp _
  · have h1 := (hRU ((q, s), y) (hTU ⟨⟨hq, hya⟩, hs, hy⟩)).2 v hv
    beta_reduce
    rw [← hΩΦ, ← hηΦ, hχ1.self_of_nhdsSet ((q, s), y) ⟨⟨hq, hya⟩, hs, hy⟩, one_smul, map_sub,
      sub_apply, h1]
    simp

/-- **Evolutions exist.** -/
theorem exists_isEvolution (h : IsTameFamily G O) (hb : ContDiff ℝ ∞ b) (hσ : ContDiff ℝ ∞ σ)
    (hΦ : ContDiff ℝ ∞ (uncurry Φ)) (hpos : ∀ q ∈ S, IsKahlerPotential (Φ q)) (hS : IsCompact S)
    (hJ : IsCompact J) (hJ' : J.OrdConnected) (hbO : ∀ q ∈ S, ∀ s ∈ J, b (q, s) ∈ O)
    (hc : IsCompact {p : Q × E | p.1 ∈ S ∧ Φ p.1 p.2 ≤ a}) : ∃ φ, IsEvolution G b Φ σ a S J φ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨X, N, C, hX, hN, hC, hXC, hNJ, hXG, hXΦ⟩ :=
    exists_transportField h hb hσ hΦ hpos hS hJ hbO hc
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘc⟩ := exists_drivenFlow ((0, 1) : Q × ℝ) hX hC hXC
  have hG := h.contDiff
  let φ : Q → ℝ → ℝ → E → E := fun q r s y => Θ (s - r) (q, r) y
  have hφ : ContDiff ℝ ∞ fun p : Q × ℝ × ℝ × E => φ p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    hΘ.comp (f := fun p : Q × ℝ × ℝ × E => (p.2.2.1 - p.2.1, (p.1, p.2.1), p.2.2.2)) (by fun_prop)
  have hmove : ∀ (q : Q) (r s : ℝ), (q, r) + (s - r) • ((0, 1) : Q × ℝ) = (q, s) := fun q r s => by
    simp
  have hder : ∀ q r s y, HasDerivAt (fun t => φ q r t y) (X ((q, s), φ q r s y)) s :=
    fun q r s y => by
      have h1 := (hΘd (s - r) (q, r) y).comp_sub_const s r
      rwa [hmove] at h1
  have hβ : ∀ q t, HasDerivAt (fun t => b (q, t)) (fderiv ℝ b (q, t) (0, 1)) t := fun q t =>
    HasFDerivAt.comp_hasDerivAt_of_eq t (hb.differentiable (by simp) (q, t)).hasFDerivAt
      ((hasDerivAt_const t q).prodMk (hasDerivAt_id t)) rfl
  have hmem : ∀ q ∈ S, ∀ r ∈ J, ∀ s ∈ J, ∀ y ∈ level G (b (q, r)),
      φ q r s y ∈ level G (b (q, s)) := fun q hq r hr s hs y hy => by
    have h1 : Continuous fun t => (b (q, t), φ q r t y) := continuous_iff_continuousAt.2 fun t =>
      (hβ q t).continuousAt.prodMk (hder q r t y).continuousAt
    refine eqOn_zero_of_hasDerivAt (g := fun t => G (b (q, t), φ q r t y))
      (hG.continuous.comp h1) hJ'.isPreconnected (fun t ht h2 => ?_) hr ?_ hs
    · filter_upwards [h1.continuousAt.eventually (hN.mem_nhds (hNJ q hq t ht _ h2))] with s hs
      exact (HasFDerivAt.comp_hasDerivAt_of_eq s
        (hG.differentiable (by simp) (b (q, s), φ q r s y)).hasFDerivAt
        ((hβ q s).prodMk (hder q r s y)) rfl).congr_deriv (hXG _ _ hs)
    · simpa [φ, hΘ0] using show G (b (q, r), y) = 0 from hy
  refine ⟨φ, hφ, fun q r y => by simp [φ, hΘ0], fun q r s t y => ?_, hmem,
    fun q hq r hr s hs y hy hya v hv => ?_, fun q hq r s hrs u hu hua t ht => ?_⟩
  · have h1 := hΘc (t - s) (s - r) (q, r) y
    rw [hmove, sub_add_sub_cancel] at h1
    exact h1.symm
  · rw [(hder q r s y).deriv]
    exact hXΦ q hq s hs _ (hmem q hq r hr s hs y hy) hya v hv
  · rcases eq_or_lt_of_le (ht.1.trans ht.2) with rfl | hlt
    · obtain rfl : t = r := le_antisymm ht.2 ht.1
      simp [φ, hΘ0]
    obtain ⟨-, Ω, -, -, -, -, hΩ⟩ := exists_contDiff_kahlerForm hΦ
    -- the velocity of a line is that of the flow
    have hvel : ∀ x ∈ Icc r s, HasDerivWithinAt u (X ((q, x), u x)) (Icc r s) x := fun x hx => by
      obtain ⟨hux, V, hV, ho⟩ := hu x hx
      refine hV.congr_deriv (sub_eq_zero.1 (by_contra fun h0 => ?_))
      have h1 : slope G (b (q, x), u x) (V - X ((q, x), u x)) = 0 := by
        rw [← fderiv_inr hG h.differentiable, show ((0, V - X ((q, x), u x)) : B × E) =
          (fderiv ℝ b (q, x) (0, 1), V) - (fderiv ℝ b (q, x) (0, 1), X ((q, x), u x)) from by simp,
          map_sub, hXG _ _ (hNJ q hq x (hrs hx) _ hux), sub_zero]
        exact fderiv_velocity hG (uniqueDiffOn_Icc hlt x hx) hx (fun t ht => (hu t ht).1)
          (hβ q x).hasDerivWithinAt hV
      have h2 : slope G (b (q, x), u x) (Complex.I • (V - X ((q, x), u x))) = 0 := by
        rw [map_smul, h1, smul_zero]
      have h3 := ho _ ((h.mem_tangent_iff (hbO q hq x (hrs hx)) hux _).2 h2)
      have h4 := hXΦ q hq x (hrs hx) _ hux (hua x hx) _ h2
      refine ((hpos q hq).pos (u x) _ h0).ne' ?_
      rw [← hΩ] at h3 h4 ⊢
      rw [map_sub, sub_apply]
      linarith
    have h1 := FlowOrbit.eqOn_of_hasDerivWithinAt
      (F := fun p : ℝ × E => ((1 : ℝ), X ((q, p.1), p.2))) (f := fun x => (x, u x))
      (g := fun x => (x, φ q r x (u r))) (a := r) (b := s) (c := r)
      (contDiff_const.prodMk ((hX.of_le (by simp)).comp (by fun_prop))) ⟨le_rfl, hlt.le⟩
      (fun x hx => (hasDerivWithinAt_id x _).prodMk (hvel x hx))
      (fun x _ => (hasDerivWithinAt_id x _).prodMk (hder q r x (u r)).hasDerivWithinAt)
      (by simp [φ, hΘ0])
    exact congrArg Prod.snd (h1 ht)

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ Q] in
/-- The paths of an evolution are lines as long as the potential is at most `a`. -/
theorem IsEvolution.isTransportLine {φ : Q → ℝ → ℝ → E → E} (hφ : IsEvolution G b Φ σ a S J φ)
    (h : IsTameFamily G O) {q : Q} (hq : q ∈ S) (hbO : ∀ s ∈ J, b (q, s) ∈ O) {r : ℝ} (hr : r ∈ J)
    {y : E} (hy : y ∈ level G (b (q, r))) (ha : ∀ s ∈ J, Φ q (φ q r s y) ≤ a) :
    IsTransportLine (Φ q) (fun t => level G (b (q, t))) (σ q) (fun t => φ q r t y) J := by
  intro s hs
  have hm := hφ.mem q hq r hr s hs y hy
  exact ⟨hm, _, (hφ.hasDerivAt q r s y).hasDerivWithinAt, fun w hw =>
    hφ.velocity q hq r hr s hs y hy (ha s hs) w ((h.mem_tangent_iff (hbO s hs) hm w).1 hw)⟩

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ Q] in
/-- **The transport is exact.**  At points whose paths stay where the potential is at most `a` it
preserves the one-form of the potential, up to a factor and differentials of functions that are
smooth in all variables. -/
theorem IsEvolution.exists_primitive {φ : Q → ℝ → ℝ → E → E} (hφ : IsEvolution G b Φ σ a S J φ)
    (h : IsTameFamily G O) (hσ : ContDiff ℝ ∞ σ) (hΦ : ContDiff ℝ ∞ (uncurry Φ))
    (hJ : J.OrdConnected) (hbO : ∀ q ∈ S, ∀ s ∈ J, b (q, s) ∈ O) :
    ∃ κ : Q → ℝ → ℝ → E → ℝ, ContDiff ℝ ∞ (fun p : Q × ℝ × ℝ × E => κ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      ∀ q ∈ S, ∀ r ∈ J, ∀ s ∈ J, ∀ y ∈ level G (b (q, r)), (∀ t ∈ uIcc r s, Φ q (φ q r t y) ≤ a) →
        ∀ v, slope G (b (q, r), y) v = 0 →
          Real.exp (σ q * (s - r)) * liouvilleForm (Φ q) (φ q r s y) (fderiv ℝ (φ q r s) y v) -
            liouvilleForm (Φ q) y v = fderiv ℝ (κ q r s) y v := by
  obtain ⟨η, Ω, hη, -, hηΦ, hηΩ, hΩ⟩ := exists_contDiff_kahlerForm hΦ
  -- the points of the paths, with times from zero to one
  let u : Q × ℝ × ℝ → E × ℝ → E := fun p z => φ p.1 p.2.1 (p.2.1 + z.2 * (p.2.2 - p.2.1)) z.1
  have hu : ContDiff ℝ ∞ (uncurry u) := hφ.contDiff.comp (f := fun z : (Q × ℝ × ℝ) × E × ℝ =>
    (z.1.1, z.1.2.1, z.1.2.1 + z.2.2 * (z.1.2.2 - z.1.2.1), z.2.1)) (by fun_prop)
  let H : Q × ℝ × ℝ → E × ℝ → E →L[ℝ] ℝ := fun p z =>
    Real.exp (σ p.1 * (z.2 * (p.2.2 - p.2.1))) • η (p.1, u p z)
  have hH : ContDiff ℝ ∞ (uncurry H) := ContDiff.smul
    (Real.contDiff_exp.comp ((hσ.comp (contDiff_fst.comp contDiff_fst)).mul (by fun_prop)))
    (hη.comp ((contDiff_fst.comp contDiff_fst).prodMk hu))
  have hκ : ContDiff ℝ ∞ fun p : (Q × ℝ × ℝ) × E =>
      ∫ x in (0 : ℝ)..1, H p.1 (p.2, x) (fderiv ℝ (u p.1) (p.2, x) (0, 1)) :=
    contDiff_intervalIntegral_of_contDiff
      (ψ := fun (p : (Q × ℝ × ℝ) × E) x => H p.1 (p.2, x) (fderiv ℝ (u p.1) (p.2, x) (0, 1))) <| by
      have h1 : ContDiff ℝ ∞ fun z : ((Q × ℝ × ℝ) × E) × ℝ => (z.1.2, z.2) := by fun_prop
      have h2 : ContDiff ℝ ∞ (uncurry fun z : ((Q × ℝ × ℝ) × E) × ℝ => u z.1.1) :=
        hu.comp (f := fun z : (((Q × ℝ × ℝ) × E) × ℝ) × E × ℝ => (z.1.1.1, z.2)) (by fun_prop)
      exact (hH.comp ((contDiff_fst.comp contDiff_fst).prodMk h1)).clm_apply
        ((h2.fderiv h1 (by simp)).clm_apply contDiff_const)
  refine ⟨fun q r s y => ∫ x in (0 : ℝ)..1,
      H (q, r, s) (y, x) (fderiv ℝ (u (q, r, s)) (y, x) (0, 1)),
    hκ.comp (f := fun p : Q × ℝ × ℝ × E => ((p.1, p.2.1, p.2.2.1), p.2.2.2)) (by fun_prop),
    fun q hq r hr s hs y hy ha v hv => ?_⟩
  have hu' : ContDiff ℝ ∞ (u (q, r, s)) := hu.comp (contDiff_prodMk_right _)
  have hud := hu'.differentiable (by simp)
  have huv : ∀ x, fderiv ℝ (u (q, r, s)) (y, x) (v, 0) = fderiv ℝ (φ q r (r + x * (s - r))) y v :=
    fun x => FurtherTheory.Faithful.fderiv_left (hud _) v
  have hut : ∀ x, fderiv ℝ (u (q, r, s)) (y, x) (0, 1) =
      (s - r) • deriv (fun t => φ q r t y) (r + x * (s - r)) := fun x => by
    exact ((hud _).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x y).prodMk (hasDerivAt_id x))).unique (((hφ.hasDerivAt q r _ y).scomp x
        (((hasDerivAt_id x).mul_const (s - r)).const_add r)).congr_deriv (by rw [one_mul]; rfl))
  have h1 := oneForm_sub_eq_fderiv_integral (η := H (q, r, s)) (p := y) (w := v)
    (fun _ _ => (hH.comp (contDiff_prodMk_right (q, r, s))).contDiffAt)
    (fun _ _ => hu'.contDiffAt) fun x hx => by
    have ht : r + x * (s - r) ∈ uIcc r s :=
      (convex_uIcc r s).add_smul_sub_mem left_mem_uIcc right_mem_uIcc hx
    have htJ := hJ.uIcc_subset hr hs ht
    have h2 : HasFDerivAt (H (q, r, s)) _ (y, x) :=
      ((((hasDerivAt_id x).mul_const (s - r)).const_mul (σ q)).exp.comp_hasFDerivAt (y, x)
        hasFDerivAt_snd).smul ((hη.differentiable (by simp)
          (q, u (q, r, s) (y, x))).hasFDerivAt.comp (y, x)
            ((hasFDerivAt_const q _).prodMk (hud _).hasFDerivAt))
    have h3 := (h.isRegularFibre (hbO q hq r hr)).fderiv_map_eq_zero
      (h.isRegularFibre (hbO q hq _ htJ)) (hφ.differentiable q r _ y)
      (eventually_nhdsWithin_of_forall fun z hz => hφ.mem q hq r hr _ htJ z hz) hy hv
    have h4 := hφ.velocity q hq r hr _ htJ y hy (ha _ ht) _ h3
    rw [← hΩ, hηΩ, ← hηΦ] at h4
    have h5 : ∀ (z : E) (X : E), fderiv ℝ η (q, z) (0, (s - r) • X) =
        (s - r) • fderiv ℝ η (q, z) (0, X) := fun z X => by
      rw [← map_smul, Prod.smul_mk, smul_zero]
    have h6 : u (q, r, s) (y, x) = φ q r (r + x * (s - r)) y := rfl
    rw [h2.fderiv]
    simp only [id_eq, comp_apply, h6, one_mul, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply, hut, h5,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, huv,
      mul_zero, zero_smul, add_zero, map_smul]
    linear_combination Real.exp (σ q * (x * (s - r))) * (s - r) * h4
  have h2 : φ q r r = id := funext fun y => hφ.self q r y
  rw [huv, huv] at h1
  refine Eq.trans ?_ h1
  simp [H, u, h2, hηΦ]

end KahlerPotential
