/-
Near each of its points the surface is straight, and legs from there are homotopic.
-/
import Canon.Lemmas.SurfaceKnot.CleanDisc
import Canon.Lemmas.SurfaceKnot.LegHomotopy

/-!
# Straightening the surface

Near a point of the surface at a time, four-space is parametrised by a point of the surface and
two coordinates across it, continuously in the time.  Two legs that run in such a region from the
surface to a common point and have the same rest are homotopic: pull the first part back towards
its end, scaling the coordinates across the surface.

## Main results

* `SurfaceKnot.Family.exists_straight`: the coordinates.
* `SurfaceKnot.Family.exists_nhds_joined`: legs with the same rest are homotopic.
-/

noncomputable section

open scoped RealInnerProductSpace
open Set Filter Topology unitInterval

namespace SurfaceKnot

/-- The coordinates across, scaled back along a path as its parameter is pushed towards one. -/
def pullBack {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (n : C(I, V)) (z : I × I) : V :=
  ((z.2 : ℝ) / ((z.1 : ℝ) + (1 - z.1) * z.2)) •
    n (Set.projIcc 0 1 zero_le_one ((z.1 : ℝ) + (1 - z.1) * z.2))

/-- The pushed parameter and the scale. -/
theorem pullBack_param (z : I × I) :
    (z.1 : ℝ) + (1 - z.1) * z.2 ∈ Icc (0 : ℝ) 1 ∧
      (z.2 : ℝ) ≤ (z.1 : ℝ) + (1 - z.1) * z.2 := by
  have := z.1.2.1; have := z.1.2.2; have := z.2.2.1; have := z.2.2.2
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith

/-- Pulling back does not lengthen. -/
theorem norm_pullBack_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (n : C(I, V))
    (z : I × I) : ‖pullBack n z‖ ≤
      ‖n (Set.projIcc 0 1 zero_le_one ((z.1 : ℝ) + (1 - z.1) * z.2))‖ := by
  obtain ⟨⟨h0, -⟩, h⟩ := pullBack_param z
  rw [pullBack, norm_smul, Real.norm_of_nonneg (div_nonneg z.2.2.1 h0)]
  exact mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ h h0)

/-- Pulling back a path that starts at zero is continuous. -/
theorem continuous_pullBack {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (n : C(I, V))
    (hn : n 0 = 0) : Continuous (pullBack n) := by
  have hu : Continuous fun z : I × I => (z.1 : ℝ) + (1 - z.1) * z.2 := by fun_prop
  have hnu : Continuous fun z : I × I =>
      n (Set.projIcc 0 1 zero_le_one ((z.1 : ℝ) + (1 - z.1) * z.2)) :=
    n.continuous.comp (continuous_projIcc.comp hu)
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne ((z.1 : ℝ) + (1 - z.1) * z.2) 0 with h | h
  · have hlim : Tendsto (fun z : I × I =>
        ‖n (Set.projIcc 0 1 zero_le_one ((z.1 : ℝ) + (1 - z.1) * z.2))‖) (𝓝 z) (𝓝 0) := by
      have := (hnu.tendsto z).norm
      rwa [h, Set.projIcc_left, show (⟨0, le_rfl, zero_le_one⟩ : I) = 0 from rfl, hn,
        norm_zero] at this
    have h0 : pullBack n z = 0 := by simp [pullBack, h]
    show Tendsto (pullBack n) (𝓝 z) (𝓝 (pullBack n z))
    rw [h0]
    exact squeeze_zero_norm (norm_pullBack_le n) hlim
  · exact ((continuous_subtype_val.comp continuous_snd).continuousAt.div hu.continuousAt h).smul
      hnu.continuousAt

variable {M : Type*} [TopologicalSpace M] {A : Atlas M}

namespace Family

variable [CompactSpace M] [T2Space M] (e : Family A)

/-- Coordinates near a point of the surfaces in which they are planes. -/
theorem exists_straight (t : ℝ) (b : M) :
    ∃ (G : ℝ × E2 × (ℝ × ℝ) → E4) (ψ : ℝ × E4 → E2 × (ℝ × ℝ)) (W : Set (ℝ × E4))
      (c : ℝ × E2 × (ℝ × ℝ)) (r : ℝ),
      IsOpen W ∧ (t, e.toFun t b) ∈ W ∧ ContinuousOn G (Metric.ball c r) ∧ ContinuousOn ψ W ∧
      c.2.2 = 0 ∧
      (∀ q ∈ W, (q.1, ψ q) ∈ Metric.ball c r ∧ G (q.1, ψ q) = q.2 ∧
        (q.2 ∈ e.surface q.1 → (ψ q).2 = 0)) ∧
      (∀ z ∈ Metric.ball c r, (z.1, G z) ∈ W ∧ ψ (z.1, G z) = z.2) ∧
      ∀ z ∈ Metric.ball c r, G z ∈ e.surface z.1 ↔ z.2.2 = 0 := by
  set χ := A.chart b
  set x₀ := χ b
  have hx₀ : x₀ ∈ χ.target := χ.map_source (A.mem_source b)
  set T := ![A.tangent (e.toFun t) b 0, A.tangent (e.toFun t) b 1]
  have hT : LinearIndependent ℝ T := by
    convert e.immersion t b using 1
    funext i
    fin_cases i <;> rfl
  obtain ⟨u, hu⟩ : ∃ u, u ∉ Submodule.span ℝ (range T) := by
    by_contra! hcon
    have htop : Submodule.span ℝ (range T) = ⊤ := Submodule.eq_top_iff'.2 hcon
    have h1 := finrank_range_le_card (R := ℝ) T
    rw [Set.finrank, htop, finrank_top] at h1
    simp at h1
  have hu' : e.IsTransverse t b u := by
    have e1 : ![A.tangent (e.toFun t) b 0, A.tangent (e.toFun t) b 1, u] = Fin.snoc T u := by
      funext i
      fin_cases i <;> rfl
    rw [IsTransverse, e1]
    exact linearIndependent_finSnoc.2 ⟨hT, hu⟩
  set v := e.meridianPartner t b u
  set D := fderiv ℝ (e.chartMap b) (t, x₀)
  let G : ℝ × E2 × (ℝ × ℝ) → E4 := fun z =>
    e.chartMap b (z.1, z.2.1) + (z.2.2.1 • u + z.2.2.2 • v)
  let Γ : ℝ × E2 × (ℝ × ℝ) → ℝ × E4 := fun z => (z.1, G z)
  set c : ℝ × E2 × (ℝ × ℝ) := (t, x₀, 0)
  let Q := ℝ × E2 × (ℝ × ℝ)
  let πt : Q →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (E2 × (ℝ × ℝ))
  let πx : Q →L[ℝ] E2 :=
    (ContinuousLinearMap.fst ℝ E2 (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (E2 × (ℝ × ℝ)))
  let πn : Q →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ E2 (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (E2 × (ℝ × ℝ)))
  have h1 : HasStrictFDerivAt (fun z : Q => e.chartMap b (z.1, z.2.1))
      (D.comp (πt.prod πx)) c :=
    ((e.contDiffAt_chartMap (p := (t, x₀)) hx₀).hasStrictFDerivAt (by simp)).comp c
      (πt.prod πx).hasStrictFDerivAt
  let N : ℝ × ℝ →L[ℝ] E4 := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v
  let L : Q →L[ℝ] ℝ × E4 := πt.prod (D.comp (πt.prod πx) + N.comp πn)
  have hΓ : HasStrictFDerivAt Γ L c :=
    (πt.hasStrictFDerivAt (x := c)).prodMk (h1.add (N.comp πn).hasStrictFDerivAt)
  have hinj : Function.Injective (L : Q →ₗ[ℝ] ℝ × E4) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨dt, dx, dp, dq⟩ h
    obtain ⟨hdt, hmid⟩ := Prod.mk_eq_zero.1 h
    change dt = 0 at hdt
    subst hdt
    change D (0, dx) + (dp • u + dq • v) = 0 at hmid
    have hD : D (0, dx) = dx 0 • A.tangent (e.toFun t) b 0 + dx 1 • A.tangent (e.toFun t) b 1 := by
      conv_lhs => rw [E2.eq_sum_single dx]
      rw [show ((0 : ℝ), dx 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          dx 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
          dx 0 • ((0 : ℝ), EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
          dx 1 • ((0 : ℝ), EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) by simp]
      rw [map_add, map_smul, map_smul]
      simp [tangent_eq, D, x₀, χ]
    rw [hD] at hmid
    have hli := Fintype.linearIndependent_iff.1 (linearIndependent_cross₄ hu')
      ![dx 0, dx 1, dp, dq] (by
        simp [Fin.sum_univ_four]
        rw [← hmid]
        simp [v, meridianPartner]
        abel)
    have e0 := hli 0; have e1 := hli 1; have e2 := hli 2; have e3 := hli 3
    simp at e0 e1 e2 e3
    obtain rfl : dx = 0 := by ext i; fin_cases i <;> simp [e0, e1]
    simp [e2, e3]
    rfl
  have hdim : Module.finrank ℝ Q = Module.finrank ℝ (ℝ × E4) := by simp [Q]
  let Φ : Q ≃L[ℝ] ℝ × E4 :=
    (LinearEquiv.ofBijective (L : Q →ₗ[ℝ] ℝ × E4)
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1
        hinj⟩).toContinuousLinearEquiv
  have hΓ' : HasStrictFDerivAt Γ (Φ : Q →L[ℝ] ℝ × E4) c := hΓ
  let P := hΓ'.toOpenPartialHomeomorph Γ
  have hcs : c ∈ P.source := hΓ'.mem_toOpenPartialHomeomorph_source
  have hΓc : Γ c = (t, e.toFun t b) := by
    simp [Γ, G, c, chartMap, x₀, χ, (A.chart b).left_inv (A.mem_source b)]
  have hPc : P c = (t, e.toFun t b) := hΓc
  have hcontG : ∀ᶠ z in 𝓝 c, ContinuousAt G z := by
    filter_upwards [continuous_snd.fst.continuousAt.eventually
      (χ.open_target.mem_nhds hx₀)] with z hz
    exact (ContinuousAt.comp (g := e.chartMap b) (f := fun z : Q => (z.1, z.2.1))
      (e.contDiffAt_chartMap (p := (z.1, z.2.1))
        (show z.2.1 ∈ χ.target from hz)).continuousAt (by fun_prop)).add (by fun_prop)
  have hN : ∀ᶠ q in 𝓝 (t, e.toFun t b), ∀ x, e.toFun q.1 x = q.2 →
      x ∈ χ.source ∧ (q.1, χ x, ((0 : ℝ), (0 : ℝ))) ∈ P.source := by
    have h0 : ∀ᶠ p in 𝓝 (t, b), p.2 ∈ χ.source ∧ (p.1, χ p.2, ((0 : ℝ), (0 : ℝ))) ∈ P.source := by
      refine (continuousAt_snd.eventually (χ.open_source.mem_nhds (A.mem_source b))).and ?_
      have hc : ContinuousAt (fun p : ℝ × M => ((p.1, χ p.2, ((0 : ℝ), (0 : ℝ))) : Q)) (t, b) :=
        continuousAt_fst.prodMk ((ContinuousAt.comp' (g := χ) (χ.continuousAt (A.mem_source b))
          continuousAt_snd).prodMk continuousAt_const)
      exact hc.eventually (P.open_source.mem_nhds hcs)
    obtain ⟨T, hT', B, hB, hTB⟩ := Filter.eventually_prod_iff.1 (nhds_prod_eq (x := t) (y := b) ▸ h0)
    filter_upwards [e.eventually_mem_of_toFun_eq (d := b) hB, (continuousAt_fst
      (p := (t, e.toFun t b))).eventually hT'] with q hq hq' x hx
    exact hTB hq' (hq x hx)
  have hsurf : ∀ᶠ z in 𝓝 c, z ∈ P.source ∧ ContinuousAt G z ∧ z.2.1 ∈ χ.target ∧
      ∀ x, e.toFun z.1 x = G z → x ∈ χ.source ∧ (z.1, χ x, ((0 : ℝ), (0 : ℝ))) ∈ P.source := by
    refine Filter.Eventually.and (P.open_source.mem_nhds hcs) (hcontG.and
      ((continuous_snd.fst.continuousAt.eventually (χ.open_target.mem_nhds hx₀)).and ?_))
    have hΓt : Tendsto Γ (𝓝 c) (𝓝 (t, e.toFun t b)) := hΓc ▸ hΓ'.continuousAt
    exact hΓt.eventually hN
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hsurf
  have hiff : ∀ z ∈ Metric.ball c r, G z ∈ e.surface z.1 ↔ z.2.2 = 0 := by
    rintro z hz
    obtain ⟨hzP, -, hzt, hzx⟩ := hball hz
    refine ⟨fun ⟨x, hx⟩ => ?_, fun h0 => ⟨χ.symm z.2.1, ?_⟩⟩
    · obtain ⟨hxs, hxP⟩ := hzx x hx
      have : ((z.1, χ x, ((0 : ℝ), (0 : ℝ))) : Q) = z := P.injOn hxP hzP (by
        show Γ _ = Γ z
        simp only [Γ, G, chartMap, χ, zero_smul, add_zero]
        rw [(A.chart b).left_inv hxs, hx]
        rfl)
      rw [← this]
      rfl
    · simp [G, chartMap, χ, h0]
  refine ⟨G, fun q => (P.symm q).2, P.target ∩ P.symm ⁻¹' Metric.ball c r, c, r,
    P.symm.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨hPc ▸ P.map_source hcs,
      show P.symm (t, e.toFun t b) ∈ Metric.ball c r by
        rw [← hPc, P.left_inv hcs]; exact Metric.mem_ball_self hr⟩,
    fun z hz => (hball hz).2.1.continuousWithinAt,
    continuous_snd.comp_continuousOn (P.continuousOn_symm.mono inter_subset_left), rfl,
    fun q ⟨hqt, hqb⟩ => ?_, fun z hz => ?_, hiff⟩
  swap
  · have hl : P.symm (z.1, G z) = z := P.left_inv (hball hz).1
    exact ⟨⟨P.map_source (hball hz).1, show P.symm (z.1, G z) ∈ _ by rw [hl]; exact hz⟩,
      congrArg Prod.snd hl⟩
  have hq : Γ (P.symm q) = q := P.right_inv hqt
  have h1 : (P.symm q).1 = q.1 := congrArg Prod.fst hq
  have hG : G (P.symm q) = q.2 := congrArg Prod.snd hq
  have e1 : ((q.1, (P.symm q).2) : Q) = P.symm q := Prod.ext h1.symm rfl
  rw [e1]
  exact ⟨hqb, hG, fun hm => (hiff _ hqb).1 (by rw [hG, h1]; exact hm)⟩

/-- **Legs near a point of the surface.**  Two legs that run near a point of the surface to a
common point and from there on alike are homotopic. -/
theorem exists_nhds_joined (t : ℝ) (b : M) :
    ∃ W ∈ 𝓝 (t, e.toFun t b), ∀ {τ R : ℝ} {p p' y q : E4} (κ : Path p y) (κ' : Path p' y)
      (β : Path y q) (hp : p ∈ e.surface τ) (hp' : p' ∈ e.surface τ) (hq : R < lastCoord q)
      (hκ : ∀ s, s ≠ 0 → κ s ∉ e.surface τ) (hκ' : ∀ s, s ≠ 0 → κ' s ∉ e.surface τ)
      (hβ : ∀ s, β s ∉ e.surface τ), (∀ s, (τ, κ s) ∈ W) → (∀ s, (τ, κ' s) ∈ W) →
      Joined (⟨_, IsLeg.of_parts hp hq hκ hβ⟩ : Leg (e.surface τ) R)
        ⟨_, IsLeg.of_parts hp' hq hκ' hβ⟩ := by
  obtain ⟨G, ψ, W, c, r, hWo, hWb, hGc, hψc, hc0, hWq, -, hiff⟩ := e.exists_straight t b
  refine ⟨W, hWo.mem_nhds hWb, fun {τ R p p' y q} κ κ' β hp hp' hq hκ hκ' hβ hκW hκ'W => ?_⟩
  -- each start is homotopic to one that depends only on its end
  have main : ∀ {p : E4} (κ : Path p y) (hp : p ∈ e.surface τ)
      (hκ : ∀ s, s ≠ 0 → κ s ∉ e.surface τ), (∀ s, (τ, κ s) ∈ W) →
      ∃ (p₁ : E4) (κ₁ : Path p₁ y) (hp₁ : p₁ ∈ e.surface τ)
        (hκ₁ : ∀ s, s ≠ 0 → κ₁ s ∉ e.surface τ),
        (∀ s : I, κ₁ s = G (τ, (ψ (τ, y)).1, (s : ℝ) • (ψ (τ, y)).2)) ∧
        Joined (⟨_, IsLeg.of_parts hp hq hκ hβ⟩ : Leg (e.surface τ) R)
          ⟨_, IsLeg.of_parts hp₁ hq hκ₁ hβ⟩ := by
    intro p κ hp hκ hκW
    have hcont : Continuous fun s => ψ (τ, κ s) :=
      hψc.comp_continuous (continuous_const.prodMk κ.continuous) hκW
    let f : C(I, E2) := ⟨fun s => (ψ (τ, κ s)).1, continuous_fst.comp hcont⟩
    let n : C(I, ℝ × ℝ) := ⟨fun s => (ψ (τ, κ s)).2, continuous_snd.comp hcont⟩
    have hn0 : n 0 = 0 := (hWq _ (hκW 0)).2.2 (by simpa using hp)
    have hn : ∀ s, s ≠ 0 → n s ≠ 0 := fun s hs h => hκ s hs <| by
      obtain ⟨hb, hG, -⟩ := hWq _ (hκW s)
      have hm := (hiff _ hb).2 h
      rwa [hG] at hm
    let w : I × I → I := fun z => Set.projIcc 0 1 zero_le_one ((z.1 : ℝ) + (1 - z.1) * z.2)
    let F : I × I → ℝ × E2 × (ℝ × ℝ) := fun z => (τ, f (w z), pullBack n z)
    have hF : ∀ z, F z ∈ Metric.ball c r := fun z => by
      have hb := (hWq _ (hκW (w z))).1
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq] at hb ⊢
      simp only [max_lt_iff] at hb ⊢
      refine ⟨hb.1, hb.2.1, ?_⟩
      rw [hc0, dist_zero_right] at hb ⊢
      exact (norm_pullBack_le n z).trans_lt hb.2.2
    have hFc : Continuous F := continuous_const.prodMk
      ((f.continuous.comp (continuous_projIcc.comp (by fun_prop))).prodMk
        (continuous_pullBack n hn0))
    have hGF : Continuous fun z => G (F z) := hGc.comp_continuous hFc hF
    have hy : ∀ r₁ : I, G (F (r₁, 1)) = y := fun r₁ => by
      have hw : w (r₁, 1) = 1 := by
        simp [w]
      have e1 : F (r₁, 1) = (τ, ψ (τ, y)) := by
        simp only [F, pullBack, hw]
        simp [f, n]
      rw [e1]
      have := hWq _ (hκW 1)
      simp only [Path.target] at this
      exact this.2.1
    let P : ∀ r₁ : I, Path (G (F (r₁, 0))) y := fun r₁ =>
      { toFun := fun s => G (F (r₁, s))
        continuous_toFun := hGF.comp (Continuous.prodMk_right r₁)
        source' := rfl
        target' := hy r₁ }
    have hP0 : ∀ r₁, G (F (r₁, 0)) ∈ e.surface τ := fun r₁ =>
      (hiff _ (hF (r₁, 0))).2 (by simp [F, pullBack])
    have hPoff : ∀ r₁ s, s ≠ 0 → P r₁ s ∉ e.surface τ := fun r₁ s hs hm => by
      have h := (hiff _ (hF (r₁, s))).1 hm
      have hs' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h0 => hs (Subtype.ext h0.symm)
      obtain ⟨hu, hsu⟩ := pullBack_param (r₁, s)
      simp only [F, pullBack, smul_eq_zero, div_eq_zero_iff] at h
      rcases h with (h | h) | h
      · exact hs'.ne' h
      · exact (hs'.trans_le hsu).ne' h
      · refine hn _ (fun h0 => ?_) h
        have := congrArg Subtype.val h0
        rw [Set.coe_projIcc, min_eq_right hu.2, max_eq_right hu.1] at this
        exact (hs'.trans_le hsu).ne' this
    refine ⟨_, P 1, hP0 1, hPoff 1, fun s => ?_, Leg.joined_of_family
      (fun r₁ s => (P r₁).trans β s)
      (Path.trans_continuous_family P hGF (fun _ => β) (β.continuous.comp continuous_snd))
      (fun r₁ => IsLeg.of_parts (hP0 r₁) hq (hPoff r₁) hβ) (fun s => ?_) fun s => rfl⟩
    · show G (F (1, s)) = _
      simp [F, pullBack, w, f, n]
    · show (P 0).trans β s = κ.trans β s
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs with hs
      · show G (F (0, _)) = κ _
        set s' : I := ⟨2 * (s : ℝ), _⟩
        have hw : w (0, s') = s' := by simp [w, Set.projIcc_val]
        have e1 : F (0, s') = (τ, ψ (τ, κ s')) := by
          rcases eq_or_ne (s' : ℝ) 0 with h0 | h0
          · have h1 : s' = 0 := Subtype.ext h0
            simp only [F, pullBack, hw]
            rw [h1]
            simp only [Set.Icc.coe_zero, zero_div, zero_smul]
            exact Prod.ext rfl (Prod.ext rfl hn0.symm)
          · simp only [F, pullBack, hw]
            simp [f, n, h0]
        rw [e1]
        exact (hWq _ (hκW s')).2.1
      · rfl
  obtain ⟨p₁, κ₁, hp₁, hκ₁, he, hj⟩ := main κ hp hκ hκW
  obtain ⟨p₂, κ₂, hp₂, hκ₂, he', hj'⟩ := main κ' hp' hκ' hκ'W
  obtain rfl : p₁ = p₂ := by rw [← κ₁.source, ← κ₂.source, he, he']
  obtain rfl : κ₁ = κ₂ := Path.ext (funext fun s => by rw [he, he'])
  exact hj.trans hj'.symm

end Family

end SurfaceKnot
