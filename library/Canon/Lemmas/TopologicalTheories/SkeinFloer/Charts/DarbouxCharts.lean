/-
Families of charts from Darboux coordinates, and change of their parameters.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Charts.Assembly

/-!
# Charts from Darboux coordinates

Coordinates adapted to the first Lagrangian near a clean point, followed by a map which pulls the
pulled back form back to the standard one and fixes the zero section, are symplectic coordinates,
and so give a family of charts when the fibres are transversal to the second Lagrangian.  A family
of charts pulls back along every holomorphic map of parameters, in particular to a single chart at
each of its parameters.

## Main definitions

* `FarTopology.SkeinFloer.ChartFamily.comap`: pull-back along a map of parameters.
* `FarTopology.SkeinFloer.ChartFamily.comapHom`: the map of families from it.

## Main results

* `FarTopology.SkeinFloer.exists_isChartData_of_darboux`: charts from Darboux coordinates.
* `FarTopology.SkeinFloer.ChartFamily.exists_chart_of_mem_range`: a single chart at each point.
-/

open Set Filter Topology

noncomputable section

namespace FarTopology.SkeinFloer

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : PairData V} {d : ℕ}

/-- **Charts from Darboux coordinates.** -/
theorem exists_isChartData_of_darboux [FiniteDimensional ℂ V] {k : ℕ} {x : V}
    (hx : IsCleanAt L k x)
    {κ₀ : Coord d × Coord L.halfDim × Coord L.halfDim → V}
    {Φ : Coord d × Coord L.halfDim × Coord L.halfDim → Coord L.halfDim × Coord L.halfDim}
    {t₀ : Coord d} (hκ₀ : AnalyticAt ℂ κ₀ (t₀, 0)) (hκ₀x : κ₀ (t₀, 0) = x)
    (hκ₀M : ∀ᶠ y in 𝓝 (t₀, (0 : Coord L.halfDim × Coord L.halfDim)), κ₀ y ∈ L.ambient)
    (hκ₀fst : ∀ᶠ z in 𝓝 (t₀, (0 : Coord L.halfDim)), κ₀ (z.1, z.2, 0) ∈ L.fst)
    (hΦ : AnalyticAt ℂ Φ (t₀, 0)) (hΦ0 : Φ (t₀, 0) = 0)
    (hΦd : ∀ u, fderiv ℂ Φ (t₀, 0) (0, u) = u)
    (hΦfix : ∀ᶠ y in 𝓝 (t₀, (0 : Coord L.halfDim × Coord L.halfDim)), y.2.2 = 0 → Φ y = y.2)
    (hpull : ∀ᶠ y in 𝓝 (t₀, (0 : Coord L.halfDim × Coord L.halfDim)),
      ∀ u w : Coord L.halfDim × Coord L.halfDim,
        L.form (κ₀ (y.1, Φ y)) (fderiv ℂ κ₀ (y.1, Φ y) (0, fderiv ℂ Φ y (0, u)))
          (fderiv ℂ κ₀ (y.1, Φ y) (0, fderiv ℂ Φ y (0, w))) =
            ∑ i, (u.2 i * w.1 i - w.2 i * u.1 i))
    {σ₀ : Coord L.halfDim → V} (hσ₀ : AnalyticAt ℂ σ₀ 0) (hσ₀x : σ₀ 0 = x)
    (hσ₀mem : ∀ᶠ b in 𝓝 0, σ₀ b ∈ L.fst) (hσ₀le : 𝓝[L.fst] x ≤ map σ₀ (𝓝 0))
    (hvol₀ : ∀ᶠ b in 𝓝 0,
      L.fstVolume (σ₀ b) (fun j => fderiv ℂ σ₀ b (Pi.single j 1)) ≠ 0)
    (htrans₀ : ∀ a b, fderiv ℂ κ₀ (t₀, 0) (0, 0, a) = fderiv ℂ σ₀ 0 b → b = 0)
    {σ₁ : Coord L.halfDim → V} (hσ₁ : AnalyticAt ℂ σ₁ 0) (hσ₁x : σ₁ 0 = x)
    (hσ₁mem : ∀ᶠ b in 𝓝 0, σ₁ b ∈ L.snd) (hσ₁le : 𝓝[L.snd] x ≤ map σ₁ (𝓝 0))
    (hvol₁ : ∀ᶠ b in 𝓝 0,
      L.sndVolume (σ₁ b) (fun j => fderiv ℂ σ₁ b (Pi.single j 1)) ≠ 0)
    (htrans₁ : ∀ a b, fderiv ℂ κ₀ (t₀, 0) (0, 0, a) = fderiv ℂ σ₁ 0 b → b = 0)
    (hiso : ∀ᶠ b in 𝓝 0, ∀ v w,
      L.form (σ₁ b) (fderiv ℂ σ₁ b v) (fderiv ℂ σ₁ b w) = 0)
    {N : Set (Coord d × Coord L.halfDim × Coord L.halfDim)} (hN : N ∈ 𝓝 (t₀, 0)) :
    ∃ (f : Coord d × Coord L.halfDim → ℂ)
      (U : Set (Coord d × Coord L.halfDim × Coord L.halfDim)),
      IsChartData L (fun y => κ₀ (y.1, Φ y)) f U ∧ (t₀, 0) ∈ U ∧ U ⊆ N ∧
        coordGradient f (t₀, 0) = 0 := by
  set y₀ : Coord d × Coord L.halfDim × Coord L.halfDim := (t₀, 0) with hy₀
  let Ψ : Coord d × Coord L.halfDim × Coord L.halfDim →
      Coord d × Coord L.halfDim × Coord L.halfDim := fun y => (y.1, Φ y)
  have hΨ : AnalyticAt ℂ Ψ y₀ := analyticAt_fst.prod hΦ
  have hΨ0 : Ψ y₀ = y₀ := Prod.ext rfl hΦ0
  have hΨt : Tendsto Ψ (𝓝 y₀) (𝓝 y₀) := by
    simpa [ContinuousAt, hΨ0] using hΨ.continuousAt
  have hκ : AnalyticAt ℂ (fun y => κ₀ (y.1, Φ y)) y₀ := hκ₀.comp_of_eq hΨ hΨ0
  have hd : ∀ᶠ y in 𝓝 y₀, ∀ u, fderiv ℂ (fun y => κ₀ (y.1, Φ y)) y (0, u) =
      fderiv ℂ κ₀ (y.1, Φ y) (0, fderiv ℂ Φ y (0, u)) := by
    filter_upwards [hΨt.eventually hκ₀.eventually_analyticAt, hΦ.eventually_analyticAt]
      with y h₁ h₂ u
    have h := h₁.differentiableAt.hasFDerivAt.comp y
      (hasFDerivAt_fst.prodMk h₂.differentiableAt.hasFDerivAt :
        HasFDerivAt Ψ _ y)
    rw [show fderiv ℂ (fun y => κ₀ (y.1, Φ y)) y = _ from h.fderiv]
    simp [Ψ]
  have hd0 : ∀ u, fderiv ℂ (fun y => κ₀ (y.1, Φ y)) y₀ (0, u) = fderiv ℂ κ₀ y₀ (0, u) := fun u => by
    rw [hd.self_of_nhds u, hΦ0, hΦd]
  have hsec : Tendsto (fun z : Coord d × Coord L.halfDim => (z.1, z.2, (0 : Coord L.halfDim)))
      (𝓝 (t₀, 0)) (𝓝 y₀) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  refine exists_isChartData hx hκ (q₀ := 0) ?_ (hΨt.eventually hκ₀M) ?_ ?_ hσ₀ hσ₀x hσ₀mem hσ₀le
    hvol₀ ?_ hσ₁ hσ₁x hσ₁mem hσ₁le hvol₁ ?_ hiso hN
  · exact (congrArg κ₀ hΨ0).trans hκ₀x
  · filter_upwards [hd, hpull] with y h₁ h₂ u w
    rw [h₁ u, h₁ w, h₂ u w]
  · filter_upwards [hκ₀fst, hsec.eventually hΦfix] with z h₁ h₂
    rw [h₂ rfl]
    exact h₁
  · exact fun a b h => htrans₀ a b ((hd0 _).symm.trans h)
  · exact fun a b h => htrans₁ a b ((hd0 _).symm.trans h)

namespace ChartFamily

variable (c : ChartFamily L) {d' : ℕ} {p : Coord d' → Coord c.paramDim}

/-- Reindexing the coordinates commutes with the derivatives in their directions. -/
theorem fderiv_comp_param {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (hp : AnalyticOnNhd ℂ p univ)
    {g : Coord c.paramDim × E → W} {y : Coord d' × E} (hg : DifferentiableAt ℂ g (p y.1, y.2))
    (a : E) : fderiv ℂ (fun y => g (p y.1, y.2)) y (0, a) = fderiv ℂ g (p y.1, y.2) (0, a) := by
  have h : HasFDerivAt (fun y : Coord d' × E => (p y.1, y.2))
      (((fderiv ℂ p y.1).comp (ContinuousLinearMap.fst ℂ _ _)).prod
        (ContinuousLinearMap.snd ℂ _ _)) y :=
    ((hp _ (mem_univ _)).differentiableAt.hasFDerivAt.comp y hasFDerivAt_fst).prodMk hasFDerivAt_snd
  rw [show fderiv ℂ (fun y => g (p y.1, y.2)) y = _ from (hg.hasFDerivAt.comp y h).fderiv]
  simp

/-- The pull-back of a family of charts along a holomorphic map of parameters. -/
def comap (hp : AnalyticOnNhd ℂ p univ) : ChartFamily L :=
  have hc : Continuous p := continuous_iff_continuousAt.2 fun t => (hp t (mem_univ t)).continuousAt
  have hpull : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (y : Coord d' × E),
      AnalyticAt ℂ (fun y : Coord d' × E => (p y.1, y.2)) y := fun y =>
    ((hp _ (mem_univ _)).comp analyticAt_fst).prod analyticAt_snd
  have hgrad : ∀ z : Coord d' × Coord L.halfDim, (p z.1, z.2) ∈ zeroSection c.domain →
      coordGradient (fun z => c.gen (p z.1, z.2)) z = coordGradient c.gen (p z.1, z.2) :=
    fun _ hz => funext fun _ =>
      c.fderiv_comp_param hp (c.analyticOn_gen _ hz).differentiableAt _
  { paramDim := d'
    domain := {y | (p y.1, y.2) ∈ c.domain}
    map := fun y => c.map (p y.1, y.2)
    gen := fun z => c.gen (p z.1, z.2)
    isOpen_domain := c.isOpen_domain.preimage (by fun_prop)
    analyticOn_map := fun y hy => (c.analyticOn_map _ hy).comp_of_eq (hpull y) rfl
    analyticOn_gen := fun z hz => (c.analyticOn_gen _ hz).comp_of_eq (hpull z) rfl
    graph_mem := fun z hz => by
      change (p z.1, z.2, coordGradient _ z) ∈ c.domain
      rw [hgrad z hz]
      exact c.graph_mem (p z.1, z.2) hz
    mem_ambient := fun y hy => c.mem_ambient _ hy
    injective := fun t a b ha hb h => c.injective _ a b ha hb h
    isOpen_image := fun t => c.isOpen_image (p t)
    form_eq := fun y hy a b => by
      rw [c.fderiv_comp_param hp (c.analyticOn_map _ hy).differentiableAt a,
        c.fderiv_comp_param hp (c.analyticOn_map _ hy).differentiableAt b]
      exact c.form_eq _ hy a b
    mem_fst_iff := fun t q r h => c.mem_fst_iff (p t) q r h
    mem_snd_iff := fun t q r h => by
      refine (c.mem_snd_iff (p t) q r h).trans (and_congr_right fun hz => ?_)
      rw [hgrad (t, q) hz]
    gen_eq_zero := fun z hz h => c.gen_eq_zero _ hz (by rwa [← hgrad z hz])
    ratio_ne_zero := fun z hz => by
      have hopen : IsOpen {w : Coord d' × Coord L.halfDim | (p w.1, w.2) ∈ zeroSection c.domain} :=
        c.isOpen_zeroSection.preimage (by fun_prop)
      have hd : fderiv ℂ (coordGradient fun z => c.gen (p z.1, z.2)) z =
          fderiv ℂ (fun w => coordGradient c.gen (p w.1, w.2)) z :=
        Filter.EventuallyEq.fderiv_eq ((hopen.eventually_mem hz).mono fun w hw => hgrad w hw)
      have hmap : ∀ (q : Coord L.halfDim), (p z.1, z.2, q) ∈ c.domain → ∀ a,
          fderiv ℂ (fun y : Coord d' × Coord L.halfDim × Coord L.halfDim => c.map (p y.1, y.2))
            (z.1, z.2, q) (0, a) = fderiv ℂ c.map (p z.1, z.2, q) (0, a) := fun q hq a =>
        c.fderiv_comp_param hp (y := (z.1, z.2, q)) (c.analyticOn_map _ hq).differentiableAt a
      have hz' : (p z.1, z.2) ∈ zeroSection c.domain := hz
      have hG : DifferentiableAt ℂ (coordGradient c.gen) (p z.1, z.2) := differentiableAt_pi.2
        fun j => ((ContinuousLinearMap.apply ℂ ℂ
          ((0 : Coord c.paramDim), (Pi.single j 1 : Coord L.halfDim))).differentiableAt.comp _
            (c.analyticOn_gen _ hz').fderiv.differentiableAt :)
      simp only [projectionRatio, hgrad z hz, hd, c.fderiv_comp_param hp hG]
      simp only [hmap _ hz', hmap _ (c.graph_mem _ hz')]
      exact c.ratio_ne_zero _ hz' }

/-- The map of families from a pull-back. -/
def comapHom (hp : AnalyticOnNhd ℂ p univ) : Hom (c.comap hp) c where
  param := p
  analyticOn_param _ _ := (hp _ (mem_univ _)).comp_of_eq analyticAt_fst rfl
  mem_domain _ hy := hy
  map_eq _ _ := rfl
  gen_eq _ _ := rfl

/-- **A point under a family lies in a single chart.** -/
theorem exists_chart_of_mem_range {x : L.intersection} (hx : x ∈ range c.toIntersection) :
    ∃ c' : ChartFamily L, c'.paramDim = 0 ∧ x ∈ range c'.toIntersection := by
  obtain ⟨⟨⟨⟨t, q⟩, hz⟩, hgrad⟩, rfl⟩ := hx
  have hp : AnalyticOnNhd ℂ (fun _ : Coord 0 => t) univ := fun _ _ => analyticAt_const
  refine ⟨c.comap hp, rfl, ⟨⟨(0, q), hz⟩, ?_⟩, Subtype.ext rfl⟩
  exact ((c.comapHom hp).coordGradient_eq (z := ((0 : Coord 0), q)) hz).trans hgrad

end ChartFamily

end FarTopology.SkeinFloer

end
