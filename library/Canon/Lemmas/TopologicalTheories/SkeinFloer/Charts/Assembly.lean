/-
Families of charts from symplectic coordinates near a clean point.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Charts.ChartMorse
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Charts.GeneratingFunction
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Charts.LocalCoordinates
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Kappa.ChartKappa

/-!
# Families of charts near a clean point

Symplectic coordinates with parameters near a clean point, in which the first Lagrangian is the
zero section and the second is transversal to the fibres, become, on a smaller domain, a family of
charts: the second Lagrangian is the graph of the differential of a generating function which
vanishes on the intersection.

## Main definitions

* `FarTopology.SkeinFloer.IsChartData`: the conditions on a domain, a map and a function.

## Main results

* `FarTopology.SkeinFloer.exists_isChartData`: the assembly.
-/

open Set Filter Topology

noncomputable section

namespace FarTopology.SkeinFloer

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : PairData V} {d : ℕ}

/-- A domain, charts and generating functions satisfy the conditions of a family of charts. -/
structure IsChartData (L : PairData V)
    (κ : Coord d × Coord L.halfDim × Coord L.halfDim → V) (f : Coord d × Coord L.halfDim → ℂ)
    (U : Set (Coord d × Coord L.halfDim × Coord L.halfDim)) : Prop where
  /-- The domain is open. -/
  isOpen_domain : IsOpen U
  /-- The charts are holomorphic. -/
  analyticOn_map : AnalyticOnNhd ℂ κ U
  /-- The generating functions are holomorphic. -/
  analyticOn_gen : AnalyticOnNhd ℂ f (zeroSection U)
  /-- The domain contains the graph. -/
  graph_mem : ∀ z ∈ zeroSection U, (z.1, z.2, coordGradient f z) ∈ U
  /-- The charts land in the manifold. -/
  mem_ambient : ∀ z ∈ U, κ z ∈ L.ambient
  /-- Each chart is injective. -/
  injective : ∀ t a b, (t, a) ∈ U → (t, b) ∈ U → κ (t, a) = κ (t, b) → a = b
  /-- Each chart has open image in the manifold. -/
  isOpen_image : ∀ t, ∃ O : Set V, IsOpen O ∧
    O ∩ L.ambient = (fun a => κ (t, a)) '' {a | (t, a) ∈ U}
  /-- Each chart is symplectic. -/
  form_eq : ∀ z ∈ U, ∀ a b : Coord L.halfDim × Coord L.halfDim,
    L.form (κ z) (fderiv ℂ κ z (0, a)) (fderiv ℂ κ z (0, b)) =
      ∑ i, (a.2 i * b.1 i - b.2 i * a.1 i)
  /-- The first Lagrangian is the zero section. -/
  mem_fst_iff : ∀ t q p, (t, q, p) ∈ U → (κ (t, q, p) ∈ L.fst ↔ p = 0)
  /-- The second Lagrangian is the graph. -/
  mem_snd_iff : ∀ t q p, (t, q, p) ∈ U →
    (κ (t, q, p) ∈ L.snd ↔ (t, q) ∈ zeroSection U ∧ p = coordGradient f (t, q))
  /-- The generating functions vanish on their critical sets. -/
  gen_eq_zero : ∀ z ∈ zeroSection U, coordGradient f z = 0 → f z = 0
  /-- The ratio of the volume forms has no zero. -/
  ratio_ne_zero : ∀ z ∈ zeroSection U, projectionRatio L κ f z ≠ 0

/-- The family of charts of such data. -/
def IsChartData.family {κ : Coord d × Coord L.halfDim × Coord L.halfDim → V}
    {f : Coord d × Coord L.halfDim → ℂ} {U : Set (Coord d × Coord L.halfDim × Coord L.halfDim)}
    (h : IsChartData L κ f U) : ChartFamily L :=
  { h with paramDim := d, domain := U, map := κ, gen := f }

/-- A map pulling the form back to the standard one is immersive. -/
theorem eq_zero_of_form_eq {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {ω : LinearMap.BilinForm ℂ V} {D : W × Coord n × Coord n →L[ℂ] V}
    (h : ∀ a b : Coord n × Coord n,
      ω (D (0, a)) (D (0, b)) = ∑ i, (a.2 i * b.1 i - b.2 i * a.1 i))
    {a : Coord n × Coord n} (ha : D (0, a) = 0) : a = 0 := by
  classical
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · have h' := h a (0, Pi.single j 1)
    rw [ha, map_zero, LinearMap.zero_apply] at h'
    simpa [Pi.single_apply, eq_comm] using h'
  · have h' := h a (Pi.single j 1, 0)
    rw [ha, map_zero, LinearMap.zero_apply] at h'
    simpa [Pi.single_apply, eq_comm] using h'

/-- A volume on the tangents of a parametrised Lagrangian does not vanish on the tangent frame of
a graph. -/
theorem volume_frame_ne_zero {n : ℕ} {vol : V [⋀^Fin n]→ₗ[ℂ] ℂ} {S : Coord n →L[ℂ] V}
    (hS : vol (fun j => S (Pi.single j 1)) ≠ 0) {M : Coord n →ₗ[ℂ] Coord n}
    (hM : ∀ a, S (M a) = 0 → a = 0) : vol (fun j => S (M (Pi.single j 1))) ≠ 0 := by
  have hdet : (LinearMap.toMatrix' M).det ≠ 0 := fun h => by
    obtain ⟨a, ha, ha0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    rw [LinearMap.toMatrix'_mulVec] at ha0
    exact ha (hM a (by rw [ha0, map_zero]))
  have h := alternatingMap_apply_matrix vol (S : Coord n →ₗ[ℂ] V) (LinearMap.toMatrix' M)
  rw [show (fun j => S (M (Pi.single j 1))) =
      fun j => (S : Coord n →ₗ[ℂ] V) ((LinearMap.toMatrix' M).col j) from funext fun j => by
    refine congrArg S (funext fun i => ?_)
    simp [LinearMap.toMatrix'_apply], h]
  exact mul_ne_zero hdet hS

variable [FiniteDimensional ℂ V]

/-- **Assembly of a family of charts at a clean point.** -/
theorem exists_isChartData {k : ℕ} {x : V} (hx : IsCleanAt L k x)
    {κ : Coord d × Coord L.halfDim × Coord L.halfDim → V} {t₀ : Coord d}
    {q₀ : Coord L.halfDim} (hκ : AnalyticAt ℂ κ (t₀, q₀, 0)) (hκx : κ (t₀, q₀, 0) = x)
    (hκM : ∀ᶠ z in 𝓝 (t₀, q₀, (0 : Coord L.halfDim)), κ z ∈ L.ambient)
    (hform : ∀ᶠ z in 𝓝 (t₀, q₀, (0 : Coord L.halfDim)), ∀ a b : Coord L.halfDim × Coord L.halfDim,
      L.form (κ z) (fderiv ℂ κ z (0, a)) (fderiv ℂ κ z (0, b)) =
        ∑ i, (a.2 i * b.1 i - b.2 i * a.1 i))
    (hκfst : ∀ᶠ z in 𝓝 (t₀, q₀), κ (z.1, z.2, 0) ∈ L.fst)
    {σ₀ : Coord L.halfDim → V} (hσ₀ : AnalyticAt ℂ σ₀ 0) (hσ₀x : σ₀ 0 = x)
    (hσ₀mem : ∀ᶠ b in 𝓝 0, σ₀ b ∈ L.fst) (hσ₀le : 𝓝[L.fst] x ≤ map σ₀ (𝓝 0))
    (hvol₀ : ∀ᶠ b in 𝓝 0,
      L.fstVolume (σ₀ b) (fun j => fderiv ℂ σ₀ b (Pi.single j 1)) ≠ 0)
    (htrans₀ : ∀ a b, fderiv ℂ κ (t₀, q₀, 0) (0, 0, a) = fderiv ℂ σ₀ 0 b → b = 0)
    {σ₁ : Coord L.halfDim → V} (hσ₁ : AnalyticAt ℂ σ₁ 0) (hσ₁x : σ₁ 0 = x)
    (hσ₁mem : ∀ᶠ b in 𝓝 0, σ₁ b ∈ L.snd) (hσ₁le : 𝓝[L.snd] x ≤ map σ₁ (𝓝 0))
    (hvol₁ : ∀ᶠ b in 𝓝 0,
      L.sndVolume (σ₁ b) (fun j => fderiv ℂ σ₁ b (Pi.single j 1)) ≠ 0)
    (htrans₁ : ∀ a b, fderiv ℂ κ (t₀, q₀, 0) (0, 0, a) = fderiv ℂ σ₁ 0 b → b = 0)
    (hiso : ∀ᶠ b in 𝓝 0, ∀ v w,
      L.form (σ₁ b) (fderiv ℂ σ₁ b v) (fderiv ℂ σ₁ b w) = 0)
    {N : Set (Coord d × Coord L.halfDim × Coord L.halfDim)} (hN : N ∈ 𝓝 (t₀, q₀, 0)) :
    ∃ (f : Coord d × Coord L.halfDim → ℂ)
      (U : Set (Coord d × Coord L.halfDim × Coord L.halfDim)),
      IsChartData L κ f U ∧ (t₀, q₀, 0) ∈ U ∧ U ⊆ N ∧ coordGradient f (t₀, q₀) = 0 := by
  obtain ⟨⟨χ, hχ, hχ0, hχinj, hle⟩, φ, hφ, hφ0, hφinj, hφmem, hφtan⟩ := hx
  set y₀ : Coord d × Coord L.halfDim × Coord L.halfDim := (t₀, q₀, 0) with hy₀
  have hκinj : ∀ a, fderiv ℂ κ y₀ (0, a) = 0 → a = 0 := fun a ha =>
    eq_zero_of_form_eq hform.self_of_nhds ha
  -- both Lagrangians as graphs
  obtain ⟨G₀, b₀, -, hb₀, -, hb₀0, hiff₀, htan₀⟩ := exists_graph hχ hχ0 hχinj hle L.fst_subset
    hκ hκx hκM hκinj hσ₀ hσ₀x hσ₀mem hσ₀le htrans₀
  obtain ⟨G, b, hG, hb, hG0, hb0, hiff, htan⟩ := exists_graph hχ hχ0 hχinj hle L.snd_subset
    hκ hκx hκM hκinj hσ₁ hσ₁x hσ₁mem hσ₁le htrans₁
  have hsec : Tendsto (fun z : Coord d × Coord L.halfDim => (z.1, z.2, (0 : Coord L.halfDim)))
      (𝓝 (t₀, q₀)) (𝓝 y₀) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have hgr : Tendsto (fun z : Coord d × Coord L.halfDim => (z.1, z.2, G z)) (𝓝 (t₀, q₀))
      (𝓝 y₀) := by
    have h := continuousAt_fst.prodMk (continuousAt_snd.prodMk hG.continuousAt)
    simpa [ContinuousAt, hG0, hy₀] using h
  have hG₀zero : ∀ᶠ z in 𝓝 (t₀, q₀), G₀ z = 0 := by
    filter_upwards [hsec.eventually hiff₀, hκfst] with z hz hm
    exact (hz.1 hm).symm
  -- the derivatives of the second graph are symmetric
  have hb' : Tendsto b (𝓝 (t₀, q₀)) (𝓝 0) := by
    simpa [ContinuousAt, hb0] using hb.continuousAt
  have hsymm : ∀ᶠ z in 𝓝 (t₀, q₀), ∀ v w,
      dotPairing L.halfDim (fderiv ℂ G z (0, v)) w =
        dotPairing L.halfDim (fderiv ℂ G z (0, w)) v := by
    filter_upwards [hgr.eventually hform, htan, hb'.eventually hiso] with z hf ht hi v w
    have h := hf (v, fderiv ℂ G z (0, v)) (w, fderiv ℂ G z (0, w))
    rw [← ht.2 v, ← ht.2 w, ht.1, hi] at h
    rw [Finset.sum_sub_distrib] at h
    simpa [dotPairing_apply] using sub_eq_zero.1 h.symm
  -- the intersection germ in the coordinates
  obtain ⟨e, R, hye, -, he, hsymm', -, -, -, hrec⟩ :=
    exists_localCoordinates hχ hχ0 hχinj hle hκ hκx hκM hκinj univ_mem
  have htgt : (t₀, R x) ∈ e.target := by
    have := e.map_source hye
    rwa [he, hκx] at this
  have hback : e.symm (t₀, R x) = y₀ := by conv_rhs => rw [← e.left_inv hye, he, hκx]
  let β : Coord d × (Fin k → ℂ) → Coord d × Coord L.halfDim × Coord L.halfDim :=
    fun w => e.symm (t₀ + w.1, R (φ w.2))
  have hφ' : AnalyticAt ℂ φ (0 : Coord d × (Fin k → ℂ)).2 := hφ
  have hβ : AnalyticAt ℂ β 0 :=
    (hsymm' _ htgt).comp_of_eq ((analyticAt_const.add analyticAt_fst).prod
      ((R.analyticAt _).comp (hφ'.comp analyticAt_snd))) (by simp [hφ0])
  have hβ0 : β 0 = y₀ := by simp [β, hφ0, hback]
  have hpair : Tendsto (fun w : Coord d × (Fin k → ℂ) => (t₀ + w.1, φ w.2)) (𝓝 0)
      (𝓝 (t₀, x)) := by
    have h : ContinuousAt (fun w : Coord d × (Fin k → ℂ) => (t₀ + w.1, φ w.2)) 0 :=
      (continuousAt_const.add continuousAt_fst).prodMk (hφ'.continuousAt.comp
      (continuousAt_snd : ContinuousAt Prod.snd (0 : Coord d × (Fin k → ℂ))))
    simpa [ContinuousAt, hφ0] using h
  have hevβ : ∀ᶠ w in 𝓝 0, (β w).1 = t₀ + w.1 ∧ κ (β w) = φ w.2 ∧ (β w).2.2 = 0 ∧
      G ((β w).1, (β w).2.1) = 0 := by
    have hproj : Tendsto (fun w => ((β w).1, (β w).2.1)) (𝓝 0) (𝓝 (t₀, q₀)) := by
      have h := (continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)).comp_of_eq
        hβ.continuousAt hβ0
      simpa [ContinuousAt, Function.comp_def, hβ0, hy₀] using h
    filter_upwards [hpair.eventually hrec, continuousAt_snd.tendsto.eventually hφmem,
      (hβ0 ▸ hβ.continuousAt.tendsto).eventually hiff₀,
      (hβ0 ▸ hβ.continuousAt.tendsto).eventually hiff,
      hproj.eventually hG₀zero] with w hw hwmem h0 h1 hz0
    obtain ⟨hwt, hwκ⟩ := hw (L.fst_subset hwmem.1)
    have h := e.right_inv hwt
    rw [he] at h
    have hp : (β w).2.2 = 0 := (h0.1 (by rw [hwκ]; exact hwmem.1)).trans hz0
    exact ⟨congrArg Prod.fst h, hwκ, hp, (h1.1 (by rw [hwκ]; exact hwmem.2)).symm.trans hp⟩
  set Dβ := fderiv ℂ β 0 with hDβ
  set Dφ := fderiv ℂ φ 0 with hDφ
  have hβd : HasFDerivAt β Dβ 0 := hβ.differentiableAt.hasFDerivAt
  have hfst : ∀ w : Coord d × (Fin k → ℂ), (Dβ w).1 = w.1 := fun w =>
    DFunLike.congr_fun (hβd.fst.unique (((hasFDerivAt_fst : HasFDerivAt Prod.fst
      (ContinuousLinearMap.fst ℂ (Coord d) (Fin k → ℂ)) 0).const_add t₀).congr_of_eventuallyEq
      (hevβ.mono fun w hw => hw.1))) w
  have hthd : ∀ w : Coord d × (Fin k → ℂ), (Dβ w).2.2 = 0 := fun w =>
    DFunLike.congr_fun (hβd.snd.snd.unique ((hasFDerivAt_const (0 : Coord L.halfDim) 0
      ).congr_of_eventuallyEq (hevβ.mono fun w hw => hw.2.2.1))) w
  have hκβ : ∀ w : Coord d × (Fin k → ℂ), fderiv ℂ κ y₀ (Dβ w) = Dφ w.2 := fun w =>
    DFunLike.congr_fun (((hβ0.symm ▸ hκ.differentiableAt.hasFDerivAt :
        HasFDerivAt κ (fderiv ℂ κ y₀) (β 0)).comp 0 hβd).unique
      (((hφ'.differentiableAt.hasFDerivAt).comp (0 : Coord d × (Fin k → ℂ)) hasFDerivAt_snd
        ).congr_of_eventuallyEq (hevβ.mono fun w hw => hw.2.1))) w
  let Φ : (Fin (d + k) → ℂ) ≃L[ℂ] Coord d × (Fin k → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let γ : (Fin (d + k) → ℂ) → Coord d × Coord L.halfDim :=
    fun w => ((β (Φ w)).1, (β (Φ w)).2.1)
  have hγ : AnalyticAt ℂ γ 0 := by
    have h : AnalyticAt ℂ (fun w => β (Φ w)) 0 :=
      hβ.comp_of_eq (Φ.toContinuousLinearMap.analyticAt 0) (map_zero Φ)
    exact (analyticAt_fst.comp h).prod ((analyticAt_fst.comp analyticAt_snd).comp h)
  have hγ0 : γ 0 = (t₀, q₀) := by simp [γ, hβ0, hy₀]
  have hγd : ∀ w, fderiv ℂ γ 0 w = ((Dβ (Φ w)).1, (Dβ (Φ w)).2.1) := fun w => by
    have h : HasFDerivAt (fun w => β (Φ w)) (Dβ.comp Φ.toContinuousLinearMap) 0 :=
      ((map_zero Φ).symm ▸ hβd : HasFDerivAt β Dβ (Φ 0)).comp 0 Φ.hasFDerivAt
    rw [show fderiv ℂ γ 0 = _ from (h.fst.prodMk h.snd.fst).fderiv]
    rfl
  have hGγ : ∀ᶠ w in 𝓝 0, G (γ w) = 0 :=
    ((Φ.continuous.tendsto' 0 0 (map_zero Φ)).eventually hevβ).mono fun w hw => hw.2.2.2
  have hinj : Function.Injective (fderiv ℂ γ 0) := (injective_iff_map_eq_zero _).2 fun w hw => by
    rw [hγd] at hw
    have h1 : (Dβ (Φ w)).1 = 0 := congrArg Prod.fst hw
    have h2 : (Dβ (Φ w)).2.1 = 0 := congrArg Prod.snd hw
    have hw1 : (Φ w).1 = 0 := (hfst _).symm.trans h1
    have h3 := hκβ (Φ w)
    rw [show Dβ (Φ w) = 0 from Prod.ext h1 (Prod.ext h2 (hthd _)), map_zero] at h3
    have hw2 : (Φ w).2 = 0 := hφinj (h3.symm.trans (map_zero Dφ).symm)
    exact Φ.map_eq_zero_iff.1 (Prod.ext hw1 hw2)
  have hsub : Function.Surjective fun w => (fderiv ℂ γ 0 w).1 := fun v =>
    ⟨Φ.symm (v, 0), by simp [hγd, hfst]⟩
  have hGd : HasFDerivAt G (fderiv ℂ G (t₀, q₀)) (γ 0) := hγ0.symm ▸ hG.differentiableAt.hasFDerivAt
  have hker : ∀ v, fderiv ℂ G (t₀, q₀) v = 0 →
      v ∈ (fderiv ℂ γ 0 : (Fin (d + k) → ℂ) →ₗ[ℂ] Coord d × Coord L.halfDim).range := by
    intro v hv
    have hann : ∀ w, fderiv ℂ G (t₀, q₀) (fderiv ℂ γ 0 w) = 0 := fun w =>
      DFunLike.congr_fun ((hGd.comp 0 hγ.differentiableAt.hasFDerivAt).unique
        ((hasFDerivAt_const (0 : Coord L.halfDim) 0).congr_of_eventuallyEq hGγ)) w
    set w₁ := Φ.symm (v.1, 0) with hw₁
    set η := (v - fderiv ℂ γ 0 w₁).2 with hη
    have hv' : v - fderiv ℂ γ 0 w₁ = ((0 : Coord d), η) :=
      Prod.ext (by simp [hγd, hfst, hw₁]) rfl
    have hη0 : fderiv ℂ G (t₀, q₀) (0, η) = 0 := by rw [← hv', map_sub, hv, hann, sub_self]
    have hG₀d : fderiv ℂ G₀ (t₀, q₀) = 0 :=
      ((hasFDerivAt_const (0 : Coord L.halfDim) (t₀, q₀)).congr_of_eventuallyEq hG₀zero).fderiv
    have hcone : ∀ {S : Set V} {σ : Coord L.halfDim → V} (u : Coord L.halfDim),
        AnalyticAt ℂ σ 0 → σ 0 = x → (∀ᶠ c in 𝓝 0, σ c ∈ S) →
        fderiv ℂ σ 0 u ∈ tangentConeAt ℂ S x := by
      intro S σ u hσ hσx hσS
      have hl : HasDerivAt (fun c : ℂ => c • u) u 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const u
      have hd : HasDerivAt (fun c : ℂ => σ (c • u)) (fderiv ℂ σ 0 u) 0 :=
        (show HasFDerivAt σ (fderiv ℂ σ 0) ((0 : ℂ) • u) by
          rw [zero_smul]; exact hσ.differentiableAt.hasFDerivAt).comp_hasDerivAt 0 hl
      have := mem_tangentConeAt_of_curve hd
        ((Continuous.tendsto' (by fun_prop : Continuous fun c : ℂ => c • u) 0 0
          (zero_smul ℂ u)).eventually hσS)
      simpa [hσx] using this
    have h0 : fderiv ℂ σ₀ 0 (fderiv ℂ b₀ (t₀, q₀) (0, η)) = fderiv ℂ κ y₀ (0, η, 0) := by
      have h := htan₀.self_of_nhds.2 η
      rw [hb₀0, hG₀d, hG₀zero.self_of_nhds] at h
      simpa [hy₀] using h
    have h1 : fderiv ℂ σ₁ 0 (fderiv ℂ b (t₀, q₀) (0, η)) = fderiv ℂ κ y₀ (0, η, 0) := by
      have h := htan.self_of_nhds.2 η
      rwa [hb0, hη0, hG0] at h
    obtain ⟨u, hu⟩ := hφtan (fderiv ℂ κ y₀ (0, η, 0))
      ⟨h0 ▸ hcone _ hσ₀ hσ₀x hσ₀mem, h1 ▸ hcone _ hσ₁ hσ₁x hσ₁mem⟩
    have hdiff : Dβ ((0 : Coord d), u) = ((0 : Coord d), η, (0 : Coord L.halfDim)) := by
      have h2 : (Dβ ((0 : Coord d), u)).2 - (η, 0) = 0 := hκinj _ (by
        rw [show ((0 : Coord d), (Dβ ((0 : Coord d), u)).2 - (η, (0 : Coord L.halfDim))) =
            Dβ ((0 : Coord d), u) - ((0 : Coord d), η, (0 : Coord L.halfDim)) from
          Prod.ext (by simp [hfst]) rfl, map_sub, hκβ, hu, sub_self])
      exact Prod.ext (hfst _) (sub_eq_zero.1 h2)
    have hv'' : fderiv ℂ γ 0 (Φ.symm ((0 : Coord d), u)) = ((0 : Coord d), η) := by
      simp [hγd, hdiff]
    exact ⟨w₁ + Φ.symm ((0 : Coord d), u), by
      change fderiv ℂ γ 0 (w₁ + Φ.symm ((0 : Coord d), u)) = v
      rw [map_add, hv'', ← hv', add_sub_cancel]⟩
  obtain ⟨f, hf, hfev⟩ := exists_generatingFunction hG hsymm hγ hγ0 hinj hGγ hsub hker
  -- a domain
  obtain ⟨e', R', hye', he's, -, -, he'M, he'inj, he'open, -⟩ :=
    exists_localCoordinates hχ hχ0 hχinj hle hκ hκx hκM hκinj
      (inter_mem hN (inter_mem hform (inter_mem hiff₀ hiff)))
  have hevZ : ∀ᶠ z in 𝓝 (t₀, q₀), (z.1, z.2, (0 : Coord L.halfDim)) ∈ e'.source ∧
      (z.1, z.2, G z) ∈ e'.source ∧ AnalyticAt ℂ G z ∧ AnalyticAt ℂ f z ∧
      coordGradient f z = G z ∧ (G z = 0 → f z = 0) ∧ G₀ z = 0 ∧
      (κ (z.1, z.2, G₀ z) = σ₀ (b₀ z) ∧ ∀ a, fderiv ℂ σ₀ (b₀ z) (fderiv ℂ b₀ z (0, a)) =
        fderiv ℂ κ (z.1, z.2, G₀ z) (0, a, fderiv ℂ G₀ z (0, a))) ∧
      (κ (z.1, z.2, G z) = σ₁ (b z) ∧ ∀ a, fderiv ℂ σ₁ (b z) (fderiv ℂ b z (0, a)) =
        fderiv ℂ κ (z.1, z.2, G z) (0, a, fderiv ℂ G z (0, a))) ∧
      L.fstVolume (σ₀ (b₀ z)) (fun j => fderiv ℂ σ₀ (b₀ z) (Pi.single j 1)) ≠ 0 ∧
      L.sndVolume (σ₁ (b z)) (fun j => fderiv ℂ σ₁ (b z) (Pi.single j 1)) ≠ 0 := by
    filter_upwards [hsec.eventually (e'.open_source.eventually_mem hye'),
      hgr.eventually (e'.open_source.eventually_mem hye'), hG.eventually_analyticAt,
      hf.eventually_analyticAt, hfev, hG₀zero, htan₀, htan,
      (show Tendsto b₀ (𝓝 (t₀, q₀)) (𝓝 0) by
        simpa [ContinuousAt, hb₀0] using hb₀.continuousAt).eventually hvol₀,
      hb'.eventually hvol₁] with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact ⟨h1, h2, h3, h4, h5.1, h5.2, h6, h7, h8, h9, h10⟩
  obtain ⟨Z, hZ, hZo, hz₀Z⟩ := _root_.mem_nhds_iff.1 hevZ
  set U := e'.source ∩ (fun z : Coord d × Coord L.halfDim × Coord L.halfDim => (z.1, z.2.1)) ⁻¹' Z
    with hU
  have hUo : IsOpen U := e'.open_source.inter (hZo.preimage (by fun_prop))
  have hzs : zeroSection U = Z := Set.ext fun z => ⟨fun h => h.2, fun h => ⟨(hZ h).1, h⟩⟩
  have hgrad : ∀ z ∈ Z, coordGradient f z = G z := fun z hz => (hZ hz).2.2.2.2.1
  refine ⟨f, U, ⟨hUo, fun z hz => (he'M z hz.1).2, ?_, ?_, fun z hz => (he'M z hz.1).1,
    fun t a c ha hc => he'inj t a c ha.1 hc.1, he'open U hUo inter_subset_left,
    fun z hz => (he's hz.1).2.1, ?_, ?_, ?_, ?_⟩, ⟨hye', hz₀Z⟩, fun z hz => (he's hz.1).1,
    (hgrad _ hz₀Z).trans hG0⟩
  · rw [hzs]
    exact fun z hz => (hZ hz).2.2.2.1
  · rw [hzs]
    intro z hz
    rw [hgrad z hz]
    exact ⟨(hZ hz).2.1, hz⟩
  · intro t q p hp
    have h : κ (t, q, p) ∈ L.fst ↔ p = G₀ (t, q) := (he's hp.1).2.2.1
    rwa [(hZ hp.2).2.2.2.2.2.2.1] at h
  · intro t q p hp
    have h : κ (t, q, p) ∈ L.snd ↔ p = G (t, q) := (he's hp.1).2.2.2
    rw [hzs, hgrad (t, q) hp.2, h]
    exact ⟨fun hpG => ⟨hp.2, hpG⟩, fun hh => hh.2⟩
  · rw [hzs]
    intro z hz hg
    exact (hZ hz).2.2.2.2.2.1 (by rwa [← hgrad z hz])
  · rw [hzs]
    intro z hz
    obtain ⟨hs0, hs1, -, -, -, -, hG₀z, ⟨ht0, ht0'⟩, ⟨ht1, ht1'⟩, hv0, hv1⟩ := hZ hz
    have hd₀ : fderiv ℂ G₀ z = 0 :=
      ((hasFDerivAt_const (0 : Coord L.halfDim) z).congr_of_eventuallyEq
        ((hZo.eventually_mem hz).mono fun w hw => (hZ hw).2.2.2.2.2.2.1)).fderiv
    have hd₁ : fderiv ℂ (coordGradient f) z = fderiv ℂ G z :=
      Filter.EventuallyEq.fderiv_eq ((hZo.eventually_mem hz).mono fun w hw => hgrad w hw)
    rw [hG₀z] at ht0 ht0'
    simp only [hd₀, zero_apply] at ht0'
    simp only [projectionRatio, hgrad z hz, hd₁, ← ht0', ← ht1', ht0, ht1]
    refine div_ne_zero ?_ ?_
    · exact volume_frame_ne_zero hv0 (M := (fderiv ℂ b₀ z).toLinearMap ∘ₗ LinearMap.inr ℂ _ _)
        fun a ha => congrArg Prod.fst (eq_zero_of_form_eq (he's hs0).2.1 (a := (a, 0))
          ((ht0' a).symm.trans ha))
    · exact volume_frame_ne_zero hv1 (M := (fderiv ℂ b z).toLinearMap ∘ₗ LinearMap.inr ℂ _ _)
        fun a ha => congrArg Prod.fst (eq_zero_of_form_eq (he's hs1).2.1
          (a := (a, fderiv ℂ G z (0, a))) ((ht1' a).symm.trans ha))

end FarTopology.SkeinFloer

end
