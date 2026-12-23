/-
Small deformations of a manifold that move every point off a closed set freely.
-/
import Canon.Lemmas.BareCurves.ParametricTransversality
import Canon.Lemmas.Manifold.ClosedCriticalValues
import Canon.Lemmas.Manifold.OpenRetraction

/-!
# Free deformations

A manifold without boundary has small deformations that depend on finitely many parameters, fix
the points of a given closed set and move every other point freely.  For almost all parameters they
make a given map transverse to another one, if it is transverse over the closed set.

## Main results

* `Manifold.exists_isFreeDeformation`: there are such deformations.
* `Manifold.IsFreeDeformation.ae_surjective_sumDeriv`: almost all of them make maps transverse.
-/

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- A smooth map with a surjective differential at a point has surjective differentials near it. -/
theorem eventually_surjective_mfderiv_of_isOpen {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : V → X} {O : Set V} (hO : IsOpen O)
    (hf : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ f O) {y : V} (hy : y ∈ O)
    (h : Surjective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f y)) :
    ∀ᶠ z in 𝓝 y, Surjective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f z) := by
  set χ := extChartAt 𝓘(ℝ, E) (f y)
  have hχ : IsOpen χ.source := isOpen_extChartAt_source _
  have hO' : IsOpen (O ∩ f ⁻¹' χ.source) := hf.continuousOn.isOpen_inter_preimage hO hχ
  have hy' : y ∈ O ∩ f ⁻¹' χ.source := ⟨hy, mem_extChartAt_source _⟩
  have hχf : ContDiffOn ℝ ∞ (χ ∘ f) (O ∩ f ⁻¹' χ.source) := by
    refine contMDiffOn_iff_contDiffOn.1 (ContMDiffOn.comp (t := χ.source) ?_
      (hf.mono inter_subset_left) fun z hz => hz.2)
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have key {z : V} (hz : z ∈ O ∩ f ⁻¹' χ.source) :
      Surjective (fderiv ℝ (χ ∘ f) z) ↔ Surjective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f z) := by
    let G : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) χ (f z)
    have hG : Bijective G := (isInvertible_mfderiv_extChartAt hz.2).bijective
    let D : V →L[ℝ] E := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f z
    have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) χ (f z) G :=
      (mdifferentiableAt_extChartAt (by
        rw [← extChartAt_source 𝓘(ℝ, E)]; exact hz.2)).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) f z D :=
      ((hf.contMDiffAt (hO.mem_nhds hz.1)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 : HasFDerivAt (χ ∘ f) (G.comp D) z := (h1.comp z h2).hasFDerivAt
    rw [h3.fderiv]
    exact ⟨fun h x => by
      obtain ⟨v, hv⟩ := h (G x)
      exact ⟨v, hG.1 hv⟩, fun h => hG.2.comp h⟩
  have hc : ContinuousAt (fderiv ℝ (χ ∘ f)) y :=
    ((hχf.contDiffAt (hO'.mem_nhds hy')).fderiv_right (m := 0) (by simp)).continuousAt
  filter_upwards [hO'.mem_nhds hy',
    hc.eventually (ClosedCriticalValues.eventually_surjective ((key hy').2 h))] with z hz hz'
  exact (key hz).1 hz'

variable (E) in
/-- A **free deformation** of a manifold off a closed set `D`: a family of homotopies `h (w, t, ·)`
of the identity, smooth in the parameter `w` of length below one too, that is constant to first
order for `t ≤ 0` and over `D`, and moves every other point freely for `t > 0`. -/
structure IsFreeDeformation {N : ℕ} (D : Set X) (h : EuclideanSpace ℝ (Fin N) × ℝ × X → X) :
    Prop where
  contMDiffOn : ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))) 𝓘(ℝ, E) ∞
    h (ball 0 1 ×ˢ univ)
  apply_eq : ∀ w t x, t ≤ 0 ∨ x ∈ D → h (w, t, x) = x
  hasMFDerivAt : ∀ w ∈ ball 0 1, ∀ t x, t ≤ 0 ∨ x ∈ D → HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
    𝓘(ℝ, E) (fun p => h (w, p)) (t, x) (ContinuousLinearMap.snd ℝ ℝ E)
  surjective : ∀ w ∈ ball 0 1, ∀ t x, ¬(t ≤ 0 ∨ x ∈ D) → Surjective
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, E) (fun v => h (v, t, x)) w)

/-- Every closed set has free deformations, as small as one likes. -/
theorem exists_isFreeDeformation [T2Space X] [SigmaCompactSpace X] {D : Set X} (hD : IsClosed D)
    {O : Set (X × X)} (hO : IsOpen O) (hdiag : ∀ x, (x, x) ∈ O) :
    ∃ (N : ℕ) (h : EuclideanSpace ℝ (Fin N) × ℝ × X → X), IsFreeDeformation E D h ∧
      ∀ w ∈ ball 0 1, ∀ t x, (x, h (w, t, x)) ∈ O := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, fun p => p.2.2, ⟨fun p => isEmptyElim p.2.2, fun _ _ x => isEmptyElim x,
      fun _ _ _ x => isEmptyElim x, fun _ _ _ x => isEmptyElim x⟩, fun _ _ _ x => isEmptyElim x⟩
  obtain ⟨N, e, O₁, ρ, he, -, -, hO₁, hρ, heO, hρe⟩ := exists_retraction_of_sigmaCompact (E := E) X
  let V := EuclideanSpace ℝ (Fin N)
  have hρat (x : X) : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) ρ (e x) :=
    (hρ.contMDiffAt (hO₁.mem_nhds (heO x))).mdifferentiableAt (by simp)
  have hid (x : X) : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) id x
      ((show V →L[ℝ] E from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ (e x)).comp
        (show E →L[ℝ] V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x)) := by
    have h1 := (hρat x).hasMFDerivAt.comp x (he.mdifferentiableAt (by simp)).hasMFDerivAt
    rwa [show ρ ∘ e = id from funext hρe] at h1
  have hcomp (x : X) : (show V →L[ℝ] E from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ (e x)).comp
      (show E →L[ℝ] V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x) = ContinuousLinearMap.id ℝ E :=
    (hid x).mfderiv.symm.trans mfderiv_id
  -- the size of the deformation
  let good (x : X) (v : V) : Prop := e x + v ∈ O₁ ∧ (x, ρ (e x + v)) ∈ O ∧
    Surjective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ (e x + v))
  have hgood (x₀ : X) : ∀ᶠ p : X × V in 𝓝 (x₀, 0), good p.1 p.2 := by
    have hm : Tendsto (fun p : X × V => e p.1 + p.2) (𝓝 (x₀, 0)) (𝓝 (e x₀)) := by
      have h1 : Continuous fun p : X × V => e p.1 + p.2 :=
        (he.continuous.comp continuous_fst).add continuous_snd
      simpa using h1.tendsto (x₀, 0)
    have hρ0 : Tendsto ρ (𝓝 (e x₀)) (𝓝 x₀) := by
      have h1 := (hρ.contMDiffAt (hO₁.mem_nhds (heO x₀))).continuousAt.tendsto
      rwa [hρe] at h1
    refine (hm.eventually (hO₁.mem_nhds (heO x₀))).and ((((continuous_fst.tendsto (x₀, (0 : V))
      ).prodMk_nhds (hρ0.comp hm)).eventually (hO.mem_nhds (hdiag x₀))).and
      (hm.eventually (eventually_surjective_mfderiv_of_isOpen hO₁ hρ (heO x₀) fun v => ?_)))
    exact ⟨(show E →L[ℝ] V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x₀) v,
      DFunLike.congr_fun (hcomp x₀) v⟩
  obtain ⟨δ, hδ⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) 𝓘(ℝ, E)
    (t := fun x : X => {d : ℝ | 0 < d ∧ ∀ v : V, ‖v‖ ≤ d → good x v})
    (fun x => (convex_iff_ordConnected.2 ⟨fun a ha b hb c hc =>
      ⟨ha.1.trans_le hc.1, fun v hv => hb.2 v (hv.trans hc.2)⟩⟩)) fun x₀ => by
        obtain ⟨P, hP, Q, hQ, hPQ⟩ :=
          eventually_prod_iff.1 (nhds_prod_eq (X := X) (Y := V) ▸ hgood x₀)
        obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hQ
        exact ⟨ε, hP.mono fun x hx => ⟨hε, fun v hv => hPQ hx (hball (by simpa using hv))⟩⟩
  obtain ⟨χ, hχ, hχr, hχD, -⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤) 𝓘(ℝ, E) hD
    isClosed_empty (disjoint_empty D)
  have hχ' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ := hχ
  let b (p : ℝ × X) : ℝ := Real.smoothTransition p.1 * χ p.2
  have hb : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ b :=
    (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul (hχ'.comp contMDiff_snd)
  have hb0 (p : ℝ × X) : 0 ≤ b p ∧ b p ≤ 1 := by
    have h1 := hχr (mem_range_self p.2)
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) h1.1,
      mul_le_one₀ (Real.smoothTransition.le_one _) h1.1 h1.2⟩
  have hbD (t : ℝ) (x : X) : b (t, x) = 0 ↔ t ≤ 0 ∨ x ∈ D := by
    simp only [b, mul_eq_zero, Real.smoothTransition.zero_iff_nonpos, hχD]
  let c (p : ℝ × X) : ℝ := b p * δ p.2
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ c := hb.mul (δ.contMDiff.comp contMDiff_snd)
  let ψ (p : V × ℝ × X) : V := e p.2.2 + (b p.2 * c p.2) • p.1
  have hψ : ContMDiff (𝓘(ℝ, V).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))) 𝓘(ℝ, V) ∞ ψ := by
    have h1 : ContMDiff (𝓘(ℝ, V).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))) 𝓘(ℝ, E) ∞
        fun p : V × ℝ × X => p.2.2 := contMDiff_snd.comp contMDiff_snd
    exact (he.comp h1).add (((hb.mul hc).comp contMDiff_snd).smul contMDiff_fst)
  have hψg (w : V) (hw : w ∈ ball 0 1) (t : ℝ) (x : X) :
      good x ((b (t, x) * c (t, x)) • w) := by
    refine (hδ x).2 _ ?_
    have h1 := hb0 (t, x)
    have h2 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.1 hw).le
    have h3 : 0 ≤ δ x := (hδ x).1.le
    have h4 : 0 ≤ b (t, x) * (b (t, x) * δ x) := mul_nonneg h1.1 (mul_nonneg h1.1 h3)
    rw [norm_smul, Real.norm_of_nonneg h4]
    calc b (t, x) * (b (t, x) * δ x) * ‖w‖ ≤ 1 * (1 * δ x) * 1 := by
          gcongr
          exacts [mul_nonneg h1.1 h3, h1.2, h1.2]
      _ = δ x := by ring
  refine ⟨N, fun p => ρ (ψ p), ⟨hρ.comp hψ.contMDiffOn fun p hp => (hψg p.1 hp.1 p.2.1 p.2.2).1,
    fun w t x hx => ?_, fun w hw t x hx => ?_, fun w hw t x hx => ?_⟩,
    fun w hw t x => (hψg w hw t x).2.1⟩
  · simp [ψ, (hbD t x).2 hx, hρe]
  · have h0 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) (fun p => b p * c p) (t, x)
        (0 : ℝ × E →L[ℝ] ℝ) := by
      let B : ℝ × E →L[ℝ] ℝ := mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) b (t, x)
      let C : ℝ × E →L[ℝ] ℝ := mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) c (t, x)
      have h1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) (fun p => b p * c p) (t, x)
          (b (t, x) • C + (b (t, x) * δ x) • B) :=
        (hb.mdifferentiableAt (by simp)).hasMFDerivAt.mul
          (hc.mdifferentiableAt (by simp)).hasMFDerivAt
      have h2 : b (t, x) • C + (b (t, x) * δ x) • B = 0 := by simp [(hbD t x).2 hx]
      rwa [h2] at h1
    let e' : E →L[ℝ] V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x
    let F : ℝ →L[ℝ] V := (1 : ℝ →L[ℝ] ℝ).smulRight w
    have h1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) (fun p => ψ (w, p)) (t, x)
        (e'.comp (ContinuousLinearMap.snd ℝ ℝ E)) := by
      have h2 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, V)
          (fun p : ℝ × X => e p.2 + F (b p * c p)) (t, x)
          (e'.comp (ContinuousLinearMap.snd ℝ ℝ E) + F.comp (0 : ℝ × E →L[ℝ] ℝ)) :=
        ((he.mdifferentiableAt (by simp)).hasMFDerivAt.comp (t, x) (hasMFDerivAt_snd (t, x))).add
          (F.hasMFDerivAt.comp (t, x) h0)
      rwa [ContinuousLinearMap.comp_zero, add_zero] at h2
    let R : V →L[ℝ] E := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ (e x)
    have h2 : ψ (w, t, x) = e x := by simp [ψ, (hbD t x).2 hx]
    have h3 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) ρ (ψ (w, t, x)) R := by
      rw [h2]
      exact (hρat x).hasMFDerivAt
    have h4 : R.comp (e'.comp (ContinuousLinearMap.snd ℝ ℝ E)) = ContinuousLinearMap.snd ℝ ℝ E :=
      congrArg (fun L : E →L[ℝ] E => L.comp (ContinuousLinearMap.snd ℝ ℝ E)) (hcomp x)
    exact (congrArg (HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun p => ρ (ψ (w, p))) (t, x))
      h4).mp (h3.comp (t, x) h1)
  · have h1 := hψg w hw t x
    have h4 : b (t, x) * c (t, x) ≠ 0 := by
      have h5 := mt (hbD t x).1 hx
      exact mul_ne_zero h5 (mul_ne_zero h5 (hδ x).1.ne')
    let R : V →L[ℝ] E := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ (ψ (w, t, x))
    have hR : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) ρ (ψ (w, t, x)) R :=
      ((hρ.contMDiffAt (hO₁.mem_nhds h1.1)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasFDerivAt (fun v : V => ψ (v, t, x))
        ((b (t, x) * c (t, x)) • ContinuousLinearMap.id ℝ V) w :=
      ((hasFDerivAt_id w).const_smul (b (t, x) * c (t, x))).const_add (e x)
    have h3 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) (fun v => ρ (ψ (v, t, x))) w
      (R.comp ((b (t, x) * c (t, x)) • ContinuousLinearMap.id ℝ V)) := hR.comp w h2.hasMFDerivAt
    rw [h3.mfderiv]
    intro u
    obtain ⟨v, hv⟩ := h1.2.2 u
    exact ⟨(b (t, x) * c (t, x))⁻¹ • v, Eq.trans (congrArg R (smul_inv_smul₀ h4 v)) hv⟩

variable {EA HA A : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} [TopologicalSpace A] [ChartedSpace HA A]
  [IsManifold IA ∞ A] [SecondCountableTopology A]
  {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B] [SecondCountableTopology B]
  {E' Z : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace Z] [ChartedSpace E' Z] [IsManifold 𝓘(ℝ, E') ∞ Z]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- **Transversality by a free deformation.** Let `Φ` be transverse to `g`, and let the time `τ` of
a free deformation off `D` depend on the point.  If `Φ ∘ f` is transverse to `g` where `τ ≤ 0` and
over `D`, then `Φ` after the deformed map is transverse to `g` everywhere, for almost all
parameters. -/
theorem IsFreeDeformation.ae_surjective_sumDeriv {N : ℕ} {D : Set X}
    {h : EuclideanSpace ℝ (Fin N) × ℝ × X → X} (hh : IsFreeDeformation E D h) {τ : A → ℝ}
    (hτ : ContMDiff IA 𝓘(ℝ, ℝ) ∞ τ) {f : A → X} (hf : ContMDiff IA 𝓘(ℝ, E) ∞ f) {Φ : X → Z}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ Φ) {g : B → Z} (hg : ContMDiff IB 𝓘(ℝ, E') ∞ g)
    (hΦg : ∀ x, ∀ q ∈ IB.interior B, Φ x = g q →
      Surjective (sumDeriv 𝓘(ℝ, E) IB 𝓘(ℝ, E') Φ g x q))
    (hfg : ∀ p ∈ IA.interior A, ∀ q ∈ IB.interior B, τ p ≤ 0 ∨ f p ∈ D → Φ (f p) = g q →
      Surjective (sumDeriv IA IB 𝓘(ℝ, E') (Φ ∘ f) g p q)) :
    ∀ᵐ w, w ∈ ball 0 1 → ∀ p ∈ IA.interior A, ∀ q ∈ IB.interior B, Φ (h (w, τ p, f p)) = g q →
      Surjective (sumDeriv IA IB 𝓘(ℝ, E') (fun p => Φ (h (w, τ p, f p))) g p q) := by
  let V := EuclideanSpace ℝ (Fin N)
  let w (p : V × A) : X := h (p.1, τ p.2, f p.2)
  have hw : ContMDiffOn (𝓘(ℝ, V).prod IA) 𝓘(ℝ, E) ∞ w (ball 0 1 ×ˢ univ) :=
    hh.contMDiffOn.comp (contMDiff_fst.prodMk ((hτ.comp contMDiff_snd).prodMk
      (hf.comp contMDiff_snd))).contMDiffOn fun p hp => ⟨hp.1, mem_univ _⟩
  have hO : IsOpen (ball (0 : V) 1 ×ˢ (univ : Set A)) := isOpen_ball.prod isOpen_univ
  have hs : ∀ z ∈ ball (0 : V) 1, ∀ p ∈ IA.interior A, ∀ q ∈ IB.interior B, Φ (w (z, p)) = g q →
      Surjective (sumDeriv (𝓘(ℝ, V).prod IA) IB 𝓘(ℝ, E') (Φ ∘ w) g (z, p) q) := by
    intro z hz p hp q hq hpq e
    let w' : V × EA →L[ℝ] E := mfderiv (𝓘(ℝ, V).prod IA) 𝓘(ℝ, E) w (z, p)
    let Φ' : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') Φ (w (z, p))
    have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') Φ (w (z, p)) Φ' :=
      (hΦ.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasMFDerivAt (𝓘(ℝ, V).prod IA) 𝓘(ℝ, E) w (z, p) w' :=
      ((hw.contMDiffAt (hO.mem_nhds (mk_mem_prod hz (mem_univ p)))).mdifferentiableAt
        (by simp)).hasMFDerivAt
    by_cases hpD : τ p ≤ 0 ∨ f p ∈ D
    · let f' : EA →L[ℝ] E := mfderiv IA 𝓘(ℝ, E) f p
      let τ' : EA →L[ℝ] ℝ := mfderiv IA 𝓘(ℝ, ℝ) τ p
      have hwp : w (z, p) = f p := hh.apply_eq z _ _ hpD
      have h3 : HasMFDerivAt IA 𝓘(ℝ, E) (fun p => w (z, p)) p
          (w'.comp ((0 : EA →L[ℝ] V).prod (ContinuousLinearMap.id ℝ EA))) :=
        h2.comp p ((hasMFDerivAt_const z p).prodMk (hasMFDerivAt_id p))
      have hf' : HasMFDerivAt IA 𝓘(ℝ, E) f p f' := (hf.mdifferentiableAt (by simp)).hasMFDerivAt
      have h4 : HasMFDerivAt IA (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun p => (τ p, f p)) p (τ'.prod f') :=
        (hτ.mdifferentiableAt (by simp)).hasMFDerivAt.prodMk hf'
      have h5 : w'.comp ((0 : EA →L[ℝ] V).prod (ContinuousLinearMap.id ℝ EA)) = f' :=
        h3.mfderiv.symm.trans ((hh.hasMFDerivAt z hz (τ p) (f p) hpD).comp p h4).mfderiv
      obtain ⟨⟨a, b⟩, hab⟩ := hfg p hp q hq hpD (hwp ▸ hpq) e
      refine ⟨((0, a), b), Eq.trans ?_ hab⟩
      have h6 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') Φ (f p) Φ' := hwp ▸ h1
      exact congrArg (· + (show EB →L[ℝ] E' from mfderiv IB 𝓘(ℝ, E') g q) b)
        ((congrArg (fun L : V × EA →L[ℝ] E' => L (0, a)) (h1.comp (z, p) h2).mfderiv).trans
          ((congrArg (fun L : EA →L[ℝ] E => Φ' (L a)) h5).trans
            (congrArg (fun L : EA →L[ℝ] E' => L a) (h6.comp p hf').mfderiv.symm)))
    · obtain ⟨⟨u, b⟩, hub⟩ := hΦg _ q hq hpq e
      obtain ⟨v, hv⟩ := hh.surjective z hz (τ p) (f p) hpD u
      have h3 : HasMFDerivAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod IA) (fun v : V => (v, p)) z
          ((ContinuousLinearMap.id ℝ V).prod (0 : V →L[ℝ] EA)) :=
        (hasMFDerivAt_id z).prodMk (hasMFDerivAt_const p z)
      refine ⟨((v, 0), b), Eq.trans ?_ hub⟩
      exact congrArg (· + (show EB →L[ℝ] E' from mfderiv IB 𝓘(ℝ, E') g q) b)
        ((congrArg (fun L : V × EA →L[ℝ] E' => L (v, 0)) (h1.comp (z, p) h2).mfderiv).trans
          (congrArg Φ' ((congrArg (fun L : V →L[ℝ] E => L v)
            (h2.comp z h3).mfderiv).symm.trans hv)))
  filter_upwards [BareCurves.ae_surjective_sumDeriv (volume : Measure V) (y := id) isOpen_ball
    contDiffOn_id le_rfl (hΦ.comp_contMDiffOn hw) hg hs] with w hw hw1
  exact hw w hw1 rfl

end Manifold
