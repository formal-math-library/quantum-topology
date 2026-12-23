/-
A map becomes transverse by a small homotopy that is fixed on a closed set.
-/
import Canon.Lemmas.BareCurves.ParametricTransversality
import Canon.Lemmas.Manifold.ClosedCriticalValues
import Canon.Lemmas.Manifold.OpenRetraction
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Relative transversality

Let `F` be a smooth map of a manifold with boundary to a manifold `X` without boundary, and let `C`
be a closed set that contains the boundary.  A small homotopy of `F` that is fixed on `C` ends in a
map that is transverse to a given map away from `C`.  For `X` is a retract of an open set of a
Euclidean space, so the points outside `C` can be moved in every direction; then almost every
motion will do.

## Main results

* `Manifold.exists_family_surjective`: families of maps that are fixed on a closed set.
* `Manifold.exists_homotopy_transverse`: **relative transversality**.
-/

open Filter Function MeasureTheory Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A retraction onto an embedded manifold has surjective derivatives near the manifold. -/
theorem eventually_surjective_mfderiv_retraction {e : X → V} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e)
    {O : Set V} (hO : IsOpen O) {ρ : V → X} (hρ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ ρ O)
    (heO : ∀ x, e x ∈ O) (hρe : ∀ x, ρ (e x) = x) (x : X) :
    ∀ᶠ y in 𝓝 (e x), Surjective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ y) := by
  let φ := extChartAt 𝓘(ℝ, E) x
  let G (p : X) : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p
  let R (y : V) : V →L[ℝ] E := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ y
  have hG {p : X} (hp : p ∈ φ.source) : Bijective (G p) :=
    (isInvertible_mfderiv_extChartAt hp).bijective
  have hφ {p : X} (hp : p ∈ φ.source) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ p := by
    rw [extChartAt_source] at hp
    exact contMDiffAt_extChartAt' hp
  have hρ' {y : V} (hy : y ∈ O) : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ ρ y :=
    hρ.contMDiffAt (hO.mem_nhds hy)
  have h1 : ∀ᶠ y in 𝓝 (e x), y ∈ O ∧ ρ y ∈ φ.source :=
    (hO.eventually_mem (heO x)).and ((hρ' (heO x)).continuousAt.preimage_mem_nhds
      ((hρe x).symm ▸ extChartAt_source_mem_nhds x))
  have h2 {y : V} (hy : y ∈ O ∧ ρ y ∈ φ.source) :
      fderiv ℝ (φ ∘ ρ) y = (G (ρ y)).comp (R y) := by
    have h2 : HasFDerivAt (φ ∘ ρ) ((G (ρ y)).comp (R y)) y :=
      (((hφ hy.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
        ((hρ' hy.1).mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
    exact h2.fderiv
  have h3 : ContDiffAt ℝ ∞ (φ ∘ ρ) (e x) :=
    ((hφ h1.self_of_nhds.2).comp (e x) (hρ' (heO x))).contDiffAt
  have h4 : Surjective (fderiv ℝ (φ ∘ ρ) (e x)) := by
    rw [h2 h1.self_of_nhds]
    refine (hG h1.self_of_nhds.2).2.comp fun v => ⟨mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x v, ?_⟩
    have h5 := mfderiv_comp x ((hρ' (heO x)).mdifferentiableAt (by simp))
      ((he x).mdifferentiableAt (by simp))
    rw [show ρ ∘ e = id from funext hρe, mfderiv_id] at h5
    exact (congrArg (fun L : E →L[ℝ] E => L v) h5).symm
  filter_upwards [h1, (h3.continuousAt_fderiv (by simp)).eventually
    (ClosedCriticalValues.eventually_surjective h4)] with y hy h5 v
  obtain ⟨w, hw⟩ := h5 (G (ρ y) v)
  rw [h2 hy] at hw
  exact ⟨w, (hG hy.2).1 hw⟩

variable {EA HA A : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} [TopologicalSpace A] [ChartedSpace HA A]
  [IsManifold IA ∞ A] [T2Space A] [SigmaCompactSpace A]

/-- A smooth function `m ≥ 0` that is as small as one likes, and vanishes exactly on a given closed
set, where its derivative is zero too. -/
theorem exists_contMDiff_small_eq_zero_iff {C : Set A} (hC : IsClosed C) {P : A → ℝ → Prop}
    (hP : ∀ a r s, s ≤ r → P a r → P a s) (hloc : ∀ a, ∃ r > 0, ∀ᶠ b in 𝓝 a, P b r) :
    ∃ m : A → ℝ, ContMDiff IA 𝓘(ℝ, ℝ) ∞ m ∧ (∀ a, 0 ≤ m a ∧ P a (m a)) ∧ (∀ a, m a = 0 ↔ a ∈ C) ∧
      ∀ a ∈ C, HasMFDerivAt IA 𝓘(ℝ, ℝ) m a 0 := by
  obtain ⟨δ, hδ⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) IA
    (t := fun a => {r : ℝ | 0 < r ∧ P a r}) (fun a => OrdConnected.convex ⟨fun x hx y hy z hz =>
      ⟨hx.1.trans_le hz.1, hP a y z hz.2 hy.2⟩⟩) fun a => by
        obtain ⟨r, hr, h⟩ := hloc a
        exact ⟨r, h.mono fun b hb => ⟨hr, hb⟩⟩
  obtain ⟨s, hs, hs01, hsC, -⟩ := exists_contMDiff_support_eq_eq_one_iff (n := ⊤) IA
    hC.isOpen_compl isClosed_empty (empty_subset _)
  have h01 (a : A) : 0 ≤ s a ∧ s a ≤ 1 := hs01 (mem_range_self a)
  have h0 (a : A) : s a = 0 ↔ a ∈ C := by
    rw [← notMem_support, hsC, notMem_compl_iff]
  have hδs : ContMDiff IA 𝓘(ℝ, ℝ) ∞ fun a => δ a * s a := δ.contMDiff.mul hs
  have hδ0 (a : A) : 0 ≤ δ a * s a := mul_nonneg (hδ a).1.le (h01 a).1
  refine ⟨fun a => δ a * s a * s a, hδs.mul hs, fun a => ⟨mul_nonneg (hδ0 a) (h01 a).1,
    hP a _ _ ?_ (hδ a).2⟩, fun a => by simp [(hδ a).1.ne', h0], fun a ha => ?_⟩
  · exact (mul_le_of_le_one_right (hδ0 a) (h01 a).2).trans
      (mul_le_of_le_one_right (hδ a).1.le (h01 a).2)
  · let D (f : A → ℝ) : EA →L[ℝ] ℝ := mfderiv IA 𝓘(ℝ, ℝ) f a
    have h1 : (δ a * s a) • D s + s a • D (fun a => δ a * s a) = 0 := by simp [(h0 a).2 ha]
    exact (((hδs a).mdifferentiableAt (by simp)).hasMFDerivAt.mul
      ((hs a).mdifferentiableAt (by simp)).hasMFDerivAt).congr_mfderiv h1

/-- **Families of small changes** of a smooth map `F` that are fixed on a closed set `C` and move
the other points in every direction. -/
theorem exists_family_surjective [T2Space X] [SigmaCompactSpace X] [Nonempty X] {F : A → X}
    (hF : ContMDiff IA 𝓘(ℝ, E) ∞ F) {C : Set A} (hC : IsClosed C) {O : Set (A × X)} (hO : IsOpen O)
    (hFO : ∀ a, (a, F a) ∈ O) :
    ∃ (N : ℕ) (w : EuclideanSpace ℝ (Fin N) × A → X),
      (∀ x, ‖x.1‖ ≤ 1 → ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod IA) 𝓘(ℝ, E) ∞ w x) ∧
      (∀ a, w (0, a) = F a) ∧ (∀ z a, ‖z‖ ≤ 1 → (a, w (z, a)) ∈ O) ∧
      (∀ z, ∀ a ∈ C, w (z, a) = F a ∧
        mfderiv IA 𝓘(ℝ, E) (fun a => w (z, a)) a = mfderiv IA 𝓘(ℝ, E) F a) ∧
      ∀ z a, ‖z‖ ≤ 1 → a ∉ C →
        Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, E) (fun z => w (z, a)) z) := by
  obtain ⟨N, e, O', ρ, he, -, -, hO', hρ, heO, hρe⟩ := exists_retraction_of_sigmaCompact (E := E) X
  let V := EuclideanSpace ℝ (Fin N)
  let O₁ : Set V := O' ∩ interior {y | Surjective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ y)}
  have hO₁ : IsOpen O₁ := hO'.inter isOpen_interior
  have heO₁ (x : X) : e x ∈ O₁ := ⟨heO x, mem_interior_iff_mem_nhds.2
    (eventually_surjective_mfderiv_retraction he hO' hρ heO hρe x)⟩
  have hρ₁ {y : V} (hy : y ∈ O₁) : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ ρ y :=
    hρ.contMDiffAt (hO'.mem_nhds hy.1)
  have heF : ContMDiff IA 𝓘(ℝ, V) ∞ (e ∘ F) := he.comp hF
  -- the size of the changes
  let S : Set (A × V) := (fun p : A × V => e (F p.1) + p.2) ⁻¹' O₁ ∩
    (fun p : A × V => (p.1, ρ (e (F p.1) + p.2))) ⁻¹' O
  have hS : IsOpen S := by
    have h1 : Continuous fun p : A × V => e (F p.1) + p.2 :=
      (heF.continuous.comp continuous_fst).add continuous_snd
    exact (continuousOn_fst.prodMk (hρ.continuousOn.comp h1.continuousOn fun p hp =>
      hp.1)).isOpen_inter_preimage (hO₁.preimage h1) hO
  obtain ⟨m, hm, hm', hm0, hdm⟩ := exists_contMDiff_small_eq_zero_iff (IA := IA) hC
    (P := fun a r => ∀ v : V, ‖v‖ ≤ r → (a, v) ∈ S)
    (fun a r s hs h v hv => h v (hv.trans hs)) fun a => by
      have h1 : (a, (0 : V)) ∈ S := ⟨by simpa using heO₁ (F a), by simpa [hρe] using hFO a⟩
      obtain ⟨W, hW, W', hW', h2⟩ := mem_nhds_prod_iff.1 (hS.mem_nhds h1)
      obtain ⟨r, hr, h3⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hW'
      exact ⟨r, hr, mem_of_superset hW fun b hb v hv => h2 ⟨hb, h3 (by simpa using hv)⟩⟩
  have hmS (a : A) {z : V} (hz : ‖z‖ ≤ 1) : (a, m a • z) ∈ S := by
    refine (hm' a).2 _ ((norm_smul _ _).trans_le ?_)
    rw [Real.norm_of_nonneg (hm' a).1]
    exact mul_le_of_le_one_right (hm' a).1 hz
  have hR {y : V} (hy : y ∈ O₁) : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) ρ y
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ y) := ((hρ₁ hy).mdifferentiableAt (by simp)).hasMFDerivAt
  refine ⟨N, fun x => ρ (e (F x.2) + m x.2 • x.1), fun x hx => ?_, fun a => by simp [hρe],
    fun z a hz => (hmS a hz).2, fun z a ha => ?_, fun z a hz ha v => ?_⟩
  · exact (hρ₁ (hmS x.2 hx).1).comp x (((heF.comp contMDiff_snd).add
      ((hm.comp contMDiff_snd).smul contMDiff_fst)) x)
  · let D : EA →L[ℝ] V := mfderiv IA 𝓘(ℝ, V) (e ∘ F) a
    let R : V →L[ℝ] E := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ (e (F a))
    have h0 : e (F a) + m a • z = e (F a) := by simp [(hm0 a).2 ha]
    have h1 : HasMFDerivAt IA 𝓘(ℝ, V) (e ∘ F) a D :=
      ((heF a).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasMFDerivAt IA 𝓘(ℝ, V) (fun b => m b • z) a (0 : EA →L[ℝ] V) :=
      ((ContinuousLinearMap.toSpanSingleton ℝ z).hasFDerivAt.hasMFDerivAt.comp a
        (hdm a ha)).congr_mfderiv (ContinuousLinearMap.comp_zero _)
    have h3 : HasMFDerivAt IA 𝓘(ℝ, V) (fun b => e (F b) + m b • z) a D :=
      (h1.add h2).congr_mfderiv (add_zero D)
    have h4 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) ρ (e (F a)) R := hR (heO₁ (F a))
    have h5 : HasMFDerivAt IA 𝓘(ℝ, E) F a (R.comp D) := by
      have h5 := h4.comp a h1
      rwa [show ρ ∘ e ∘ F = F from funext fun b => hρe (F b)] at h5
    have h6 : HasMFDerivAt IA 𝓘(ℝ, E) (fun b => ρ (e (F b) + m b • z)) a (R.comp D) :=
      HasMFDerivAt.comp a (by rwa [h0]) h3
    exact ⟨(congrArg ρ h0).trans (hρe _), h6.mfderiv.trans h5.mfderiv.symm⟩
  · let R : V →L[ℝ] E := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ (e (F a) + m a • z)
    have h1 : HasFDerivAt (fun z : V => e (F a) + m a • z) (m a • ContinuousLinearMap.id ℝ V) z :=
      ((hasFDerivAt_id z).const_smul (m a)).const_add (e (F a))
    have h2 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z : V => ρ (e (F a) + m a • z)) z
        (R.comp (m a • ContinuousLinearMap.id ℝ V)) :=
      HasMFDerivAt.comp z (hR (hmS a hz).1) h1.hasMFDerivAt
    obtain ⟨u, hu⟩ : ∃ u, R u = v := interior_subset (hmS a hz).1.2 v
    refine ⟨(m a)⁻¹ • u, ?_⟩
    rw [h2.mfderiv, ← hu]
    exact congrArg R (smul_inv_smul₀ ((hm0 a).not.2 ha) u)

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ EA] [IsManifold IA ∞ A]
  [T2Space A] [SigmaCompactSpace A] [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] in
/-- A family of maps that moves the image of a point in every direction is transverse there. -/
theorem surjective_sumDeriv_of_surjective {w : V × A → X} {z : V} {a : A}
    (hw : MDifferentiableAt (𝓘(ℝ, V).prod IA) 𝓘(ℝ, E) w (z, a))
    (h : Surjective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => w (z, a)) z)) (g : B → X) (b : B) :
    Surjective (sumDeriv (𝓘(ℝ, V).prod IA) IB 𝓘(ℝ, E) w g (z, a) b) := fun v => by
  obtain ⟨u, rfl⟩ := h v
  let D : V × EA →L[ℝ] E := mfderiv (𝓘(ℝ, V).prod IA) 𝓘(ℝ, E) w (z, a)
  let D' : EB →L[ℝ] E := mfderiv IB 𝓘(ℝ, E) g b
  have h1 : HasMFDerivAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod IA) (fun z : V => (z, a)) z (.inl ℝ V EA) :=
    (hasMFDerivAt_id z).prodMk (hasMFDerivAt_const a z)
  have h2 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => w (z, a)) z (D.comp (.inl ℝ V EA)) :=
    hw.hasMFDerivAt.comp z h1
  refine ⟨((u, 0), 0), ?_⟩
  rw [h2.mfderiv]
  exact (congrArg (D (u, 0) + ·) (map_zero D')).trans (add_zero _)

omit [T2Space A] in
/-- If a family of maps moves all points outside a closed set in every direction, then some of its
maps are transverse to a given map there. -/
theorem exists_forall_surjective_sumDeriv [FiniteDimensional ℝ V] [SecondCountableTopology B]
    [BoundarylessManifold IB B] {w : V × A → X}
    (hw : ∀ x, ‖x.1‖ < 1 → ContMDiffAt (𝓘(ℝ, V).prod IA) 𝓘(ℝ, E) ∞ w x) {C : Set A}
    (hC : IsClosed C) (hAC : IA.boundary A ⊆ C) (hs : ∀ z a, ‖z‖ < 1 → a ∉ C →
      Surjective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => w (z, a)) z)) {g : B → X}
    (hg : ContMDiff IB 𝓘(ℝ, E) ∞ g) : ∃ z, ‖z‖ < 1 ∧ ∀ a ∉ C, ∀ b, w (z, a) = g b →
      Surjective (sumDeriv IA IB 𝓘(ℝ, E) (fun a => w (z, a)) g a b) := by
  have := IA.secondCountableTopology
  have : SecondCountableTopology A := ChartedSpace.secondCountable_of_sigmaCompact HA A
  borelize V
  let A' : TopologicalSpace.Opens A := ⟨Cᶜ, hC.isOpen_compl⟩
  let w' (x : V × A') : X := w (x.1, x.2)
  have hw' {z : V} (hz : z ∈ Metric.ball (0 : V) 1) (a : A') :
      ContMDiffAt (𝓘(ℝ, V).prod IA) 𝓘(ℝ, E) ∞ w' (z, a) :=
    ContMDiffAt.comp (z, a) (hw (z, a) (mem_ball_zero_iff.1 hz)) (contMDiff_fst.prodMk
      (contMDiff_subtype_val.comp contMDiff_snd) (z, a))
  have h1 : ∀ᵐ c ∂Measure.addHaar (G := V), ∀ z ∈ Metric.ball (0 : V) 1, id z = c →
      ∀ a ∈ IA.interior A', ∀ b ∈ IB.interior B, w' (z, a) = g b →
        Surjective (sumDeriv IA IB 𝓘(ℝ, E) (fun a => w' (z, a)) g a b) :=
    BareCurves.ae_surjective_sumDeriv _ Metric.isOpen_ball contDiffOn_id le_rfl
      (fun x hx => (hw' hx.1 x.2).contMDiffWithinAt) hg fun z hz a _ b _ _ =>
        surjective_sumDeriv_of_surjective ((hw' hz a).mdifferentiableAt (by simp))
          (hs z a (mem_ball_zero_iff.1 hz) a.2) g b
  obtain ⟨z, h, hz⟩ := (Measure.dense_of_ae h1).exists_mem_open Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self one_pos⟩
  refine ⟨z, mem_ball_zero_iff.1 hz, fun a ha b hab => ?_⟩
  have h2 := h z hz rfl ⟨a, ha⟩ (by
    rw [ModelWithCorners.interior_open]
    exact (IA.compl_boundary (M := A)).subset fun h => ha (hAC h)) b
      BoundarylessManifold.isInteriorPoint hab
  have h3 : MDifferentiableAt IA 𝓘(ℝ, E) (fun a => w (z, a)) a :=
    (ContMDiffAt.comp a (hw (z, a) (mem_ball_zero_iff.1 hz))
      (contMDiff_const.prodMk contMDiff_id a)).mdifferentiableAt (by simp)
  have h4 := mfderiv_comp (⟨a, ha⟩ : A') h3
    ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp))
  rw [mfderiv_opens_subtype_val] at h4
  intro v
  obtain ⟨u, rfl⟩ := h2 v
  exact ⟨u, congrArg (fun L : EA →L[ℝ] E =>
    L u.1 + (show EB →L[ℝ] E from mfderiv IB 𝓘(ℝ, E) g b) u.2) h4.symm⟩

/-- **Relative transversality**: a small homotopy that is fixed on a closed set `C`, which contains
the boundary, makes a smooth map transverse to a given one away from `C`.  The derivative of the map
at the points of `C` does not change. -/
theorem exists_homotopy_transverse [T2Space X] [SigmaCompactSpace X] [SecondCountableTopology B]
    [BoundarylessManifold IB B] {F : A → X} (hF : ContMDiff IA 𝓘(ℝ, E) ∞ F) {g : B → X}
    (hg : ContMDiff IB 𝓘(ℝ, E) ∞ g) {C : Set A} (hC : IsClosed C) (hAC : IA.boundary A ⊆ C)
    {O : Set (A × X)} (hO : IsOpen O) (hFO : ∀ a, (a, F a) ∈ O) :
    ∃ G : ℝ × A → X, ContMDiff (𝓘(ℝ, ℝ).prod IA) 𝓘(ℝ, E) ∞ G ∧ (∀ a, G (0, a) = F a) ∧
      (∀ t a, (a, G (t, a)) ∈ O) ∧ (∀ t, ∀ a ∈ C, G (t, a) = F a ∧
        mfderiv IA 𝓘(ℝ, E) (fun a => G (t, a)) a = mfderiv IA 𝓘(ℝ, E) F a) ∧
          ∀ a ∉ C, ∀ b, G (1, a) = g b →
            Surjective (sumDeriv IA IB 𝓘(ℝ, E) (fun a => G (1, a)) g a b) := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact ⟨fun p => isEmptyElim p.2, fun p => isEmptyElim p.2, isEmptyElim, fun _ => isEmptyElim,
      fun _ => isEmptyElim, isEmptyElim⟩
  have : Nonempty X := ⟨F a₀⟩
  obtain ⟨N, w, hw, hw0, hwO, hwC, hws⟩ := exists_family_surjective hF hC hO hFO
  obtain ⟨c, hc, h⟩ := exists_forall_surjective_sumDeriv (IA := IA) (IB := IB)
    (fun x hx => hw x hx.le) hC hAC (fun z a hz => hws z a hz.le) hg
  have hcn (t : ℝ) : ‖Real.smoothTransition t • c‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
    exact mul_le_one₀ (Real.smoothTransition.le_one t) (norm_nonneg c) hc.le
  refine ⟨fun x => w (Real.smoothTransition x.1 • c, x.2), fun x => ?_, fun a => ?_,
    fun t a => hwO _ a (hcn t), fun t a ha => hwC _ a ha, fun a ha b hab => ?_⟩
  · exact ContMDiffAt.comp x (hw _ (hcn x.1)) (((Real.smoothTransition.contDiff.contMDiff.comp
      contMDiff_fst).smul contMDiff_const).prodMk contMDiff_snd x)
  · simp [hw0]
  · simp only [Real.smoothTransition.one, one_smul] at hab ⊢
    exact h a ha b hab

end Manifold
