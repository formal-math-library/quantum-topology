/-
The degree of a field from the zeros of a normal section.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.GaugeClutch
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Integrality
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.TubeFunctions
import Canon.Lemmas.SeibergWitten.MengTaubes.TubeClass
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The degree from the zeros of a normal section

On a framed three-manifold, compact or not, let the direction `n` of a field be horizontal
outside a compact set, and let `b` be a unit normal of `n` which is vertical there and is defined
off the cores of finitely many disjoint positive tubes, round each of which it turns once
positively against a normal which extends over the tube.  Then twice the degree of the field
against a map to the circle is the sum of the values of the class of the map on the cores.

The pull-back of the area form by `n` less half of the pull-backs by the maps which cover the
sphere once across each tube is the exterior derivative of a one-form of compact support: the
connection form of `b` off the tubes, that of the other normal near the cores and their
interpolation between, by Stokes' formula.

## Main definitions

* `SeibergWitten.Cylinder.locusCut`: the interpolation across a tube.
* `SeibergWitten.Cylinder.IsNormalLocus`: a normal section and the tubes of its zeros.

## Main results

* `SeibergWitten.Cylinder.IsNormalLocus.two_mul_degree_eq_sum`: twice the degree.
-/

universe u

open scoped Manifold ContDiff Topology Matrix Real
open Set Filter Function Manifold Matrix MeasureTheory Module AlgebraicTopology ComplexConjugate

noncomputable section

namespace SeibergWitten.Cylinder

open HeegaardFloer (normalConnection)

/-- The interpolation across a tube: one near the core and zero from squared radius `3 / 4`. -/
def locusCut (w : ℂ) : ℝ :=
  (1 - tubeHeight (Complex.normSq w)) / 2

/-- The band of a tube where the two normals are compared. -/
def locusBand : Set ℂ :=
  {w | Complex.normSq w ∈ Ioo (1 / 8 : ℝ) (7 / 8)}

theorem contDiff_normSq' : ContDiff ℝ ∞ fun w : ℂ => Complex.normSq w := by
  simp only [Complex.normSq_apply]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

theorem contDiff_locusCut : ContDiff ℝ ∞ locusCut :=
  (contDiff_const.sub (contDiff_tubeHeight.comp contDiff_normSq')).div_const 2

theorem locusCut_of_le {w : ℂ} (h : Complex.normSq w ≤ 1 / 4) : locusCut w = 1 := by
  simp [locusCut, tubeHeight, tubeAngle_of_le h]

theorem locusCut_of_ge {w : ℂ} (h : 3 / 4 ≤ Complex.normSq w) : locusCut w = 0 := by
  simp [locusCut, tubeHeight, tubeAngle_of_ge h]

/-- The differential of the interpolation. -/
theorem fderiv_locusCut (w a : ℂ) :
    fderiv ℝ locusCut w a =
      -(deriv tubeHeight (Complex.normSq w) * (w.re * a.re + w.im * a.im)) := by
  have hn : HasFDerivAt (fun z : ℂ => Complex.normSq z)
      ((w.re • Complex.reCLM + w.re • Complex.reCLM) +
        (w.im • Complex.imCLM + w.im • Complex.imCLM)) w := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt).add
      (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt)
  have h := ((((contDiff_tubeHeight.differentiable (by simp))
    (Complex.normSq w)).hasDerivAt.comp_hasFDerivAt w hn).const_sub 1).const_smul (2⁻¹ : ℝ)
  have h' : HasFDerivAt locusCut _ w := h.congr_of_eventuallyEq
    (Eventually.of_forall fun z => by simp [locusCut]; ring)
  rw [h'.fderiv]
  simp
  ring

/-- The area which the sphere map spans on two vectors. -/
theorem tubeSphereMap_dotProduct_cross (z a b : ℂ) :
    tubeSphereMap z ⬝ᵥ (fderiv ℝ tubeSphereMap z a ⨯₃ fderiv ℝ tubeSphereMap z b) =
      -2 * deriv tubeHeight (Complex.normSq z) * (a.re * b.im - a.im * b.re) := by
  have hsplit : ∀ v : ℂ, fderiv ℝ tubeSphereMap z v =
      v.re • fderiv ℝ tubeSphereMap z 1 + v.im • fderiv ℝ tubeSphereMap z Complex.I := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [hsplit a, hsplit b, ← area_tubeSphereMap z]
  simp [dotProduct, Fin.sum_univ_three, cross_apply]
  ring

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι]

/-- The map to the sphere carried by one tube, turned so that it counts a positive core once. -/
def locusSphereMap (τ : ℝ × ℂ → M) : M → Fin 3 → ℝ :=
  extend τ (fun p => tubeSphereMap (conj p.2)) fun _ => ![0, 0, 1]

/-- The interpolation carried by one tube. -/
def locusWeight (τ : ℝ × ℂ → M) : M → ℝ :=
  extend τ (fun p => locusCut p.2) fun _ => 0

/-- A unit normal `b` of the map `n` to the sphere, defined off the cores of the disjoint tubes
`τ i`, round each of which it turns once positively against the normal `B i` of the tube. -/
structure IsNormalLocus (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H) (K : Set M)
    (n b : M → Fin 3 → ℝ) (τ : ι → ℝ × ℂ → M) (B : ι → ℝ × ℂ → Fin 3 → ℝ) : Prop where
  /-- The tubes. -/
  tube : ∀ i, IsPeriodicTube I (τ i)
  /-- They are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (range (τ i)) (range (τ j))
  /-- The set outside which everything is standard. -/
  isCompact : IsCompact K
  /-- The normal is smooth off the cores. -/
  contMDiffAt : ∀ x, (∀ i t, τ i (t, 0) ≠ x) → ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ b x
  /-- It has length one. -/
  dot_self : ∀ x, (∀ i t, τ i (t, 0) ≠ x) → b x ⬝ᵥ b x = 1
  /-- It is normal. -/
  dot_eq_zero : ∀ x, (∀ i t, τ i (t, 0) ≠ x) → n x ⬝ᵥ b x = 0
  /-- The map is horizontal outside the compact set. -/
  horizontal : ∀ x ∉ K, n x 2 = 0
  /-- The normal is vertical there. -/
  vertical : ∀ x ∉ K, b x = ![0, 0, 1]
  /-- The normals of the tubes are smooth. -/
  contDiff_normal : ∀ i, ContDiff ℝ ∞ (B i)
  /-- They are periodic. -/
  periodic_normal : ∀ i t w, B i (t + 2 * Real.pi, w) = B i (t, w)
  /-- They have length one. -/
  normal_dot_self : ∀ i (p : ℝ × ℂ), ‖p.2‖ < 1 → B i p ⬝ᵥ B i p = 1
  /-- They are normal. -/
  normal_dot_eq_zero : ∀ i (p : ℝ × ℂ), ‖p.2‖ < 1 → n (τ i p) ⬝ᵥ B i p = 0
  /-- The normal turns once round the cores. -/
  turn : ∀ i (p : ℝ × ℂ), p.2 ∈ locusBand →
    b (τ i p) = (p.2.re / ‖p.2‖) • B i p + (p.2.im / ‖p.2‖) • (n (τ i p) ⨯₃ B i p)

variable {e : Fin 3 → (x : M) → TangentSpace I x}

omit [IsManifold I ∞ M] in
/-- The derivative along the frame of a composite. -/
theorem frameDeriv_of_eventuallyEq_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : M → V} {g : W → V} {φ : M → W} {x : M}
    (hf : f =ᶠ[𝓝 x] g ∘ φ) (hg : DifferentiableAt ℝ g (φ x))
    (hφ : MDifferentiableAt I 𝓘(ℝ, W) φ x) (l : Fin 3) :
    frameDeriv e l f x = fderiv ℝ g (φ x) (frameDeriv e l φ x) := by
  have h := mfderiv_comp x hg.mdifferentiableAt hφ
  rw [mfderiv_eq_fderiv] at h
  unfold frameDeriv
  rw [hf.mfderiv_eq, h]
  rfl

omit [IsManifold I ∞ M] in
/-- The interpolated connection form of a normal section and of the normals of its tubes. -/
def locusConnection (e : Fin 3 → (x : M) → TangentSpace I x) (n b : M → Fin 3 → ℝ)
    (τ : ι → ℝ × ℂ → M) (B : ι → ℝ × ℂ → Fin 3 → ℝ) (l : Fin 3) (y : M) : ℝ :=
  ∑ i, locusWeight (τ i) y * normalConnection e n (extend (τ i) (B i) fun _ => 0) l y +
    (1 - ∑ i, locusWeight (τ i) y) * normalConnection e n b l y

omit [IsManifold I ∞ M] in
/-- A map which is constant near a point pulls the area form back to zero there. -/
theorem areaComponent_eq_zero_of_eventually_const {N : M → Fin 3 → ℝ} {c : Fin 3 → ℝ} {x : M}
    (hN : ∀ᶠ y in 𝓝 x, N y = c) (i j : Fin 3) : areaComponent e N i j x = 0 := by
  rw [(areaComponent_congr (e := e) (N₂ := fun _ => c) hN i j).self_of_nhds]
  simp only [areaComponent, frameDeriv, mfderiv_const]
  exact (congrArg (c ⬝ᵥ ·) (LinearMap.map_zero₂ crossProduct (0 : Fin 3 → ℝ))).trans
    (dotProduct_zero _)

namespace IsNormalLocus

variable {K : Set M} {n b : M → Fin 3 → ℝ} {τ : ι → ℝ × ℂ → M} {B : ι → ℝ × ℂ → Fin 3 → ℝ}
  (h : IsNormalLocus I K n b τ B)

include h

omit [IsManifold I ∞ M] [Fintype ι] in
theorem weight_apply (i : ι) (p : ℝ × ℂ) : locusWeight (τ i) (τ i p) = locusCut p.2 :=
  (h.tube i).extend_apply (fun _ _ => rfl) _ p

omit [IsManifold I ∞ M] [Fintype ι] in
theorem sphereMap_apply (i : ι) (p : ℝ × ℂ) :
    locusSphereMap (τ i) (τ i p) = tubeSphereMap (conj p.2) :=
  (h.tube i).extend_apply (fun _ _ => rfl) _ p

omit [IsManifold I ∞ M] [Fintype ι] in
theorem normal_apply (i : ι) (p : ℝ × ℂ) : extend (τ i) (B i) (fun _ => 0) (τ i p) = B i p :=
  (h.tube i).extend_apply (h.periodic_normal i) _ p

omit [IsManifold I ∞ M] [Fintype ι] in
/-- Off the discs of a tube its functions are constant. -/
theorem eventually_off [T2Space M] (i : ι) {x : M}
    (hx : x ∉ IsPeriodicTube.discs (τ i) (Real.sqrt (3 / 4))) :
    (∀ᶠ y in 𝓝 x, locusWeight (τ i) y = 0) ∧
      ∀ᶠ y in 𝓝 x, locusSphereMap (τ i) y = ![0, 0, 1] := by
  have hsq : ∀ p : ℝ × ℂ, Real.sqrt (3 / 4) < ‖p.2‖ → 3 / 4 < Complex.normSq p.2 := fun p hp => by
    rw [Complex.normSq_eq_norm_sq]
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    nlinarith [Real.sqrt_nonneg (3 / 4 : ℝ)]
  refine ⟨(h.tube i).extend_eventuallyEq_const (fun _ _ => rfl)
    (fun p hp => locusCut_of_ge (by linarith [hsq p hp])) hx,
    (h.tube i).extend_eventuallyEq_const (fun _ _ => rfl) (fun p hp => ?_) hx⟩
  simp [tubeSphereMap, tubeRadial, tubeHeight,
    tubeAngle_of_ge (le_of_lt (hsq p hp))]

variable [BoundarylessManifold I M] [T2Space M]

omit [Fintype ι] in
theorem contMDiff_weight (i : ι) : ContMDiff I 𝓘(ℝ) ∞ (locusWeight (τ i)) :=
  (h.tube i).contMDiff_extend (contDiff_locusCut.comp contDiff_snd) (fun _ _ => rfl) (r := 1)
    fun p hp => locusCut_of_ge (by rw [Complex.normSq_eq_norm_sq]; nlinarith)

omit [Fintype ι] in
theorem contMDiff_sphereMap (i : ι) :
    ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (locusSphereMap (τ i)) :=
  (h.tube i).contMDiff_extend
    (contDiff_tubeSphereMap.comp (Complex.conjCLE.contDiff.comp contDiff_snd)) (fun _ _ => rfl)
    (r := 1) fun p hp => tubeSphereMap_of_one_le (by simpa using hp.le)

omit [IsManifold I ∞ M] [Fintype ι] [BoundarylessManifold I M] [T2Space M] in
theorem sum_sq_sphereMap (i : ι) (x : M) : ∑ j, locusSphereMap (τ i) x j ^ 2 = 1 := by
  by_cases hr : x ∈ range (τ i)
  · obtain ⟨p, rfl⟩ := hr
    rw [h.sphereMap_apply]
    exact sum_sq_tubeSphereMap _
  · rw [locusSphereMap, extend_apply' _ _ _ hr]
    simp [Fin.sum_univ_three]

omit [Fintype ι] [T2Space M] in
/-- Inside a tube only its own functions are not constant. -/
theorem eventually_only (i : ι) (p : ℝ × ℂ) :
    ∀ j ≠ i, (∀ᶠ y in 𝓝 (τ i p), locusWeight (τ j) y = 0) ∧
      ∀ᶠ y in 𝓝 (τ i p), locusSphereMap (τ j) y = ![0, 0, 1] := fun j hj => by
  have hy : ∀ᶠ y in 𝓝 (τ i p), y ∉ range (τ j) :=
    eventually_of_mem ((h.tube i).isOpen_range.mem_nhds ⟨p, rfl⟩) fun y hy hy' =>
      disjoint_left.1 (h.disjoint hj) hy' hy
  exact ⟨hy.mono fun y hy => extend_apply' _ _ _ hy,
    hy.mono fun y hy => extend_apply' _ _ _ hy⟩

omit [T2Space M] in
/-- Inside a tube the connection is the interpolation of two. -/
theorem eventually_connection_eq (i : ι) (p : ℝ × ℂ) (l : Fin 3) :
    locusConnection e n b τ B l =ᶠ[𝓝 (τ i p)] fun y =>
      locusWeight (τ i) y * normalConnection e n (extend (τ i) (B i) fun _ => 0) l y +
        (1 - locusWeight (τ i) y) * normalConnection e n b l y := by
  classical
  have hy : ∀ᶠ y in 𝓝 (τ i p), ∀ j ≠ i, locusWeight (τ j) y = 0 :=
    eventually_all.2 fun j => by
      by_cases hj : j = i
      · exact Eventually.of_forall fun y hne => absurd hj hne
      · exact (h.eventually_only i p j hj).1.mono fun y hy _ => hy
  filter_upwards [hy] with y hy
  have h1 : ∀ g : ι → ℝ, ∑ j, locusWeight (τ j) y * g j = locusWeight (τ i) y * g i := fun g =>
    Fintype.sum_eq_single i fun j hj => by rw [hy j hj, zero_mul]
  have h2 : ∑ j, locusWeight (τ j) y = locusWeight (τ i) y := Fintype.sum_eq_single i hy
  rw [locusConnection, h1, h2]

variable [SigmaCompactSpace M]

omit [Fintype ι] [T2Space M] [SigmaCompactSpace M] in
/-- The normal of a tube is an orthonormal partner near the points of its unit discs. -/
theorem eventually_tubeNormal (i : ι) {p : ℝ × ℂ}
    (hp : ‖p.2‖ < 1) :
    (∀ᶠ y in 𝓝 (τ i p),
      ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ (extend (τ i) (B i) fun _ => 0) y) ∧
    (∀ᶠ y in 𝓝 (τ i p), (extend (τ i) (B i) fun _ => 0) y ⬝ᵥ
      (extend (τ i) (B i) fun _ => 0) y = 1) ∧
    ∀ᶠ y in 𝓝 (τ i p), n y ⬝ᵥ (extend (τ i) (B i) fun _ => 0) y = 0 := by
  have hnhds : τ i '' {q | ‖q.2‖ < 1} ∈ 𝓝 (τ i p) :=
    (IsLocalDiffeomorph.isLocalHomeomorph (fun q => (h.tube i).isLocalDiffeomorphAt q)).isOpenMap
      _ (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const) |>.mem_nhds ⟨p, hp, rfl⟩
  refine ⟨eventually_of_mem hnhds ?_, eventually_of_mem hnhds ?_, eventually_of_mem hnhds ?_⟩
  all_goals rintro _ ⟨q, hq, rfl⟩
  · exact (h.tube i).contMDiffAt_extend (h.contDiff_normal i).contDiffAt (h.periodic_normal i) _
  · rw [h.normal_apply]
    exact h.normal_dot_self i q hq
  · rw [h.normal_apply]
    exact h.normal_dot_eq_zero i q hq

omit [IsManifold I ∞ M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Off the cores the normal is an orthonormal partner. -/
theorem eventually_normal {x : M} (hx : ∀ i t, τ i (t, 0) ≠ x) :
    (∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ b y) ∧
    (∀ᶠ y in 𝓝 x, b y ⬝ᵥ b y = 1) ∧ ∀ᶠ y in 𝓝 x, n y ⬝ᵥ b y = 0 := by
  have hy : ∀ᶠ y in 𝓝 x, ∀ i t, τ i (t, 0) ≠ y := eventually_all.2 fun i => by
    refine eventually_of_mem (((h.tube i).isCompact_discs 0).isClosed.isOpen_compl.mem_nhds
      fun hd => ?_) fun y hy t e => hy (e ▸ (h.tube i).mem_discs_iff.2 (by simp))
    obtain ⟨⟨t, w⟩, hq, rfl⟩ := hd
    exact hx i t (by rw [show w = 0 by simpa using hq.2])
  exact ⟨hy.mono h.contMDiffAt, hy.mono h.dot_self, hy.mono h.dot_eq_zero⟩

/-- **The relation on a band.** -/
theorem smooth_and_curl_band (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1) (i : ι) {p : ℝ × ℂ}
    (hp : p.2 ∈ locusBand) :
    (∀ l, ContMDiffAt I 𝓘(ℝ) ∞ (locusConnection e n b τ B l) (τ i p)) ∧
      ∀ k, areaComponent e n (k + 1) (k + 2) (τ i p) =
        frameCurl he (locusConnection e n b τ B) k (τ i p) +
          2⁻¹ * areaComponent e (locusSphereMap (τ i)) (k + 1) (k + 2) (τ i p) := by
  set x := τ i p with hx
  set b₁ := extend (τ i) (B i) fun _ => (0 : Fin 3 → ℝ) with hb₁def
  have hp1 : ‖p.2‖ < 1 := by
    have h2 := hp.2
    rw [Complex.normSq_eq_norm_sq] at h2
    nlinarith [norm_nonneg p.2]
  have hp0 : p.2 ≠ 0 := fun h0 => by
    have h1 := hp.1
    rw [h0, map_zero] at h1
    linarith
  have hcore : ∀ j t, τ j (t, 0) ≠ x := fun j t e => by
    obtain rfl : j = i := by
      by_contra hne
      exact disjoint_left.1 (h.disjoint hne) ⟨_, rfl⟩ ⟨p, e.symm⟩
    exact hp0 ((h.tube j).eq_of_apply_eq _ _ e).1.symm
  obtain ⟨hb1s, hb11, hb1n⟩ := h.eventually_tubeNormal i hp1
  obtain ⟨hbs, hb2, hbn⟩ := h.eventually_normal hcore
  have hnev : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ n y :=
    Eventually.of_forall fun y => hn y
  have hn1ev : ∀ᶠ y in 𝓝 x, n y ⬝ᵥ n y = 1 := Eventually.of_forall hn1
  have hC₁ := fun k => HeegaardFloer.frameCurl_normalConnection_of_eventually he hnev hb1s hn1ev
    hb11 hb1n k
  have hC₂ := fun k => HeegaardFloer.frameCurl_normalConnection_of_eventually he hnev hbs hn1ev
    hb2 hbn k
  -- the coordinate across the tube and its angle
  have hl := (h.tube i).isLocalDiffeomorphAt p
  set W : M → ℂ := fun y => (hl.localInverse y).2 with hWdef
  have hlp : hl.localInverse x = p := hl.localInverse_left_inv hl.localInverse_mem_target
  have hWx : W x = p.2 := congrArg Prod.snd hlp
  have hsrc : hl.localInverse.source ∈ 𝓝 x :=
    hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source
  have hWs : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ W y :=
    eventually_of_mem hsrc fun y hy => contDiff_snd.contDiffAt.comp_contMDiffAt
      (hl.contmdiffOn_localInverse.contMDiffAt (hl.localInverse_open_source.mem_nhds hy))
  have hW := hWs.self_of_nhds.mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp)
  have hinv : ∀ᶠ y in 𝓝 x, τ i (hl.localInverse y) = y :=
    eventually_of_mem hsrc fun y hy => hl.localInverse_right_inv hy
  set c := Complex.arg p.2 with hc
  set A : ℂ → ℝ := fun z => (Complex.log (z * p.2⁻¹)).im + c with hA
  have hslit : p.2 * p.2⁻¹ ∈ Complex.slitPlane := by simp [mul_inv_cancel₀ hp0]
  have hAd : HasFDerivAt A (Complex.imCLM.comp (p.2⁻¹ •
      ContinuousLinearMap.id ℝ ℂ)) p.2 := by
    have h1 : HasFDerivAt (fun z : ℂ => z * p.2⁻¹) (p.2⁻¹ • ContinuousLinearMap.id ℝ ℂ) p.2 :=
      (hasFDerivAt_id (𝕜 := ℝ) p.2).mul_const p.2⁻¹
    have h2 := ((Complex.hasStrictFDerivAt_log_real hslit).hasFDerivAt.comp p.2 h1)
    refine ((Complex.imCLM.hasFDerivAt.comp p.2 h2).add_const c).congr_fderiv ?_
    ext
    simp [mul_inv_cancel₀ hp0]
  have hWev : ∀ᶠ y in 𝓝 x, W y * p.2⁻¹ ∈ Complex.slitPlane :=
    ((hW.continuousAt.mul continuousAt_const) : ContinuousAt (fun y => W y * p.2⁻¹) x
      ).eventually_mem (Complex.isOpen_slitPlane.mem_nhds
        (show W x * p.2⁻¹ ∈ _ by rw [hWx]; exact hslit))
  set t : M → ℝ := fun y => A (W y) with htdef
  have hts : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ t y := by
    filter_upwards [hWs, hWev] with y hy hy'
    have hAs : ContDiffAt ℝ ∞ A (W y) :=
      (Complex.imCLM.contDiff.contDiffAt.comp (W y)
        (((Complex.contDiffAt_log hy').restrict_scalars ℝ).comp (W y)
          ((contDiff_id (𝕜 := ℝ) (E := ℂ)).mul
            (contDiff_const (c := p.2⁻¹))).contDiffAt)).add contDiffAt_const
    exact hAs.comp_contMDiffAt hy
  obtain ⟨t', ht', htt⟩ := Manifold.exists_contMDiff_eventuallyEq hts
  -- the turn
  have hturn : ∀ᶠ y in 𝓝 x, b y =
      Real.cos (t' y) • b₁ y + Real.sin (t' y) • (n y ⨯₃ b₁ y) := by
    have hband : ∀ᶠ y in 𝓝 x, W y ∈ locusBand :=
      hW.continuousAt.eventually_mem ((isOpen_Ioo.preimage
        contDiff_normSq'.continuous).mem_nhds (by rw [hWx]; exact hp))
    filter_upwards [hinv, hband, hWev, htt] with y hy hb hy' hyt
    rw [hyt]
    have hb₁ : b₁ y = B i (hl.localInverse y) := by
      conv_lhs => rw [← hy]
      exact h.normal_apply i _
    conv_lhs => rw [← hy]
    rw [h.turn i _ hb, hy, ← hb₁]
    have hw0 : W y ≠ 0 := fun h0 => by
      have h1 := hb.1
      rw [h0, map_zero] at h1
      linarith
    have hang : (t y : Real.Angle) = (Complex.arg (W y) : Real.Angle) := by
      simp only [htdef, hA, Complex.log_im, Real.Angle.coe_add]
      rw [Complex.arg_mul_coe_angle hw0 (inv_ne_zero hp0), Complex.arg_inv_coe_angle]
      abel
    have hcos : Real.cos (t y) = (W y).re / ‖W y‖ := by
      rw [← Real.Angle.cos_coe, hang, Real.Angle.cos_coe, Complex.cos_arg hw0]
    have hsin : Real.sin (t y) = (W y).im / ‖W y‖ := by
      rw [← Real.Angle.sin_coe, hang, Real.Angle.sin_coe, Complex.sin_arg]
    rw [hcos, hsin]
  have hA₂ : ∀ l, normalConnection e n b l =ᶠ[𝓝 x]
      fun y => normalConnection e n b₁ l y - frameDeriv e l t' y := fun l => by
    filter_upwards [hturn.eventually_nhds, hb1s, hb11.eventually_nhds, hb1n.eventually_nhds]
      with y hy hys hy1 hyn
    exact HeegaardFloer.normalConnection_eq_sub_of_eventually (hn y) hys (ht' y)
      (Eventually.of_forall hn1) hy1 hyn hy l
  set ρ := locusWeight (τ i) with hρdef
  set μ : Fin 3 → M → ℝ := fun l y => frameDeriv e l t' y with hμ
  have hμs : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (μ l) := fun l =>
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he l) ht'
  have hAev : ∀ l, locusConnection e n b τ B l =ᶠ[𝓝 x]
      fun y => normalConnection e n b l y + ρ y * μ l y := fun l => by
    filter_upwards [h.eventually_connection_eq (e := e) i p l, hA₂ l] with y hy hy2
    rw [hy]
    simp only [hμ, hy2]
    ring
  have hρ := h.contMDiff_weight i
  have hAs : ∀ l, ContMDiffAt I 𝓘(ℝ) ∞ (locusConnection e n b τ B l) x := fun l =>
    (((hC₂ 0).1 l).add ((hρ x).mul (hμs l x))).congr_of_eventuallyEq (hAev l)
  refine ⟨hAs, fun k => ?_⟩
  have hsum : frameCurl he (locusConnection e n b τ B) k x =
      frameCurl he (normalConnection e n b) k x + frameCurl he (fun l y => ρ y * μ l y) k x := by
    have h2 := Manifold.frameCurl_finsetSum he (Finset.univ : Finset (Fin 2))
      (μ := ![normalConnection e n b, fun l y => ρ y * μ l y]) (x := x) (fun j _ l => by
        fin_cases j
        · exact ((hC₂ 0).1 l).mdifferentiableAt (by simp)
        · exact ((hρ x).mul (hμs l x)).mdifferentiableAt (by simp)) k
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rw [Manifold.frameCurl_congr he hAev k, ← h2]
  rw [hsum, (hC₂ k).2, HeegaardFloer.frameCurl_mul he ((hρ x).mdifferentiableAt (by simp))
    (fun l => (hμs l x).mdifferentiableAt (by simp)) k,
    show frameCurl he μ k x = 0 from frameCurl_frameDeriv he ht' k x]
  -- the differentials at the point
  set a : Fin 3 → ℂ := fun l => frameDeriv e l W x with ha
  have hρd : ∀ l, frameDeriv e l ρ x =
      -(deriv tubeHeight (Complex.normSq p.2) * (p.2.re * (a l).re + p.2.im * (a l).im)) :=
    fun l => by
      rw [frameDeriv_of_eventuallyEq_comp (g := locusCut) (φ := W)
        (hinv.mono fun y hy => by
          conv_lhs => rw [← hy]
          exact h.weight_apply i _)
        ((contDiff_locusCut.differentiable (by simp)) _) hW l, hWx, fderiv_locusCut]
  have htd : ∀ l, μ l x = (p.2⁻¹ * a l).im := fun l => by
    have h1 : frameDeriv e l t' x = frameDeriv e l t x :=
      congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e l x)) htt.mfderiv_eq
    show frameDeriv e l t' x = _
    rw [h1, frameDeriv_of_eventuallyEq_comp (f := t) (g := A) (φ := W) EventuallyEq.rfl
      (by rw [hWx]; exact hAd.differentiableAt) hW l, hWx, hAd.fderiv]
    simp [a]
  have hNd : ∀ l, frameDeriv e l (locusSphereMap (τ i)) x =
      fderiv ℝ tubeSphereMap (conj p.2) (conj (a l)) := fun l => by
    have hS : DifferentiableAt ℝ tubeSphereMap (Complex.conjCLE p.2) :=
      (contDiff_tubeSphereMap.differentiable (by simp)) _
    have hc' : HasFDerivAt (fun z => tubeSphereMap (Complex.conjCLE z))
        ((fderiv ℝ tubeSphereMap (Complex.conjCLE p.2)).comp
          (Complex.conjCLE : ℂ →L[ℝ] ℂ)) p.2 :=
      hS.hasFDerivAt.comp p.2 Complex.conjCLE.hasFDerivAt
    rw [frameDeriv_of_eventuallyEq_comp (g := fun z => tubeSphereMap (Complex.conjCLE z)) (φ := W)
      (hinv.mono fun y hy => by
        conv_lhs => rw [← hy]
        exact h.sphereMap_apply i _)
      (by rw [hWx]; exact hc'.differentiableAt) hW l, hWx, hc'.fderiv]
    rfl
  have harea : areaComponent e (locusSphereMap (τ i)) (k + 1) (k + 2) x =
      2 * deriv tubeHeight (Complex.normSq p.2) *
        ((a (k + 1)).re * (a (k + 2)).im - (a (k + 1)).im * (a (k + 2)).re) := by
    unfold areaComponent
    rw [hNd, hNd, hx, h.sphereMap_apply, tubeSphereMap_dotProduct_cross]
    simp only [Complex.normSq_conj, Complex.conj_re, Complex.conj_im]
    ring
  rw [hρd, hρd, htd, htd, harea]
  have hs : Complex.normSq p.2 ≠ 0 := (Complex.normSq_pos.2 hp0).ne'
  simp only [Complex.mul_im, Complex.inv_re, Complex.inv_im]
  field_simp
  rw [Complex.normSq_apply]
  ring

/-- **The relation at every point.** -/
theorem smooth_and_curl (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1) (x : M) :
    (∀ l, ContMDiffAt I 𝓘(ℝ) ∞ (locusConnection e n b τ B l) x) ∧
      ∀ k, areaComponent e n (k + 1) (k + 2) x =
        frameCurl he (locusConnection e n b τ B) k x +
          2⁻¹ * ∑ i, areaComponent e (locusSphereMap (τ i)) (k + 1) (k + 2) x := by
  classical
  have hnev : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ n y :=
    Eventually.of_forall fun y => hn y
  by_cases hin : ∃ i p, τ i p = x ∧ Complex.normSq p.2 < 7 / 8
  · obtain ⟨i, p, rfl, hp7⟩ := hin
    have hsum : ∀ k, ∑ j, areaComponent e (locusSphereMap (τ j)) (k + 1) (k + 2) (τ i p) =
        areaComponent e (locusSphereMap (τ i)) (k + 1) (k + 2) (τ i p) := fun k =>
      Fintype.sum_eq_single i fun j hj =>
        areaComponent_eq_zero_of_eventually_const (h.eventually_only i p j hj).2 _ _
    by_cases hband : p.2 ∈ locusBand
    · obtain ⟨h1, h2⟩ := h.smooth_and_curl_band he hn hn1 i hband
      exact ⟨h1, fun k => by rw [hsum]; exact h2 k⟩
    have hsmall : Complex.normSq p.2 < 1 / 4 := by
      by_contra hge
      exact hband ⟨by linarith [not_lt.1 hge], hp7⟩
    -- near the core
    have hp1 : ‖p.2‖ < 1 := by
      rw [Complex.normSq_eq_norm_sq] at hsmall
      nlinarith [norm_nonneg p.2]
    obtain ⟨hb1s, hb11, hb1n⟩ := h.eventually_tubeNormal i hp1
    have hC₁ := fun k => HeegaardFloer.frameCurl_normalConnection_of_eventually he hnev hb1s
      (Eventually.of_forall hn1) hb11 hb1n k
    have hnear : τ i '' {q | Complex.normSq q.2 < 1 / 4} ∈ 𝓝 (τ i p) :=
      (IsLocalDiffeomorph.isLocalHomeomorph
        (fun q => (h.tube i).isLocalDiffeomorphAt q)).isOpenMap _
        (isOpen_lt (contDiff_normSq'.continuous.comp continuous_snd) continuous_const)
        |>.mem_nhds ⟨p, hsmall, rfl⟩
    have hAev : ∀ l, locusConnection e n b τ B l =ᶠ[𝓝 (τ i p)]
        normalConnection e n (extend (τ i) (B i) fun _ => 0) l := fun l => by
      filter_upwards [h.eventually_connection_eq (e := e) i p l, hnear] with y hy hy'
      obtain ⟨q, hq, rfl⟩ := hy'
      rw [hy, h.weight_apply, locusCut_of_le (le_of_lt hq)]
      ring
    refine ⟨fun l => ((hC₁ 0).1 l).congr_of_eventuallyEq (hAev l), fun k => ?_⟩
    have hS : ∀ᶠ y in 𝓝 (τ i p), locusSphereMap (τ i) y = ![0, 0, -1] := by
      filter_upwards [hnear] with y hy'
      obtain ⟨q, hq, rfl⟩ := hy'
      simp [h.sphereMap_apply, tubeSphereMap, tubeRadial, tubeHeight,
        tubeAngle_of_le (le_of_lt hq)]
    rw [hsum, areaComponent_eq_zero_of_eventually_const hS, mul_zero, add_zero,
      Manifold.frameCurl_congr he hAev k, (hC₁ k).2]
  · push Not at hin
    have hcore : ∀ i t, τ i (t, 0) ≠ x := fun i t e' => by
      have h1 := hin i (t, 0) e'
      simp only [map_zero] at h1
      linarith
    have hoff : ∀ i, x ∉ IsPeriodicTube.discs (τ i) (Real.sqrt (3 / 4)) := fun i hd => by
      obtain ⟨q, hq, e'⟩ := hd
      have h1 := hin i q e'
      have h2 := pow_le_pow_left₀ (norm_nonneg q.2) (mem_closedBall_zero_iff.1 hq.2) 2
      rw [Real.sq_sqrt (by norm_num), ← Complex.normSq_eq_norm_sq] at h2
      linarith
    obtain ⟨hbs, hb2, hbn⟩ := h.eventually_normal hcore
    have hC₂ := fun k => HeegaardFloer.frameCurl_normalConnection_of_eventually he hnev hbs
      (Eventually.of_forall hn1) hb2 hbn k
    have hAev : ∀ l, locusConnection e n b τ B l =ᶠ[𝓝 x] normalConnection e n b l := fun l => by
      filter_upwards [eventually_all.2 fun i => (h.eventually_off i (hoff i)).1] with y hy
      simp [locusConnection, hy]
    refine ⟨fun l => ((hC₂ 0).1 l).congr_of_eventuallyEq (hAev l), fun k => ?_⟩
    rw [Fintype.sum_eq_zero _ fun i =>
      areaComponent_eq_zero_of_eventually_const (h.eventually_off i (hoff i)).2 _ _,
      mul_zero, add_zero, Manifold.frameCurl_congr he hAev k, (hC₂ k).2]

omit [IsManifold I ∞ M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- The connection vanishes outside the compact set and the discs. -/
theorem connection_eq_zero (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) {x : M} (hxK : x ∉ K)
    (hx : ∀ i, x ∉ IsPeriodicTube.discs (τ i) 1) (l : Fin 3) :
    locusConnection e n b τ B l x = 0 := by
  have hw : ∀ i, locusWeight (τ i) x = 0 := fun i =>
    ((h.tube i).extend_eventuallyEq_const (fun _ _ => rfl)
      (fun p hp => locusCut_of_ge (by rw [Complex.normSq_eq_norm_sq]; nlinarith))
      (hx i)).self_of_nhds
  simp only [locusConnection, hw, zero_mul, Finset.sum_const_zero, sub_zero, one_mul, zero_add]
  have hb : b =ᶠ[𝓝 x] fun _ => ![0, 0, 1] :=
    eventually_of_notMem_isCompact h.isCompact h.vertical hxK
  rw [(HeegaardFloer.normalConnection_congr (e := e) (EventuallyEq.refl _ n) hb l).self_of_nhds]
  have hc : ∀ᶠ y in 𝓝 x, (n y ⨯₃ ![0, 0, 1]) 2 = 0 :=
    Eventually.of_forall fun y => by simp [cross_apply]
  have hd := frameDeriv_apply_eq_zero (e := e)
    ((Manifold.contMDiff_cross hn contMDiff_const x).mdifferentiableAt (by simp)) hc l
  simp [normalConnection, dotProduct, Fin.sum_univ_three, hd]

variable [MeasurableSpace M] [BorelSpace M]

/-- **Twice the degree is the sum of the classes of the zeros.** -/
theorem two_mul_degree_eq_sum (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    (hdir : direction he u = n)
    (hdet : ∀ i p, 0 < (he.toBasisAt (mem_univ (τ i p))).det
      (fun j => mfderiv 𝓘(ℝ, ℝ × ℂ) I (τ i) p (Manifold3.realComplexBasis j)))
    {γ : ι → C(stdSimplex ℝ (Fin 2), M)} (hγ : ∀ i s, γ i s = τ i (2 * Real.pi * s.1 1, 0))
    {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ)
    {α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ} (hα : IsWindingHom θ α) :
    2 * IsTuraevClass.degree o he θ u = ∑ i, (α (cycleClass ℤ (singularChainComplexB ℤ M) 1
      (singularChainComplexB.ofSimplex ℤ 1 (γ i))) : ℝ) := by
  subst hdir
  have hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) := contMDiff_direction he u hu hu0
  have hn1 : ∀ x, direction he u x ⬝ᵥ direction he u x = 1 := fun x =>
    dotProduct_direction_self he u (hu0 x)
  have := isLocallyFiniteMeasure_frameVolume he
  have hθ1 : ∀ x, ‖θ x‖ = 1 := hα.2.1
  set η : Fin 3 → M → ℝ := fun k x => angularForm I θ x (fun _ => e k x) with hη
  have hηs : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (η k) := fun k => contMDiff_angularForm_frame he hθ k
  -- one tube
  have hone : ∀ i, HasCompactSupport (fun x => ∑ k, η k x *
        areaComponent e (locusSphereMap (τ i)) (k + 1) (k + 2) x) ∧
      (4 * π)⁻¹ * ∫ x, ∑ k, η k x * areaComponent e (locusSphereMap (τ i)) (k + 1) (k + 2) x
        ∂frameVolume e = α (cycleClass ℤ (singularChainComplexB ℤ M) 1
          (singularChainComplexB.ofSimplex ℤ 1 (γ i))) := fun i => by
    have hsupp : HasCompactSupport fun x => ∑ k, η k x *
        areaComponent e (locusSphereMap (τ i)) (k + 1) (k + 2) x := by
      refine HasCompactSupport.intro ((h.tube i).isCompact_discs 1) fun x hx => ?_
      refine Finset.sum_eq_zero fun k _ => ?_
      have hev : ∀ᶠ y in 𝓝 x, locusSphereMap (τ i) y = ![0, 0, 1] :=
        (h.tube i).extend_eventuallyEq_const (fun _ _ => rfl) (fun p hp =>
          tubeSphereMap_of_one_le (by simpa using hp.le)) hx
      rw [areaComponent_eq_zero_of_eventually_const hev, mul_zero]
    refine ⟨hsupp, ?_⟩
    set N := locusSphereMap (τ i) with hN
    set v : (x : M) → TangentSpace I x := fun x => ∑ j, N x j • e j x with hvdef
    have hdv : ∀ x, direction he v x = N x := fun x =>
      direction_sum_smul he (h.sum_sq_sphereMap i x)
    have hv : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, v x⟩ : TangentBundle I M)) :=
      ContMDiff.sum_section fun j _ => ((contMDiff_pi_space.1 (h.contMDiff_sphereMap i)) j
        ).smul_section (contMDiff_totalSpace_of_isLocalFrameOn he j)
    have hv0 : ∀ x, v x ≠ 0 := fun x h0 => by
      have h1 := hdv x
      simp only [direction, h0, map_zero] at h1
      have h2 := h.sum_sq_sphereMap i x
      rw [← hN, ← h1] at h2
      simp at h2
    -- the tube with the opposite orientation
    let J : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
      (ContinuousLinearMap.id ℝ ℝ).prodMap (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    set τ' : ℝ × ℂ → M := τ i ∘ J with hτ'
    have hτ's : ContMDiff 𝓘(ℝ, ℝ × ℂ) I ∞ τ' :=
      (h.tube i).contMDiff.comp J.contDiff.contMDiff
    have hdet' : ∀ q, (he.toBasisAt (mem_univ (τ' q))).det
        (fun j => mfderiv 𝓘(ℝ, ℝ × ℂ) I τ' q (Manifold3.realComplexBasis j)) < 0 := fun q => by
      have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) I τ' q
          ((mfderiv 𝓘(ℝ, ℝ × ℂ) I (τ i) (J q)).comp J) :=
        ((h.tube i).contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp q
          J.hasFDerivAt.hasMFDerivAt
      set w : Fin 3 → TangentSpace I (τ i (J q)) := fun j =>
        mfderiv 𝓘(ℝ, ℝ × ℂ) I (τ i) (J q) (Manifold3.realComplexBasis j) with hw
      have h3 : (fun j => mfderiv 𝓘(ℝ, ℝ × ℂ) I τ' q (Manifold3.realComplexBasis j)) =
          Function.update w 2 ((-1 : ℝ) • w 2) := by
        funext j
        rw [hd.mfderiv]
        fin_cases j
        · rw [Function.update_of_ne (by decide)]
          show mfderiv 𝓘(ℝ, ℝ × ℂ) I (τ i) (J q) (J (Manifold3.realComplexBasis 0)) = _
          simp [hw, J, Manifold3.realComplexBasis_zero]
        · rw [Function.update_of_ne (by decide)]
          show mfderiv 𝓘(ℝ, ℝ × ℂ) I (τ i) (J q) (J (Manifold3.realComplexBasis 1)) = _
          simp [hw, J, Manifold3.realComplexBasis_one]
        · show mfderiv 𝓘(ℝ, ℝ × ℂ) I (τ i) (J q) (J (Manifold3.realComplexBasis 2)) = _
          simp only [Fin.reduceFinMk, Function.update_self, hw]
          refine Eq.trans ?_ (map_smul _ _ _)
          congr 1
          simp only [J, Manifold3.realComplexBasis_two]
          refine Prod.ext (mul_zero _).symm ?_
          show (starRingEnd ℂ) Complex.I = (-1 : ℝ) • Complex.I
          simp
      rw [h3, show τ' q = τ i (J q) from rfl, AlternatingMap.map_update_smul,
        Function.update_eq_self, smul_eq_mul, neg_one_mul, neg_lt_zero]
      exact hdet i (J q)
    have hdeg := degree_eq_of_tube o he ho hτ's
      (fun t w => (h.tube i).periodic t (conj w))
      (fun p q e' => by
        obtain ⟨h2, hk⟩ := (h.tube i).eq_of_apply_eq _ _ e'
        exact ⟨Complex.conjCLE.injective h2, hk⟩)
      hdet' (γ := γ i) (fun s => by rw [hγ]; simp [τ', J]) hv hv0
      (fun p => by rw [hdv, hN, show τ' p = τ i (J p) from rfl, h.sphereMap_apply]; simp [J])
      (fun x hx => by
        rw [funext hdv]
        refine (h.tube i).extend_eventuallyEq_const (fun _ _ => rfl) (r := 1) (fun p hp =>
          tubeSphereMap_of_one_le (by simpa using hp.le)) fun hx' => hx ?_
        obtain ⟨p, -, rfl⟩ := hx'
        exact ⟨J p, congrArg (τ i) (Prod.ext (by simp [J]) (Complex.conj_conj _))⟩) hθ hα
    rw [← hdeg, degree_eq_integral_of_hasCompactSupport o he ho he hθ hv hv0
      (by rw [funext hdv]; exact hsupp), funext hdv]
  -- Stokes
  set A := locusConnection e (direction he u) b τ B with hA
  have hAs : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (A l) := fun l x =>
    (h.smooth_and_curl he hn hn1 x).1 l
  have hK' : IsCompact (K ∪ ⋃ i, IsPeriodicTube.discs (τ i) 1) :=
    h.isCompact.union (isCompact_iUnion fun i => (h.tube i).isCompact_discs 1)
  have hA0 : ∀ x ∉ K ∪ ⋃ i, IsPeriodicTube.discs (τ i) 1, ∀ l, A l x = 0 := fun x hx l => by
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hx
    exact h.connection_eq_zero hn hx.1 hx.2 l
  have hst := integral_sum_mul_frameCurl_eq_zero he hηs hAs
    (frameCurl_angularForm_eq_zero he hθ hθ1) hK' hA0
  have hdeg := degree_eq_integral_of_horizontal o he ho he hθ hu hu0 h.isCompact h.horizontal
  have hint : ∀ i, Integrable (fun x => ∑ k, η k x *
      areaComponent e (locusSphereMap (τ i)) (k + 1) (k + 2) x) (frameVolume e) := fun i =>
    (continuous_finsetSum _ fun k _ => (hηs k).continuous.mul
      (contMDiff_areaComponent he (h.contMDiff_sphereMap i) _ _).continuous
      ).integrable_of_hasCompactSupport (hone i).1
  have hpt : ∀ x, ∑ k, η k x * frameCurl he A k x =
      ∑ k, η k x * areaComponent e (direction he u) (k + 1) (k + 2) x -
        2⁻¹ * ∑ i, ∑ k, η k x * areaComponent e (locusSphereMap (τ i)) (k + 1) (k + 2) x :=
    fun x => by
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(h.smooth_and_curl he hn hn1 x).2 k, ← Finset.mul_sum]
      ring
  simp only [hpt] at hst
  rw [integral_sub (integrable_sum_mul_areaComponent he hηs hn h.isCompact h.horizontal)
    ((integrable_finsetSum _ fun i _ => hint i).const_mul _), integral_const_mul,
    integral_finsetSum _ fun i _ => hint i, sub_eq_zero] at hst
  rw [hdeg, hst, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (hone i).2]
  ring

end IsNormalLocus

end SeibergWitten.Cylinder
