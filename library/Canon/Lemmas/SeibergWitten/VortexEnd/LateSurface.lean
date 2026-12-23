/-
The section of a surface at late times.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ExistsSmallMotion
import Canon.Lemmas.SeibergWitten.VortexSurface.FollowingSection
import Canon.Lemmas.SeibergWitten.VortexSurface.PolynomialLimit
import Canon.Lemmas.SeibergWitten.VortexSurface.SliceDerivative
import Canon.Lemmas.SeibergWitten.VortexSurface.SolutionDecay

/-!
# The late end of a surface

At late times the slices of a surface in `ℝ × Y` are moved to each other by small motions, and in
the tubes about closed orbits the surface is given by polynomials. Then a section whose zeros are
the surface can be replaced at late times by one that comes to rest and is given by the polynomials
in the tubes.

## Main results

* `SeibergWitten.VortexEnd.exists_nhdsSet_diagonal`: fields at late times hardly change under small
  motions.
* `SeibergWitten.VortexEnd.exists_lateSection`: **the late end of a surface**.
-/

open Complex Filter Manifold MonopoleFloer Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The normal vectors depend on the section near the point only. -/
private theorem normalVector_congr {f g : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}
    (h : ∀ᶠ q : ℝ × Y in 𝓝 (t, y), f q.1 q.2 = g q.1 q.2) (w : ℍ[ℝ]) :
    normalVector e f t y w = normalVector e g t y w := by
  simp only [normalVector, VortexSurface.pathDeriv_congr h]

/-- Static sections have the same normal vectors at all times. -/
private theorem normalVector_static (f : Y → ℍ[ℝ]) (t s : ℝ) (y : Y) (w : ℍ[ℝ]) :
    normalVector e (fun _ => f) t y w = normalVector e (fun _ => f) s y w := by
  simp only [normalVector, pathDeriv_static f t, pathDeriv_static f s]

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : IsSteady e v)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {ι : Type*} {T : ι → LinearTube e}
  (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hT : ∀ i t p, ‖p.2‖ < (T i).radius →
    v t (T i p) = ![1, 0, 0] ∧ direction he u (T i p) = ![-1, 0, 0])
  {k m : ι → ℕ} {V₀ V : Set Y} (hV₀ : IsClosed V₀) (hV : IsOpen V) (hV₀V : V₀ ⊆ V)
  (hVT : ∀ i, Disjoint V ((T i).image (T i).radius)) (hVv : ∀ t, ∀ y ∈ V, v t y = v 0 y)
  {S : Set (ℝ × Y)} (hS : ∀ p : ℝ × Y, p.2 ∉ V₀ → ∃ τ, IsMovingSectionAt he u T k S v τ p)
  {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ} (hc : IsPolynomialEnd he u (fun _ => ![1, 0, 0]) T k
    (S ∩ {p | ∃ i, p.2 ∈ (T i).image (T i).radius}) 1 c)
  (hφ : ∀ O ∈ 𝓝ˢ (diagonal Y), ∀ δ > 0, ∀ᶠ b in atTop, ∃ φ : ℝ → Y → Y, IsSmallMotion e δ φ ∧
    (∀ t y, (y, φ t y) ∈ O) ∧ (∀ t, ∀ y ∈ V, φ t y = y) ∧
    (∀ t i, ∀ y ∈ (T i).image (T i).radius, φ t y = y) ∧ ∀ t ≥ b, ∀ y ∉ V₀,
      (∀ i, y ∉ (T i).image ((T i).radius / 2)) → ((t, y) ∈ S ↔ (b, φ t y) ∈ S))

include hV hV₀V hVv in
/-- The slices of sections that are equal to `x` in `V`. -/
private theorem contMDiff_slice {x : Y → ℍ[ℝ]} (hx : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x V)
    (hxv : ∀ y ∈ V, imQ (v 0 y) * x y = x y * imQ (direction he u y)) {σ : ℝ → Y → ℍ[ℝ]} {b : ℝ}
    (hσ : ∀ y ∉ V₀, IsMovingSectionAt he u T k S v σ (b, y)) (hσx : ∀ y ∈ V, σ b y = x y) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (σ b) ∧
      ∀ y, imQ (v b y) * σ b y = σ b y * imQ (direction he u y) := by
  refine ⟨fun y => ?_, fun y => ?_⟩ <;> by_cases hy : y ∈ V
  · refine (hx.contMDiffAt (hV.mem_nhds hy)).congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hy] with z hz using hσx z hz
  · exact (hσ y fun h => hy (hV₀V h)).eventually_contMDiffAt.self_of_nhds.comp y
      (contMDiffAt_const.prodMk contMDiffAt_id)
  · rw [hσx y hy, hVv b y hy, hxv y hy]
  · exact (hσ y fun h => hy (hV₀V h)).eventually_imQ_mul.self_of_nhds

include hT hc in
/-- At late times the zeros in the tubes are those of the polynomials. -/
private theorem eventually_tube [Finite ι] : ∀ᶠ s in atTop, ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius →
    IsMovingSectionAt he u T k S v
      (fun s => (T i).extend fun q => orbitSpinor (endPolynomial (T i) (c i) s q)) (s, T i p) ∧
    ((T i).radius / 3 ≤ ‖p.2‖ → (s, T i p) ∉ S) := by
  filter_upwards [eventually_all.2 hc.eventually_isSectionAt] with s hs i p hp
  have h1 := hs i p hp
  simp only [one_mul] at h1
  have h2 : IsMovingSectionAt he u T k S v
      (fun s => (T i).extend fun q => orbitSpinor (endPolynomial (T i) (c i) s q)) (s, T i p) := by
    refine h1.congr_field ?_
    filter_upwards [continuousAt_snd.eventually_mem (((T i).isOpen_image he le_rfl).mem_nhds
      ⟨p, hp, rfl⟩)] with ⟨s', y⟩ ⟨q, hq, (h : T i q = y)⟩
    subst h
    exact ⟨(hT i s' q hq).1, ⟨fun h => ⟨h, i, q, hq, rfl⟩, fun h => h.1⟩⟩
  refine ⟨h2, fun hp' hpS => ?_⟩
  have h3 := h2.eventually_eq_zero_iff.self_of_nhds.2 (.inl hpS)
  dsimp only at h3
  rw [(T i).extend_apply (fun t z => by simp only [endPolynomial, hc.periodic]) hp,
    endPolynomial_eq_pow _ _ _ hp', ← norm_eq_zero, norm_orbitSpinor, norm_pow] at h3
  exact (pow_pos (lt_of_lt_of_le (by linarith [(T i).radius_pos]) hp') _).ne' h3

variable [T2Space Y] [CompactSpace Y]

include hn hv in
/-- **Fields at late times** are nearly the same at near points. -/
theorem exists_nhdsSet_diagonal {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {ε : ℝ} (hε : 0 < ε) :
    ∃ O ∈ 𝓝ˢ (diagonal Y), ∀ᶠ b in atTop, ∀ s t, b ≤ ς * s → b ≤ ς * t → ∀ q ∈ O,
      ‖imQ (v s q.1 - v t q.2)‖ ≤ ε ∧ ‖imQ (direction he u q.1 - direction he u q.2)‖ ≤ ε := by
  have h0 := hv.clm he imQCLM
  obtain ⟨x, hx⟩ : ∃ x, HasEnd e x fun s y => imQCLM (v (ς * s) y) := by
    obtain ⟨x, x', hx, hx'⟩ := h0.exists_hasEnd he
    rcases hς with rfl | rfl
    · exact ⟨x', by simpa only [one_mul] using hx'⟩
    · exact ⟨x, by simpa only [neg_one_mul] using hx⟩
  have hxc : Continuous x := (hx.contMDiff (he := he) (h0.contMDiff.comp
    ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd))).continuous
  have hnc : Continuous fun y => imQCLM (direction he u y) :=
    imQCLM.continuous.comp hn.continuous
  have hς2 (t : ℝ) : ς * (ς * t) = t := by rcases hς with rfl | rfl <;> ring
  obtain ⟨δ, hδ, h⟩ := hx
  obtain ⟨C, hC⟩ := h []
  simp only [pathDerivs] at hC
  refine ⟨{q | ‖x q.1 - x q.2‖ < ε / 3} ∩
    {q | ‖imQCLM (direction he u q.1) - imQCLM (direction he u q.2)‖ < ε},
    (IsOpen.inter (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt
      ((hnc.comp continuous_fst).sub (hnc.comp continuous_snd)).norm
        continuous_const)).mem_nhdsSet.2 ?_, ?_⟩
  · rintro ⟨y, z⟩ hq
    obtain rfl : y = z := hq
    simp [hε]
  · have h1 : Tendsto (fun t => C * Real.exp (-(δ * t))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hδ)).const_mul C
    filter_upwards [eventually_forall_ge_atTop.2 (h1.eventually_le_const (by positivity :
      0 < ε / 3)), eventually_ge_atTop 0] with b hb hb0 s t hs ht q ⟨hq, hq'⟩
    constructor
    · have h2 := (hC _ (hb0.trans hs) q.1).trans (hb _ hs)
      have h3 := (hC _ (hb0.trans ht) q.2).trans (hb _ ht)
      rw [hς2] at h2 h3
      have h4 : imQ (v s q.1 - v t q.2) = (imQCLM (v s q.1) - x q.1) + (x q.1 - x q.2) -
          (imQCLM (v t q.2) - x q.2) := by
        rw [show imQ (v s q.1 - v t q.2) = imQCLM (v s q.1 - v t q.2) from rfl, map_sub]
        abel
      have h5 : ‖x q.1 - x q.2‖ < ε / 3 := hq
      rw [h4]
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_add_le (imQCLM (v s q.1) - x q.1) (x q.1 - x q.2)]
    · rw [show imQ (direction he u q.1 - direction he u q.2) =
        imQCLM (direction he u q.1 - direction he u q.2) from rfl, map_sub]
      exact le_of_lt hq'

include hn hn1 hv hv1 hV₀ hV hV₀V hVv hS in
/-- **A late slice** of a surface that small motions follow. A section of the slice that is one of
the surface in `V` extends to later times, and comes to rest. -/
private theorem eventually_exists_isSteady (hTV : ∀ i t, k i ≠ 0 → T i (t, 0) ∈ V₀)
    (hφ : ∀ O ∈ 𝓝ˢ (diagonal Y), ∀ δ > 0, ∀ᶠ b in atTop, ∃ φ : ℝ → Y → Y, IsSmallMotion e δ φ ∧
      (∀ t y, (y, φ t y) ∈ O) ∧ (∀ t, ∀ y ∈ V, φ t y = y) ∧
      ∀ t ≥ b, ∀ y ∉ V₀, (t, y) ∈ S ↔ (b, φ t y) ∈ S) {A : Set Y} (hA : IsClosed A) :
    ∀ᶠ b in atTop, ∀ x : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x →
      (∀ y, imQ (v b y) * x y = x y * imQ (direction he u y)) →
      (∀ t ≥ b, ∀ y ∈ V \ V₀, IsMovingSectionAt he u T k S v (fun _ => x) (t, y)) →
      (∀ y ∉ V, ∃ σ, IsMovingSectionAt he u T k S v σ (b, y) ∧ x =ᶠ[𝓝 y] σ b) →
      (∀ y ∈ A ∩ V₀, x y = 0 → IsTransverseAt he u (v b) (fun _ => x) (b, y)) →
      ∃ σ : ℝ → Y → ℍ[ℝ], IsSteady e σ ∧
        (∀ t ≥ b, ∀ y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y)) ∧
        (∀ y ∈ V₀, ∀ᶠ z in 𝓝 y, ∀ t, σ t z = x z) ∧
        (∀ t ≥ b + 1, ∀ y ∉ V₀, IsMovingSectionAt he u T k S v σ (t, y)) ∧
        (∃ C, ∀ t, ∀ y ∈ V, ‖x y‖ ≤ C * ‖σ t y‖) ∧
        ∃ c > 0, ∀ t ≥ b, ∀ y ∈ A, ‖σ t y‖ < c → ∀ w : ℍ[ℝ],
          imQ (v t y) * w = w * imQ (direction he u y) → c * ‖w‖ ≤ ‖normalVector e σ t y w‖ := by
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed hV₀ hV.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hV₀V)
  have hfV {y : Y} (hy : f y < 1) : y ∈ V := by
    by_contra h
    exact hy.ne (hf1 h)
  have hf0' {y : Y} (hy : y ∈ V₀) : f y < 1 / 2 := (hf0 hy).trans_lt (by norm_num)
  have hK : {y | f y < 1 / 2} ⊆ interior {y | f y ≤ 1 / 2} := interior_maximal
    (fun y (hy : f y < 1 / 2) => hy.le) (isOpen_lt f.continuous continuous_const)
  have hO' : {q : Y × Y | f q.1 < f q.2 + 1 / 8} ∈ 𝓝ˢ (diagonal Y) := by
    refine (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhdsSet.2 ?_
    rintro ⟨y, z⟩ (rfl : y = z)
    exact lt_add_of_pos_right (f y) (by norm_num)
  obtain ⟨O, hO, hOv⟩ := exists_nhdsSet_diagonal (he := he) (u := u) hn hv (.inl rfl)
    (show (0 : ℝ) < 1 / 100 by norm_num)
  simp only [one_mul] at hOv
  have h0 : Tendsto (fun b : ℝ => b - 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-2 : ℝ) tendsto_id
  filter_upwards [hφ _ (inter_mem hO hO') (1 / 100) (by norm_num), h0.eventually hOv,
    h0.eventually (hφ univ univ_mem (1 / 400) (by norm_num))]
    with b ⟨φ, hφ, hφO, hφV, hφS⟩ hb ⟨ψ, hψ, _, _, hψS⟩ x hx hxv hxS hxσ hx0
  have hvb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (v b) :=
    hv.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  -- the section near the zeros off `V₀`
  have hxσ' (y : Y) (hy : y ∉ V₀) :
      ∃ σ, IsMovingSectionAt he u T k S v σ (b, y) ∧ x =ᶠ[𝓝 y] σ b := by
    by_cases h : y ∈ V
    exacts [⟨_, hxS b le_rfl y ⟨h, hy⟩, .rfl⟩, hxσ y h]
  have hxZ (y : Y) (hy : y ∉ V₀) : x y = 0 ↔ y ∈ {y | (b, y) ∈ S} := by
    obtain ⟨σ, hσ, h⟩ := hxσ' y hy
    rw [h.self_of_nhds]
    exact hσ.eventually_eq_zero_iff.self_of_nhds.trans
      (or_iff_left fun ⟨i, t, hk, ht⟩ => hy (by rw [show y = T i (t, 0) from ht]; exact hTV i t hk))
  -- the field without the early times
  obtain ⟨τ, hτ, hτb, hτt⟩ := hv.exists_delay he (.inl rfl) (b - 1)
  simp only [one_mul] at hτb hτt
  have hvS {σ : ℝ → Y → ℍ[ℝ]} {t : ℝ} (ht : b ≤ t) {y : Y} :
      IsMovingSectionAt he u T k S (fun t => v (τ t)) σ (t, y) ↔
        IsMovingSectionAt he u T k S v σ (t, y) := by
    have h1 : ∀ᶠ q : ℝ × Y in 𝓝 (t, y), v (τ q.1) q.2 = v q.1 q.2 := by
      filter_upwards [continuousAt_fst.eventually_const_lt (show b - 1 < t by linarith)] with q hq
      rw [hτt _ hq.le]
    exact ⟨fun h => h.congr_field (h1.mono fun q hq => ⟨hq.symm, .rfl⟩),
      fun h => h.congr_field (h1.mono fun q hq => ⟨hq, .rfl⟩)⟩
  obtain ⟨σ, hσ, hσv, hσx, hσS, ⟨c, hc, h1⟩, C, hC⟩ := exists_isMovingSectionAt_of_isSmallMotion
    (he := he)
    (u := u) (T := T) (k := k) (S := S) (v₀ := v b) (ς := 1) (b₀ := b) (V := V₀)
    (W := {y | f y < 3 / 4}) (W' := {y | f y ≤ 1 / 2}) (Z := {y | (b, y) ∈ S}) hn hn1 hτ
    (fun t y => hv1 _ _) hvb (hv1 _) hx hxv (fun y hy => hxZ y fun h => hy (hf0' h).le)
    (fun y hy => by
      have hy0 : y ∉ V₀ := fun h => hy.2 (hf0' h).le
      obtain ⟨σ, hσ, h⟩ := hxσ' y hy0
      refine hσ.exists_norm_defect_le (hv1 _ _) hy.1 hψ ?_ h
      filter_upwards [continuousAt_fst.eventually_const_lt (show b - 2 < b by linarith),
        continuousAt_snd.eventually (hV₀.isOpen_compl.mem_nhds hy0)] with q h2 h3 h4
      refine (hψS _ h2.le _ h3).2 ?_
      rw [h4]
      exact (hψS b (by linarith) y hy0).1 hy.1) hφ
    (fun t y => hb _ _ (by linarith [hτb t]) (by linarith) (y, φ t y) (hφO t y).1) (.inl rfl)
    (fun t ht y hy => hφS t (by linarith) y fun h => hy (hf0' h).le)
    (fun t ht y hy => (hS (t, y) hy).imp fun τ h => (hvS (by linarith)).2 h)
    (isOpen_lt f.continuous continuous_const) (isClosed_le f.continuous continuous_const)
    (fun y (hy : f y ≤ 1 / 2) => show f y < 3 / 4 by linarith) (fun y hy => hK (hf0' hy))
    (fun i t hk => hK (hf0' (hTV i t hk))) (fun t y (hy : f y < 3 / 4) => by
      have hyV := hfV (hy.trans (by norm_num))
      exact ⟨by rw [hVv _ y hyV, hVv b y hyV], hφV t y hyV⟩) (fun t y hy h => by
        have h1 : f y < f (φ t y) + 1 / 8 := (hφO t y).2
        have h2 : f (φ t y) < 3 / 4 := h
        exact hy (hφV t y (hfV (by linarith)) ▸ h))
    fun t ht y hy => (hvS (by linarith)).2 (hxS t (by linarith) y
      ⟨hfV (lt_trans hy.1 (by norm_num)), hy.2⟩)
  -- the zeros are transverse
  obtain ⟨c', hc', h2⟩ := exists_le_norm_normalVector (he := he) (u := u) (σ := fun _ => x)
    (K := ({b} : Set ℝ) ×ˢ (A ∩ {y | f y ≤ 1 / 2})) hn.continuous hv.contMDiff.continuous
    (hx.comp contMDiff_snd) (isCompact_singleton.prod
      (hA.inter (isClosed_le f.continuous continuous_const)).isCompact)
    fun ⟨t, y⟩ ⟨(ht : t = b), (hyA : y ∈ A), (hy : f y ≤ 1 / 2)⟩ h0 => by
      subst ht
      by_cases hy0 : y ∈ V₀
      · exact hx0 y ⟨hyA, hy0⟩ h0
      · exact (hxS t le_rfl y ⟨hfV (hy.trans_lt (by norm_num)), hy0⟩).isTransverseAt hn
          hv.contMDiff hv1 ((hxZ y hy0).1 h0)
  refine ⟨σ, hσ, fun t ht y => ?_, fun y hy => ?_, fun t ht y hy => ?_,
    ⟨C, fun t y hy => by simpa only [hφV t y hy] using hC t y⟩, min c c', lt_min hc hc',
    fun t ht y hyA h3 w hw => ?_⟩
  · have h3 := hσv t y
    rwa [hτt t (by linarith)] at h3
  · filter_upwards [f.continuous.continuousAt.eventually_lt_const (hf0' hy)] with z hz t
      using hσx t z hz.le
  · exact (hvS (by linarith)).1 (hσS t (by linarith) y hy)
  by_cases hy : y ∈ interior {y | f y ≤ 1 / 2}
  · have hyf : f y ≤ 1 / 2 := (interior_subset hy :)
    have hyV := hfV (hyf.trans_lt (by norm_num))
    have h4 : ∀ᶠ q : ℝ × Y in 𝓝 (t, y), σ q.1 q.2 = x q.2 := by
      filter_upwards [continuousAt_snd.eventually (isOpen_interior.mem_nhds hy)] with q hq
        using hσx _ _ (interior_subset hq)
    rw [normalVector_congr (g := fun _ => x) h4, normalVector_static x t b]
    rw [h4.self_of_nhds] at h3
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg w)).trans
      (h2 (b, y) ⟨rfl, hyA, hyf⟩ (h3.trans_le (min_le_right _ _)) w
        (by rwa [hVv b y hyV, ← hVv t y hyV]))
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg w)).trans
      (h1 t y hy (h3.trans_le (min_le_left _ _)) w (by rwa [hτt t (by linarith)]))

variable [Finite ι]

include hd hc in
/-- **Polynomials in the tubes** in the place of the powers. -/
private theorem exists_isSteady_polynomial {b : ℝ}
    (hcb : ∀ s ≥ b, ∀ i j t, ContDiffAt ℝ ∞ (c i j) (s, t)) {σ : ℝ → Y → ℍ[ℝ]} {d : ι → ℤ}
    (hσ : IsSteady e σ) (hσT : ∀ t i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius / 2 → σ t (T i p) =
      orbitSpinor (exp (2 * Real.pi * I * d i * p.1 / (T i).period) * p.2 ^ m i)) :
    ∃ σ' : ℝ → Y → ℍ[ℝ], IsSteady e σ' ∧
      (∀ t y, (∀ i, y ∉ (T i).image ((T i).radius / 3)) → σ' t y = σ t y) ∧
      ∀ t ≥ b + 1, ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius / 2 → σ' t (T i p) = orbitSpinor
        (exp (2 * Real.pi * I * d i * p.1 / (T i).period) * endPolynomial (T i) (c i) t p) := by
  have hr (i : ι) := (T i).radius_pos
  have hσ0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (σ 0) :=
    hσ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨θ, hθ, -, -, hθ0, hθ1⟩ := exists_timeStep one_ne_zero (lt_add_one b)
  simp only [one_mul] at hθ0 hθ1
  set c' : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ := fun i j q => θ q.1 * c i j q
  have hc' (i : ι) (j : Fin (m i)) : ContDiff ℝ ∞ (c' i j) := contDiff_iff_contDiffAt.2 fun q => by
    rcases lt_or_ge q.1 b with hq | hq
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_fst.eventually_lt_const hq] with q hq
      simp [c', hθ0 _ hq.le]
    · exact ((ofRealCLM.contDiff.comp (hθ.comp contDiff_fst)).contDiffAt).mul (hcb _ hq i j q.2)
  choose M hM hM' using fun t => exists_eq_tube hd (r := fun i => (T i).radius / 2)
    (fun i => by linarith [hr i]) (f := fun i p => orbitSpinor
      (exp (2 * Real.pi * I * d i * p.1 / (T i).period) * endPolynomial (T i) (c' i) t p))
    (fun i t z => by
      rw [phase_add _ _ (T i).period_pos.ne']
      simp only [endPolynomial, c', hc.periodic]) (σ 0)
  have hMσ (t : ℝ) (y : Y) (hy : ∀ i, y ∉ (T i).image ((T i).radius / 3)) : M t y = σ 0 y := by
    by_cases h : ∃ i, y ∈ (T i).image ((T i).radius / 2)
    · obtain ⟨i, p, hp, rfl⟩ := h
      rw [hM t i p hp, hσT 0 i p hp,
        endPolynomial_eq_pow _ _ _ (not_lt.1 fun h => hy i ⟨p, h, rfl⟩)]
    · exact hM' t y (not_exists.1 h)
  have hMs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => M p.1 p.2 := by
    rintro ⟨t, y⟩
    by_cases h : ∃ i, y ∈ (T i).image ((T i).radius / 2)
    · obtain ⟨i, p, hp, rfl⟩ := h
      refine contMDiffAt_path_of_tube (he := he) (T i) (q := (t, p))
        (lt_trans hp (by linarith [hr i])) (ContDiffAt.congr_of_eventuallyEq (f := fun x =>
          orbitSpinor (exp (2 * Real.pi * I * d i * x.2.1 / (T i).period) *
            endPolynomial (T i) (c' i) x.1 x.2)) ?_ ?_)
      · have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => x.2.2 := contDiff_snd.comp contDiff_snd
        exact (contDiff_orbitSpinor.comp (((contDiff_phase (d i) (T i).period).comp
          (contDiff_fst.comp contDiff_snd)).mul ((h2.pow _).add
            (((T i).contDiff_cutoff.comp (contDiff_const.mul h2)).smul
              (ContDiff.sum fun j _ => ((hc' i j).comp (contDiff_fst.prodMk
                (contDiff_fst.comp contDiff_snd))).mul (h2.pow _)))))).contDiffAt
      · filter_upwards [(continuous_snd.comp continuous_snd).norm.continuousAt.eventually_lt_const
          (show ‖((t, p) : ℝ × ℝ × ℂ).2.2‖ < (T i).radius / 2 from hp)] with q hq using hM _ i _ hq
    · refine (hσ0.comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq ?_
      have h1 (i : ι) : (T i).radius / 3 < (T i).radius := by linarith [hr i]
      filter_upwards [continuousAt_snd.eventually (eventually_all.2 fun i =>
        ((T i).isClosed_image_le (h1 i)).isOpen_compl.mem_nhds fun ⟨q, hq, h'⟩ => h ⟨i, q,
          lt_of_le_of_lt hq (show (T i).radius / 3 < (T i).radius / 2 by linarith [hr i]), h'⟩)]
        with q hq
      exact hMσ q.1 q.2 fun i ⟨q', hq', h⟩ => hq i ⟨q', show ‖q'.2‖ ≤ _ from le_of_lt hq', h⟩
  have hMs' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => M (-p.1) p.2 :=
    hMs.comp (contMDiff_fst.neg.prodMk contMDiff_snd)
  have hMP (i : ι) (s : ℝ) (hs : b + 1 ≤ s) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius / 2) :
      M s (T i p) = orbitSpinor
        (exp (2 * Real.pi * I * d i * p.1 / (T i).period) * endPolynomial (T i) (c i) s p) := by
    rw [hM s i p hp]
    simp only [endPolynomial, c', hθ1 s hs, ofReal_one, one_mul]
  obtain ⟨w', hw'⟩ := HasPolynomialEnd.exists_hasEnd (c := c) (d := d) (x := σ 0) he hd hMs
    hc.exists_hasDecay ⟨.of_forall fun s y hy => hM' s y hy, fun i => by
      filter_upwards [eventually_ge_atTop (b + 1)] with s hs using hMP i s hs⟩
  obtain ⟨w, hw⟩ := HasPolynomialEnd.exists_hasEnd (c := fun _ _ _ => 0) (m := m) (d := d)
    (x := σ 0) (σ := fun s => M (-s)) he hd hMs' (fun i j => by
      obtain ⟨δ, hδ, h⟩ := hc.exists_hasDecay i j
      exact ⟨δ, hδ, by simpa using h.clm (0 : ℂ →L[ℝ] ℂ)⟩)
    ⟨.of_forall fun s y hy => hM' _ y hy, fun i => by
      filter_upwards [eventually_ge_atTop (-b)] with s hs p hp
      rw [hM _ i p hp]
      simp [endPolynomial, c', hθ0 (-s) (by linarith)]⟩
  have hMe := (hasBoundedDerivs_of_hasEnd he hMs (hw.contMDiff (he := he) hMs')
    (hw'.contMDiff (he := he) hMs) hw hw').isSteady he hw hw'
  refine ⟨fun t y => σ t y + (M t y - σ 0 y), hσ.add he (hMe.sub he (.const he hσ0)),
    fun t y hy => by simp [hMσ t y hy], fun t ht i p hp => ?_⟩
  dsimp only
  rw [hσT t i p hp, hσT 0 i p hp, add_sub_cancel, hMP i t ht p hp]

include hn hn1 hv hv1 hd hT hc in
/-- **A slice** of a surface is the set of zeros of a section, up to the zeros in the tubes, which
are replaced by the orbits. -/
private theorem exists_slice {b : ℝ}
    (hP : ∀ᶠ s in 𝓝 b, ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius → IsMovingSectionAt he u T k S v
      (fun s => (T i).extend fun q => orbitSpinor (endPolynomial (T i) (c i) s q)) (s, T i p))
    {σ : ℝ → Y → ℍ[ℝ]} (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (σ b))
    (hσv : ∀ y, imQ (v b y) * σ b y = σ b y * imQ (direction he u y))
    (hσT : ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius →
      IsMovingSectionAt he u T k S v σ (b, T i p)) :
    ∃ (x : Y → ℍ[ℝ]) (d : ι → ℤ), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x ∧
      (∀ y, imQ (v b y) * x y = x y * imQ (direction he u y)) ∧
      (∀ y, (∀ i, y ∉ (T i).image (3 * (T i).radius / 4)) → x y = σ b y) ∧
      ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius → (x (T i p) = 0 → p.2 = 0) ∧
        (‖p.2‖ < (T i).radius / 2 → x (T i p) =
          orbitSpinor (exp (2 * Real.pi * I * d i * p.1 / (T i).period) * p.2 ^ m i)) := by
  set P : ι → ℝ → Y → ℍ[ℝ] := fun i s =>
    (T i).extend fun q => orbitSpinor (endPolynomial (T i) (c i) s q)
  have hg (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius) :=
    (((hσT i p hp).isComparableAt hn hn1 hv.contMDiff hv1 hT
      (hP.self_of_nhds i p hp)).sectionQuotient_spec hn1 (by
        filter_upwards [continuousAt_fst.eventually hP, continuousAt_snd.eventually_mem
          (((T i).isOpen_image he le_rfl).mem_nhds ⟨p, hp, rfl⟩)]
          with ⟨s, y⟩ h1 ⟨q, hq, (h : T i q = y)⟩
        subst h
        exact (h1 i q hq).frequently_ne_zero)).self_of_nhds
  obtain ⟨x, d, ℓ, -, h1, h2, h3, h4⟩ := exists_section_of_quotient (he := he) (u := u)
    (v := v b) (α := σ b) (m := m) (g := fun i y => sectionQuotient he u σ (P i) (b, y)) hd
    (fun i => hT i b) hσ hσv (fun i _ ⟨p, hp, h⟩ => h ▸ ⟨(hg i p hp).1.comp (by fun_prop),
      (hg i p hp).2.1⟩) fun i p hp hp' => by
      have h1 := (hg i p hp').2.2
      dsimp only [P] at h1
      rw [h1, (hT i b p hp').2,
        (T i).extend_apply (fun t z => by simp only [endPolynomial, hc.periodic]) hp',
        spinorSMul_orbitSpinor, endPolynomial_eq_pow _ _ _ hp]
  refine ⟨x, d, h1, h2, fun y hy => (h3 y hy).2, fun i p hp => ⟨fun h => ?_, fun hp' => ?_⟩⟩
  · rw [(h4 i p hp).1, ← norm_eq_zero, norm_orbitSpinor, norm_eq_zero, mul_eq_zero,
      or_iff_right (mul_ne_zero (hg i p hp).2.1 (exp_ne_zero _)), pow_eq_zero_iff'] at h
    exact h.1
  · rw [(h4 i p hp).1, (h4 i p hp).2 hp']

include hn hn1 hv hv1 hd hT hV₀ hV hV₀V hVT hVv hS hc hφ in
/-- The section at late times, with powers in the tubes. -/
private theorem exists_lateSection_pow {x : Y → ℍ[ℝ]} (hx : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x V)
    (hxv : ∀ y ∈ V, imQ (v 0 y) * x y = x y * imQ (direction he u y))
    (hx0 : ∀ y ∈ V₀, x y = 0 → ∀ w : ℍ[ℝ], imQ (v 0 y) * w = w * imQ (direction he u y) →
      normalVector e (fun _ => x) 0 y w = 0 → w = 0) {σ : ℝ → Y → ℍ[ℝ]} {a : ℝ}
    (hσ : ∀ p : ℝ × Y, a ≤ p.1 → p.2 ∉ V₀ → IsMovingSectionAt he u T k S v σ p)
    (hσx : ∀ t ≥ a, ∀ y ∈ V, σ t y = x y) :
    ∃ (b : ℝ) (σ' : ℝ → Y → ℍ[ℝ]) (d : ι → ℤ), IsSteady e σ' ∧
      (∀ t ≥ b, ∀ y, imQ (v t y) * σ' t y = σ' t y * imQ (direction he u y)) ∧
      (∀ y ∈ V₀, ∀ᶠ z in 𝓝 y, ∀ t, σ' t z = x z) ∧
      (∀ t i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius / 2 → σ' t (T i p) =
        orbitSpinor (exp (2 * Real.pi * I * d i * p.1 / (T i).period) * p.2 ^ m i)) ∧
      (∀ i, ∀ r < (T i).radius, ∃ c₁ > 0, ∀ t, ∀ p : ℝ × ℂ, (T i).radius / 2 ≤ ‖p.2‖ →
        ‖p.2‖ ≤ r → c₁ ≤ ‖σ' t (T i p)‖) ∧
      ∃ c₀ > 0, ∀ t ≥ b, ∀ y, (∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ ≤ (T i).radius / 3 → T i p ≠ y) →
        (y ∉ V₀ → IsMovingSectionAt he u T k S v σ' (t, y)) ∧
        (‖σ' t y‖ < c₀ → ∀ w : ℍ[ℝ], imQ (v t y) * w = w * imQ (direction he u y) →
          c₀ * ‖w‖ ≤ ‖normalVector e σ' t y w‖) := by
  have hr (i : ι) := (T i).radius_pos
  have hTo (i : ι) : IsOpen ((T i).image (T i).radius) := (T i).isOpen_image he le_rfl
  have hTT : ⋃ i, T i '' {p | ‖p.2‖ ≤ (T i).radius / 2} ⊆ ⋃ i, (T i).image (T i).radius :=
    iUnion_mono fun i => image_mono fun p hp => lt_of_le_of_lt hp (half_lt_self (hr i))
  obtain ⟨B, hB⟩ := eventually_atTop.1 (eventually_tube hT hc)
  obtain ⟨b, hb, hbB, hba⟩ := ((eventually_exists_isSteady (he := he) (u := u) (T := T) (k := k)
    (S := S) (V₀ := V₀ ∪ ⋃ i, T i '' {p | ‖p.2‖ ≤ (T i).radius / 2})
    (V := V ∪ ⋃ i, (T i).image (T i).radius) (A := {y | ∀ i, y ∉ (T i).image ((T i).radius / 3)})
    hn hn1 hv hv1 (hV₀.union (isClosed_iUnion_of_finite fun i =>
      (T i).isClosed_image_le (half_lt_self (hr i)))) (hV.union (isOpen_iUnion hTo))
    (union_subset_union hV₀V hTT) (fun t y hy => hy.elim (hVv t y) fun hy => by
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
      rw [(hT i t p hp).1, (hT i 0 p hp).1]) (fun p hp => hS p fun h => hp (.inl h))
    (fun i t _ => .inr (mem_iUnion.2 ⟨i, (t, 0), by simpa using (half_pos (hr i)).le, rfl⟩))
    (fun O hO δ hδ => (hφ O hO δ hδ).mono fun b ⟨φ, h1, h2, h3, h4, h5⟩ => ⟨φ, h1, h2,
      fun t y hy => hy.elim (h3 t y) fun hy => by
        obtain ⟨i, hy⟩ := mem_iUnion.1 hy
        exact h4 t i y hy,
      fun t ht y hy => h5 t ht y (fun h => hy (.inl h)) fun i ⟨p, hp, h⟩ =>
        hy (.inr (mem_iUnion.2 ⟨i, p, show ‖p.2‖ ≤ _ from le_of_lt hp, h⟩))⟩) (by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i =>
        ((T i).isOpen_image he (by linarith [hr i])).isClosed_compl)).and
      ((eventually_gt_atTop B).and (eventually_gt_atTop a))).exists
  -- the slice
  have hσb (y : Y) (hy : y ∉ V₀) : IsMovingSectionAt he u T k S v σ (b, y) := hσ (b, y) hba.le hy
  obtain ⟨hσs, hσv⟩ := contMDiff_slice hV hV₀V hVv hx hxv hσb (hσx _ hba.le)
  obtain ⟨x₁, d, hx₁, hx₁v, hx₁σ, hx₁T⟩ := exists_slice hn hn1 hv hv1 hd hT hc (b := b) (by
    filter_upwards [lt_mem_nhds hbB] with s hs i p hp using (hB s hs.le i p hp).1) hσs hσv
      fun i p hp => hσb _ fun h => disjoint_left.1 (hVT i) (hV₀V h) ⟨p, hp, rfl⟩
  have hx₁0 {i : ι} {p : ℝ × ℂ} (hp : ‖p.2‖ < (T i).radius) (hp' : (T i).radius / 3 ≤ ‖p.2‖) :
      x₁ (T i p) ≠ 0 := fun h => by
    rw [(hx₁T i p hp).1 h, norm_zero] at hp'
    linarith [hr i]
  have hx₁V {y : Y} (hy : y ∈ V) : x₁ y = x y := by
    refine (hx₁σ y fun i ⟨p, hp, h⟩ => disjoint_left.1 (hVT i) hy ⟨p, ?_, h⟩).trans
      (hσx _ hba.le y hy)
    exact lt_of_lt_of_le hp (show 3 * (T i).radius / 4 ≤ (T i).radius by linarith [hr i])
  have hx₁S {t : ℝ} (ht : b ≤ t) {y : Y} (hy0 : y ∉ V₀)
      (hy1 : ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ ≤ (T i).radius / 3 → T i p ≠ y)
      (hy : y ∈ V ∪ ⋃ i, (T i).image (T i).radius) :
      IsMovingSectionAt he u T k S v (fun _ => x₁) (t, y) := by
    rcases hy with hy | hy
    · refine (hσ (t, y) (show a ≤ t by linarith) hy0).congr ?_
      filter_upwards [continuousAt_fst.eventually_const_lt (show a < t by linarith),
        continuousAt_snd.eventually (hV.mem_nhds hy)] with q h1 h2
      rw [hx₁V h2, hσx _ h1.le _ h2]
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
      refine isMovingSectionAt_of_ne_zero ?_ (hx₁0 hp (not_le.1 fun h => hy1 i p h rfl).le)
        fun j s _ => (hy1 j (s, 0) (by simpa using (by linarith [hr j])) ).symm
      filter_upwards [continuousAt_fst.eventually_const_lt (show B < t by linarith),
        continuousAt_snd.eventually ((hTo i).mem_nhds ⟨p, hp, rfl⟩),
        continuousAt_snd.eventually (((T i).isClosed_image_le (show (T i).radius / 3 < (T i).radius
          by linarith [hr i])).isOpen_compl.mem_nhds fun ⟨q, hq, h⟩ => hy1 i q hq h)]
        with ⟨s, z⟩ h1 ⟨q, hq, (h2 : T i q = z)⟩ h3
      subst h2
      exact ⟨(hx₁.comp contMDiff_snd).contMDiffAt,
        by rw [(hT i s q hq).1, ← (hT i b q hq).1, hx₁v],
        (hB s h1.le i q hq).2 (not_le.1 fun h => h3 ⟨q, h, rfl⟩).le⟩
  obtain ⟨σ₁, hσ₁, hσ₁v, hσ₁x, hσ₁S, ⟨C, hC⟩, c₀, hc₀, h1⟩ := hb x₁ hx₁ hx₁v
    (fun t ht y ⟨hy, hy'⟩ => hx₁S ht (fun h => hy' (.inl h)) (fun i p hp h => hy' (.inr
      (mem_iUnion.2 ⟨i, p, show ‖p.2‖ ≤ (T i).radius / 2 by linarith [hr i], h⟩))) hy)
    (fun y hy => ⟨σ, hσb y fun h => hy (.inl (hV₀V h)), by
      have h1 (i : ι) : 3 * (T i).radius / 4 < (T i).radius := by linarith [hr i]
      filter_upwards [eventually_all.2 fun i => ((T i).isClosed_image_le
        (h1 i)).isOpen_compl.mem_nhds fun ⟨p, hp, h⟩ => hy (.inr (mem_iUnion.2 ⟨i, p,
          lt_of_le_of_lt hp (h1 i), h⟩))] with z hz
      exact hx₁σ z fun i ⟨p, hp, h⟩ => hz i ⟨p, show ‖p.2‖ ≤ _ from le_of_lt hp, h⟩⟩)
    (fun y ⟨hyA, hy⟩ h0 => by
      rcases hy with hy0 | hy
      · intro w hw hw0
        have hyV := hV₀V hy0
        refine hx0 y hy0 ((hx₁V hyV).symm.trans h0) w (by rwa [← hVv b y hyV]) ?_
        rw [normalVector_static x 0 b, ← hw0]
        refine normalVector_congr ?_ w
        filter_upwards [continuousAt_snd.eventually (hV.mem_nhds hyV)] with q hq
          using (hx₁V hq).symm
      · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
        exact absurd h0 (hx₁0 (lt_of_le_of_lt hp (half_lt_self (hr i)))
          (not_lt.1 fun h => hyA i ⟨p, h, rfl⟩)))
  refine ⟨b + 1, σ₁, d, hσ₁, fun t ht => hσ₁v t (by linarith), fun y hy => ?_, fun t i p hp => ?_,
    fun i r hr' => ?_, c₀, hc₀, fun t ht y hy => ⟨fun hy0 => ?_, h1 t (by linarith) y
      fun i ⟨p, hp, h⟩ => hy i p (le_of_lt hp) h⟩⟩
  · filter_upwards [hσ₁x y (.inl hy), hV.mem_nhds (hV₀V hy)] with z hz hz' t
    rw [hz, hx₁V hz']
  · rw [(hσ₁x _ (.inr (mem_iUnion.2 ⟨i, p, hp.le, rfl⟩))).self_of_nhds,
      (hx₁T i p (hp.trans (half_lt_self (hr i)))).2 hp]
  · obtain ⟨c₁, hc₁, h2⟩ := (((T i).isClosed_image_le hr').sdiff ((T i).isOpen_image he
      (half_le_self (hr i).le))).isCompact.exists_forall_le' (a := 0)
        hx₁.continuous.norm.continuousOn fun y ⟨⟨p, hp, h⟩, hy⟩ => by
          subst h
          have hp' : (T i).radius / 2 ≤ ‖p.2‖ := not_lt.1 fun h => hy ⟨p, h, rfl⟩
          exact norm_pos_iff.2 (hx₁0 (lt_of_le_of_lt hp hr') (by linarith [hr i]))
    refine ⟨c₁ / (|C| + 1), by positivity, fun t p hp hp' => (div_le_iff₀ (by positivity)).2 ?_⟩
    have hp1 := hp'.trans_lt hr'
    have h3 := h2 (T i p) ⟨⟨p, hp', rfl⟩, fun h =>
      hp.not_gt (((T i).apply_mem_image hp1 (half_le_self (hr i).le)).1 h)⟩
    have h4 := hC t (T i p) (.inr (mem_iUnion.2 ⟨i, p, hp1, rfl⟩))
    nlinarith [le_abs_self C, norm_nonneg (σ₁ t (T i p))]
  · by_cases h : y ∈ ⋃ i, T i '' {p | ‖p.2‖ ≤ (T i).radius / 2}
    · refine (hx₁S (show b ≤ t by linarith) hy0 hy (.inr (hTT h))).congr ?_
      filter_upwards [continuousAt_snd.eventually (hσ₁x y (.inr h))] with q hq using hq _
    · exact hσ₁S t ht y (not_or.2 ⟨hy0, h⟩)

include hn hn1 hv hv1 hd hT hV₀ hV hV₀V hVT hVv hS hc hφ in
/-- **The late end of a surface.** Small motions take its late slices to each other, and in the
tubes it is given by polynomials. Then a section whose zeros are the surface can be replaced at late
times by one that comes to rest and is given by the polynomials in the tubes. -/
theorem exists_lateSection {x : Y → ℍ[ℝ]} (hx : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x V)
    (hxv : ∀ y ∈ V, imQ (v 0 y) * x y = x y * imQ (direction he u y))
    (hx0 : ∀ y ∈ V₀, x y = 0 → ∀ w : ℍ[ℝ], imQ (v 0 y) * w = w * imQ (direction he u y) →
      normalVector e (fun _ => x) 0 y w = 0 → w = 0) {σ : ℝ → Y → ℍ[ℝ]} {a : ℝ}
    (hσ : ∀ p : ℝ × Y, a ≤ p.1 → p.2 ∉ V₀ → IsMovingSectionAt he u T k S v σ p)
    (hσx : ∀ t ≥ a, ∀ y ∈ V, σ t y = x y) :
    ∃ (b : ℝ) (σ' : ℝ → Y → ℍ[ℝ]) (d : ι → ℤ), IsSteady e σ' ∧
      (∀ t ≥ b, ∀ y, imQ (v t y) * σ' t y = σ' t y * imQ (direction he u y)) ∧
      (∀ y ∈ V₀, ∀ᶠ z in 𝓝 y, ∀ t, σ' t z = x z) ∧
      (∀ p : ℝ × Y, b ≤ p.1 → p.2 ∉ V₀ → IsMovingSectionAt he u T k S v σ' p) ∧
      (∀ i, ∀ s ≥ b, ∀ p, ‖p.2‖ < (T i).radius / 2 → σ' s (T i p) = orbitSpinor
        (exp (2 * Real.pi * I * d i * p.1 / (T i).period) * endPolynomial (T i) (c i) s p)) ∧
      (∃ c₀ > 0, ∀ t ≥ b, ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 3)) → ‖σ' t y‖ < c₀ →
        ∀ w : ℍ[ℝ], imQ (v t y) * w = w * imQ (direction he u y) →
          c₀ * ‖w‖ ≤ ‖normalVector e σ' t y w‖) ∧
      ∀ i, ∀ r < (T i).radius, ∃ c₁ > 0, ∀ s ≥ b, ∀ p, (T i).radius / 2 ≤ ‖p.2‖ → ‖p.2‖ ≤ r →
        c₁ ≤ ‖σ' s (T i p)‖ := by
  have hr (i : ι) := (T i).radius_pos
  obtain ⟨b₁, σ₁, d, hσ₁, hσ₁v, hσ₁x, hσ₁T, hσ₁r, c₁, hc₁, h1⟩ := exists_lateSection_pow hn hn1 hv
    hv1 hd hT hV₀ hV hV₀V hVT hVv hS hc hφ hx hxv hx0 hσ hσx
  obtain ⟨b₂, hb₂⟩ := eventually_atTop.1 ((eventually_tube hT hc).and (eventually_comap.1
    (eventually_all.2 fun i => eventually_all.2 fun j =>
      (hc.exists_hasDecay i j).choose_spec.2.eventually_contDiffAt)))
  obtain ⟨c₂, h2⟩ := Finite.exists_ge fun i => (⟨((T i).radius / 3) ^ m i,
    mem_Ioi.2 (pow_pos (div_pos (hr i) three_pos) _)⟩ : Ioi (0 : ℝ))
  obtain ⟨b, hb₁, hb₂'⟩ : ∃ b, b₁ ≤ b ∧ b₂ ≤ b := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨σ', hσ', hσ'σ, hσ'T⟩ := exists_isSteady_polynomial (b := b) hd hc (fun s hs i j t =>
    (hb₂ s (hb₂'.trans hs)).2 (s, t) rfl i j) hσ₁ hσ₁T
  have h3 {t : ℝ} {y : Y} (hy : ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ ≤ (T i).radius / 3 → T i p ≠ y) :
      ∀ᶠ q : ℝ × Y in 𝓝 (t, y), σ' q.1 q.2 = σ₁ q.1 q.2 := by
    have h4 (i : ι) : (T i).radius / 3 < (T i).radius := by linarith [hr i]
    filter_upwards [continuousAt_snd.eventually (eventually_all.2 fun i => ((T i).isClosed_image_le
      (h4 i)).isOpen_compl.mem_nhds fun ⟨p, hp, h⟩ => hy i p hp h)] with q hq
    exact hσ'σ _ _ fun i ⟨p, hp, h⟩ => hq i ⟨p, show ‖p.2‖ ≤ _ from le_of_lt hp, h⟩
  refine ⟨b + 2, σ', d, hσ', fun t ht y => ?_, fun y hy => ?_, fun ⟨t, y⟩ ht hy => ?_,
    fun i s hs p hp => hσ'T s (by linarith) i p hp, ⟨min c₁ c₂, lt_min hc₁ c₂.2,
    fun t ht y hy h0 w hw => ?_⟩, fun i r hr' => ?_⟩
  · by_cases h : ∃ i, y ∈ (T i).image ((T i).radius / 3)
    · obtain ⟨i, p, hp, rfl⟩ := h
      have hp' : ‖p.2‖ < (T i).radius / 2 := lt_trans hp (by linarith [hr i])
      rw [hσ'T t (by linarith) i p hp', (hT i t p (by linarith [hr i])).1,
        (hT i t p (by linarith [hr i])).2, imQ_mul_orbitSpinor]
    · rw [hσ'σ t y (not_exists.1 h), hσ₁v t (by linarith)]
  · filter_upwards [hσ₁x y hy, hV.mem_nhds (hV₀V hy)] with z hz hzV t
    rw [hσ'σ t z fun i ⟨p, hp, h⟩ => disjoint_left.1 (hVT i) hzV ⟨p, ?_, h⟩, hz]
    exact lt_trans hp (show (T i).radius / 3 < (T i).radius by linarith [hr i])
  · dsimp only at ht hy
    by_cases h : ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ ≤ (T i).radius / 3 ∧ T i p = y
    · obtain ⟨i, p, hp, rfl⟩ := h
      refine ((hb₂ t (by linarith)).1 i p (by linarith [hr i])).1.of_phase hn hn1 hT
        (r := (T i).radius / 2) (d := d i) (P := endPolynomial (T i) (c i))
        (fun s t z => by simp only [endPolynomial, hc.periodic]) (by linarith [hr i])
        (by linarith [hr i]) ?_
      filter_upwards [lt_mem_nhds (show b + 1 < t by linarith)] with s hs p hp
        using hσ'T s hs.le i p hp
    · push Not at h
      exact ((h1 t (by linarith) y h).1 hy).congr (h3 h)
  · by_cases h : ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ ≤ (T i).radius / 3 ∧ T i p = y
    · obtain ⟨i, p, hp, rfl⟩ := h
      have hp' : (T i).radius / 3 ≤ ‖p.2‖ := not_lt.1 fun h => hy i ⟨p, h, rfl⟩
      rw [hσ'T t (by linarith) i p (by linarith [hr i]), endPolynomial_eq_pow _ _ _ hp',
        norm_orbitSpinor, norm_mul, norm_phase, one_mul, norm_pow] at h0
      exact absurd (h0.trans_le ((min_le_right _ _).trans (h2 i)))
        (pow_le_pow_left₀ (by linarith [hr i]) hp' _).not_gt
    · push Not at h
      rw [normalVector_congr (h3 h)]
      rw [(h3 h).self_of_nhds] at h0
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg w)).trans
        ((h1 t (by linarith) y h).2 (h0.trans_le (min_le_left _ _)) w hw)
  · obtain ⟨c₃, hc₃, h4⟩ := hσ₁r i r hr'
    refine ⟨c₃, hc₃, fun s _ p hp hp' => ?_⟩
    have hp1 := hp'.trans_lt hr'
    rw [hσ'σ s (T i p) fun j hj => ?_]
    · exact h4 s p hp hp'
    have h5 : (T j).radius / 3 ≤ (T j).radius := by linarith [hr j]
    rcases eq_or_ne i j with rfl | hij
    · linarith [((T i).apply_mem_image hp1 h5).1 hj, hr i]
    · exact disjoint_left.1 (hd hij) ⟨p, hp1, rfl⟩
        (image_mono (fun q hq => lt_of_lt_of_le hq h5) hj)

end SeibergWitten.VortexEnd
