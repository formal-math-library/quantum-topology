/-
Approximate solutions of the Seiberg-Witten equations along surfaces, with a given normal section.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.PatchFields
import Canon.Lemmas.SeibergWitten.VortexEnd.PieceFields
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfacePatches

/-!
# Approximate solutions along surfaces

We join the explicit field of the normal section of a surface with the fields near its multiple
cylinders and its ends with many sheets, with the vacuum where the perturbation does not move, and
with static solutions near the zeros of the perturbation.

## Main result

* `SeibergWitten.VortexEnd.exists_isSurfaceStart_of_isFitted`
-/

open Filter SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ}

/-- The change of the connection is zero where the length is one. -/
theorem strengthForm_eq_zero {μ : ℝ → Y → ℝ} {t : ℝ} {y : Y}
    (h : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), μ p.1 p.2 = 1) : strengthForm e v μ t y = 0 := by
  have h1 : pathDeriv e (fun s z => Real.log (μ s z)) t y = pathDeriv e (fun _ _ => (0 : ℝ)) t y :=
    VortexSurface.pathDeriv_congr (h.mono fun p hp => by simp only [hp, Real.log_one])
  simp [strengthForm, pathGradient, h1, VortexSurface.pathDeriv_const]

/-- Transverse zeros are regular. -/
theorem IsTransverseSection.mem_regularSet [IsManifold (𝓡 3) ∞ Y]
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y}
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    {σ : ℝ → Y → ℍ[ℝ]} (hσ : IsTransverseSection he u v σ) {p : ℝ × Y} (h0 : σ p.1 p.2 = 0) :
    p ∈ regularSet e σ := by
  obtain ⟨c, hc, h⟩ := hσ.exists_le
  refine mem_regularSet_of_normalVector (hv1 p.1 p.2) (hn1 p.2) fun w hw h1 => ?_
  have h2 := h p.1 p.2 (by rwa [h0, norm_zero]) w hw
  rw [h1, norm_zero] at h2
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h2 hc)

end SeibergWitten.VortexSurface

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **Approximate solutions along a surface** with a given normal section. -/
theorem exists_isSurfaceStart_of_isFitted [MeasurableSpace Y] [BorelSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {v : ℝ → Y → Fin 3 → ℝ}
    (hv : IsSteady e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {μ : ℝ → Y → ℝ} (hμ : IsSteady e μ)
    {m₀ : ℝ} (hm : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y) {ι : Type*} [Finite ι] {T : ι → LinearTube e}
    {b₀ : Y → Fin 3 → ℝ} (hb₀ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b₀)
    (hT : ∀ i t, (T i).IsAdapted he u (v t) b₀)
    (hμT : ∀ i t (p : ℝ × ℂ), ‖p.2‖ < (T i).radius → μ t (T i p) = 1)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {J : Type*} [Finite J] {N : StillSet he u J}
    (hNT : ∀ i, Disjoint N.domain ((T i).image (T i).radius)) {k m m' : ι → ℕ} {ν : ι → ℝ}
    (hν : ∀ i, 1 < m i ∨ 1 < m' i → ∀ t, (T i).rotation t = ν i ∧ (T i).shear t = 0)
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {S₁ : ℝ}
    (ha : ∀ i, (1 < m i → IsSheets (T i).period (-1 * ν i * (T i).period) S₁ (a i)) ∧
      (1 < m' i → IsSheets (T i).period (1 * ν i * (T i).period) S₁ (a' i)) ∧ (1 < k i →
        1 < m i ∧ 1 < m' i ∧ HasCoreSheets (k i) S₁ (a i) ∧ HasCoreSheets (k i) S₁ (a' i)))
    {l : ℝ} (hl : 0 ≤ l) {κ : ℝ} (hκ : 0 < κ) {f : ℂ → ℝ} (hf : IsProfile κ f)
    {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ {r M d : ℝ} {V : Set Y} {σ P B : ℝ → Y → ℍ[ℝ]}
      {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, 0 < r → r ≤ r₀ →
      closure V ⊆ interior N.carrier →
      let Ω := simpleRegion T k m m' (S - 2 + (l + 4)) (3 / 4 * r) (2 / 5) \ {p | p.2 ∈ V}
      IsTransverseSection he u v σ → IsNormalSection he u v Ω σ P B →
      (∀ j, IsSteady e (![σ, P, B] j)) → IsRetraction e σ d foot R →
      (∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2) →
      IsFitted he u T k m m' ν (S - 2) (l + 4) (3 / 4 * r) a a' σ P B →
      N.IsJoined (interior N.carrier) v μ σ P B →
      (∃ C ρ₀ : ℝ, ∀ j ρ, ρ₀ ≤ ρ → ∃ A φ : Y → ℍ[ℝ],
        N.IsZeroField j v μ κ ρ (ε / 2) C f σ P B A φ) →
      ∃ K : ℝ, ∀ τ C : ℝ, 0 < τ → ∃ C' ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ w : ℝ → Y → Fin 3 → ℝ,
        N.IsPerturbation v μ κ ρ (C / ρ) b₀ w → ∃ A φ : ℝ → Y → ℍ[ℝ],
          IsSurfaceStart N v μ T k m m' ν κ ρ S l r (C' / ρ) ε ε' K f σ P B a a' A φ ∧
          (∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, ρ ^ τ ≤ t → ∀ y, A (s * t) y = A (s * ρ ^ τ) y ∧
            φ (s * t) y = φ (s * ρ ^ τ) y) ∧
          let E := pathError he u w A φ
          (∀ t y, ‖A t y‖ ≤ C' * ρ ∧ ‖φ t y‖ ≤ C' * ρ ∧ ‖E t y‖ ≤ C') ∧
          ∀ s, windowMean e E s ≤ C' / ρ := by
  obtain ⟨S₂, hS₂⟩ := exists_patchFields hn hn1 hv hv1 hT hd hν ha hl hκ hf hε'
  refine ⟨max 0 S₂, fun S hS => ?_⟩
  obtain ⟨hS0, hS2⟩ := max_le_iff.1 hS
  obtain ⟨r₁, hr₁, hfields⟩ := hS₂ S hS2
  obtain ⟨r₂, hr₂⟩ := Finite.exists_ge fun i =>
    (⟨(T i).radius / 2, half_pos (T i).radius_pos⟩ : {x : ℝ // 0 < x})
  refine ⟨min r₁ r₂, lt_min hr₁ r₂.2, ?_⟩
  intro r M d V σ P B foot R hr hr' hV Ω hσt hσ hσP hfoot hμσ hF hN hZ
  obtain ⟨hrr₁, hrr₂⟩ := le_min_iff.1 hr'
  have hrT (i : ι) : 2 * r ≤ (T i).radius := by
    have h1 : (r₂ : ℝ) ≤ (T i).radius / 2 := hr₂ i
    linarith
  have hVN : V ⊆ N.domain :=
    subset_closure.trans (hV.trans (interior_subset.trans N.carrier_subset_domain))
  obtain ⟨K, hK⟩ := hfields hr hrr₁ hσ (fun i s p hp h => ⟨h, fun h' => disjoint_left.1 (hNT i)
    (hVN h') ⟨p, hp.trans_lt (by linarith [(T i).radius_pos]), rfl⟩⟩) hσP hF
  refine ⟨K, fun τ C hτ => ?_⟩
  obtain ⟨C₁, ρ₁, h1⟩ := hK τ hτ
  obtain ⟨C₀, c₁, ρ₀, hc₁, hbase⟩ := hσ.exists_constant_ends hn hn1 hκ hv hv1 hμ hm hμm hf hσP
    (fun t y h => hμσ (t, y) h) hb₀ hτ
  obtain ⟨C₂, ρ₂, hpieces⟩ := N.exists_pieceFields hn hn1 hκ hv hv1 hμ hm hμm hf hσ hN hZ
  -- the cut-off functions
  obtain ⟨χ, hχ, h01, hχ0, hχ1, hχt⟩ := exists_surfaceCutoff (N := N) (T := T) (k := k) (m := m)
    (m' := m') (fun i hi => ((ha i).2.2 hi).imp_right And.left) hS0
    (by linarith : S + 1 ≤ S + l + 1) hr hrT
  obtain ⟨ξ, hξ, hξ0, hξ1⟩ := exists_surfaceRegion_cutoff (N := N) (T := T) (k := k) (m := m)
    (m' := m') (by linarith : S < S - 2 + (l + 4)) (by linarith : 3 / 4 * r < r)
    (fun i => by linarith [hrT i]) hV
  set D₀ := simpleRegion T k m m' S r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
  set Ω₁ := simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
  have hD₀Ω₁ : D₀ ⊆ Ω₁ :=
    sdiff_subset_sdiff_left (simpleRegion_subset (by linarith) le_rfl le_rfl)
  set C₃ := |C| + |C₀| + |C₁| + |C₂| with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  obtain ⟨C', ρ₃, hjoint⟩ := exists_joinedField hn hn1 hv.toHasBoundedDerivs hv1 hσ hfoot
    (fun p => hσt.mem_regularSet hn1 hv1) hD₀Ω₁ hχ h01 hχ0 hχ1 hχt hξ hξ0 hξ1 hc₁ C₃
  obtain ⟨ρ₄, hslice⟩ := N.exists_isNearSlices_of_norm_sub_le hκ (half_lt_self hε) C'
  obtain ⟨ρ₅, hρ₅⟩ := eventually_atTop.1 ((eventually_ge_atTop (max 1 (max ρ₀ (max ρ₁
    (max ρ₂ (max ρ₃ ρ₄)))))).and ((tendsto_rpow_atTop hτ).eventually_ge_atTop (S + 1)))
  refine ⟨|C'| + C₃, ρ₅, fun ρ hρ w hw => ?_⟩
  obtain ⟨h2, hτS⟩ := hρ₅ ρ hρ
  simp only [max_le_iff] at h2
  obtain ⟨hρ1, hρ₀, hρ₁, hρ₂, hρ₃, hρ₄⟩ := h2
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hC₀ : |C| + C₀ ≤ C₃ := by
    linarith [le_abs_self C₀, abs_nonneg C₁, abs_nonneg C₂]
  have hC₁ : C₁ + |C| ≤ C₃ := by
    linarith [le_abs_self C₁, abs_nonneg C₀, abs_nonneg C₂]
  have hC₂ : C₂ + |C| ≤ C₃ := by
    linarith [le_abs_self C₂, abs_nonneg C₀, abs_nonneg C₁]
  obtain ⟨A₀, φ₀, hA₀, hφ₀, hA₀t, hb⟩ := hbase ρ hρ₀
  obtain ⟨A₁, φ₁, hleft, hright, hcore, hp₁, hs₁, hij₁⟩ := h1 ρ hρ₁
  obtain ⟨A₂, φ₂, hp₂, hs₂, hij₂, hvac, hnear⟩ := hpieces ρ hρ₂
  have hdiv {x : ℝ} (hx : x ≤ C₃) : x / ρ ≤ C₃ / ρ ∧ x * ρ ≤ C₃ * ρ := by
    constructor <;> gcongr
  have htube {j} {p : ℝ × Y} (hp : p ∈ patch T k m m' (S + l + 1) (S - 1) (2 * r) (2 / 3) j) :
      p.2 ∉ N.domain ∧ ∀ᶠ q : ℝ × Y in 𝓝 p, μ q.1 q.2 = 1 := by
    obtain ⟨i, hi⟩ := exists_mem_image_of_mem_patch hrT (by norm_num) hp
    refine ⟨fun h => disjoint_left.1 (hNT i) h hi, ?_⟩
    filter_upwards [continuousAt_snd.eventually (((T i).isOpen_image he le_rfl).mem_nhds hi)]
    rintro q ⟨b, hb, h⟩
    exact h ▸ hμT i _ b hb
  have G1 (t : ℝ) (y : Y) : (‖A₀ t y‖ ≤ C₃ * ρ ∧ ‖φ₀ t y‖ ≤ C₃ * ρ) ∧
      (‖A₀ t y - (vortexForm he u v f ρ P σ t y + strengthForm e v μ t y)‖ ≤ C₃ / ρ ∧
        ‖φ₀ t y - √(μ t y) • vortexSpinor κ f ρ σ B t y‖ ≤ C₃ / ρ) ∧ ((t, y) ∈ D₀ →
          ‖pathError he u w A₀ φ₀ t y‖ ≤ C₃ * (Real.exp (-(c₁ * ρ * ‖σ t y‖)) + ρ⁻¹)) := by
    have h2 := hdiv (by linarith [abs_nonneg C] : C₀ ≤ C₃)
    refine ⟨(hb t y).1.imp h2.2.trans' h2.2.trans', (hb t y).2.1.imp h2.1.trans' h2.1.trans',
      fun h => ?_⟩
    have h3 := (hb t y).2.2 fun s hs hst => ⟨mem_simpleRegion_of_abs_le (by linarith)
      (by linarith) (by linarith) (by norm_num) h.1 hs hst, fun h' => h.2 (hV (subset_closure h'))⟩
    refine ((norm_pathError_le_add _ w A₀ φ₀ t y).trans
      (add_le_add h3 (hw.norm_sub_le t y h.2))).trans ?_
    have h4 := Real.exp_pos (-(c₁ * ρ * ‖σ t y‖))
    calc _ ≤ C₀ * (Real.exp (-(c₁ * ρ * ‖σ t y‖)) + ρ⁻¹) +
          |C| * (Real.exp (-(c₁ * ρ * ‖σ t y‖)) + ρ⁻¹) := by
            rw [div_eq_mul_inv]
            gcongr
            exacts [le_abs_self C, le_add_of_nonneg_left h4.le]
      _ = (|C| + C₀) * (Real.exp (-(c₁ * ρ * ‖σ t y‖)) + ρ⁻¹) := by ring
      _ ≤ _ := by gcongr
  have G2 (j) : IsPatchField he u w C₃ ρ (ρ ^ τ)
      (surfacePatch N T k m m' (S + l + 1) (S - 1) (2 * r) j)
      (Sum.elim (fun i _ => A₂ i) A₁ j) (Sum.elim (fun i _ => φ₂ i) φ₁ j) := by
    rcases j with i | j
    · refine (hp₂ i _).of_le hρ0 (abs_nonneg C) (fun p hp => ?_) hC₂
      refine (hw.norm_sub_field_le p.1 p.2 (N.piece_subset_domain i hp.2)).trans ?_
      gcongr
      exact le_abs_self C
    · refine (hp₁ j).of_le hρ0 (abs_nonneg C) (fun p hp => ?_) hC₁
      have h2 := hw.norm_sub_le p.1 p.2
        fun h => (htube hp).1 (N.carrier_subset_domain (interior_subset h))
      rw [(htube hp).2.self_of_nhds, mul_one] at h2
      refine h2.trans ?_
      gcongr
      exact le_abs_self C
  have G3 (j) (p : ℝ × Y) (hp : p ∈ surfacePatch N T k m m' (S + l + 1) (S - 1) (2 * r) j ∩ Ω₁) :
      ‖Sum.elim (fun i _ => A₂ i) A₁ j p.1 p.2 -
        (vortexForm he u v f ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ C₃ / ρ ∧
      ‖Sum.elim (fun i _ => φ₂ i) φ₁ j p.1 p.2 -
        √(μ p.1 p.2) • vortexSpinor κ f ρ σ B p.1 p.2‖ ≤ C₃ / ρ := by
    rcases j with i | j
    · have h2 := (hdiv (by linarith [abs_nonneg C] : C₂ ≤ C₃)).1
      exact (hs₂ i p.2 hp.1.2 hp.2.2 p.1).imp h2.trans' h2.trans'
    · have h2 := (hdiv (by linarith [abs_nonneg C] : C₁ ≤ C₃)).1
      obtain ⟨-, h3⟩ := htube hp.1
      rw [strengthForm_eq_zero h3, add_zero, h3.self_of_nhds, Real.sqrt_one, one_smul]
      exact (hs₁ j p ⟨hp.1, hp.2.1⟩).imp h2.trans' h2.trans'
  have G4 (i j) (p : ℝ × Y) (hp : p ∈ surfacePatch N T k m m' (S + l + 1) (S - 1) (2 * r) i ∩
        surfacePatch N T k m m' (S + l + 1) (S - 1) (2 * r) j) :
      ‖Sum.elim (fun i _ => A₂ i) A₁ i p.1 p.2 - Sum.elim (fun i _ => A₂ i) A₁ j p.1 p.2‖ ≤
        C₃ / ρ ∧ ‖Sum.elim (fun i _ => φ₂ i) φ₁ i p.1 p.2 -
          Sum.elim (fun i _ => φ₂ i) φ₁ j p.1 p.2‖ ≤ C₃ / ρ := by
    rcases i with i | i <;> rcases j with j | j
    · have h2 := (hdiv (by linarith [abs_nonneg C] : C₂ ≤ C₃)).1
      exact (hij₂ i j p.2 ⟨hp.1.2, hp.2.2⟩).imp h2.trans' h2.trans'
    · exact ((htube hp.2).1 (N.piece_subset_domain i hp.1.2)).elim
    · exact ((htube hp.1).1 (N.piece_subset_domain j hp.2.2)).elim
    · have h2 := (hdiv (by linarith [abs_nonneg C] : C₁ ≤ C₃)).1
      exact (hij₁ i j p hp).imp h2.trans' h2.trans'
  obtain ⟨A, φ, hA, hφ, ht, hs, hD, hsize, hwin⟩ := hjoint (T := ρ ^ τ) (w := w)
    (A := Sum.elim (fun i _ => A₂ i) A₁) (φ := Sum.elim (fun i _ => φ₂ i) φ₁) (A₀ := A₀) (φ₀ := φ₀)
    (a := fun t y => vortexForm he u v f ρ P σ t y + strengthForm e v μ t y)
    (f := fun t y => √(μ t y) • vortexSpinor κ f ρ σ B t y) hρ₃ hτS hw.continuous hA₀ hφ₀ hA₀t
    G1 G2 G3 G4
  have hdiv' {x : ℝ} (hx : x ≤ |C'| + C₃) : x / ρ ≤ (|C'| + C₃) / ρ ∧ x * ρ ≤ (|C'| + C₃) * ρ := by
    constructor <;> gcongr
  have hC' : C' ≤ |C'| + C₃ := by linarith [le_abs_self C']
  have hsum {x : ℝ} (hx : x ≤ C₃) : x / ρ + C' / ρ ≤ (|C'| + C₃) / ρ := by
    rw [← add_div]
    exact (hdiv' (by linarith [le_abs_self C'])).1
  have hC₁' : C₁ ≤ C₃ := by linarith [abs_nonneg C]
  refine ⟨A, φ, ⟨⟨hA, hφ, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩,
    fun p hp hp' => (hs p ⟨hp, hp'⟩).imp (hdiv' hC').1.trans' (hdiv' hC').1.trans',
      fun t y hy => ?_, fun j => ?_⟩, fun s hs => ht s hs.symm, fun t y => ?_,
        fun s => (hwin s).trans (hdiv' hC').1⟩
  · obtain ⟨g, hg, hg', h2⟩ := hleft i hi
    exact ⟨g, hg, hg', h2.congr (hsum hC₁') le_rfl fun s p hp => ⟨hp,
      hD (.inr (.inr (.inl ⟨i, hi⟩))) (s, T i p) ⟨by linarith [hp.1], p, hp.2, rfl⟩⟩⟩
  · obtain ⟨g, hg, hg', h2⟩ := hright i hi
    exact ⟨g, hg, hg', h2.congr (hsum hC₁') le_rfl fun s p hp => ⟨hp,
      hD (.inr (.inr (.inr ⟨i, hi⟩))) (s, T i p) ⟨by linarith [hp.1], p, hp.2, rfl⟩⟩⟩
  · exact (hcore i hi).congr (hsum hC₁') le_rfl fun s p hp => ⟨hp,
      hD (.inr (.inl ⟨i, hi⟩)) (s, T i p) ⟨by linarith [hp.1], p, hp.2, rfl⟩⟩
  · obtain ⟨h2, h3⟩ := hD (.inl none) (t, y) ⟨trivial, hy⟩
    obtain ⟨h4, h5⟩ := hvac y hy
    rw [harmonicForm_const, ← h4]
    refine ⟨h2.trans (hdiv' hC').1, (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add h3 h5).trans ?_)⟩
    rw [add_comm]
    exact hsum (by linarith [abs_nonneg C])
  · obtain ⟨g, hg⟩ := hnear j
    exact ⟨g, hslice ρ hρ₄ j (fun t y hy => hD (.inl (some j)) (t, y) ⟨trivial, hy⟩) hg⟩
  · exact ⟨(hsize t y).1.trans (hdiv' hC').2, (hsize t y).2.1.trans (hdiv' hC').2,
      (hsize t y).2.2.trans hC'⟩

end SeibergWitten.VortexEnd
