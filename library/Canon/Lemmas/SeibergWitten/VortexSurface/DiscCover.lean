/-
Finite covers of a holomorphic curve by coordinates on normal discs.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveEquation
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeNorm
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalField

/-!
# Covers of a curve by charts

A compact piece of a holomorphic curve has finitely many coordinates on normal discs, with a
partition of unity. So fields near the curve that are near the values of a function of the centre,
on the normal discs of every chart, are so near the whole piece, with a constant that does not
depend on the charts.

## Main definition

* `SeibergWitten.VortexSurface.IsDiscCover`: finitely many charts with functions that sum up to one
  at most.

## Main results

* `SeibergWitten.VortexSurface.exists_isDiscCover`: compact pieces have such covers.
* `SeibergWitten.VortexSurface.exists_setIntegral_le_of_isDiscCover`: integrals near the curve.
* `SeibergWitten.VortexSurface.exists_pathMean_sub_le_of_isDiscCover`: fields from functions in
  charts.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

section General

/-- The square of the length is convex. -/
private theorem norm_sum_smul_sq_le {ι W : Type*} [Fintype ι] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (hb1 : ∑ i, b i ≤ 1) (x : ι → W) :
    ‖∑ i, b i • x i‖ ^ 2 ≤ ∑ i, b i * ‖x i‖ ^ 2 := by
  have h1 : ‖∑ i, b i • x i‖ ≤ ∑ i, b i * ‖x i‖ :=
    norm_sum_le_of_le _ fun i _ => by rw [norm_smul, Real.norm_of_nonneg (hb i)]
  have h2 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (r := fun i => b i * ‖x i‖)
    (fun i _ => hb i) (g := fun i => b i * ‖x i‖ ^ 2)
    (fun i _ => mul_nonneg (hb i) (sq_nonneg _)) fun i _ => le_of_eq (by ring)
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans ?_)
  exact mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => mul_nonneg (hb i) (sq_nonneg _)) hb1

variable {M ι : Type*} [MeasurableSpace M] {μ : Measure M} [Fintype ι] {F : ι → M → ℝ}

/-- Integrals of functions that are bounded by a sum with small weights. -/
private theorem setIntegral_le_of_le_sum {X : Set M} {f G : M → ℝ} {b : ι → M → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hX : MeasurableSet X) (hf : IntegrableOn f X μ)
    (hF : ∀ i, IntegrableOn (fun p => b i p * F i p) X μ)
    (hbG : ∀ i, IntegrableOn (fun p => b i p * G p) X μ) (hG : Integrable G μ) (hG0 : ∀ p, 0 ≤ G p)
    (hb : ∀ p, ∑ i, b i p ≤ 1) (hfF : ∀ p ∈ X, f p ≤ ∑ i, b i p * F i p)
    (h : ∀ i, ∫ p in X, b i p * F i p ∂μ ≤ C * ∫ p in X, b i p * G p ∂μ) :
    ∫ p in X, f p ∂μ ≤ C * ∫ p, G p ∂μ := by
  refine (setIntegral_mono_on hf (integrable_finsetSum _ fun i _ => hF i) hX hfF).trans ?_
  rw [integral_finsetSum _ fun i _ => hF i]
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ => hbG i]
  refine mul_le_mul_of_nonneg_left ((setIntegral_mono_on (integrable_finsetSum _ fun i _ => hbG i)
    hG.integrableOn hX fun p _ => ?_).trans (setIntegral_le_integral hG (ae_of_all _ hG0))) hC
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (hG0 p) (hb p)

/-- The integral of a sum. -/
private theorem integral_add_sum_add {f g h : M → ℝ} (hf : Integrable f μ)
    (hF : ∀ i, Integrable (F i) μ) (hg : Integrable g μ) (hh : Integrable h μ) (x : ℝ) :
    ∫ p, (f p + ∑ i, F i p + x * g p + h p) ∂μ =
      ∫ p, f p ∂μ + ∑ i, ∫ p, F i p ∂μ + x * ∫ p, g p ∂μ + ∫ p, h p ∂μ := by
  have h1 := integrable_finsetSum Finset.univ fun i _ => hF i
  have h2 : Integrable (fun p => f p + ∑ i, F i p) μ := hf.add h1
  have h3 : Integrable (fun p => f p + ∑ i, F i p + x * g p) μ := h2.add (hg.const_mul x)
  rw [integral_add h3 hh, integral_add h2 (hg.const_mul x), integral_add hf h1,
    integral_finsetSum _ fun i _ => hF i, integral_const_mul]

/-- The sum of the bounds. -/
private theorem mul_le_sqrt_mul {C D ρ a c x N : ℝ} {b : ι → ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (hb : ∀ i, 0 ≤ b i) (hc : 0 ≤ c) (hx : 0 ≤ x) (h : ρ ^ 2 * N ^ 2 ≤
      C * (a ^ 2 + ∑ i, b i ^ 2 + ρ ^ 2 * c ^ 2 + x ^ 2) + D * x ^ 2) :
    ρ * N ≤ √(C + D) * (a + ∑ i, b i + ρ * c + x) := by
  have h1 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) fun i _ => hb i
  have h2 : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ => hb i
  generalize ∑ i, b i ^ 2 = y at *
  generalize ∑ i, b i = z at *
  have h3 := mul_nonneg hρ hc
  have h4 : a ^ 2 + y + ρ ^ 2 * c ^ 2 + x ^ 2 ≤ (a + z + ρ * c + x) ^ 2 := by
    nlinarith [mul_nonneg ha h2, mul_nonneg ha h3, mul_nonneg ha hx, mul_nonneg h2 h3,
      mul_nonneg h2 hx, mul_nonneg h3 hx]
  have h5 : x ^ 2 ≤ (a + z + ρ * c + x) ^ 2 := pow_le_pow_left₀ hx (by linarith) 2
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), add_mul]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left h4 hC) (mul_le_mul_of_nonneg_left h5 hD))

end General

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d r s K : ℝ}
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- The points of the curve in coordinates on the normal discs. -/
theorem IsDiscChart.chart_eq {c : ℍ[ℝ]} {A : ℝ → Y → ℂ} {V : Set (ℝ × Y)} {S : Set ℂ}
    {Φ : ℂ × ℂ → ℝ × Y} (h : IsDiscChart he u v σ foot R r K c A V S Φ)
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hσ : IsNormalSection he u v Ω σ P B) (hd : IsRetraction e σ d foot R) (hrd : r ≤ d)
    (hr : 0 < r) {p : ℝ × Y} (hp : p ∈ V) (h0 : σ p.1 p.2 = 0) :
    A p.1 p.2 ∈ S ∧ Φ (A p.1 p.2, 0) = p := by
  have hf := hd.eq_self p h0
  obtain ⟨x, hx, rfl⟩ := h.bijOn.surjOn (show p ∈ {p : ℝ × Y | ‖σ p.1 p.2‖ < r ∧ foot p ∈ V} from
    ⟨by rwa [h0, norm_zero], by rwa [hf]⟩)
  have h1 := h.base_eq x hx
  rw [hf] at h1
  rw [h1]
  exact ⟨hx.1, (h.foot_eq hn1 hv1 hσ hd hrd hx).symm.trans hf⟩

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The part of a curve below a field near it. -/
theorem IsTestField.isCompact_foot (hd : IsRetraction e σ d foot R)
    (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)
    (hsd : s ≤ d) {V : ℝ → Y → SpinorPair} (hV : IsTestField (Ω ∩ {p | ‖σ p.1 p.2‖ < s}) V) :
    IsCompact (foot '' tsupport fun p : ℝ × Y => V p.1 p.2) ∧
      ∀ p ∈ foot '' tsupport fun p : ℝ × Y => V p.1 p.2, p ∈ Ω ∧ σ p.1 p.2 = 0 := by
  refine ⟨hV.2.1.isCompact.image_of_continuousOn (hd.contMDiffOn.continuousOn.mono fun p hp =>
    (hV.2.2 hp).2.trans_le hsd), ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have h1 : ‖σ q.1 q.2‖ < d := (hV.2.2 hq).2.trans_le hsd
  have h2 := hd.eq_zero q h1
  exact ⟨hΩ q _ h1 (by rw [h2, norm_zero]; exact hd.pos) (hd.eq_self _ h2).symm (hV.2.2 hq).1, h2⟩

/-- Vectors that a field on a normal disc bounds vanish where the field does. -/
theorem IsDiscChart.eq_zero_of_notMem {c : ℍ[ℝ]} {A : ℝ → Y → ℂ} {O : Set (ℝ × Y)} {S : Set ℂ}
    {Φ : ℂ × ℂ → ℝ × Y} (h : IsDiscChart he u v σ foot R r K c A O S Φ)
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hσ : IsNormalSection he u v Ω σ P B) (hd : IsRetraction e σ d foot R) (hrd : r ≤ d)
    (hsr : s ≤ r) {V : ℝ → Y → SpinorPair} {b : ℂ} (hb : b ∈ S)
    (hV : Φ (b, 0) ∉ foot '' tsupport fun p : ℝ × Y => V p.1 p.2) {w : ℍ[ℝ]} {C : ℝ}
    (hw : ‖w‖ ^ 2 ≤ C * ∫ z in Metric.ball 0 s, ‖V (Φ (b, z)).1 (Φ (b, z)).2‖ ^ 2) : w = 0 := by
  rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero] at hw
  · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hw (sq_nonneg _)))
  · intro z hz
    have h1 : V (Φ (b, z)).1 (Φ (b, z)).2 = 0 := by
      by_contra h1
      refine hV ⟨_, subset_tsupport _ h1, ?_⟩
      exact h.foot_eq hn1 hv1 hσ hd hrd ⟨hb, Metric.ball_subset_ball hsr hz⟩
    rw [h1, norm_zero, zero_pow two_ne_zero]

/-- Finitely many charts on the normal discs of a holomorphic curve, with functions `β i` that sum
up to one at most. -/
structure IsDiscCover (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (σ : ℝ → Y → ℍ[ℝ])
    (foot : ℝ × Y → ℝ × Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (r K : ℝ) {ι : Type*} [Fintype ι]
    (c : ι → ℍ[ℝ]) (A : ι → ℝ → Y → ℂ) (O : ι → Set (ℝ × Y)) (S : ι → Set ℂ)
    (Φ : ι → ℂ × ℂ → ℝ × Y) (β : ι → ℝ × Y → ℝ) : Prop where
  isDiscChart (i : ι) : IsDiscChart he u v σ foot R r K (c i) (A i) (O i) (S i) (Φ i)
  contMDiff (i : ι) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (β i)
  hasCompactSupport (i : ι) : HasCompactSupport (β i)
  tsupport_subset (i : ι) : tsupport (β i) ⊆ O i ∩ {p | A i p.1 p.2 ∈ S i}
  subset_regularSet (i : ι) : O i ⊆ regularSet e σ
  nonneg (i : ι) (p : ℝ × Y) : 0 ≤ β i p
  sum_le_one (p : ℝ × Y) : ∑ i, β i p ≤ 1

/-- Partitions of unity near compact sets. -/
private theorem exists_partition [T2Space Y] [CompactSpace Y] {Z : Set (ℝ × Y)} (hZ : IsCompact Z)
    {O : Z → Set (ℝ × Y)} (hO : ∀ q : Z, O q ∈ 𝓝 (q : ℝ × Y)) :
    ∃ (t : Finset Z) (β : t → ℝ × Y → ℝ), (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (β i)) ∧
      (∀ i, tsupport (β i) ⊆ O i) ∧ (∀ i p, 0 ≤ β i p) ∧ (∀ p, ∑ i, β i p ≤ 1) ∧
        ∀ p ∈ Z, ∑ i, β i p = 1 := by
  obtain ⟨t, ht⟩ := hZ.elim_finite_subcover (fun q : Z => interior (O q)) (fun q => isOpen_interior)
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, mem_interior_iff_mem_nhds.2 (hO ⟨p, hp⟩)⟩
  obtain ⟨β, hβ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℝ).prod (𝓡 3)) hZ.isClosed
    (fun q : t => interior (O q)) (fun q => isOpen_interior)
    (ht.trans_eq (biUnion_eq_iUnion (t : Set Z) fun q _ => interior (O q)))
  refine ⟨t, fun i => β i, fun i => (β i).contMDiff, fun i => (hβ i).trans interior_subset,
    fun i p => β.nonneg i p, fun p => ?_, fun p hp => ?_⟩
  · rw [← finsum_eq_sum_of_fintype]
    exact β.sum_le_one p
  · rw [← finsum_eq_sum_of_fintype]
    exact β.sum_eq_one hp

/-- Covers from several covers. -/
theorem IsDiscCover.sigma {α : Type*} [Fintype α] {ι : α → Type*} [∀ a, Fintype (ι a)]
    {c : ∀ a, ι a → ℍ[ℝ]} {A : ∀ a, ι a → ℝ → Y → ℂ} {O : ∀ a, ι a → Set (ℝ × Y)}
    {S : ∀ a, ι a → Set ℂ} {Φ : ∀ a, ι a → ℂ × ℂ → ℝ × Y} {β : ∀ a, ι a → ℝ × Y → ℝ}
    (h : ∀ a, IsDiscCover he u v σ foot R r K (c a) (A a) (O a) (S a) (Φ a) (β a))
    {θ : α → ℝ × Y → ℝ} (hθ : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (θ a))
    (h0 : ∀ a p, 0 ≤ θ a p) (h1 : ∀ p, ∑ a, θ a p ≤ 1) :
    IsDiscCover he u v σ foot R r K (fun i : Σ a, ι a => c i.1 i.2) (fun i => A i.1 i.2)
      (fun i => O i.1 i.2) (fun i => S i.1 i.2) (fun i => Φ i.1 i.2)
      fun i p => θ i.1 p * β i.1 i.2 p where
  isDiscChart i := (h i.1).isDiscChart i.2
  contMDiff i := (hθ i.1).mul ((h i.1).contMDiff i.2)
  hasCompactSupport i := ((h i.1).hasCompactSupport i.2).mul_left
  tsupport_subset i := (closure_mono (Function.support_mul_subset_right _ _)).trans
    ((h i.1).tsupport_subset i.2)
  subset_regularSet i := (h i.1).subset_regularSet i.2
  nonneg i p := mul_nonneg (h0 _ _) ((h i.1).nonneg _ _)
  sum_le_one p := by
    rw [Fintype.sum_sigma]
    exact (Finset.sum_le_sum fun a _ => (Finset.mul_sum _ _ _).symm.trans_le
      (mul_le_of_le_one_right (h0 a p) ((h a).sum_le_one p))).trans (h1 p)

variable [T2Space Y] [CompactSpace Y]

section Cover

variable (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hσ : IsNormalSection he u v Ω σ P B) (hd : IsRetraction e σ d foot R) (hrd : r ≤ d)

include hn1 hv1 hσ hd hrd in
/-- **Compact pieces of the curve** are covered by finitely many charts. -/
theorem exists_isDiscCover (hr : 0 < r) {Z : Set (ℝ × Y)} (hZ : IsCompact Z)
    (hZΩ : ∀ p ∈ Z, p ∈ Ω ∧ σ p.1 p.2 = 0) (c : ℝ × Y → ℍ[ℝ])
    (hchart : ∀ q ∈ Z, ∀ N ∈ 𝓝 q, ∃ (A : ℝ → Y → ℂ) (V : Set (ℝ × Y)) (S : Set ℂ)
      (Φ : ℂ × ℂ → ℝ × Y), q ∈ V ∧ V ⊆ N ∧ IsDiscChart he u v σ foot R r K (c q) A V S Φ) :
    ∃ (t : Finset Z) (A : t → ℝ → Y → ℂ) (O : t → Set (ℝ × Y)) (S : t → Set ℂ)
      (Φ : t → ℂ × ℂ → ℝ × Y) (β : t → ℝ × Y → ℝ),
      IsDiscCover he u v σ foot R r K (fun i : t => c i) A O S Φ β ∧ ∀ p ∈ Z, ∑ i, β i p = 1 := by
  have hN (q : Z) : ∃ N ∈ 𝓝 (q : ℝ × Y), IsCompact N ∧ N ⊆ regularSet e σ := by
    have : LocallyCompactSpace (ℝ × Y) := inferInstance
    obtain ⟨N, h5, h6, h7⟩ := local_compact_nhds ((isOpen_regularSet (he := he)
      hσ.contMDiff).mem_nhds (hσ.mem_regularSet hn1 hv1 (hZΩ q q.2).1 (hZΩ q q.2).2))
    exact ⟨N, h5, h7, h6⟩
  choose N hNq hNc hNr using hN
  choose A O S Φ hqO hON hΦ using fun q : Z => hchart q q.2 (N q) (hNq q)
  obtain ⟨t, β, hβ, hβO, hβ0, hβ1, hβZ⟩ := exists_partition hZ
    (O := fun q => O q ∩ {p | A q p.1 p.2 ∈ S q}) fun q =>
      ((hΦ q).isOpen.inter ((hΦ q).isOpen_base.preimage (hΦ q).contMDiff.continuous)).mem_nhds
        ⟨hqO q, ((hΦ q).chart_eq hn1 hv1 hσ hd hrd hr (hqO q) (hZΩ q q.2).2).1⟩
  exact ⟨t, fun i => A i, fun i => O i, fun i => S i, fun i => Φ i, β, ⟨fun i => hΦ i, hβ,
    fun i => (hNc i).of_isClosed_subset isClosed_closure ((hβO i).trans
      (inter_subset_left.trans (hON i))), hβO, fun i => (hON i).trans (hNr i), hβ0, hβ1⟩, hβZ⟩

variable {ι : Type*} [Fintype ι] {c : ι → ℍ[ℝ]} {A : ι → ℝ → Y → ℂ} {O : ι → Set (ℝ × Y)}
  {S : ι → Set ℂ} {Φ : ι → ℂ × ℂ → ℝ × Y} {β : ι → ℝ × Y → ℝ}
  (h : IsDiscCover he u v σ foot R r K c A O S Φ β)

include h in
omit [T2Space Y] [CompactSpace Y] in
/-- Functions on the curve that are given in charts. -/
theorem IsDiscCover.isTestField_sum {W : ι → ℂ → ℍ[ℝ]} (hW : ∀ i, ContDiffOn ℝ ∞ (W i) (S i)) :
    IsTestField univ fun t y => ∑ i, β i (t, y) • W i (A i t y) := by
  refine IsTestField.sum fun i => ⟨contMDiff_of_tsupport fun p hp => ?_, ?_, subset_univ _⟩
  · have h5 := h.tsupport_subset i (closure_mono (Function.support_smul_subset_left _ _) hp)
    exact (h.contMDiff i p).smul (((hW i).contDiffAt ((h.isDiscChart i).isOpen_base.mem_nhds
      h5.2)).contMDiffAt.comp p ((h.isDiscChart i).contMDiff p))
  · exact (h.hasCompactSupport i).smul_right

end Cover

variable [MeasurableSpace Y] [BorelSpace Y]
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C *
    (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
include hn hn1 hv hvl hv1 hσ hd hc

/-- **Integrals near the curve** of functions that are bounded on the normal discs of every chart.
-/
theorem exists_setIntegral_le_of_isDiscCover (hrd : r ≤ d) (hsr : s < r) : ∃ C, 0 ≤ C ∧
    ∀ {ι : Type*} [Fintype ι] {c : ι → ℍ[ℝ]} {A : ι → ℝ → Y → ℂ} {O : ι → Set (ℝ × Y)}
    {S : ι → Set ℂ} {Φ : ι → ℂ × ℂ → ℝ × Y} {β : ι → ℝ × Y → ℝ},
    IsDiscCover he u v σ foot R r K c A O S Φ β → ∀ {f G : ℝ × Y → ℝ} {F : ι → ℝ × Y → ℝ},
    IntegrableOn f {p : ℝ × Y | ‖σ p.1 p.2‖ < s} (volume.prod (frameVolume e)) → Continuous G →
    Integrable G (volume.prod (frameVolume e)) → (∀ p, 0 ≤ G p) → (∀ i p, 0 ≤ F i p) →
    (∀ i, ContinuousOn (F i) {p | ‖σ p.1 p.2‖ < r ∧ foot p ∈ O i}) →
    (∀ p : ℝ × Y, ‖σ p.1 p.2‖ < s → f p ≤ ∑ i, β i (foot p) * F i p) →
    (∀ i, ∀ b ∈ S i, ∫ z in Metric.ball 0 s, F i (Φ i (b, z)) ≤
      ∫ z in Metric.ball 0 s, G (Φ i (b, z))) →
      ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < s}, f p ∂(volume.prod (frameVolume e)) ≤
        C * ∫ p, G p ∂(volume.prod (frameVolume e)) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have := isLocallyFiniteMeasure_frameVolume he
  have hσc := hσ.contMDiff.continuous
  obtain ⟨C₀, hC₀, h0⟩ := exists_norm_le_discMap hc
  obtain ⟨C, hC, h2⟩ := exists_integral_chart_le (K := K) hn hn1 hv hvl hv1 hσ hd hrd
  refine ⟨C, hC, fun {ι _ c A O S Φ β} h {f G F} hf hG hGi hG0 hF0 hF hfF hFG => ?_⟩
  have hX : MeasurableSet {p : ℝ × Y | ‖σ p.1 p.2‖ < s} :=
    measurableSet_lt hσc.norm.measurable measurable_const
  have hβV (i : ι) : tsupport (β i) ⊆ O i := (h.tsupport_subset i).trans inter_subset_left
  have hint (i : ι) {F : ℝ × Y → ℝ} (hF : ContinuousOn F {p | ‖σ p.1 p.2‖ < r ∧ foot p ∈ O i}) :
      IntegrableOn (fun p => β i (foot p) * F p) {p : ℝ × Y | ‖σ p.1 p.2‖ < s}
        (volume.prod (frameVolume e)) := by
    have h5 := isCompact_disc hσ.contMDiff hσ.imQ_mul hn hn1 hv hv1 hd hC₀ h0
      (h.hasCompactSupport i) ((hβV i).trans (h.subset_regularSet i)) (hsr.trans_le hrd)
    refine IntegrableOn.of_forall_sdiff_eq_zero (ContinuousOn.integrableOn_compact h5
      (((h.contMDiff i).continuous.comp_continuousOn (hd.contMDiffOn.continuousOn.mono fun p hp =>
        hp.1.trans_lt (hsr.trans_le hrd))).mul (hF.mono fun p hp =>
          ⟨hp.1.trans_lt hsr, hβV i hp.2⟩))) hX fun p hp => ?_
    have h6 : β i (foot p) = 0 := by
      by_contra h6
      exact hp.2 ⟨le_of_lt hp.1, subset_tsupport _ h6⟩
    rw [h6, zero_mul]
  exact setIntegral_le_of_le_sum hC hX hf (fun i => hint i (hF i)) (fun i => hint i hG.continuousOn)
    hGi hG0 (fun p => h.sum_le_one _) hfF fun i => h2 (h.isDiscChart i) hsr hsr
      (h.contMDiff i).continuous (h.hasCompactSupport i) (hβV i) (h.nonneg i) (hF0 i) hG0 (hF i)
        hG.continuousOn (hFG i)

omit hσ in
/-- The norm of a function that is constant on normal discs, in terms of smaller discs. -/
theorem exists_integral_spread_sq_le (hσ : IsNormalSection he u v Ω σ P B) (hs : 0 < s)
    (hsd : s ≤ d / 3) : ∃ C, 0 ≤ C ∧ ∀ w : ℝ → Y → ℍ[ℝ],
    IsTestField univ w → IsTestField Ω (spread σ d foot w) →
      ∫ p, ‖spread σ d foot w p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)) ≤
        C * ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < s}, ‖spread σ d foot w p.1 p.2‖ ^ 2
          ∂(volume.prod (frameVolume e)) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨C, ρ₀, h1⟩ := exists_integral_spread_le hn hn1 hv hvl hv1 hσ hd hc one_pos
  refine ⟨|C| * max ρ₀ (2 / s) ^ 2, by positivity, fun w hw hw' => ?_⟩
  obtain ⟨h2, h3⟩ := hw.isCompactPath_spread_norm_sq hσ hd hw'
  have h4 : Integrable (fun p : ℝ × Y => spread σ d foot (fun t y => ‖w t y‖ ^ 2) p.1 p.2)
      (volume.prod (frameVolume e)) := memLp_one_iff_integrable.1 (h2.memLp he 1)
  have h5 (p : ℝ × Y) : 0 ≤ spread σ d foot (fun t y => ‖w t y‖ ^ 2) p.1 p.2 :=
    mul_nonneg tubeCutoff_mem_Icc.1 (sq_nonneg _)
  have h6 : {p : ℝ × Y | max ρ₀ (2 / s) * ‖σ p.1 p.2‖ ≤ 1} ⊆ {p | ‖σ p.1 p.2‖ < s} := fun p hp => by
    have h7 := (mul_le_mul_of_nonneg_right (le_max_right ρ₀ (2 / s))
      (norm_nonneg (σ p.1 p.2))).trans hp
    rw [div_mul_eq_mul_div, div_le_one hs] at h7
    exact (by linarith : ‖σ p.1 p.2‖ < s)
  refine (integral_mono (hw'.integrable_norm_sq he) h4 fun p => ?_).trans ((h1 _ (le_max_left _ _) _
    (hw.1.continuous.norm.pow 2) (hw.2.1.mono fun p hp h0 => hp
      (by simp [show w p.1 p.2 = 0 from h0])) (fun t y => sq_nonneg _) h3).2.trans
        (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _))
          ((setIntegral_mono_set h4.integrableOn (ae_of_all _ h5) h6.eventuallyLE).trans_eq
            (setIntegral_congr_fun (measurableSet_lt hσ.contMDiff.continuous.norm.measurable
              measurable_const) fun p hp => ?_)) (integral_nonneg h5) (by positivity)))
  · simp only [spread, norm_smul, mul_pow, smul_eq_mul]
    have h7 := tubeCutoff_mem_Icc (σ := σ) (a := d) (t := p.1) (y := p.2)
    rw [Real.norm_of_nonneg h7.1]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one h7.1 h7.2 two_ne_zero) (sq_nonneg _)
  · simp only [spread, tubeCutoff_eq_one hd.pos ((le_of_lt hp).trans hsd), one_smul]

/-- **Fields from functions in charts.** A field near the curve that is near linear functions of
`W i` on the normal discs of the charts is near one function that is constant on normal discs. -/
theorem exists_pathMean_sub_le_of_isDiscCover
    (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)
    (hrd : r ≤ d) (hs : 0 < s) (hsr : s < r) (hsd : s ≤ d / 3) {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 ≤ C₁) : ∃ C, 0 ≤ C ∧
    ∀ {ι : Type*} [Fintype ι] {c : ι → ℍ[ℝ]} {A : ι → ℝ → Y → ℂ} {O : ι → Set (ℝ × Y)}
    {S : ι → Set ℂ} {Φ : ι → ℂ × ℂ → ℝ × Y} {β : ι → ℝ × Y → ℝ},
    IsDiscCover he u v σ foot R r K c A O S Φ β → ∀ {ρ : ℝ} {V L : ℝ → Y → SpinorPair}
    {T : ℝ → Y → ℍ[ℝ] →L[ℝ] SpinorPair} {W : ι → ℂ → ℍ[ℝ]}, 0 ≤ ρ →
    IsTestField (Ω ∩ {p | ‖σ p.1 p.2‖ < s}) V → IsCompactPath L →
    (∀ p ∈ foot '' tsupport fun p : ℝ × Y => V p.1 p.2, ∑ i, β i p = 1) →
    Continuous (fun p : ℝ × Y => T p.1 p.2) →
    (∀ t y w, s ≤ ‖σ t y‖ → (ρ * ‖T t y w‖) ^ 2 ≤ C₀ * ‖w‖ ^ 2) →
    (∀ i, ContDiffOn ℝ ∞ (W i) (S i)) → (∀ i, ∀ b ∈ S i,
      ‖W i b‖ ^ 2 ≤ C₁ * ∫ z in Metric.ball 0 s, ‖V (Φ i (b, z)).1 (Φ i (b, z)).2‖ ^ 2 ∧
      ∫ z in Metric.ball 0 s, ρ ^ 2 * ‖V (Φ i (b, z)).1 (Φ i (b, z)).2 -
          T (Φ i (b, z)).1 (Φ i (b, z)).2 (W i b)‖ ^ 2 ≤
        ∫ z in Metric.ball 0 s, C₁ * (‖L (Φ i (b, z)).1 (Φ i (b, z)).2‖ ^ 2 +
          ∑ k, ‖‖σ (Φ i (b, z)).1 (Φ i (b, z)).2‖ •
            pathDeriv e V (Φ i (b, z)).1 (Φ i (b, z)).2 (unit k)‖ ^ 2 +
          ρ ^ 2 * ‖‖σ (Φ i (b, z)).1 (Φ i (b, z)).2‖ • V (Φ i (b, z)).1 (Φ i (b, z)).2‖ ^ 2 +
          ‖V (Φ i (b, z)).1 (Φ i (b, z)).2‖ ^ 2)) →
      let w := fun t y => ∑ i, β i (t, y) • W i (A i t y)
      IsTestField Ω (spread σ d foot w) ∧ pathMean e (spread σ d foot w) ≤ C * pathMean e V ∧
        ρ * pathMean e (fun t y => V t y - T t y (spread σ d foot w t y)) ≤
          C * (pathMean e L +
            (∑ k, pathMean e fun t y => ‖σ t y‖ • pathDeriv e V t y (unit k)) +
            ρ * pathMean e (fun t y => ‖σ t y‖ • V t y) + pathMean e V) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have := isLocallyFiniteMeasure_frameVolume he
  have hr := hs.trans hsr
  have hd0 := hd.pos
  have hσc := hσ.contMDiff.continuous
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_le_discMap hc
  obtain ⟨C₃, hC₃, key⟩ :=
    exists_setIntegral_le_of_isDiscCover (K := K) hn hn1 hv hvl hv1 hσ hd hc hrd hsr
  obtain ⟨C₄, hC₄, h4⟩ := exists_integral_spread_sq_le hn hn1 hv hvl hv1 hd hc hσ hs hsd
  set m₀ := volume.real (Metric.ball (0 : ℂ) s)
  have hm₀ : 0 ≤ m₀ := measureReal_nonneg
  set M := C₄ * (C₃ * (C₁ * m₀))
  have hM : 0 ≤ M := by positivity
  refine ⟨√M + √(C₃ * C₁ + C₀ * M), by positivity,
    fun {ι _ c A O S Φ β} h {ρ V L T W} hρ hV hL hβZ hT hTs hW hWb => ?_⟩
  set w : ℝ → Y → ℍ[ℝ] := fun t y => ∑ i, β i (t, y) • W i (A i t y)
  have hΦ := h.isDiscChart
  have hβV (i : ι) : tsupport (β i) ⊆ O i := (h.tsupport_subset i).trans inter_subset_left
  -- the part of the curve
  set Z : Set (ℝ × Y) := foot '' tsupport fun p : ℝ × Y => V p.1 p.2
  obtain ⟨hZ, hZ0⟩ : IsCompact Z ∧ ∀ p ∈ Z, p ∈ Ω ∧ σ p.1 p.2 = 0 :=
    hV.isCompact_foot hd hΩ (hsr.le.trans hrd)
  have hZΩ (p : ℝ × Y) (hp : ‖σ p.1 p.2‖ < d) (hpZ : foot p ∈ Z) : p ∈ Ω := by
    have h5 := hZ0 _ hpZ
    exact hΩ (foot p) p (by rw [h5.2, norm_zero]; exact hd0) hp (hd.eq_self _ h5.2) h5.1
  have hZr : Z ⊆ regularSet e σ := fun p hp => hσ.mem_regularSet hn1 hv1 (hZ0 p hp).1 (hZ0 p hp).2
  have heq (i : ι) {p : ℝ × Y} (hp : p ∈ O i) (h0 : σ p.1 p.2 = 0) :
      A i p.1 p.2 ∈ S i ∧ Φ i (A i p.1 p.2, 0) = p := (hΦ i).chart_eq hn1 hv1 hσ hd hrd hr hp h0
  have hw0 (i : ι) (p : ℝ × Y) (h0 : σ p.1 p.2 = 0) (hp : β i p ≠ 0) (hpZ : p ∉ Z) :
      W i (A i p.1 p.2) = 0 := by
    obtain ⟨h5, h6⟩ := heq i (hβV i (subset_tsupport _ hp)) h0
    exact (hΦ i).eq_zero_of_notMem hn1 hv1 hσ hd hrd hsr.le h5 (by rwa [h6]) (hWb i _ h5).1
  have hwZ (t' : ℝ) (y : Y) (h0 : σ t' y = 0) (h5 : w t' y ≠ 0) : (t', y) ∈ Z := by
    by_contra h6
    refine h5 (Finset.sum_eq_zero fun i _ => ?_)
    by_cases h7 : β i (t', y) = 0
    · rw [h7, zero_smul]
    · rw [show W i (A i t' y) = 0 from hw0 i (t', y) h0 h7 h6, smul_zero]
  have hw : IsTestField univ w := h.isTestField_sum hW
  have hw' : IsTestField Ω (spread σ d foot w) := isTestField_spread hσ.contMDiff hσ.imQ_mul hn hn1
    hv hv1 hd hC₂ h2 hw.1 hZ hZr hwZ hZΩ
  refine ⟨hw', ?_⟩
  -- integrals over the normal discs
  set X : Set (ℝ × Y) := {p | ‖σ p.1 p.2‖ < s}
  have hX : MeasurableSet X := measurableSet_lt hσc.norm.measurable measurable_const
  have hsum (p : ℝ × Y) (hp : ‖σ p.1 p.2‖ < s) : spread σ d foot w p.1 p.2 =
      ∑ i, β i (foot p) • W i (A i (foot p).1 (foot p).2) := by
    rw [spread, tubeCutoff_eq_one hd0 (hp.le.trans hsd), one_smul]
  have hWc (i : ι) : ContinuousOn (fun p => W i (A i (foot p).1 (foot p).2))
      {p | ‖σ p.1 p.2‖ < r ∧ foot p ∈ O i} := by
    refine (hW i).continuousOn.comp ((hΦ i).contMDiff.continuous.comp_continuousOn
      (hd.contMDiffOn.continuousOn.mono fun p hp => hp.1.trans_le hrd)) fun p hp => ?_
    exact (heq i hp.2 (hd.eq_zero p (hp.1.trans_le hrd))).1
  have hA (i : ι) {b z : ℂ} (hb : b ∈ S i) (hz : z ∈ Metric.ball 0 s) :
      A i (foot (Φ i (b, z))).1 (foot (Φ i (b, z))).2 = b :=
    (hΦ i).base_eq (b, z) ⟨hb, Metric.ball_subset_ball hsr.le hz⟩
  have hJ : ∫ p in X, ‖spread σ d foot w p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)) ≤
      C₃ * (C₁ * m₀) * pathMean e V ^ 2 := by
    refine (key h (F := fun i p => ‖W i (A i (foot p).1 (foot p).2)‖ ^ 2)
      (G := fun p => C₁ * m₀ * ‖V p.1 p.2‖ ^ 2) (hw'.integrable_norm_sq he).integrableOn
      (continuous_const.mul (hV.1.continuous.norm.pow 2)) ((hV.integrable_norm_sq he).const_mul _)
      (fun p => by positivity) (fun i p => by positivity) (fun i => (hWc i).norm.pow 2)
      (fun p hp => ?_) fun i b hb => ?_).trans_eq ?_
    · rw [hsum p hp]
      exact norm_sum_smul_sq_le (fun i => h.nonneg i _) (h.sum_le_one _) _
    · rw [setIntegral_congr_fun measurableSet_ball fun z hz => by rw [hA i hb hz],
        setIntegral_const, integral_const_mul, smul_eq_mul, mul_comm C₁, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hWb i b hb).1 measureReal_nonneg
    · rw [integral_const_mul, ← pathMean_sq, ← mul_assoc]
  have hN := h4 w hw hw'
  have hS : pathMean e (spread σ d foot w) ^ 2 ≤ M * pathMean e V ^ 2 := by
    rw [pathMean_sq]
    refine hN.trans ((mul_le_mul_of_nonneg_left hJ hC₄).trans_eq ?_)
    ring
  have hV0 : 0 ≤ pathMean e V := pathMean_nonneg _
  constructor
  · refine le_trans (le_of_sq_le_sq (hS.trans_eq ?_) (by positivity)) (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hV0)
    rw [mul_pow, Real.sq_sqrt hM]
  -- the distance
  have hi {f : ℝ → Y → SpinorPair} (hf : IsCompactPath f) :
      Integrable (fun p : ℝ × Y => ‖f p.1 p.2‖ ^ 2) (volume.prod (frameVolume e)) :=
    (hf.memLp he 2).integrable_norm_pow two_ne_zero
  have hσV {f : ℝ → Y → SpinorPair} (hf : IsCompactPath f) :
      IsCompactPath fun t y => ‖σ t y‖ • f t y :=
    hf.of_eq_zero (hσc.norm.smul hf.1) fun t y h => by rw [h, smul_zero]
  have q2 (k : Fin 4) := hσV (hV.pathDeriv he (unit k)).isCompactPath
  have q3 := hσV hV.isCompactPath
  have q4 := hV.isCompactPath
  have q5 : IsCompactPath fun t y => V t y - T t y (spread σ d foot w t y) :=
    q4.sub (hw'.isCompactPath.of_eq_zero (hT.clm_apply hw'.1.continuous) fun t y h => by
      rw [h, map_zero])
  have h5 : ∫ p in X, ρ ^ 2 * ‖V p.1 p.2 - T p.1 p.2 (spread σ d foot w p.1 p.2)‖ ^ 2
      ∂(volume.prod (frameVolume e)) ≤ C₃ * C₁ * (pathMean e L ^ 2 +
        ∑ k, pathMean e (fun t y => ‖σ t y‖ • pathDeriv e V t y (unit k)) ^ 2 +
        ρ ^ 2 * pathMean e (fun t y => ‖σ t y‖ • V t y) ^ 2 + pathMean e V ^ 2) := by
    refine (key h (F := fun i p => ρ ^ 2 * ‖V p.1 p.2 -
      T p.1 p.2 (W i (A i (foot p).1 (foot p).2))‖ ^ 2) (G := fun p => C₁ * (‖L p.1 p.2‖ ^ 2 +
        ∑ k, ‖‖σ p.1 p.2‖ • pathDeriv e V p.1 p.2 (unit k)‖ ^ 2 +
          ρ ^ 2 * ‖‖σ p.1 p.2‖ • V p.1 p.2‖ ^ 2 + ‖V p.1 p.2‖ ^ 2))
      ((hi q5).const_mul _).integrableOn (continuous_const.mul ((((hL.1.norm.pow 2).add
        (continuous_finsetSum _ fun k _ => (q2 k).1.norm.pow 2)).add
          (continuous_const.mul (q3.1.norm.pow 2))).add (q4.1.norm.pow 2)))
      ((((hi hL).add (integrable_finsetSum _ fun k _ => hi (q2 k))).add
        ((hi q3).const_mul _)).add (hi q4) |>.const_mul _) (fun p => by positivity)
      (fun i p => by positivity) (fun i => continuousOn_const.mul
        ((hV.1.continuous.continuousOn.sub (hT.continuousOn.clm_apply (hWc i))).norm.pow 2))
      (fun p hp => ?_) fun i b hb => ?_).trans_eq ?_
    · by_cases hpZ : foot p ∈ Z
      · have h6 : V p.1 p.2 - T p.1 p.2 (spread σ d foot w p.1 p.2) = ∑ i, β i (foot p) •
            (V p.1 p.2 - T p.1 p.2 (W i (A i (foot p).1 (foot p).2))) := by
          simp only [hsum p hp, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib,
            ← Finset.sum_smul, hβZ _ hpZ, one_smul]
        rw [h6]
        refine (mul_le_mul_of_nonneg_left (norm_sum_smul_sq_le (fun i => h.nonneg i _)
          (h.sum_le_one _) _) (sq_nonneg ρ)).trans_eq ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      · have h6 : V p.1 p.2 = 0 := image_eq_zero_of_notMem_tsupport
          (f := fun p : ℝ × Y => V p.1 p.2) fun h => hpZ ⟨p, h, rfl⟩
        have h7 : spread σ d foot w p.1 p.2 = 0 := by
          rw [spread, by_contra fun h => hpZ (hwZ _ _ (hd.eq_zero p
            (lt_of_lt_of_le hp (hsr.le.trans hrd))) h), smul_zero]
        rw [h7, h6, map_zero, sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (h.nonneg i _) (by positivity)
    · refine (setIntegral_congr_fun measurableSet_ball fun z hz => ?_).trans_le (hWb i b hb).2
      simp only [hA i hb hz]
    · rw [integral_const_mul C₁, integral_add_sum_add (hi hL) (fun k => hi (q2 k)) (hi q3) (hi q4)
        (ρ ^ 2), ← mul_assoc]
      simp only [pathMean_sq]
  have h6 : ρ ^ 2 * pathMean e (fun t y => V t y - T t y (spread σ d foot w t y)) ^ 2 ≤
      (∫ p in X, ρ ^ 2 * ‖V p.1 p.2 - T p.1 p.2 (spread σ d foot w p.1 p.2)‖ ^ 2
        ∂(volume.prod (frameVolume e))) + C₀ * pathMean e (spread σ d foot w) ^ 2 := by
    have i1 := hw'.integrable_norm_sq he
    have i2 := (hi q5).const_mul (ρ ^ 2)
    rw [pathMean_sq, pathMean_sq, ← integral_const_mul, ← integral_const_mul,
      ← integral_indicator hX, ← integral_add (i2.indicator hX) (i1.const_mul _)]
    refine integral_mono i2 ((i2.indicator hX).add (i1.const_mul _)) fun p => ?_
    by_cases hp : p ∈ X
    · simp only [indicator_of_mem hp]
      exact le_add_of_nonneg_right (by positivity)
    · simp only [indicator_of_notMem hp, zero_add]
      rw [image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => V p.1 p.2) fun h =>
        hp (hV.2.2 h).2, zero_sub, norm_neg, ← mul_pow]
      exact hTs p.1 p.2 _ (not_lt.1 hp)
  refine (mul_le_sqrt_mul (by positivity) (by positivity) hρ (pathMean_nonneg _)
    (fun k => pathMean_nonneg _) (pathMean_nonneg _) hV0 (h6.trans (add_le_add h5
      ((mul_le_mul_of_nonneg_left hS hC₀).trans_eq (mul_assoc _ _ _).symm)))).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.sqrt_nonneg _)) ?_)
  have h7 : 0 ≤ ∑ k, pathMean e fun t y => ‖σ t y‖ • pathDeriv e V t y (unit k) :=
    Finset.sum_nonneg fun k _ => pathMean_nonneg _
  have h8 := mul_nonneg hρ (pathMean_nonneg (e := e) fun t y => ‖σ t y‖ • V t y)
  have h9 : 0 ≤ pathMean e L := pathMean_nonneg _
  linarith

end SeibergWitten.VortexSurface
