/-
Conormal fields near the edges of the pages as functions on a wide strip.
-/
import Batteries.Tactic.OpenPrivate
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayFunctions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceTimes

/-!
# Functions on a wide strip near the edges of the pages

Over the pages the surface of a holomorphic disc consists of the points of its tuples. Near the
edges of the pages these are the points of the sheets, and conormal fields with support there are
functions on the wide strip.

## Main results

* `SeibergWitten.HeegaardPlug.DiscSetting.EdgeSheet.exists_map_eq_page`
* `SeibergWitten.HeegaardPlug.DiscSetting.IsWideLift.exists_function_of_page`
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation FloerAnalysis.TR
open HeegaardFloer MeasureTheory Metric SeibergWitten.DiscSurface SeibergWitten.VortexSurface Set
open SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

open private mem_stripPart from Canon.Lemmas.SeibergWitten.HeegaardPlug.RayFunctions

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}
  {F : PlugField o ι a b c thin T L} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {f : Fin g ⊕ Fin g → ℂ → ℂ}

omit [T2Space M] [CompactSpace M] [CompactSpace S] in
/-- **Near the edges of the pages** the surface of a disc consists of the sheets. -/
theorem DiscSetting.EdgeSheet.exists_map_eq_page {q : ℂ → SymmetricProductSpace S g}
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q f t} {R : Fin g ⊕ Fin g → RaySheet w d}
    {K₁ h r₀ : ℝ} (Z : ∀ j, D.EdgeSheet (R j) K₁ h r₀ j) {x : S} {z : ℂ}
    (hx : (x, 2 - ε - (1 - 2 * ε) * z.re) ∈ F.page.source)
    (hz : min z.re (1 - z.re) ∈ Ioo 0 (ℓ / 4)) :
    let y := F.page (x, 2 - ε - (1 - 2 * ε) * z.re)
    ((1 - 2 * ε) * z.im, y) ∈ D.surface → ∃ j,
      (edgeCoord (zeroSign j) z).re = min z.re (1 - z.re) ∧
        (Z j).map z = ((1 - 2 * ε) * z.im, y) := by
  intro y hy
  have hε := hP.mem_Ioc
  have hℓ := hP.edge_mem_Ioc
  have hμ := D.pos
  set c₁ : ℝ := 1 - 2 * ε with hc₁
  have hc0 : 0 < c₁ := by linarith [hε.2]
  have hcμ : 0 < c₁ + 2 * D.μ := by linarith
  set x' := min z.re (1 - z.re) with hx'
  have hxq := D.mem_points_of_mem_surface hP hx (by
    have h1 := hz.1.trans_le (min_le_left z.re _)
    have h2 := hz.1.trans_le (min_le_right _ (1 - z.re))
    constructor <;> dsimp only <;> nlinarith) hy
  obtain ⟨i⟩ : Nonempty (Fin g) := by
    obtain ⟨q', hq'⟩ := mk_surjective (narrowDisc ε D.μ q
      ⟨2 - (2 - ε - c₁ * z.re), c₁ * z.im + F.height x⟩)
    rw [← hq', mem_points_mk] at hxq
    exact hxq.nonempty
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin g ⊕ Fin g, 1 / 2 + zeroSign j₀ * (1 / 2 - z.re) = x' := by
    rcases min_choice z.re (1 - z.re) with h4 | h4
    · exact ⟨.inr i, by rw [hx', h4, show zeroSign (.inr i) = -1 from rfl]; ring⟩
    · exact ⟨.inl i, by rw [hx', h4, show zeroSign (.inl i) = 1 from rfl]; ring⟩
  have hσ : zeroSign j₀ ^ 2 = 1 := by rcases zeroSign_eq j₀ with h | h <;> simp [h]
  have ht : -c₁ * x' ∈ Ioc (-ℓ) 0 := by
    constructor <;> nlinarith [hz.1, hz.2, hε.1]
  -- the point of the tuple
  have h4 : 1 / 2 + zeroSign j₀ * (1 / 2 - ε + -c₁ * x') = 2 - (2 - ε - c₁ * z.re) := by
    rw [← hj₀]
    linear_combination c₁ * (z.re - 1 / 2) * hσ
  obtain ⟨j, hj, hxj⟩ := (D.isDiscSection.isGuided.points_eq j₀ _ _ ht x).1 (h4.symm ▸ hxq)
  rw [D.isDiscSection.curve_eq j _ _ ht] at hxj
  let z' : ℂ := ⟨z.re, z.im + F.height x / c₁⟩
  have hz' : c₁ * z'.im = c₁ * z.im + F.height x := by
    rw [mul_add, mul_div_cancel₀ _ hc0.ne']
  have h5 : (edgeCoord (zeroSign j) z').re = x' := hj ▸ hj₀
  have h6 : edgeCoord (zeroSign j) ((c₁ * z' + D.μ) / (c₁ + 2 * D.μ : ℝ)) =
      (D.μ - (-c₁ * x' : ℝ) + (c₁ * z.im + F.height x : ℝ) * I) / (c₁ + 2 * D.μ : ℝ) := by
    rw [edgeCoord_place hcμ, h5, hz', ofReal_mul (-c₁), ofReal_neg, neg_mul, sub_neg_eq_add]
  have h7 : (Z j).map z' = (c₁ * z.im, y) := by
    rw [(Z j).map_eq_page z' (h5.symm ▸ ⟨hz.1.le, hz.2⟩), h6, ← hxj]
    refine Prod.ext ?_ (congrArg F.page (Prod.ext rfl ?_))
    · change (ε + c₁ * z' : ℂ).im - F.height x = c₁ * z.im
      rw [add_im, ofReal_im, im_ofReal_mul, zero_add, hz', add_sub_cancel_right]
    · change 2 - (ε + c₁ * z' : ℂ).re = 2 - ε - c₁ * z.re
      rw [add_re, ofReal_re, re_ofReal_mul, sub_sub]
  obtain ⟨-, -, -, h8, -⟩ := (Z j).mem_domain z' (h5.symm ▸ ⟨by
    linarith [(Z j).isBarrier.le, (Z j).isBarrier.nonpos, hz.1], hz.2⟩)
  have h9 : z' = z := Complex.ext rfl (mul_left_cancel₀ hc0.ne' (h8.symm.trans (by rw [h7])))
  exact ⟨j, h9 ▸ h5, h9 ▸ h7⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {F : PlugField o ι a b c thin T L}

omit [T2Space M] [CompactSpace M] [CompactSpace S] in
/-- **Conormal fields near the edges of the pages are functions on the wide strip**, with support at
nearly the same distances from the edges. -/
theorem DiscSetting.IsWideLift.exists_function_of_page
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {R : Fin g ⊕ Fin g → RaySheet w d} {K₁ h r₀ : ℝ} {Z : ∀ j, D.EdgeSheet (R j) K₁ h r₀ j}
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {ℓ' ρ N : ℝ} {K' : ℝ → ℝ} {π : ℝ × M → ℂ}
    {Λ Λ' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    {A C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (hZ : D.IsWideLift Z Φ ξ G ℓ' ρ N K' π Λ Λ' A C) (hℓ' : ℓ' ≤ ℓ / 4) {s : ℝ}
    (hs : s ∈ Icc ρ (ℓ / 2)) {x₀ x₁ x₂ x₃ : ℝ} (h₀ : 0 ≤ x₀) (h₀₁ : x₀ < x₁) (h₂₃ : x₂ < x₃)
    (h₃ : x₃ ≤ ℓ') {x : ℝ → M → ℍ[ℝ]} (hx : IsTestField univ x)
    (hc : IsConormal D.field.isFrame D.u D.v D.σ x)
    (hxp : ∀ t y, D.σ t y = 0 → x t y ≠ 0 → (t, y) ∈ D.surface ∧ ∃ (p : S) (r : ℝ),
      min r (1 - r) ∈ Icc x₁ x₂ ∧ (p, 2 - ε - (1 - 2 * ε) * r) ∈ F.page.source ∧
        F.page (p, 2 - ε - (1 - 2 * ε) * r) = y) :
    ∃ a : ℂ → EuclideanSpace ℂ (Fin g),
      (∀ i, IsPlaneTest (D.stripPart Z s i ∩ {z | min z.re (1 - z.re) ∈ Ioo x₀ x₃})
        fun z => a z i) ∧
      (∀ t y, D.σ t y = 0 → x t y = Λ' (t, y) (a (π (t, y)))) ∧
      ∫ z, ‖a z‖ ^ 2 ≤ K' s * curveIntegral D.field.frame D.σ D.foot fun t y => ‖x t y‖ ^ 2 := by
  have hε := hP.mem_Ioc
  have hℓ := hP.edge_mem_Ioc
  have hμ := D.pos
  have hσ (j : Fin g ⊕ Fin g) : zeroSign j ^ 2 = 1 := by
    rcases zeroSign_eq j with h | h <;> simp [h]
  set c₁ : ℝ := 1 - 2 * ε with hc₁
  have hc0 : 0 < c₁ := by linarith [hε.2]
  have hback (j : Fin g ⊕ Fin g) : (Z j).back - 8 * D.μ < 0 := by
    linarith [(Z j).isBarrier.le, (Z j).isBarrier.nonpos]
  -- points of the field
  have key (t : ℝ) (y : M) (h0 : D.σ t y = 0) (hy : x t y ≠ 0) : ∃ j, ∃ z : ℂ,
      (edgeCoord (zeroSign j) z).re = min z.re (1 - z.re) ∧ min z.re (1 - z.re) ∈ Icc x₁ x₂ ∧
        c₁ * z.im = t ∧ (Z j).map z = (t, y) ∧ π (t, y) = z := by
    obtain ⟨hr, p, r, hr2, hp, rfl⟩ := hxp t y h0 hy
    have h1 : c₁ * (t / c₁) = t := mul_div_cancel₀ _ hc0.ne'
    have h2 : min r (1 - r) ∈ Ioo 0 ℓ' :=
      ⟨h₀.trans_lt (h₀₁.trans_le hr2.1), hr2.2.trans_lt (h₂₃.trans_le h₃)⟩
    obtain ⟨j, h3, h4⟩ := DiscSetting.EdgeSheet.exists_map_eq_page hP Z (z := ⟨r, t / c₁⟩) hp
      ⟨h2.1, h2.2.trans_le hℓ'⟩ (by rwa [h1])
    rw [h1] at h4
    refine ⟨j, _, h3, hr2, h1, h4, ?_⟩
    rw [← h4]
    exact (hZ.sheet_eq j _ (h3.symm ▸ ⟨(hback j).trans h2.1, h2.2⟩) 0).1
  -- the function
  obtain ⟨B, hB⟩ := (hx.2.1.image continuous_fst).isBounded.exists_norm_le
  let E : Set ℂ := Icc x₁ x₂ ×ℂ Icc (-(B / c₁)) (B / c₁)
  have hE : IsCompact E := isCompact_Icc.reProdIm isCompact_Icc
  have hsub (j : Fin g ⊕ Fin g) : edgeCoord (zeroSign j) '' E ⊆ D.stripPart Z s (j.elim id id) := by
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : 0 ≤ z.re := h₀.trans (h₀₁.le.trans hz.1.1)
    have hx2 : x₂ ≤ 1 := by linarith [hℓ.2]
    obtain ⟨v, hv⟩ : ∃ v, v = edgeCoord (zeroSign j) z := ⟨_, rfl⟩
    rw [← hv]
    have hr (y : ℂ) : (edgeCoord (zeroSign j) y).re = 1 / 2 + zeroSign j * (1 / 2 - y.re) := rfl
    have h1 : (edgeCoord (zeroSign j) v).re = z.re := by rw [hv, edgeCoord_edgeCoord (hσ j)]
    have h4 : (edgeCoord (zeroSign j) v).re ∈ Ioc ((Z j).back - 8 * D.μ) x₂ := by
      rw [h1]
      exact ⟨(hback j).trans_le hz0, hz.1.2⟩
    -- the point on the edge
    have h3 : (edgeCoord (zeroSign j) (v + (zeroSign j * z.re : ℝ))).re = 0 := by
      rw [hr] at h1
      rw [hr, add_re, ofReal_re]
      linear_combination h1 - z.re * hσ j
    have hn : ‖zeroSign j‖ = 1 := by rcases zeroSign_eq j with h | h <;> simp [h]
    have hd : dist (v + (zeroSign j * z.re : ℝ)) v ≤ x₂ := by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, norm_mul, hn, one_mul,
        Real.norm_of_nonneg hz0]
      exact hz.1.2
    obtain ⟨-, h2⟩ := mem_stripPart hP (Z := Z) (s := s + x₂) (by linarith [hs.2, hℓ.1]) (j := j)
      (z := v + (zeroSign j * z.re : ℝ)) (by rw [h3]; exact ⟨hback j, le_rfl⟩)
    refine ⟨?_, fun ζ hζ hzζ => ?_⟩
    · rcases j with i | i
      · change 1 / 2 + (1 : ℝ) * (1 / 2 - v.re) ∈ _ at h4
        change v.re ∈ Ioo ((Z (.inr i)).back - 8 * D.μ) (1 - ((Z (.inl i)).back - 8 * D.μ))
        constructor <;> linarith [h4.1, h4.2, hback (.inr i)]
      · change 1 / 2 + (-1 : ℝ) * (1 / 2 - v.re) ∈ _ at h4
        change v.re ∈ Ioo ((Z (.inr i)).back - 8 * D.μ) (1 - ((Z (.inl i)).back - 8 * D.μ))
        constructor <;> linarith [h4.1, h4.2, hback (.inl i)]
    · have h5 := dist_triangle (v + (zeroSign j * z.re : ℝ)) v ζ
      have h6 := dist_comm v ζ
      have h7 := dist_comm (v + (zeroSign j * z.re : ℝ)) ζ
      refine h2 ζ ?_ ?_ <;> first
        | exact hζ
        | exact hzζ
        | (try simp only [mem_closedBall, mem_ball, ← dist_eq_norm] at hζ hzζ ⊢
           linarith)
  obtain ⟨a, ha, haw, haK⟩ := hZ.exists_function s hs.1 x hx hc
    (fun i => edgeCoord (zeroSign (.inl i)) '' E ∪ edgeCoord (zeroSign (.inr i)) '' E)
    (fun i => (hE.image (contDiff_edgeCoord _).continuous).union
      (hE.image (contDiff_edgeCoord _).continuous))
    (fun i => union_subset (hsub (.inl i)) (hsub (.inr i))) fun t y h0 hy => by
      obtain ⟨j, z, h1, h2, h3, h4, h5⟩ := key t y h0 hy
      refine ⟨j.elim id id, ?_, 1, ?_⟩
      · have h6 : z ∈ edgeCoord (zeroSign j) '' E := by
          refine ⟨edgeCoord (zeroSign j) z, ⟨mem_preimage.2 (h1.symm ▸ h2), abs_le.1 ?_⟩,
            edgeCoord_edgeCoord (hσ j) z⟩
          have h2 := hB t ⟨_, subset_tsupport (fun p : ℝ × M => x p.1 p.2) (a := (t, y)) hy, rfl⟩
          rwa [← h3, norm_mul, Real.norm_of_nonneg hc0.le, ← le_div_iff₀' hc0] at h2
        rw [h5]
        rcases j with i | i
        exacts [.inl h6, .inr h6]
      · have h6 : (edgeCoord (zeroSign j) z).re ∈ Ioo ((Z j).back - 8 * D.μ) ℓ' := h1.symm ▸
          ⟨(hback j).trans (h₀.trans_lt (h₀₁.trans_le h2.1)), h2.2.trans_lt (h₂₃.trans_le h₃)⟩
        rw [← h4, (hZ.sheet_eq j z h6 _).2.2.1, PiLp.single_apply, if_pos rfl]
        exact fun h7 => one_ne_zero ((injective_iff_map_eq_zero _).1
          ((Z j).injective_value z ⟨h6.1, h6.2.trans_le hℓ'⟩) _ h7)
  -- the function ends near the edges
  obtain ⟨ψ, hψ0, hψ1, hψI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ) (n := (⊤ : ℕ∞))
    (s := (Ioo x₀ x₃ ∪ Ioo (1 - x₃) (1 - x₀))ᶜ) (t := Icc x₁ x₂ ∪ Icc (1 - x₂) (1 - x₁))
    (isOpen_Ioo.union isOpen_Ioo).isClosed_compl (isClosed_Icc.union isClosed_Icc)
    (disjoint_compl_left_iff_subset.2 (union_subset_union (Icc_subset_Ioo h₀₁ h₂₃)
      (Icc_subset_Ioo (by linarith) (by linarith))))
  rw [eventually_nhdsSet_iff_forall] at hψ0 hψ1
  have hψre : ContDiff ℝ ∞ fun z : ℂ => ψ z.re := ψ.contMDiff.contDiff.comp reCLM.contDiff
  refine ⟨fun z => ψ z.re • a z, fun i => ?_, fun t y h0 => ?_, ?_⟩
  · have h1 := (ha i).smul hψre
    refine ⟨h1.contDiff, h1.hasCompactSupport, subset_inter h1.tsupport_subset fun z hz => ?_⟩
    have h2 : z.re ∈ tsupport ψ := closure_minimal (t := re ⁻¹' tsupport ψ) (fun z hz =>
      subset_tsupport ψ (left_ne_zero_of_smul hz)) ((isClosed_tsupport ψ).preimage continuous_re) hz
    have h3 : x₃ ≤ 1 / 4 := by linarith [hℓ.2]
    have h5 : z.re ∈ Ioo x₀ x₃ ∪ Ioo (1 - x₃) (1 - x₀) := by_contra fun h5 =>
      notMem_tsupport_iff_eventuallyEq.2 (hψ0 _ h5) h2
    rcases h5 with h4 | h4
    · rw [mem_ofPred_eq, min_eq_left (by linarith [h4.2])]
      exact h4
    · rw [mem_ofPred_eq, min_eq_right (by linarith [h4.1])]
      constructor <;> linarith [h4.1, h4.2]
  · rw [map_smul, ← haw t y h0]
    by_cases hy : x t y = 0
    · rw [hy, smul_zero]
    · obtain ⟨-, z, -, h1, -, -, h2⟩ := key t y h0 hy
      rw [h2, (hψ1 z.re ?_).self_of_nhds, one_smul]
      rcases min_choice z.re (1 - z.re) with h3 | h3 <;> rw [h3] at h1
      · exact .inl h1
      · exact .inr ⟨by linarith [h1.2], by linarith [h1.1]⟩
  · have h1 := isPlaneTest_of_components ha
    have h2 : HasCompactSupport fun z => ‖a z‖ ^ 2 := h1.hasCompactSupport.comp_left
      (g := fun v : EuclideanSpace ℂ (Fin g) => ‖v‖ ^ 2) (by simp)
    refine (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
      ((h1.contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport h2)
      (.of_forall fun z => ?_)).trans haK
    change ‖ψ z.re • a z‖ ^ 2 ≤ ‖a z‖ ^ 2
    rw [norm_smul, Real.norm_of_nonneg (hψI _).1]
    exact pow_le_pow_left₀ (mul_nonneg (hψI _).1 (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (hψI _).2) 2

end SeibergWitten.HeegaardPlug
