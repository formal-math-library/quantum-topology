/-
Monopoles of long necks, gauged and conjugated once, converge on every piece with small tails.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.UnitaryBands

/-!
# The limit of monopoles of long necks in one unitary gauge

Monopoles of longer and longer necks with bounded curvature on the seams have, along a
subsequence, gauge images which, all conjugated by one map to the unit quaternions fixing the
direction on the seams, converge with their derivatives off every strip and are, uniformly, close
to the constant solution with small energy deep in the necks.  These are the pieces and the tails
from which the limit on the manifold with cylindrical ends is assembled.

## Main results

* `SeibergWitten.Cylinder.IsUnitarySequence.exists_jet_le_compl_strip`: the pieces.
* `SeibergWitten.Cylinder.IsUnitarySequence.exists_tail_le`: the tails.
* `SeibergWitten.Cylinder.exists_subseq_unitary_limit`: the subsequence.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Filter Quaternion Manifold MeasureTheory Module
open Manifold.FrameHodge Manifold.SobolevEmbedding

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- The integral over a set covered by finitely many is at most the sum of theirs. -/
private theorem setIntegral_le_sum {X β : Type*} [MeasurableSpace X] [Fintype β] {μ : Measure X}
    {f : X → ℝ} (hf : Integrable f μ) (h0 : ∀ x, 0 ≤ f x) {S : Set X} (hS : MeasurableSet S)
    {B : β → Set X} (hB : ∀ b, MeasurableSet (B b)) (hSB : S ⊆ ⋃ b, B b) :
    ∫ x in S, f x ∂μ ≤ ∑ b, ∫ x in B b, f x ∂μ := by
  simp only [← integral_indicator hS, ← integral_indicator (hB _)]
  rw [← integral_finsetSum _ fun b _ => hf.indicator (hB b)]
  refine integral_mono (hf.indicator hS) (integrable_finsetSum _ fun b _ => hf.indicator (hB b))
    fun x => ?_
  by_cases hx : x ∈ S
  · obtain ⟨b, hb⟩ := mem_iUnion.1 (hSB hx)
    rw [indicator_of_mem hx]
    exact (indicator_of_mem hb f).symm.trans_le (Finset.single_le_sum
      (f := fun b => (B b).indicator f x) (fun b _ => indicator_nonneg (fun z _ => h0 z) x)
      (Finset.mem_univ b))
  · rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg fun b _ => indicator_nonneg (fun z _ => h0 z) x

/-- What is small on finitely many sets is small on what they cover. -/
private theorem exists_le_of_cover {X β : Type*} [MeasurableSpace X] [Fintype β] {μ : Measure X}
    {P : ℕ → ℕ → X → ℝ} (hP : ∀ i j, Integrable (P i j) μ) (h0 : ∀ i j x, 0 ≤ P i j x)
    {S : Set X} (hS : MeasurableSet S) {B : β → Set X} (hB : ∀ b, MeasurableSet (B b))
    (hSB : S ⊆ ⋃ b, B b)
    (h : ∀ b, ∀ ε > 0, ∃ K, ∀ i ≥ K, ∀ j ≥ K, ∫ x in B b, P i j x ∂μ ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ i ≥ K, ∀ j ≥ K, ∫ x in S, P i j x ∂μ ≤ ε := by
  choose K hK using fun b => h b (ε / (Fintype.card β + 1)) (by positivity)
  obtain ⟨K', hK'⟩ := Finite.exists_le K
  refine ⟨K', fun i hi j hj => (setIntegral_le_sum (hP i j) (h0 i j) hS hB hSB).trans ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ _ fun b _ =>
    hK b i ((hK' b).trans hi) j ((hK' b).trans hj)).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ, mul_div, div_le_iff₀ (by positivity)]
  nlinarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {V : Set M} {τ : M → ℝ}
  {ι : Type*} [Finite ι] {U : ι → Set M} {Φ : ι → (Fin 3 → ℝ) → M}
  {L : ι → AddSubgroup (Fin 3 → ℝ)} {A : ι → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
  {hU : IsCollar he u V τ} {r D δ : ℝ} {N : ℕ → ℕ} {n : ℕ → ℝ} {v : ℕ → M → C₇}
  {g : ℕ → M → ℂ} {W : ι → ℕ → (Fin 3 → ℝ) → C₇} {θ : ι → ℕ → (Fin 3 → ℝ) → ℝ}
  {q : M → ℍ[ℝ]} {G : ℕ → M → ℂ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [CompactSpace M] [Finite ι] in
/-- The image of one period is measurable. -/
private theorem measurableSet_image_period
    (hΦ : ∀ a, IsNeckCoordinates he u (U a) τ (Φ a) (L a) (A a)) (a : ι) {t p R : ℝ}
    (h : ∀ s ∈ Icc (p - R) (p + R), |s| < neckLength t) :
    MeasurableSet (neckChart (Φ a) t '' (A a '' neckBox (p - R) (p + R))) :=
  (((isCompact_Icc.image (A a).continuous).image_of_continuousOn
    (((hΦ a).isTorusCollar_neckChart t).contMDiffOn.continuousOn.mono fun y hy => by
      obtain ⟨z, hz, rfl⟩ := hy
      rw [mem_slab, (hΦ a).apply_two]
      exact h _ (mem_neckBox.1 hz).2.2))).measurableSet

/-- The sign of a side. -/
private def sideSign : Bool → ℝ
  | true => 1
  | false => -1

private theorem sideSign_eq (b : Bool) : sideSign b = 1 ∨ sideSign b = -1 := by
  cases b <;> simp [sideSign]

private theorem exists_sideSign (t : ℝ) : ∃ b, sideSign b * t = |t| := by
  rcases le_total 0 t with h | h
  · exact ⟨true, by simp [sideSign, abs_of_nonneg h]⟩
  · exact ⟨false, by simp [sideSign, abs_of_nonpos h]⟩

/-- A place with absolute value in an interval lies in the interval on its side. -/
private theorem mem_side {b : Bool} {c R t : ℝ} (hb : sideSign b * t = |t|)
    (h : |t| ∈ Icc (c - R) (c + R)) :
    t ∈ Icc (sideSign b * c - R) (sideSign b * c + R) := by
  cases b <;> simp only [sideSign] at hb ⊢ <;> constructor <;> linarith [h.1, h.2]

private theorem abs_lt_of_side {b : Bool} {c R ℓ t : ℝ} (hcR : R ≤ c) (hℓ : c + R < ℓ)
    (h : t ∈ Icc (sideSign b * c - R) (sideSign b * c + R)) : |t| < ℓ := by
  cases b <;> simp only [sideSign] at h <;> rw [abs_lt] <;> constructor <;>
    linarith [h.1, h.2]

/-- **The pieces**: off every strip the conjugated gauge images converge with their derivatives. -/
theorem IsUnitarySequence.exists_jet_le_compl_strip
    (h : IsUnitarySequence hU Φ A r D δ N n v g W θ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hΦ : ∀ a, IsNeckCoordinates he u (U a) τ (Φ a) (L a) (A a)) (hUV : ∀ a, U a ⊆ V)
    (hcov : ∀ x ∈ V, |τ x| < 1 / 4 → ∃ a, x ∈ U a)
    (hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q) (hq1 : ∀ x, normSq (q x) = 1)
    (hG : ∀ k, ContMDiff I 𝓘(ℝ, ℂ) ∞ (G k)) (hG1 : ∀ k x, ‖G k x‖ = 1)
    (hGg : ∀ k x, (x ∈ V → 1 / (N 3 : ℝ) ≤ |τ x|) → G k x = g k x)
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) {b : ℝ} (hb : 1 / (N 4 : ℝ) < b)
    (hread : ∀ a k (y : Fin 3 → ℝ), |y 2| < neckLength (N 9) - stripDepth (N 2) →
        flatReading he u (conjugatedGauge
            (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (N 9))) u q (G k) (v k))
            (neckChart (Φ a) (N 9) y) =
          gaugedFlat (fun z => Complex.exp
              (((1 - ρ (neckChart (Φ a) (N 9) z)) * θ a k z : ℝ) * Complex.I))
            (addReference r (readingUnitaryField he u r (neckChart (Φ a) (N 9)) (v k))) y)
    (hread' : ∀ a k (t : ℝ) (y : Fin 3 → ℝ), y ∈ slab (neckLength t) →
        |neckTime (cappedProfile t) (y 2)| < b →
        flatReading he u (conjugatedGauge
            (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile t)) u q (G k) (v k))
            (neckChart (Φ a) t y) =
          addReference r (readingUnitaryField he u r (neckChart (Φ a) t) (v k)) y)
    {f : ℕ → M → C₇} (hf : ∀ k, f k = conjugatedGauge
      (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (n k))) u q (G k) (v k))
    {m : ℝ} (hm : 4 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ i ≥ K, ∀ j ≥ K, ∫ x in (V ∩ τ ⁻¹' Icc (-(1 / m)) (1 / m))ᶜ,
      ‖((f i x - f j x, fun l => frameDeriv (stretchFrame V τ (cappedProfile m) e) l
        (fun z => f i z - f j z) x) : C₇ × (Fin 3 → C₇))‖ ^ 2
        ∂frameVolume (stretchFrame V τ (cappedProfile m) e) ≤ ε := by
  have _ := Fintype.ofFinite ι
  have hN4 : ∀ i, (4 : ℝ) ≤ N i := fun i => by exact_mod_cast h.four_le i
  have hN : ∀ {i j : ℕ}, i ≤ j → (N i : ℝ) ≤ N j := fun hij =>
    Nat.cast_le.2 (h.strictMono.monotone hij)
  have hdep : ∀ {i j : ℕ}, i ≤ j → stripDepth (N i) ≤ stripDepth (N j) := fun {i _} hij =>
    stripDepth_le_stripDepth (by linarith [hN4 i]) (hN hij)
  set m₀ : ℝ := (N 9 : ℝ)
  set M₁ := max m m₀
  set M₂ := M₁ + 1
  have hM₁ : m₀ ≤ M₁ := le_max_right _ _
  have hM₁4 : 4 ≤ M₁ := (hN4 9).trans hM₁
  have hM₂4 : 4 ≤ M₂ := by linarith
  set F : ℝ → ℕ → M → C₇ := fun t k => conjugatedGauge
    (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile t)) u q (G k) (v k)
  have hF : ∀ t k, ContMDiff I 𝓘(ℝ, C₇) ∞ (F t k) := fun t k =>
    contMDiff_conjugatedGauge _ hu hq (hG k) (hG1 k) (h.contMDiff_config k)
  set P : ℕ → ℕ → M → ℝ := fun i j x => ‖((F M₂ i x - F M₂ j x,
    fun l => frameDeriv (stretchFrame V τ (cappedProfile M₂) e) l
      (fun z => F M₂ i z - F M₂ j z) x) : C₇ × (Fin 3 → C₇))‖ ^ 2
  set μ := frameVolume (stretchFrame V τ (cappedProfile M₂) e)
  have hP : ∀ i j, Integrable (P i j) μ := fun i j =>
    integrable_norm_jet_sq (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile M₂))
      ((hF M₂ i).sub (hF M₂ j))
  -- the sets
  set ℓ₀ := neckLength m₀
  set ℓ₂ := neckLength M₂
  set R₀ := (stripDepth (N 4) - stripDepth (N 3)) / 2 with hR₀
  set R₂ := (stripDepth M₁ - stripDepth (N 4)) / 2 with hR₂
  set c₀ := ℓ₀ - (stripDepth (N 3) + stripDepth (N 4)) / 2 with hc₀
  set c₂ := ℓ₂ - (stripDepth (N 4) + stripDepth M₁) / 2 with hc₂
  set S₁ : ι × Bool → Set M := fun o => neckChart (Φ o.1) m₀ '' (A o.1 ''
    neckBox (sideSign o.2 * c₀ - R₀) (sideSign o.2 * c₀ + R₀))
  set S₂ : ι × Bool → Set M := fun o => neckChart (Φ o.1) M₂ '' (A o.1 ''
    neckBox (sideSign o.2 * c₂ - R₂) (sideSign o.2 * c₂ + R₂))
  set B : Option (ι × Bool ⊕ ι × Bool) → Set M := fun o =>
    o.elim (V ∩ τ ⁻¹' Icc (-(1 / (N 3 : ℝ))) (1 / N 3))ᶜ fun o => Sum.elim S₁ S₂ o
  have hdD : 0 < stripDepth (N 3) := by
    have := hdep (show 0 ≤ 3 by norm_num)
    linarith [h.nonneg, h.depth_le]
  have hℓ₀ : stripDepth m₀ ≤ ℓ₀ := stripDepth_le_neckLength (hN4 9)
  have hℓ₂ : stripDepth M₂ ≤ ℓ₂ := stripDepth_le_neckLength hM₂4
  have h12 : stripDepth M₁ ≤ stripDepth M₂ :=
    stripDepth_le_stripDepth (by linarith) (by linarith)
  have h34 := h.gap 3
  have h49 := hdep (show 4 ≤ 9 by norm_num)
  have hin₀ : ∀ (o : Bool), ∀ t ∈ Icc (sideSign o * c₀ - R₀) (sideSign o * c₀ + R₀),
      |t| < ℓ₀ ∧ ℓ₀ - |t| ≤ stripDepth (N 4) := fun o t ht => by
    refine ⟨abs_lt_of_side (by linarith) (by linarith) ht, ?_⟩
    cases o <;> simp only [sideSign] at ht <;> linarith [ht.1, ht.2, le_abs_self t, neg_abs_le t]
  have hin₂ : ∀ (o : Bool), ∀ t ∈ Icc (sideSign o * c₂ - R₂) (sideSign o * c₂ + R₂), |t| < ℓ₂ :=
    fun o t ht => abs_lt_of_side (by linarith) (by linarith) ht
  have hopen3 : IsOpen (V ∩ τ ⁻¹' Icc (-(1 / (N 3 : ℝ))) (1 / N 3))ᶜ :=
    (hU.isClosed_inter_preimage (one_div_le_one_div_of_le two_pos
      (by linarith [hN4 3]))).isOpen_compl
  have hBm : ∀ o, MeasurableSet (B o)
    | none => hopen3.measurableSet
    | some (Sum.inl o) => measurableSet_image_period hΦ o.1 fun t ht => (hin₀ o.2 t ht).1
    | some (Sum.inr o) => measurableSet_image_period hΦ o.1 fun t ht => hin₂ o.2 t ht
  -- the cover
  have hcover : (V ∩ τ ⁻¹' Icc (-(1 / M₁)) (1 / M₁))ᶜ ⊆ ⋃ o, B o := fun x hx => by
    by_cases h3 : x ∈ (V ∩ τ ⁻¹' Icc (-(1 / (N 3 : ℝ))) (1 / N 3))ᶜ
    · exact mem_iUnion.2 ⟨none, h3⟩
    rw [notMem_strip_iff, Classical.not_imp, not_lt] at h3
    obtain ⟨hxV, hx3⟩ := h3
    have hx1 : 1 / M₁ < |τ x| := notMem_strip_iff.1 hx hxV
    have hx4 : |τ x| < 1 / 4 := hx3.trans_lt
      (one_div_lt_one_div_of_lt four_pos (lt_of_le_of_lt (hN4 0)
        (Nat.cast_lt.2 (h.strictMono (show 0 < 3 by norm_num)))))
    obtain ⟨a, ha⟩ := hcov x hxV hx4
    rcases le_or_gt (1 / (N 4 : ℝ)) |τ x| with h4 | h4
    · obtain ⟨y, hy, rfl⟩ := (hΦ a).exists_neckChart_eq m₀ ha hx4
      rw [((hΦ a).neckChart_mem hy).2] at hx3 h4
      obtain ⟨o, ho⟩ := exists_sideSign (y 2)
      refine mem_iUnion.2 ⟨some (Sum.inl (a, o)), ?_⟩
      have h4' : ℓ₀ - stripDepth (N 4) ≤ |y 2| := not_lt.1 fun hlt =>
        (not_lt.2 h4) ((abs_neckTime_lt_iff (hN4 4) (hN (show 4 ≤ 9 by norm_num))).2 hlt)
      have h3' := (abs_neckTime_le_iff (hN4 3) (hN (show 3 ≤ 9 by norm_num))).1 hx3
      refine (hΦ a).mem_image_neckBox ?_ ?_ (mem_side ho ⟨by linarith, by linarith⟩)
      · cases o <;> simp only [sideSign] <;> linarith
      · cases o <;> simp only [sideSign] <;> linarith
    · obtain ⟨y, hy, rfl⟩ := (hΦ a).exists_neckChart_eq M₂ ha hx4
      rw [((hΦ a).neckChart_mem hy).2] at hx1 h4
      obtain ⟨o, ho⟩ := exists_sideSign (y 2)
      refine mem_iUnion.2 ⟨some (Sum.inr (a, o)), ?_⟩
      have h4' := ((abs_neckTime_lt_iff (hN4 4)
        (((hN (show 4 ≤ 9 by norm_num)).trans hM₁).trans (by linarith))).1 h4).le
      have h1' : ℓ₂ - stripDepth M₁ ≤ |y 2| := not_lt.1 fun hlt =>
        (not_lt.2 hx1.le) ((abs_neckTime_lt_iff hM₁4 (by linarith)).2 hlt)
      refine (hΦ a).mem_image_neckBox ?_ ?_ (mem_side ho ⟨by linarith, by linarith⟩)
      · cases o <;> simp only [sideSign] <;> linarith
      · cases o <;> simp only [sideSign] <;> linarith
  -- smallness on the sets
  have hframe : ∀ {S : Set M}, MeasurableSet S →
      S ⊆ (V ∩ τ ⁻¹' Icc (-(1 / m₀)) (1 / m₀))ᶜ → ∀ i j,
      ∫ x in S, P i j x ∂μ = ∫ x in S, ‖((F m₀ i x - F m₀ j x,
        fun l => frameDeriv (stretchFrame V τ (cappedProfile m₀) e) l
          (fun z => F m₀ i z - F m₀ j z) x) : C₇ × (Fin 3 → C₇))‖ ^ 2
        ∂frameVolume (stretchFrame V τ (cappedProfile m₀) e) := fun hS hSm i j =>
    hU.setIntegral_jet_sub_eq (by linarith [hN4 9]) (by linarith) hS hSm
      (p := fun z => F m₀ i z - F m₀ j z) (p' := fun z => F M₂ i z - F M₂ j z) fun x hx => by
        simp only [F, hU.conjugatedGauge_eq q _ _ (show (0 : ℝ) < m₀ by linarith [hN4 9])
          (show m₀ ≤ M₂ by linarith) hx]
  have hsmall : ∀ o, ∀ η > 0, ∃ K, ∀ i ≥ K, ∀ j ≥ K, ∫ x in B o, P i j x ∂μ ≤ η := by
    intro o η hη
    match o with
    | none =>
      obtain ⟨K, hK⟩ := h.exists_jet_le_off_strip hu hq hq1 hG hG1 hGg hη
      refine ⟨K, fun i hi j hj => (hframe hopen3.measurableSet ?_ i j).trans_le (hK i hi j hj)⟩
      exact compl_strip_subset (by linarith [hN4 3]) (hN (show 3 ≤ 9 by norm_num))
    | some (Sum.inl o) =>
      obtain ⟨K, hK⟩ := h.exists_jet_le_outer_band hu hΦ hUV hq hG hG1 hρ hread o.1
        (sideSign_eq o.2) hη
      refine ⟨K, fun i hi j hj => (hframe (hBm (some (Sum.inl o))) ?_ i j).trans_le (hK i hi j hj)⟩
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨h1, h2⟩ := hin₀ o.2 _ (mem_neckBox.1 hz).2.2
      have hys : A o.1 z ∈ slab ℓ₀ := by rwa [mem_slab, (hΦ o.1).apply_two]
      refine notMem_strip_iff.2 fun _ => lt_of_not_ge fun hle => ?_
      rw [((hΦ o.1).neckChart_mem hys).2, abs_neckTime_le_iff (hN4 9) le_rfl,
        (hΦ o.1).apply_two] at hle
      linarith [h.gap 4, hdep (show 5 ≤ 9 by norm_num)]
    | some (Sum.inr o) =>
      exact h.exists_jet_le_inner_band hu hΦ hUV hq hG hG1 hb hread' o.1 hM₁
        (show M₁ < M₂ by linarith) (sideSign_eq o.2) hη
  -- back to the parameters of the sequence
  have hopen : IsOpen (V ∩ τ ⁻¹' Icc (-(1 / M₁)) (1 / M₁))ᶜ :=
    (hU.isClosed_inter_preimage (one_div_le_one_div_of_le two_pos (by linarith))).isOpen_compl
  obtain ⟨K, hK⟩ := exists_le_of_cover hP (fun i j x => sq_nonneg _) hopen.measurableSet hBm hcover
    hsmall hε
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (h.tendsto.eventually_ge_atTop M₂)
  refine ⟨max K K₀, fun i hi j hj => ?_⟩
  have hopenm : IsOpen (V ∩ τ ⁻¹' Icc (-(1 / m)) (1 / m))ᶜ :=
    (hU.isClosed_inter_preimage (one_div_le_one_div_of_le two_pos (by linarith))).isOpen_compl
  have hmM : m ≤ M₂ := by linarith [le_max_left m m₀]
  rw [← hU.setIntegral_jet_sub_eq (m := m) (n := M₂) (by linarith) hmM hopenm.measurableSet
    subset_rfl (p := fun z => f i z - f j z) (p' := fun z => F M₂ i z - F M₂ j z) fun x hx => ?_]
  · exact (setIntegral_mono_set (hP i j).integrableOn (ae_of_all _ fun x => sq_nonneg _)
      (compl_strip_subset (by linarith) (le_max_left m m₀)).eventuallyLE).trans
      (hK i (le_of_max_le_left hi) j (le_of_max_le_left hj))
  · have hx' : x ∈ (V ∩ τ ⁻¹' Icc (-(1 / M₂)) (1 / M₂))ᶜ := compl_strip_subset (by linarith) hmM hx
    simp only [hf, F, hU.conjugatedGauge_eq q _ _ (show (0 : ℝ) < M₂ by linarith)
      (hK₀ i (le_of_max_le_right hi)) hx', hU.conjugatedGauge_eq q _ _
      (show (0 : ℝ) < M₂ by linarith) (hK₀ j (le_of_max_le_right hj)) hx']

/-- **The tails**: deep in the necks the conjugated gauge images are the constant solution up to
uniformly small energy. -/
theorem IsUnitarySequence.exists_tail_le (h : IsUnitarySequence hU Φ A r D δ N n v g W θ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hΦ : ∀ a, IsNeckCoordinates he u (U a) τ (Φ a) (L a) (A a)) (hUV : ∀ a, U a ⊆ V)
    (hcov : ∀ x ∈ V, |τ x| < 1 / 4 → ∃ a, x ∈ U a)
    (hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q)
    (hG : ∀ k, ContMDiff I 𝓘(ℝ, ℂ) ∞ (G k)) (hG1 : ∀ k x, ‖G k x‖ = 1)
    {b : ℝ} (hb : 1 / (N 4 : ℝ) < b)
    (hread' : ∀ a k (t : ℝ) (y : Fin 3 → ℝ), y ∈ slab (neckLength t) →
        |neckTime (cappedProfile t) (y 2)| < b →
        flatReading he u (conjugatedGauge
            (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile t)) u q (G k) (v k))
            (neckChart (Φ a) t y) =
          addReference r (readingUnitaryField he u r (neckChart (Φ a) t) (v k)) y)
    {f : ℕ → M → C₇} (hf : ∀ k, f k = conjugatedGauge
      (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (n k))) u q (G k) (v k))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t > 0, ∀ᶠ k in atTop, ∫ x in {x ∈ V | |τ x| < t},
      ‖((f k x - (((2 * √r : ℝ) : ℍ[ℝ]), 0),
        fun l => frameDeriv (stretchFrame V τ (cappedProfile (n k)) e) l
          (fun z => f k z - (((2 * √r : ℝ) : ℍ[ℝ]), 0)) x) : C₇ × (Fin 3 → C₇))‖ ^ 2
        ∂frameVolume (stretchFrame V τ (cappedProfile (n k)) e) ≤ ε := by
  have _ := Fintype.ofFinite ι
  obtain ⟨C, hC0, hC⟩ := hU.exists_setIntegral_band_le hu.1 hu.2
  set dt : ι → ℝ := fun a => |LinearMap.det (A a : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))|
  choose T₀ hT₀ using fun a => h.tail a
    (ε / ((Fintype.card ι + 1) * (C * dt a + 1))) (by positivity)
  obtain ⟨Tm, hTm⟩ := Finite.exists_le T₀
  obtain ⟨M₂, hM₂T, hM₂N⟩ := ((tendsto_stripDepth.eventually_ge_atTop Tm).and
    (eventually_ge_atTop (N 4 : ℝ))).exists
  have hN4 : (4 : ℝ) ≤ N 4 := by exact_mod_cast h.four_le 4
  have hM₂4 : 4 ≤ M₂ := hN4.trans hM₂N
  have hD : D < stripDepth M₂ := by
    have h1 := stripDepth_le_stripDepth (by linarith : (0 : ℝ) < N 4) hM₂N
    linarith [h.depth_le, h.gap 0, h.gap 1, h.gap 2, h.gap 3]
  refine ⟨1 / M₂, by positivity, (h.tendsto.eventually_ge_atTop M₂).mono fun k hk => ?_⟩
  set ℓ := neckLength (n k)
  set hek := hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (n k))
  set c₀ : M → C₇ := fun _ => (((2 * √r : ℝ) : ℍ[ℝ]), 0)
  set p : M → C₇ := fun z => f k z - c₀ z
  have hp : ContMDiff I 𝓘(ℝ, C₇) ∞ p := by
    simp only [p, hf]
    exact (contMDiff_conjugatedGauge hek hu hq (hG k) (hG1 k) (h.contMDiff_config k)).sub
      contMDiff_const
  set T := ℓ - stripDepth M₂
  have hTℓ : stripDepth M₂ ≤ ℓ := (stripDepth_le_stripDepth (by linarith) hk).trans
    (stripDepth_le_neckLength (hM₂4.trans hk))
  have hTlt : T < ℓ := by linarith [h.nonneg]
  set B : ι → Set M := fun a => {x ∈ U a | |τ x| < 1 / 4 ∧
    arcLength (cappedProfile (n k)) (τ x) ∈ Icc (-T) T}
  have hopen : IsOpen {x ∈ V | |τ x| < 1 / M₂} :=
    hU.contMDiffOn.continuousOn.abs.isOpen_inter_preimage hU.isOpen isOpen_Iio
  have hBm : ∀ a, MeasurableSet (B a) := fun a => by
    have hU4 : IsOpen {x ∈ U a | |τ x| < 1 / 4} := (hΦ a).isOpen_neck
    have hc : ContinuousOn (fun x => arcLength (cappedProfile (n k)) (τ x))
        {x ∈ U a | |τ x| < 1 / 4} :=
      (contDiff_arcLength (isNeckProfile_cappedProfile (n k))).continuous.comp_continuousOn
        (hU.contMDiffOn.continuousOn.mono fun x hx => hUV a hx.1)
    obtain ⟨Z, hZ, hZeq⟩ := continuousOn_iff_isClosed.1 hc (Icc (-T) T) isClosed_Icc
    have : B a = Z ∩ {x ∈ U a | |τ x| < 1 / 4} := by
      rw [← hZeq]
      ext x
      simp only [B, mem_ofPred_eq, mem_inter_iff, mem_preimage]
      tauto
    rw [this]
    exact hZ.measurableSet.inter hU4.measurableSet
  have hsub : {x ∈ V | |τ x| < 1 / M₂} ⊆ ⋃ a, B a := fun x hx => by
    have h4 : |τ x| < 1 / 4 := hx.2.trans_le (one_div_le_one_div_of_le four_pos hM₂4)
    obtain ⟨a, ha⟩ := hcov x hx.1 h4
    obtain ⟨y, hy, rfl⟩ := (hΦ a).exists_neckChart_eq (n k) ha h4
    refine mem_iUnion.2 ⟨a, ha, h4, ?_⟩
    rw [(hΦ a).arcLength_neckChart hy]
    have hy2 := hx.2
    rw [((hΦ a).neckChart_mem hy).2, abs_neckTime_lt_iff hM₂4 hk] at hy2
    exact abs_le.1 hy2.le
  refine (setIntegral_le_sum (integrable_norm_jet_sq hek hp) (fun x => sq_nonneg _)
    hopen.measurableSet hBm hsub).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (ε / (Fintype.card ι + 1)) fun a _ => ?_).trans ?_
  swap
  · rw [nsmul_eq_mul, Finset.card_univ, mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  refine ((hC _ _ _ _ (hΦ a) (hUV a) (n k) (-T) T (by linarith) hTlt p hp).1).trans ?_
  have hK : IsCompact (A a '' neckBox (-T) T) := isCompact_Icc.image (A a).continuous
  have hKs : ∀ y ∈ A a '' neckBox (-T) T, |y 2| ≤ T := by
    rintro _ ⟨z, hz, rfl⟩
    rw [(hΦ a).apply_two]
    exact abs_le.2 (mem_neckBox.1 hz).2.2
  set O : Set (Fin 3 → ℝ) := {y | |y 2| < ℓ - D ∧ |neckTime (cappedProfile (n k)) (y 2)| < b}
  have hO : IsOpen O := (isOpen_lt (continuous_apply (2 : Fin 3)).abs continuous_const).inter
    (isOpen_lt ((contDiff_neckTime (isNeckProfile_cappedProfile (n k))).1.continuous.comp
      (continuous_apply (2 : Fin 3))).abs continuous_const)
  have hKO : A a '' neckBox (-T) T ⊆ O := fun y hy => ⟨(hKs y hy).trans_lt (by linarith),
    (((abs_neckTime_le_iff hM₂4 hk).2 (hKs y hy)).trans
      (one_div_le_one_div_of_le (by linarith) hM₂N)).trans_lt hb⟩
  have hev : ∀ y ∈ O, (fun z => flatReading he u p (neckChart (Φ a) (n k) z)) =ᶠ[𝓝 y] W a k :=
    fun y hy => eventually_of_mem (hO.mem_nhds hy) fun z hz => by
      have hzs : z ∈ slab (neckLength (n k)) :=
        mem_slab.2 (hz.1.trans_le (by linarith [h.nonneg]))
      show flatReading he u p _ = _
      rw [show p = fun x => f k x - c₀ x from rfl, flatReading_sub, hf k,
        hread' a k (n k) z hzs hz.2, flatReading_const, (h.field_eq a k z hz.1).eq_of_nhds]
      simp [addReference]
  have hen : ∫ y in A a '' neckBox (-T) T,
      energyDensity (fun z => flatReading he u p (neckChart (Φ a) (n k) z)) y =
        dt a * neckEnergy (A a) (W a k) (-T) T := by
    rw [setIntegral_congr_fun hK.measurableSet fun y hy => show _ = energyDensity (W a k) y by
      simp only [energyDensity, (hev y (hKO hy)).eq_of_nhds, (hev y (hKO hy)).fderiv_eq]]
    exact setIntegral_linearImage (A a) measurableSet_Icc _
  rw [hen]
  have hT₀k : T₀ a ≤ ℓ := ((hTm a).trans hM₂T).trans hTℓ
  have hmono : neckEnergy (A a) (W a k) (-T) T ≤
      neckEnergy (A a) (W a k) (-(ℓ - T₀ a)) (ℓ - T₀ a) :=
    setIntegral_neckBox_mono ((continuous_energyDensity ((h.contDiff_field a k).of_le
      (by norm_num))).comp (A a).continuous) (fun y => energyDensity_nonneg _ _)
      (by linarith [hTm a]) (by linarith [hTm a])
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmono.trans (hT₀ a k hT₀k))
    (abs_nonneg _)) hC0).trans ?_
  rw [← mul_assoc, mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ ε * (Fintype.card ι + 1 : ℝ) := by positivity
  nlinarith

/-- **The subsequence**: monopoles of longer and longer necks with bounded curvature on the seams
have gauge images which, conjugated by one map to the unit quaternions fixing the direction on the
seams, converge with their derivatives off every strip and have uniformly small tails. -/
theorem exists_subseq_unitary_limit (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hU : IsCollar he u V τ) (hΦ : ∀ a, IsNeckCoordinates he u (U a) τ (Φ a) (L a) (A a))
    (hdisj : Pairwise (Function.onFun Disjoint U)) (hUV : ∀ a, U a ⊆ V)
    (hcov : ∀ x ∈ V, |τ x| < 1 / 4 → ∃ a, x ∈ U a)
    (hdense : ∀ a, Dense ((fun l : Fin 3 → ℝ => l 1) '' (L a : Set (Fin 3 → ℝ))))
    {r : ℝ} (hr : 0 < r) {η : ℝ → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ n, 4 ≤ n → ∀ x ∈ V, |τ x| < 1 / 4 → ∀ k, η n x
      ![flatField (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile n)) u (k + 1) x,
        flatField (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile n)) u (k + 2) x] =
        r * (Pi.single 0 1 : Fin 3 → ℝ) k)
    (hηeq : ∀ m n x, neckScale V τ (cappedProfile m) x = neckScale V τ (cappedProfile n) x →
      η m x = η n x)
    (hηL : ∀ n, 4 ≤ n → ∀ k : Fin 3, MemLp (fun x => η n x
      ![stretchFrame V τ (cappedProfile n) e (k + 1) x,
        stretchFrame V τ (cappedProfile n) e (k + 2) x]) 2
      (frameVolume (stretchFrame V τ (cappedProfile n) e)))
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {v : ℕ → M → C₇}
    (hv : ∀ k, ContMDiff I 𝓘(ℝ, C₇) ∞ (v k))
    (hsol : ∀ k x, seibergWittenAt (hU.isLocalFrameOn_stretchFrame
      (isNeckProfile_cappedProfile (n k))) u (η (n k)) x
        (v k x, fun i => frameDeriv (stretchFrame V τ (cappedProfile (n k)) e) i (v k) x) = 0)
    {E₀ : ℝ} (hE₀ : ∀ a k, ∫ x in {x ∈ U a | |τ x| < 1 / 4},
      ((‖(v k x).1‖ ^ 2 - 2 * normalBetaSq (direction he u x) (v k x).1) / 4 - r) ^ 2
        ∂frameVolume (stretchFrame V τ (cappedProfile (n k)) e) ≤ E₀) :
    ∃ (ψ : ℕ → ℕ) (g : ℕ → M → ℂ) (q : M → ℍ[ℝ]) (f : ℕ → M → C₇),
      StrictMono ψ ∧ (∀ k, ContMDiff I 𝓘(ℝ, ℂ) ∞ (g k)) ∧ (∀ k x, ‖g k x‖ = 1) ∧
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q ∧ (∀ x, normSq (q x) = 1) ∧
      (∃ t > 0, ∀ x ∈ V, |τ x| < t →
        star (q x) * imQ (direction he u x) * q x = imQ (direction he u x)) ∧
      (∀ k, f k = conjugatedGauge (hU.isLocalFrameOn_stretchFrame
        (isNeckProfile_cappedProfile (n (ψ k)))) u q (g k) (v (ψ k))) ∧
      (∀ k, ContMDiff I 𝓘(ℝ, C₇) ∞ (f k)) ∧
      (∀ m, 4 ≤ m → ∀ ε > 0, ∃ K, ∀ i ≥ K, ∀ j ≥ K,
        ∫ x in (V ∩ τ ⁻¹' Icc (-(1 / m)) (1 / m))ᶜ,
          ‖((f i x - f j x, fun l => frameDeriv (stretchFrame V τ (cappedProfile m) e) l
            (fun z => f i z - f j z) x) : C₇ × (Fin 3 → C₇))‖ ^ 2
            ∂frameVolume (stretchFrame V τ (cappedProfile m) e) ≤ ε) ∧
      ∀ ε > 0, ∃ t > 0, ∀ᶠ k in atTop, ∫ x in {x ∈ V | |τ x| < t},
        ‖((f k x - (((2 * √r : ℝ) : ℍ[ℝ]), 0),
          fun l => frameDeriv (stretchFrame V τ (cappedProfile (n (ψ k))) e) l
            (fun z => f k z - (((2 * √r : ℝ) : ℍ[ℝ]), 0)) x) : C₇ × (Fin 3 → C₇))‖ ^ 2
          ∂frameVolume (stretchFrame V τ (cappedProfile (n (ψ k))) e) ≤ ε := by
  obtain ⟨D, δ, N, ψ, g, W, θ, hψ, h⟩ := exists_isUnitarySequence hE hu hU hΦ hUV hcov hdense hr
    hη hηeq hηL hn hv hsol hE₀
  obtain ⟨q, G, ρ, b, hq, hq1, hqfix, hG, hG1, hρ, hb, hGg, hread, hread'⟩ :=
    h.exists_unitaryGauge hE hu hΦ hdisj hUV hcov
  refine ⟨ψ, G, q, fun k => conjugatedGauge (hU.isLocalFrameOn_stretchFrame
    (isNeckProfile_cappedProfile (n (ψ k)))) u q (G k) (v (ψ k)), hψ, hG, hG1, hq, hq1,
    ⟨1 / N 2, one_div_pos.2 (Nat.cast_pos.2 (by linarith [h.four_le 2])), hqfix⟩, fun k => rfl,
    fun k => contMDiff_conjugatedGauge _ hu hq (hG k) (hG1 k) (hv _),
    fun m hm ε hε => h.exists_jet_le_compl_strip hu hΦ hUV hcov hq hq1 hG hG1 hGg hρ hb hread
      hread' (fun k => rfl) hm hε,
    fun ε hε => h.exists_tail_le hu hΦ hUV hcov hq hG hG1 hb hread' (fun k => rfl) hε⟩

end SeibergWitten.Cylinder

end
