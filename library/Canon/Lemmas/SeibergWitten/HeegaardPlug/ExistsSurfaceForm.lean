/-
One-forms relative to the surface of a disc exist.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsPositiveForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JoinedPages

/-!
# One-forms relative to the surface of a disc

A field that follows a holomorphic disc leads its edges to the zeros. If there is a barrier behind
the pages, then there is a one-form that vanishes on the surface of the disc, and whose derivative
is positive behind the pages: near the curves of the diagram we know such forms in the coordinates
of the lines, and elsewhere the barrier gives one.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isSurfaceForm`: **these one-forms exist.**
-/

open Filter Manifold Set SeibergWitten.MovingPath Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}

omit [T2Space M] [CompactSpace M] in
/-- The curves in the pages are near the edges, and move slowly. -/
private theorem AlignedField.curve_guide_le {thin : Set (S × ℝ)} {d : ℝ}
    {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {ε δ μ B κ ℓ : ℝ} {C : ℕ → ℝ}
    (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ) {j : Fin g ⊕ Fin g} {f : ℝ × ℝ → ℂ}
    (hf : IsEdge (zeroSign j) κ ℓ C (ν j) f) (hκ : 0 < κ) (s : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (μ - ℓ) 0) : |((N.guide j f).curve (s, t)).im| ≤ |C 1| * (μ - t) ∧
      ‖fderiv ℝ (N.guide j f).curve (s, t) (1, 0)‖ ≤ |C 1| := by
  have h0 : μ - t ∈ Ioo (-ℓ) ℓ := ⟨by linarith [ht.1, ht.2], by linarith [ht.1]⟩
  constructor
  · rw [N.curve_guide hμ j f s (by linarith [ht.2])]
    simpa [abs_of_pos (by linarith [ht.2] : 0 < μ - t)] using hf.abs_im_le hκ s h0
  · have h1 : (N.guide j f).curve =ᶠ[𝓝 (s, t)] fun x => f (x.1, μ - x.2) := by
      filter_upwards [continuous_snd.continuousAt.eventually_lt_const ht.2] with x hx
      exact N.curve_guide hμ j f x.1 (hx.le.trans (by positivity))
    have h2 : DifferentiableAt ℝ f (s, μ - t) :=
      (hf.contDiffOn.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨mem_univ _, h0⟩)).differentiableAt (by simp)
    have h3 : HasFDerivAt (fun x : ℝ × ℝ => (x.1, μ - x.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_sub μ)
    have h4 := h2.hasFDerivAt.comp (s, t) h3
    calc _ = ‖fderiv ℝ f (s, μ - t) (1, 0)‖ := by
          rw [(h4.congr_of_eventuallyEq h1).fderiv]
          simp
      _ ≤ ‖fderiv ℝ f (s, μ - t)‖ * ‖((1, 0) : ℝ × ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 1 f (s, μ - t)‖ := by simp [norm_iteratedFDeriv_one]
      _ ≤ C 1 * Real.exp (-κ * |s|) := hf.norm_iteratedFDeriv_le 0 s _ h0
      _ ≤ |C 1| := (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (abs_nonneg _)
          (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg s])))

/-- **One-forms relative to the surface of a disc** exist if there is a barrier. -/
theorem exists_isSurfaceForm {δ₀ κ ℓ : ℝ} (hw : 0 < w) (hδ₀ : 0 < δ₀)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j))
    (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) :
    ∃ d₀, ∀ d ≥ d₀, ∀ (H : Handle w d) (thin : Set (S × ℝ)) (F : PlugField o ι a b c thin T L)
      (A : Set M) (ε δ B r δ₁ ℓ₁ κ₁ k : ℝ)
      (φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M), ε ∈ Ioo 0 (1 / 4) →
      δ ∈ Ioc 0 (1 / 4) → δ ≤ δ₀ → H.radius (d + 1) + 1 ≤ B →
      (∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
        F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) →
      δ₁ ∈ Ioc 0 δ₀ → (∀ j, ∀ z : ℂ, |z.im| < δ₁ → F.height (P j z) = 0) → 0 < ℓ₁ → 0 < κ₁ →
      0 < k →
      ∃ η₁ > 0, ∀ η ∈ Ioc 0 η₁, ∃ C₁, ∃ ℓ₂ > 0, ∀ ℓ' ∈ Ioc 0 ℓ₂, ∃ C₂ > 0, ∀ᶠ μ in 𝓝[>] 0,
        ∀ (N : AlignedField F A H P ν ε δ μ B) (e : ℝ → ℝ) (m : Fin g ⊕ Fin g → ℝ → ℝ) (h : M → ℝ)
          (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
          (f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (K : ℝ) (q : ℂ → SymmetricProductSpace S g)
          (G : ℝ → ExactField o), N.IsBarrier r δ₁ ℓ₁ φ κ₁ (k * μ) C₁ e m h β →
        (∀ j, IsEdge (zeroSign j) κ (2 * ℓ) C (ν j) (f j)) →
        let ξ j := (N.guide j (f j)).curve
        N.IsGuided K κ ℓ η q G ξ (fun j => curlField (N.edgeForm η j (f j))) →
        ∃ γ > 0, ∃ (φ' : ℝ → M → ℝ) (α : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ),
          N.IsSurfaceForm G (N.back r ℓ' φ) (N.surface q ξ ∪ N.planes (H.radius 1)) δ₁ ℓ' C₂ γ ξ
            φ' α := by
  have key {p : ℝ → Prop} : (∃ x > 0, ∀ y ∈ Ioc 0 x, p y) ↔ ∀ᶠ y in 𝓝[>] 0, p y :=
    mem_nhdsGT_iff_exists_Ioc_subset.symm
  obtain ⟨d₀, hform⟩ := exists_isPositiveAt_isJoinedForm (M := M) (o := o) (ι := ι) (c := c)
    (T := T) (L := L) hw hδ₀ hP hκ hℓ C
  refine ⟨max d₀ 3, fun d hd H thin F A ε δ B r δ₁ ℓ₁ κ₁ k φ hε hδ hδδ₀ hB hF hδ₁ hh hℓ₁ hκ₁ hk =>
    ?_⟩
  have hd0 : 0 < d := by linarith [(le_max_right d₀ 3).trans hd]
  have hν (j) : IsSqueeze w δ (P j) (ν j) := (hP j).2.mono hδδ₀
  have hB0 : H.radius 0 < B := by
    linarith [H.strictMono_radius (by linarith : (0 : ℝ) < d + 1)]
  obtain ⟨B₁, -, hform⟩ := hform d ((le_max_left _ _).trans hd) H thin F A ε δ B r δ₁ ℓ₁ κ₁ k φ hε
    hδ hδδ₀ hB (fun q hq hq2 => (hF q hq hq2).1) hℓ₁ hk
  obtain ⟨k₀, hk₀, hcol⟩ := exists_collarHeight_mem hδ.1 hν H
  obtain ⟨M₁, hweight⟩ := AlignedField.exists_abs_collarWeight_le (F := F) (A := A) (ε := ε)
    (B := B) (H := H) hδ.1 hν B₁
  obtain ⟨⟨κ₂, hκ₂⟩, hκ₂'⟩ := Finite.exists_ge fun j => (⟨k₀ j, hk₀ j⟩ : Ioi (0 : ℝ))
  replace hκ₂' (j) : κ₂ ≤ k₀ j := hκ₂' j
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j, (η * k₀ j) ^ 2 < κ₁ := by
    refine eventually_all.2 fun j => Tendsto.eventually_lt_const (v := (0 * k₀ j) ^ 2)
      (by simpa using hκ₁) (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
    exact (tendsto_id.mul_const (k₀ j)).pow 2
  refine key.2 ?_
  filter_upwards [hform, hsmall, self_mem_nhdsWithin] with η ⟨C₁, C₄, _, k₁, hk₁₀, hform⟩ hηκ hη
  replace hη : 0 < η := hη
  have small {x : ℝ} (hx : 0 < x) : ∀ᶠ y in 𝓝[>] (0 : ℝ), 8 * y < x := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < x / 8)] with y hy
    linarith [hy.2]
  have hη2 : 0 < η * κ₂ := mul_pos hη hκ₂
  have hC1 : 0 < 2 * (|C 1| + 1) := by positivity
  refine ⟨C₁, key.2 ?_⟩
  filter_upwards [hform, small hℓ, small (x := 1 / 4) (by norm_num), small (div_pos hη2 hC1),
    self_mem_nhdsWithin] with ℓ' hform h8 h9 h10 hℓ'
  replace hℓ' : 0 < ℓ' := hℓ'
  rw [lt_div_iff₀ hC1] at h10
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, M₀ = δ₁ ^ 2 + 8 / (k₁ * ℓ') + |M₁| + |C 1| := ⟨_, rfl⟩
  refine ⟨max (1600 * (1 + δ₁ ^ 2 / κ₁) * k₁)
    (20 * (1 + M₀) ^ 2 * (1 + 1 / (η * κ₂ / 2) ^ 2 + 1 / w ^ 2)), lt_max_of_lt_left (by positivity),
    ?_⟩
  filter_upwards [hform, hcol, hweight, small hℓ', small (div_pos hη2 hC1), self_mem_nhdsWithin]
    with μ hform hcol hweight hμℓ hμC hμ N e m h β f K q G hb hf ξ hG
  replace hμ : 0 < μ := hμ
  rw [lt_div_iff₀ hC1] at hμC
  obtain ⟨hb', hD, hA, hS, φ', α, hJ, γ, hγ, hγ'⟩ := hform N e m h β f K q G hb hf hG
  have hN (j) := N.isNeck hδ.1 j
  have hεℓ : ε + 2 * (2 * ℓ') < 1 / 2 := by linarith [hε.2]
  have hℓ'' : ℓ' < 2 * ℓ' := by linarith
  have h11 : μ + 2 * ℓ' < 2 * ℓ := by linarith
  have h12 (j) : N.height j 0 = k₀ j := (hcol j _ (hN j)).2.1
  have h13 (j) : η * κ₂ ≤ η * N.height j 0 :=
    (mul_le_mul_of_nonneg_left (hκ₂' j) hη.le).trans_eq (by rw [h12])
  have hM₀ℓ : 0 < 8 / (k₁ * ℓ') := by positivity
  have h14 (s x) : N.field x ⬝ᵥ N.field x ≤ 2 * ((G s).field x ⬝ᵥ (G s).field x) :=
    hG.dotProduct_self_le s x
  refine ⟨γ, hγ, φ', α, hJ.smooth_function, hJ.smooth_form, ?_, ?_, hγ', fun j s t ht z v hz => ?_,
    fun j s t ht z v hz => ?_⟩
  · obtain ⟨K', hK'⟩ := hJ.exists_abs_le
    refine ⟨|K'| * 2, fun s x => (hK' s x).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self K') (h14 s x) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      (abs_nonneg _)
  · obtain ⟨K', hK'⟩ := hJ.exists_isBoundedBy
    refine ⟨|K'| * √2, fun s x => (hK' s x).trans ?_⟩
    rw [mul_assoc, ← Real.sqrt_mul zero_le_two]
    exact mul_le_mul (le_abs_self K') (Real.sqrt_le_sqrt (h14 s x)) (Real.sqrt_nonneg _)
      (abs_nonneg _)
  · have h15 := hJ.sq_le_apply hδ₁.2 hP hb' hμ (mul_pos hk₁₀ hμ) hη hℓ'' hεℓ hD hF hh
      hA hS hd0 hB0 hδδ₀ hf h11 (by linarith) hκ₁
      (fun j => (h12 j ▸ hηκ j).le) (fun j s t ht => by
        have h16 := (N.curve_guide_le hμ (hf j) hκ s (t := t) ⟨by linarith [ht.1], ht.2⟩).1
        have h17 : |C 1| * (μ - t) ≤ |C 1| * (2 * μ) :=
          mul_le_mul_of_nonneg_left (by linarith [ht.1]) (abs_nonneg _)
        linarith [h13 j]) j s t ht z v hz
    have h16 := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h15) (by positivity)
    refine h15.trans (mul_le_mul_of_nonneg_right ?_ h16)
    rw [← mul_assoc, mul_assoc _ μ μ, ← sq]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg μ)
  · refine (hJ.abs_le hδ₁.2 hP hb' hμ (mul_pos hk₁₀ hμ) hη hℓ' hℓ'' hεℓ hD
      (fun q hq hq2 => (hF q hq hq2).1) hd0 hδδ₀ hf h11 hκ₁ (fun j => (h12 j ▸ hηκ j).le) (M₀ := M₀)
      (half_pos hη2) (fun j => by linarith [h13 j]) (fun y hy => ?_)
      (fun j t ht => ⟨?_, ?_⟩) (fun j s t ht => ?_) j s t ht z v hz).trans ?_
    · have h15 := (hb.square_le y).trans (sq_le_sq' (abs_lt.1 hy).1.le (abs_lt.1 hy).2.le)
      linarith [abs_nonneg M₁, abs_nonneg (C 1)]
    · rw [hb.factor_eq j t (by linarith [ht.2])]
      have h15 : 4 * μ / (4 * μ - t) / (2 * (k₁ * μ)) ≤ 8 / (k₁ * ℓ') := by
        have h16 : 0 < 4 * μ - t := by linarith [ht.2]
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h17 : 0 < k₁ * μ := mul_pos hk₁₀ hμ
        nlinarith [ht.2]
      linarith [sq_nonneg δ₁, abs_nonneg M₁, abs_nonneg (C 1)]
    · refine (hweight N j t ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans ?_
      linarith [sq_nonneg δ₁, le_abs_self M₁, abs_nonneg (C 1)]
    · have h16 := N.curve_guide_le hμ (hf j) hκ s (t := t)
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h17 : |C 1| * (μ - t) ≤ |C 1| * ℓ' :=
        mul_le_mul_of_nonneg_left (by linarith [ht.1]) (abs_nonneg _)
      exact ⟨by linarith, by linarith [sq_nonneg δ₁, abs_nonneg M₁]⟩
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end SeibergWitten.HeegaardPlug
