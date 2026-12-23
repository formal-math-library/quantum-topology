/-
Fields along the surface of a disc that are given in a chart are given in a sheet.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DualSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartProducts
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableCover

/-!
# Fields in a sheet of a disc

The surface of a holomorphic disc has charts which in the pages are the sheets of the disc, up to a
shift. Conormal spinors and normal fields that are given in the chart by functions in the pages are
given in the sheet by the same functions.

## Main results

* `SeibergWitten.HeegaardPlug.DiscSetting.IsSheetOn.isSheetField`: conormal spinors.
* `SeibergWitten.HeegaardPlug.DiscSetting.IsSheetOn.isDualField`: normal fields.
* `SeibergWitten.HeegaardPlug.HasDenseValues.exists_of_finite`,
  `SeibergWitten.HeegaardPlug.HasDenseDuals.exists_of_finite`: finitely many of them are nearly
  values of the linearised equation and of its adjoint, with one bound.
-/

open MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.LargeField
open SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ a₀ a₁ b₁ t : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ} (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t)
  {G₀ : ℂ × ℂ → ℂ × S} {f : ℂ → ℂ} {U : Set ℂ} {F₁ : ℂ → ℝ × M} {E k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {x : ℂ}
  {s : ℝ → M → ℍ[ℝ]}

namespace DiscSetting

/-- On the support of the function `f` the chart `F₁` with the frame `E` is the sheet with the
coordinates `G₀`, up to the shift `x`. -/
def IsSheetOn (G₀ : ℂ × ℂ → ℂ × S) (f : ℂ → ℂ) (F₁ : ℂ → ℝ × M) (E : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (x : ℂ) :
    Prop :=
  ∀ z : ℂ, z + x ∈ tsupport f → let G₁ (x : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε D.μ (G₀ x))
    (∀ᶠ y in 𝓝 z, F₁ y = G₁ (y + x, 0)) ∧ ∀ y : ℂ,
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ (z + x, 0) ((0 : ℂ), y) =
        tangentVector D.field.frame (G₁ (z + x, 0)) (E z y)

variable {D}

/-- Conormal spinors that are given in the chart are **given in the sheet**. -/
theorem IsSheetOn.isSheetField (hG : D.IsSheetOn G₀ f F₁ E x) (hU : IsOpen U)
    (hF : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F₁ U) (hk' : ∀ z ∈ U, ∀ (b : ℂ) (h : ℍ[ℝ]),
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z (1 : ℂ) = tangentVector D.field.frame (F₁ z) h →
        h * k' z b = imQ (D.v (F₁ z).1 (F₁ z).2) * derivMap D.field.frame D.σ (F₁ z) (E z b))
    (hf : ∀ z, z + x ∈ tsupport f → z ∈ U) (hs : IsTestField univ s)
    (hs0 : ∀ t y, D.σ t y = 0 → s t y ≠ 0 → ∃ z ∈ U, F₁ z = (t, y))
    (hsf : ∀ z ∈ U, s (F₁ z).1 (F₁ z).2 = k' z (f (z + x))) : D.IsSheetField G₀ f s := by
  refine ⟨hs, fun t y h0 hy => ?_, fun z hz h h' => ?_⟩
  · obtain ⟨z, hz, hzt⟩ := hs0 t y h0 hy
    have h1 := hsf z hz
    rw [hzt] at h1
    have h2 : z + x ∈ tsupport f := subset_tsupport f fun h => hy (by rw [h1, h, map_zero])
    exact ⟨z + x, h2, (hG z h2).1.self_of_nhds.symm.trans hzt⟩
  · intro G₁ h1 h2
    obtain ⟨z, rfl⟩ : ∃ y, y + x = z := ⟨z - x, sub_add_cancel z x⟩
    obtain ⟨h3, h4⟩ := hG z hz
    have hzU := hf z hz
    have h5 : F₁ z = G₁ (z + x, 0) := h3.self_of_nhds
    have h6 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun y => G₁ (y, 0)) (z + x)
        (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z) := by
      have h6 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ (z + x - x)
          (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z) := by
        rw [add_sub_cancel_right]
        exact ((hF.contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt (by simp)).hasMFDerivAt
      have h7 : Filter.Tendsto (fun y => y - x) (𝓝 (z + x)) (𝓝 z) := by
        simpa using (continuous_sub_right x).tendsto (z + x)
      refine (HasMFDerivAt.comp (g := F₁) (z + x) h6
        ((hasFDerivAt_id (𝕜 := ℝ) (z + x)).sub_const x).hasMFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [h7.eventually h3] with y hy
      rw [sub_add_cancel] at hy
      exact hy.symm
    rw [h6.mfderiv, ← h5] at h1
    rw [← h5, hsf z hzU, hk' z hzU _ h h1]
    congr 2
    refine injective_tangentVector D.field.isFrame (p := F₁ z) ?_
    rw [h5]
    exact (h4 _).symm.trans h2

/-- Normal fields whose products are given in the chart are **given in the sheet**. -/
theorem IsSheetOn.isDualField [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hG : D.IsSheetOn G₀ f F₁ E x) {K₁ : ℝ} {α : ℂ → ℝ}
    (hF : IsDualChart D.field.isFrame D.u D.v D.σ D.radius D.foot D.domain K₁ U F₁
      (fun z => (derivMap D.field.frame D.σ (F₁ z)).comp (E z)) k' α)
    (hs : IsTestField univ s)
    (hsn : ∀ t y, imQ (D.v t y) * s t y = s t y * imQ (direction D.field.isFrame D.u y))
    (hs0 : ∀ t y, D.σ t y = 0 → s t y ≠ 0 → (t, y) ∈ D.region)
    (hsf : ∀ (φ : ℝ → M → ℍ[ℝ]) (g : ℂ → ℂ), (Continuous fun p : ℝ × M => φ p.1 p.2) →
      (∀ z ∈ U, φ (F₁ z).1 (F₁ z).2 = derivMap D.field.frame D.σ (F₁ z) (E z (g z))) →
        curveIntegral D.field.frame D.σ D.foot (fun t y => ⟪s t y, φ t y⟫) =
          ∫ z, ⟪f (z + x), g z⟫) : D.IsDualField G₀ f 0 s := by
  classical
  refine ⟨hs, hsn, hs0, fun η h hη hη' hηh => ?_⟩
  have hS := D.isDiscSection.isCurveSetting
  have hn := contMDiff_direction D.field.isFrame D.u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : M) := dotProduct_direction_self D.field.isFrame D.u (hS.field_ne_zero y)
  let φ (t : ℝ) (y : M) : ℍ[ℝ] := alphaPart (D.v t y) (direction D.field.isFrame D.u y) (η t y)
  have hφ : IsTestField univ φ := by
    refine hη.of_eq_zero ?_ fun t y h => by simp [φ, alphaPart, h]
    have h1 : IsSmoothFunctionFamily fun t y =>
        imQ (D.v t y) * η t y * imQ (direction D.field.isFrame D.u y) :=
      isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ])
        (IsSmoothFunctionFamily.clm_comp (u := D.v) hS.contMDiff imQCLM) hη.1)
        (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hn))
    exact (IsSmoothFunctionFamily.sub hη.1 h1).const_smul (1 / 2)
  obtain ⟨g, -, hg, -⟩ := hF.exists_coordinates φ hφ
    (fun t y => imQ_mul_alphaPart (hS.dotProduct_self t y) (hn1 y))
    ((closure_minimal (fun p hp => mem_of_isTestField_spread hS.isRetraction hη' hp.1 fun h =>
      hp.2 (by simp [φ, alphaPart, h])) D.isClosed_region).trans
        (D.region_subset.trans interior_subset))
  have h1 := hsf φ (fun z => if z + x ∈ tsupport f then h (z + x) else g z) hφ.1.continuous
    fun z hz => by
      split_ifs with hzf
      · obtain ⟨h2, h3⟩ := hG z hzf
        have h4 := hηh _ hzf (E z (h (z + x))) (h3 _)
        rw [← h2.self_of_nhds] at h4
        have h5 := hS.isNormalSection.imQ_mul_derivMap (p := F₁ z) hn hS.contMDiff (hF.eq_zero z hz)
          (E z (h (z + x)))
        simp only [φ]
        rw [h4, alphaPart, h5, mul_assoc, imQ_mul_self_of_dotProduct_self (hn1 _), mul_neg_one,
          sub_neg_eq_add, ← two_smul ℝ, smul_smul]
        norm_num
      · exact hg z hz
  have h2 : curveIntegral D.field.frame D.σ D.foot (fun t y => ⟪s t y, η t y⟫) =
      ∫ z, ⟪f z, h z⟫ := by
    have h3 (t : ℝ) (y : M) : ⟪s t y, η t y⟫ = ⟪s t y, φ t y⟫ := by
      rw [real_inner_comm, ← inner_alphaPart_left (hS.dotProduct_self t y) (hn1 y) (hsn t y),
        real_inner_comm]
    simp only [h3, h1]
    rw [← integral_add_right_eq_self (fun z => ⟪f z, h z⟫) x]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z + x ∈ tsupport f
    · simp only [if_pos hz]
    · simp only [image_eq_zero_of_notMem_tsupport hz, inner_zero_left]
  rw [h2, sub_self, abs_zero, zero_mul]

end DiscSetting

variable [MeasurableSpace M] [BorelSpace M] {N₀ : Set (ℂ × ℂ)} {J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
  {S₀ : Set (ℂ → ℂ)} {δ' : ℝ}

/-- One bound for finitely many conormal spinors in a sheet. -/
theorem HasDenseValues.exists_of_finite (h : HasDenseValues F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X)
    (hG : IsSheetChart q N₀ G₀ J₀) (hS₀ : S₀.Finite)
    (hf : ∀ f ∈ S₀, IsPlaneTest {z | (z, 0) ∈ N₀} f ∧ ∀ z ∈ tsupport f,
      (G₀ (z, 0)).1 ∈ verticalStrip 0 1 ∧ (points (q (G₀ (z, 0)).1)).Nodup ∧
        c.symm 0 ∉ points (q (G₀ (z, 0)).1)) (hδ' : 0 < δ') :
    ∃ K', 0 ≤ K' ∧ ∃ t₀ > 0, ∀ {t : ℝ} (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t), t ≤ t₀ →
      ∀ f ∈ S₀, ∀ s, D.IsSheetField G₀ f s → IsNearlyValue D.field.isFrame D.u D.v D.σ D.form
        D.spinor D.radius D.foot (curveRegion D.σ D.radius D.foot D.region) K' δ' s := by
  induction S₀, hS₀ using Set.Finite.induction_on with
  | empty => exact ⟨0, le_rfl, 1, one_pos, fun _ _ _ hf => hf.elim⟩
  | @insert f S₀ _ _ ih =>
    obtain ⟨K₁, hK₁, t₁, ht₁, h1⟩ := ih fun f hfS => hf f (mem_insert_of_mem _ hfS)
    obtain ⟨hf1, hf2⟩ := hf f (mem_insert _ _)
    obtain ⟨K₂, t₂, ht₂, h2⟩ := h N₀ G₀ J₀ f hG hf1 hf2 δ' hδ'
    have hK (K₀ : ℝ) (hK₀ : |K₀| ≤ max K₁ |K₂|) : K₀ ^ 2 ≤ max K₁ |K₂| ^ 2 :=
      sq_le_sq.2 (hK₀.trans (le_abs_self _))
    refine ⟨max K₁ |K₂|, hK₁.trans (le_max_left _ _), min t₁ t₂, lt_min ht₁ ht₂,
      fun D ht f' hf' s hs => ?_⟩
    rcases hf' with rfl | hf'
    · obtain ⟨η, w, h3, h4, h5, h6, h7, h8, h9⟩ :=
        h2 (D.ofLE (ht.trans (min_le_right _ _))) s ⟨hs.1, hs.2, hs.3⟩
      exact ⟨η, w, h3, h4, h5, h6, h7, h8.trans (hK _ (le_max_right _ _)), h9⟩
    · obtain ⟨η, w, h3, h4, h5, h6, h7, h8, h9⟩ := h1 D (ht.trans (min_le_left _ _)) f' hf' s hs
      exact ⟨η, w, h3, h4, h5, h6, h7,
        h8.trans (hK _ ((abs_of_nonneg hK₁).trans_le (le_max_left _ _))), h9⟩

/-- One bound for finitely many normal fields in a sheet. -/
theorem HasDenseDuals.exists_of_finite {m : ℕ} {G : Fin m → ℂ × ℂ → ℂ × S} {f : Fin m → ℂ → ℂ}
    (h : HasDenseDuals F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X G f) (hG : IsSheetChart q N₀ G₀ J₀)
    (hS₀ : S₀.Finite) (hf : ∀ f ∈ S₀, IsPlaneTest {z | (z, 0) ∈ N₀} f ∧ ∀ z ∈ tsupport f,
      (G₀ (z, 0)).1 ∈ verticalStrip 0 1 ∧ (points (q (G₀ (z, 0)).1)).Nodup ∧
        c.symm 0 ∉ points (q (G₀ (z, 0)).1)) (hδ' : 0 < δ') :
    ∃ K', 0 ≤ K' ∧ ∃ t₀ > 0, ∀ {t : ℝ} (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t), t ≤ t₀ →
      ∀ f₀ ∈ S₀, ∀ (s₀ : ℝ → M → ℍ[ℝ]) (s : Fin m → ℝ → M → ℍ[ℝ]), D.IsDualField G₀ f₀ 0 s₀ →
        (∀ i, D.IsDualField (G i) (f i) t (s i)) →
          IsNearlyDualValue D.field.isFrame D.u D.v D.σ D.form D.spinor D.radius D.foot s
            (curveRegion D.σ D.radius D.foot D.region) K' δ' s₀ := by
  induction S₀, hS₀ using Set.Finite.induction_on with
  | empty => exact ⟨0, le_rfl, 1, one_pos, fun _ _ _ hf => hf.elim⟩
  | @insert f₀ S₀ _ _ ih =>
    obtain ⟨K₁, hK₁, t₁, ht₁, h1⟩ := ih fun f hfS => hf f (mem_insert_of_mem _ hfS)
    obtain ⟨hf1, hf2⟩ := hf f₀ (mem_insert _ _)
    obtain ⟨K₂, t₂, ht₂, h2⟩ := h N₀ G₀ J₀ f₀ hG hf1 hf2 δ' hδ'
    have hK (K₀ : ℝ) (hK₀ : |K₀| ≤ max K₁ |K₂|) : K₀ ^ 2 ≤ max K₁ |K₂| ^ 2 :=
      sq_le_sq.2 (hK₀.trans (le_abs_self _))
    refine ⟨max K₁ |K₂|, hK₁.trans (le_max_left _ _), min t₁ t₂, lt_min ht₁ ht₂,
      fun D ht f' hf' s₀ s hs₀ hs => ?_⟩
    rcases hf' with rfl | hf'
    · have ht' := ht.trans (min_le_right _ _)
      obtain ⟨w, r, h3, h4, h5, h6, h7⟩ := h2 (D.ofLE ht') s₀ s ⟨hs₀.1, hs₀.2, hs₀.3, hs₀.4⟩
        fun i => ⟨(hs i).1, (hs i).2, (hs i).3, fun η h h8 h9 h10 => ((hs i).4 η h h8 h9 h10).trans
          (mul_le_mul_of_nonneg_right ht' (Real.sqrt_nonneg _))⟩
      exact ⟨w, r, h3, h4, h5, h6.trans (hK _ (le_max_right _ _)), h7⟩
    · obtain ⟨w, r, h3, h4, h5, h6, h7⟩ := h1 D (ht.trans (min_le_left _ _)) f' hf' s₀ s hs₀ hs
      exact ⟨w, r, h3, h4, h5,
        h6.trans (hK _ ((abs_of_nonneg hK₁).trans_le (le_max_left _ _))), h7⟩

end SeibergWitten.HeegaardPlug
