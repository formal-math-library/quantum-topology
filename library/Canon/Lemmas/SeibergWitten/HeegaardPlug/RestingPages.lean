/-
The pages of a holomorphic disc that come to rest.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeOverlap
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageArcs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.RestingSheets

/-!
# Resting pages

At each of its ends a holomorphic disc tends to a constant disc. Over the pages its surface has one
sheet for each point of the limit there, and these sheets come to rest.

## Main result

* `SeibergWitten.HeegaardPlug.DiscSetting.IsMotionMap.exists_areRestingSheets`: **the pages of a
  disc come to rest.**
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric
open SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Charts

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

/-- The only point of a tuple in a disc. -/
private theorem mem_points_of_onePoint {φ : OpenPartialHomeomorph S ℂ} {c : ℂ} {r : ℝ}
    {q : SymmetricProductSpace S g} (hq : q ∈ onePoint φ c r g) :
    φ.symm (c + coordinate φ c r q) ∈ points q := by
  obtain ⟨t, h1, -⟩ := exists_points_eq_cons_coordinate hq rfl
  exact h1 ▸ Multiset.mem_cons_self _ _

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {φ : Fin g → OpenPartialHomeomorph S ℂ}
  {m : Fin g → ℂ} {ρ : Fin g → ℝ} {z : SymmetricProductSpace S g}

/-- The tuples near `z` have one point in each chart, near the point of `z`, and no other points. -/
private theorem ArePointCharts.eventually (h : ArePointCharts φ m ρ z) {U : Set S} (hU : IsOpen U)
    (hz : ∀ s ∈ points z, s ∈ U) : ∀ᶠ q in 𝓝 z,
      (∀ i, q ∈ onePoint (φ i) (m i) (ρ i) g) ∧ ∀ s ∈ points q, s ∈ U ∧
        ∃ i, (φ i).symm (m i + coordinate (φ i) (m i) (ρ i) q) = s := by
  let p (i : Fin g) (q : SymmetricProductSpace S g) : S :=
    (φ i).symm (m i + coordinate (φ i) (m i) (ρ i) q)
  have h1 (i : Fin g) : onePoint (φ i) (m i) (ρ i) g ∈ 𝓝 z :=
    (isOpen_onePoint (h.subset_target i)).mem_nhds (h.mem_onePoint i)
  have h2 (i : Fin g) : ContinuousAt (p i) z :=
    ContinuousAt.comp (g := (φ i).symm)
      ((φ i).continuousAt_symm (add_coordinate_mem (h.mem_onePoint i)).1)
      (continuousAt_const.add ((contMDiffOn_coordinate (h.mem_maximalAtlas i)
        (h.subset_target i)).contMDiffAt (h1 i)).continuousAt)
  have h3 : ∀ᶠ q in 𝓝 z, ∀ i j, i ≠ j → p i q ≠ p j q :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hij =>
      ((h2 i).ne_iff_eventually_ne (h2 j)).1 (h.injective.ne hij)
  have h4 : ∀ᶠ q in 𝓝 z, ∀ i, p i q ∈ U := eventually_all.2 fun i =>
    (h2 i).eventually (hU.mem_nhds (hz _ (mem_points_of_onePoint (h.mem_onePoint i))))
  filter_upwards [eventually_all.2 h1, h3, h4] with q h1 h3 h4
  refine ⟨h1, fun s hs => ?_⟩
  have h5 : Finset.univ.val.map (fun i => p i q) ≤ points q := by
    refine (Multiset.le_iff_subset (Finset.univ.nodup.map fun i j hij =>
      by_contra fun h => h3 i j h hij)).2 fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    exact mem_points_of_onePoint (h1 i)
  rw [← Multiset.eq_of_le_of_card_le h5 (by simp [card_points])] at hs
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hs
  exact ⟨h4 i, i, rfl⟩

end Charts

/-- Late places in another scale. -/
private theorem tendsto_add_mul (m : ℝ) {k : ℝ} (hk : 0 < k) (c x : ℝ) :
    Tendsto (fun z : ℂ => (m + k * z : ℂ)) (comap re (𝓝 x) ⊓ comap (fun z => c * z.im) atTop)
      (comap re (𝓝 (m + k * x)) ⊓ comap (fun z => c * z.im) atTop) := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_comap_iff.2 ?_⟩
  · refine (((tendsto_comap.mono_left inf_le_left).const_mul k).const_add m).congr fun z => ?_
    simp
  · refine ((tendsto_comap.mono_left inf_le_right).const_mul_atTop hk).congr fun z => ?_
    simp [mul_left_comm]

/-- The velocity of a curve in another scale. -/
private theorem eq_smul_of_mfderiv_eq {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {f f' : ℂ → ℝ × Y} {m k : ℝ}
    (hf : ∀ z : ℂ, f' (m + k * z) = f z) {z : ℂ} {h h' : ℍ[ℝ]} (h0 : h' ≠ 0)
    (h1 : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f' (m + k * z) (1 : ℂ) =
      tangentVector e (f' (m + k * z)) h')
    (h2 : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f z (1 : ℂ) = tangentVector e (f z) h) :
    h = k • h' := by
  obtain rfl : (fun z => f' (m + k * z)) = f := funext hf
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f' (m + k * z) := by
    by_contra h3
    refine h0 (injective_tangentVector he (h1.symm.trans ?_))
    rw [mfderiv_zero_of_not_mdifferentiableAt h3]
    simp [tangentVector]
    rfl
  have h4 := h3.hasMFDerivAt.comp z (f := fun z : ℂ => (m + k * z : ℂ))
    (((hasFDerivAt_id (𝕜 := ℝ) z).const_mul (k : ℂ)).const_add (m : ℂ)).hasMFDerivAt
  have h5 := tangentVector_smul_add_smul (e := e) (f' (m + k * z)) k 0 h' 0
  rw [smul_zero, add_zero, zero_smul, add_zero] at h5
  refine injective_tangentVector he (h2.symm.trans (Eq.trans ?_ h5.symm))
  have h6 : ((k : ℂ) • ContinuousLinearMap.id ℝ ℂ) 1 = k • (1 : ℂ) := by simp
  exact (DFunLike.congr_fun h4.mfderiv (1 : ℂ)).trans ((congrArg _ h6).trans
    ((map_smul (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f' (m + k * z)) k (1 : ℂ)).trans
      (congrArg (k • ·) h1)))

section Pages

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  (F : PlugField o ι a b c thin T L)

/-- The time of a point of the closed pages. -/
private theorem pagePoint_fst (ε : ℝ) (z : ℂ) (s : S) :
    (F.pagePoint ε z s).1 = (1 - 2 * ε) * z.im - F.height s := by
  simp only [PlugField.pagePoint, PlugField.pageMap, discMap, add_im, ofReal_im, im_ofReal_mul,
    zero_add]

/-- The points of the closed pages at the places of the disc. -/
private theorem pageMap_discPlace {ε μ : ℝ} (h : 1 - 2 * ε + 2 * μ ≠ 0) (z : ℂ) (s : S) :
    F.pageMap (narrowPoint ε μ (discPlace ε μ z, s)) = F.pagePoint ε z s := by
  refine congrArg F.pageMap (Prod.ext ?_ rfl)
  have h1 := ofReal_ne_zero.2 h
  simp only [narrowPoint, discPlace]
  rw [mul_div_cancel₀ _ h1]
  push_cast
  ring

/-- The function `h` of the pages is bounded off a tube about the short orbit. -/
private theorem exists_abs_height_le [CompactSpace M] (hT : 0 < T) {r : ℝ} (hr : 0 < r) :
    ∃ C, 0 ≤ C ∧ ∀ q ∈ F.page.source, r ≤ ‖F.winding (F.page q)‖ → |F.height q.1| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    F.contMDiff_winding.continuous.continuousOn
  have hT' : 0 < 2 * Real.pi / T := by positivity
  refine ⟨(|Real.log r| + |Real.log C|) / (2 * Real.pi / T), by positivity, fun q hq hrq => ?_⟩
  have h1 := hC _ (mem_univ (F.page q))
  rw [F.winding_page q hq, norm_exp_time] at hrq h1
  have h2 := (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)
  have h3 := (Real.log_le_log hr hrq).trans_eq (Real.log_exp _)
  rw [le_div_iff₀ hT', mul_comm, ← abs_of_pos hT', ← abs_mul]
  exact abs_le.2 ⟨by linarith [neg_abs_le (Real.log r), abs_nonneg (Real.log C)],
    by linarith [le_abs_self (Real.log C), abs_nonneg (Real.log r)]⟩

end Pages

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {n : ℕ}
  {F : PlugField o ι a b c thin T L} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {f : Fin g ⊕ Fin g → ℂ → ℂ}

/-- At each zero motions are normal and right sides are conormal. -/
private theorem normal_and_conormal (hD : IsPlugDiagram a b c T) {s : S}
    (R : RegularDisc p a b s x y u n)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} (hr : 0 < r) {E : Set ℂ} (hE : D.IsOverPages x₁ r E) {π : ℝ × M → ℂ}
    {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} (hm : D.IsMotionMap R.chart R.curve E π N N')
    {p : ℝ × M} (h0 : D.σ p.1 p.2 = 0) (v : Fin g → ℂ) :
    imQ (D.v p.1 p.2) * N p v = N p v * imQ (direction D.field.isFrame D.u p.2) ∧
      ∀ w w' : ℍ[ℝ], imQ (D.v p.1 p.2) * w = w * imQ (direction D.field.isFrame D.u p.2) →
        imQ (D.v p.1 p.2) * w' = w' * imQ (direction D.field.isFrame D.u p.2) →
          ⟪N' p v, star (normalVector D.field.frame D.σ p.1 p.2 w) * w'⟫ = 0 := by
  obtain ⟨hπ, -⟩ | ⟨-, hN, hN'⟩ := hm.exists_eq p
  · have h1 (ζ : ℂ) : equivRealProdCLM.symm (ζ.re, ζ.im) = ζ :=
      equivRealProdCLM.symm_apply_apply ζ
    obtain ⟨χ, h2, h3, h4, -, h5⟩ := exists_contDiff_tsupport_subset (n := ⊤)
      ((hE.isOpen.preimage equivRealProdCLM.symm.continuous).mem_nhds ((h1 (π p)).symm ▸ hπ))
    have h6 : ContDiff ℝ ∞ fun q => χ q • v := h4.smul contDiff_const
    have h7 (ζ : ℂ) (hζ : (ζ.re, ζ.im) ∈ tsupport fun q => χ q • v) : ζ ∈ E :=
      h1 ζ ▸ h2 (tsupport_smul_subset_left χ _ hζ)
    obtain ⟨η, _, -, -, k1, k2, -⟩ := hm.exists_field hD R.isWhitneyDisk R.isDiscChart
      R.isHolomorphicDisk R.isSectionOf hP hE h6 h3.smul_right h7
    obtain ⟨q, -, k3, k4, -⟩ := hm.exists_value hD R.isWhitneyDisk R.isDiscChart
      R.isHolomorphicDisk R.isSectionOf hP hE hr h6 h3.smul_right h7
    have k5 := (k2 p.1 p.2 h0).1
    have k6 := k4 p.1 p.2 h0
    simp only [Prod.mk.eta, h5, one_smul] at k5 k6
    exact ⟨k5 ▸ k1 p.1 p.2, k6 ▸ k3 p.1 p.2 h0⟩
  · simp [hN, hN']

/-- **The pages of a disc come to rest at its ends.** There is one sheet for each point of the limit
`z`, and the limits of the sheets are the lines of the pages through these points. -/
theorem DiscSetting.IsMotionMap.exists_areRestingSheets (hD : IsPlugDiagram a b c T) {s : S}
    (R : RegularDisc p a b s x y u n)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} (hr : 0 < r) {E : Set ℂ} (hE : D.IsOverPages x₁ r E) {π : ℝ × M → ℂ}
    {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} (hm : D.IsMotionMap R.chart R.curve E π N N')
    {ς : ℤˣ} {T₀ : ℝ} (hZE : ∀ z : ℂ, z.re ∈ Ioo 0 1 → T₀ ≤ ((ς : ℤ) : ℝ) * z.im →
      discPlace ε D.μ z ∈ E)
    {z : SymmetricProductSpace S g} (hz : ς = 1 ∧ z = y ∨ ς = -1 ∧ z = x)
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {Λ₀ : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hG : ConvergesAtEnd (fun q => ((Transverse.chartRep R.chart (complexStructurePath _)
      (CR.rep R.curve)).frameInChart z q).comp (G q)) Λ₀ ς) (hΛ₀ : ContinuousOn Λ₀ (Ioo 0 1))
    {σ₀ : M → ℍ[ℝ]} (hσ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ₀)
    (hσ : HasEnd D.field.frame σ₀ fun t => D.σ (((ς : ℤ) : ℝ) * t))
    {φ : Fin g → OpenPartialHomeomorph S ℂ} {m : Fin g → ℂ} {ρ : Fin g → ℝ}
    (hφ : ArePointCharts φ m ρ z) :
    let k₀ : ℝ := (1 - 2 * ε + 2 * D.μ) / (1 - 2 * ε)
    let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ).toContinuousLinearMap
    let w (i : Fin g) : ℂ := m i + coordinate (φ i) (m i) (ρ i) z
    let Q (i : Fin g) (ζ v : ℂ) : ℝ × M := F.pagePoint ε ζ ((φ i).symm v)
    let Λ (i : Fin g) (x : ℝ) : EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ] :=
      (fderiv ℝ (fun v => σ₀ (Q i x v).2) (w i)).comp ((fderiv ℝ (fun v =>
        coordinate (φ i) (m i) (ρ i) ((extChartAt 𝓘(ℝ, Fin g → ℂ) z).symm v))
          (extChartAt 𝓘(ℝ, Fin g → ℂ) z z)).comp ((Λ₀ (discPlace ε D.μ x).re).comp e))
    ∀ {h : Fin g → ℝ → ℍ[ℝ]}, (∀ i, ∀ x ∈ Ioo (0 : ℝ) 1,
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun ζ => Q i ζ (w i)) x (1 : ℂ) =
        tangentVector D.field.frame (Q i x (w i)) (h i x)) → ∀ {δ' : ℝ}, 0 < δ' → ∃ T₁,
      AreRestingSheets D.field.isFrame D.u (1 - 2 * ε) ((ς : ℤ) : ℝ) T₁
        (fun _ : Fin g => Icc δ' (1 - δ')) D.v D.domain D.σ
        (fun p => (-D.μ / (1 - 2 * ε) : ℝ) + k₀ * π p)
        (fun p => (N p).comp ((G ((π p).re, (π p).im)).comp e))
        (fun p => (N' p).comp ((G ((π p).re, (π p).im)).comp ((k₀ * I : ℂ) • e)))
        (fun _ : Fin g => Ioo 0 1) (fun _ => Icc δ' (1 - δ')) (fun i x => (Q i x (w i)).2) Λ
        (fun i x => (ContinuousLinearMap.mul ℝ ℍ[ℝ] (h i x)⁻¹).comp ((Λ i x).comp
          (I • .id ℝ (EuclideanSpace ℂ (Fin g)))))
        fun i ζ => Q i ζ (m i + coordinate (φ i) (m i) (ρ i)
          (stripForm u ((discPlace ε D.μ ζ).re, (discPlace ε D.μ ζ).im))) := by
  intro k₀ e w Q Λ h hh δ' hδ'
  have hε := hP.mem_Ioc
  have hμ0 := D.pos
  have hc₀ : 1 / 2 ≤ 1 - 2 * ε := by linarith [hε.2]
  have hc₁ : 0 < 1 - 2 * ε + 2 * D.μ := by linarith
  have hk : k₀ ∈ Icc (1 / 2) 2 := scale_mem_Icc hε.2 ⟨hμ0.le, by linarith [hE.mem_Ioc.2, hε.2]⟩
  have hk0 : 0 < k₀ := by linarith [hk.1]
  have hk₁ : (1 - 2 * ε) * k₀ = 1 - 2 * ε + 2 * D.μ := mul_div_cancel₀ _ (by linarith)
  have hq (z : ℂ) := add_mul_discPlace (ε := ε) (μ := D.μ) (by linarith) hc₁.ne' z
  have hq' (ζ : ℂ) := discPlace_add_mul (ε := ε) (μ := D.μ) (by linarith) hc₁.ne' ζ
  have hQ (z : ℂ) (s : S) := pageMap_discPlace F (ε := ε) hc₁.ne' z s
  have hF (x : S × ℝ) (hx : x ∈ F.page.source) (hx' : x.2 ∈ Ioo (1 + ε) (2 - ε)) :=
    (hP.isProductAt x hx hx').1
  obtain ⟨σ', hσ'⟩ : ∃ σ' : ℝ, σ' = ((ς : ℤ) : ℝ) := ⟨_, rfl⟩
  have him (z : ℂ) : z.im = k₀ * (discPlace ε D.μ z).im := by
    conv_lhs => rw [← hq z]
    rw [add_im, ofReal_im, im_ofReal_mul, zero_add]
  -- the points of the limit
  have hz0 : ∀ s ∈ points z, s ∈ (c.symm '' closedBall 0 1)ᶜ := by
    have h1 : z ∈ torus (range ∘ a) := by
      obtain ⟨h1, h2, h3, -⟩ := R.isWhitneyDisk
      obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := hz
      · exact h2 ⟨I, by simp⟩ rfl ▸ h3 ⟨I, by simp⟩ (by simp) (by simp)
      · exact h1 ⟨-I, by simp⟩ rfl ▸ h3 ⟨-I, by simp⟩ (by simp) (by simp)
    obtain ⟨p, hp, rfl⟩ := h1
    intro s hs hs'
    obtain ⟨i, rfl⟩ := mem_points_mk.1 hs
    exact disjoint_left.1 (hD.disjoint_lower i) (hp i)
      (image_mono (closedBall_subset_closedBall one_le_two) hs')
  have hK : IsClosed (c.symm '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn (c.continuousOn_symm.mono
      ((closedBall_subset_closedBall one_le_two).trans hD.closedBall_subset))).isClosed
  -- late tuples
  obtain ⟨T₁, hT₁, hlate⟩ : ∃ T₁, 0 ≤ T₁ ∧ ∀ ζ ∈ E, T₁ ≤ σ' * ζ.im →
      (∀ i, stripForm u (ζ.re, ζ.im) ∈ onePoint (φ i) (m i) (ρ i) g) ∧
        ∀ s ∈ points (stripForm u (ζ.re, ζ.im)), s ∈ (c.symm '' closedBall 0 1)ᶜ ∧
          ∃ i, (φ i).symm (m i + coordinate (φ i) (m i) (ρ i) (stripForm u (ζ.re, ζ.im))) = s := by
    have h1 := (R.tendsto_stripForm hz (l := comap (fun ζ => ((ς : ℤ) : ℝ) * ζ.im) atTop ⊓
      𝓟 (verticalStrip 0 1)) (mem_inf_of_right (mem_principal_self _))
        (tendsto_comap.mono_left inf_le_left)).eventually (hφ.eventually hK.isOpen_compl hz0)
    rw [eventually_inf_principal, (atTop_basis.comap _).eventually_iff] at h1
    obtain ⟨T₁, -, h2⟩ := h1
    exact ⟨max T₁ 0, le_max_right _ _, fun ζ hζ hT => h2 (show T₁ ≤ ((ς : ℤ) : ℝ) * ζ.im from
      hσ' ▸ (le_max_left _ _).trans hT) (hE.mem_strip hε ζ hζ)⟩
  obtain ⟨C, -, hC⟩ := exists_abs_height_le F (by linarith [hD.lt]) hr
  replace hC (ζ : ℂ) (hζ : ζ ∈ E) (s : S) (hs : s ∈ points (stripForm u (ζ.re, ζ.im))) :
      |F.height s| ≤ C := by
    obtain ⟨h1, -, h2⟩ := hE.mem_region ζ hζ s hs
    exact hC _ (F.mem_source_narrowPoint hε (x := (ζ, s)) ⟨hE.mem_Ioo ζ hζ, h1⟩).1 h2
  -- the points of the sheets
  let p (i : Fin g) (z' : ℂ) : ℝ × M := Q i z' (m i + coordinate (φ i) (m i) (ρ i)
    (stripForm u ((discPlace ε D.μ z').re, (discPlace ε D.μ z').im)))
  let A : ℝ := max T₀ (2 * T₁)
  have hA {z' : ℂ} (hT : A ≤ σ' * z'.im) : T₁ ≤ σ' * (discPlace ε D.μ z').im := by
    have h1 := (le_max_right _ _).trans hT
    rw [him] at h1
    by_contra! h2
    nlinarith [mul_lt_mul_of_pos_left h2 hk0, mul_le_mul_of_nonneg_right hk.2 hT₁]
  have hp (i : Fin g) (z' : ℂ) (hz' : z'.re ∈ Ioo 0 1) (hT : A ≤ σ' * z'.im) :
      discPlace ε D.μ z' ∈ E ∧ (p i z').1 = (1 - 2 * ε) * z'.im ∧ p i z' ∈ interior D.domain ∧
        D.σ (p i z').1 (p i z').2 = 0 ∧ π (p i z') = discPlace ε D.μ z' := by
    have h1 : discPlace ε D.μ z' ∈ E := hZE z' hz' (hσ' ▸ (le_max_left _ _).trans hT)
    obtain ⟨h2, h3⟩ := hlate _ h1 (hA hT)
    have h4 := mem_points_of_onePoint (h2 i)
    obtain ⟨h5, h6, -⟩ := hE.mem_region _ h1 _ h4
    have h7 := D.region_subset h6
    have h8 := (hE.isPageSection _ (hE.mem_Ioo _ h1) _ h4 h5 h7).1
    have h9 := hm.place_eq hE h1 h4
    rw [hQ] at h7 h8 h9
    refine ⟨h1, ?_, h7, h8, h9⟩
    rw [pagePoint_fst, F.height_eq_zero _ (h3 _ h4).1, sub_zero]
  -- late zeros
  let π' (p : ℝ × M) : ℂ := (-D.μ / (1 - 2 * ε) : ℝ) + k₀ * π p
  have hz' {q : ℝ × M} (hq₀ : q ∈ stripZeros D.σ π'
      (fun p => (N p).comp ((G ((π p).re, (π p).im)).comp e))
      (fun p => (N' p).comp ((G ((π p).re, (π p).im)).comp ((k₀ * I : ℂ) • e)))
      fun _ => Icc δ' (1 - δ')) : π q ∈ E ∧ (π' q).re ∈ Icc δ' (1 - δ') ∧
        ∃ s ∈ points (stripForm u ((π q).re, (π q).im)), F.pagePoint ε (π' q) s = q := by
    obtain ⟨-, j, b, h1, h2⟩ := hq₀
    obtain ⟨h3, s, hs, h4⟩ | ⟨-, hN, hN'⟩ := hm.exists_eq q
    · exact ⟨h3, h1, s, hs, by rw [← hQ, hq', h4]⟩
    · exact absurd h2 (by simp [hN, hN'])
  refine ⟨A, ?_⟩
  rw [← hσ']
  exact {
    continuousOn := fun i z' hz' => by
      obtain ⟨h1, -⟩ := hp i z' hz'.1 hz'.2
      obtain ⟨h2, -⟩ := hlate _ h1 (hA hz'.2)
      have h3 := (mdifferentiableAt_page F hε hF (hE.mem_Ioo _ h1) (hφ.mem_maximalAtlas i)
        (add_coordinate_mem (h2 i)).1
          (hE.mem_region _ h1 _ (mem_points_of_onePoint (h2 i))).1).1.continuousAt
      have h4 : Continuous (discPlace ε D.μ) := by
        unfold discPlace
        fun_prop
      have h5 : ContinuousAt (fun ζ : ℂ => coordinate (φ i) (m i) (ρ i) (stripForm u (ζ.re, ζ.im)))
          (discPlace ε D.μ z') :=
        ((contMDiffOn_coordinate (hφ.mem_maximalAtlas i) (hφ.subset_target i)).contMDiffAt
          ((isOpen_onePoint (hφ.subset_target i)).mem_nhds (h2 i))).continuousAt.comp
            (f := fun ζ : ℂ => stripForm u (ζ.re, ζ.im))
              (contMDiffAt_stripForm R.isHolomorphicDisk (hE.mem_strip hε _ h1)).continuousAt
      have h6 := h3.comp (f := fun z' => (discPlace ε D.μ z', m i + coordinate (φ i) (m i) (ρ i)
        (stripForm u ((discPlace ε D.μ z').re, (discPlace ε D.μ z').im))))
          (h4.continuousAt.prodMk (continuousAt_const.add (h5.comp h4.continuousAt)))
      exact (h6.congr (.of_forall fun z => hQ z _)).continuousWithinAt
    mem := fun i z' hz' hT => by
      obtain ⟨-, h1, h2, h3, h4⟩ := hp i z' hz' hT
      exact ⟨h1, h2, h3, (congrArg (fun ζ : ℂ => ((-D.μ / (1 - 2 * ε) : ℝ) : ℂ) + k₀ * ζ) h4).trans
        (hq z')⟩
    imQ_mul := fun i z' hz' hT b => (normal_and_conormal hD R hP hr hE hm
      (hp i z' hz' hT).2.2.2.1 _).1
    inner_eq_zero := fun i z' hz' hT b => (normal_and_conormal hD R hP hr hE hm
      (hp i z' hz' hT).2.2.2.1 _).2
    tendsto := fun i x hx => by
      intro l₀
      let m₀ : ℝ := D.μ / (1 - 2 * ε + 2 * D.μ)
      have h0 (z : ℂ) : m₀ + (k₀⁻¹ : ℝ) * z = discPlace ε D.μ z := by
        simp only [m₀, k₀, inv_div, discPlace, ofReal_div]
        ring
      have hs₀ : ((m₀ + k₀⁻¹ * x : ℝ) : ℂ) = discPlace ε D.μ x := by
        rw [← h0]
        push_cast
        rfl
      have hs₁ : m₀ + k₀⁻¹ * x = (discPlace ε D.μ x).re := by rw [← hs₀, ofReal_re]
      have hs₂ : m₀ + k₀⁻¹ * x ∈ Ioo 0 1 := by
        rw [hs₁, re_discPlace, ofReal_re]
        exact ⟨div_pos (by nlinarith [hx.1]) hc₁, (div_lt_one hc₁).2 (by nlinarith [hx.2])⟩
      have h1 := (tendsto_add_mul m₀ (inv_pos.2 hk0) σ' x).congr h0
      have h2 : ∀ᶠ z' in l₀, z'.re ∈ Ioo 0 1 ∧ A ≤ σ' * z'.im :=
        ((tendsto_comap.mono_left inf_le_left).eventually (Ioo_mem_nhds hx.1 hx.2)).and
          ((tendsto_comap.mono_left inf_le_right).eventually_ge_atTop A)
      have h3 := tendsto_add_mul (-D.μ / (1 - 2 * ε)) hk0 σ' (m₀ + k₀⁻¹ * x)
      have h4 : -D.μ / (1 - 2 * ε) + k₀ * (m₀ + k₀⁻¹ * x) = x := by
        have h4 := hq x
        rw [← hs₀] at h4
        exact_mod_cast h4
      rw [h4] at h3
      obtain ⟨k1, k2, h', k3, k4, k5⟩ := hm.tendsto_pages R hP hE hz hG hσ₀ hσ
        (hφ.mem_maximalAtlas i) (hφ.subset_target i) (hφ.mem_onePoint i)
        (s₀ := m₀ + k₀⁻¹ * x) (hΛ₀.continuousAt (Ioo_mem_nhds hs₂.1 hs₂.2)) (by
          rw [← hσ']
          filter_upwards [h3.eventually h2] with ζ hζ
          exact hq' ζ ▸ hZE _ hζ.1 (hσ' ▸ (le_max_left _ _).trans hζ.2))
      rw [← hσ'] at k1 k2 k5
      replace k1 := k1.comp h1
      replace k2 := k2.comp h1
      replace k5 := k5.comp h1
      simp only [Function.comp_def, hs₀, hQ] at k1 k2 k5
      rw [hs₁] at k2 k5
      have k6 : ∀ᶠ z' in l₀, π (p i z') = discPlace ε D.μ z' :=
        h2.mono fun z' h => (hp i z' h.1 h.2).2.2.2.2
      have k7 := Gauge.tendsto_clm_comp k2 (tendsto_const_nhds (x := e))
      have k8 := Gauge.tendsto_clm_comp k5 (tendsto_const_nhds (x := (k₀ * I : ℂ) • e))
      refine ⟨k1, k7.congr' (k6.mono fun z' h => ?_), ?_⟩
      · change _ = (N (p i z')).comp ((G ((π (p i z')).re, (π (p i z')).im)).comp e)
        rw [h]
        rfl
      · -- the velocity in the coordinate of the closed pages
        have k9 : h i x = k₀⁻¹ • h' := by
          refine eq_smul_of_mfderiv_eq D.field.isFrame (f' := fun ζ => F.pageMap (narrowPoint ε D.μ
            (ζ, (φ i).symm (w i)))) (m := m₀) (k := k₀⁻¹) (fun z => ?_) k3 ?_ (hh i x hx)
          · rw [h0]
            exact hQ z _
          · rw [h0, ← hs₀]
            exact k4
        have k10 : ((ContinuousLinearMap.mul ℝ ℍ[ℝ] h'⁻¹).comp ((Λ i x).comp
            ((k₀ * I : ℂ) • .id ℝ (EuclideanSpace ℂ (Fin g))))) =
            (ContinuousLinearMap.mul ℝ ℍ[ℝ] (h i x)⁻¹).comp ((Λ i x).comp
              (I • .id ℝ (EuclideanSpace ℂ (Fin g)))) := by
          refine ContinuousLinearMap.ext fun b => ?_
          change h'⁻¹ * Λ i x ((k₀ * I : ℂ) • b) = (h i x)⁻¹ * Λ i x (I • b)
          rw [k9, mul_smul, coe_smul, map_smul, smul_inv₀, inv_inv, mul_smul_comm, smul_mul_assoc]
        rw [← k10]
        refine k8.congr' (k6.mono fun z' h => ?_)
        change _ = (N' (p i z')).comp ((G ((π (p i z')).re, (π (p i z')).im)).comp
          ((k₀ * I : ℂ) • e))
        rw [h]
        rfl
    exists_abs_sub_le := ⟨C, fun q hq₀ => by
      obtain ⟨h1, -, s, hs, h2⟩ := hz' hq₀
      rw [← congrArg Prod.fst h2, pagePoint_fst, sub_sub_cancel]
      exact hC _ h1 s hs⟩
    exists_eq := fun q hq₀ hT => by
      obtain ⟨h1, h2, s, hs, h3⟩ := hz' hq₀
      have h7 := hA hT
      rw [show discPlace ε D.μ (π' q) = π q from hq' _] at h7
      obtain ⟨-, i, h9⟩ := (hlate _ h1 h7).2 s hs
      refine ⟨i, h2, ?_⟩
      change F.pagePoint ε (π' q) ((φ i).symm (m i + coordinate (φ i) (m i) (ρ i)
        (stripForm u ((discPlace ε D.μ (π' q)).re, (discPlace ε D.μ (π' q)).im)))) = q
      rw [show discPlace ε D.μ (π' q) = π q from hq' _, h9, h3] }

end SeibergWitten.HeegaardPlug
