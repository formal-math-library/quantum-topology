/-
The sheets of a holomorphic disc near its edges, in a coordinate of the surface.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageGraph
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetChart

/-!
# Sheets in a coordinate of the surface

Near its edges a holomorphic disc has coordinates in which its sheets are parts of the plane. Far
away the sheets are graphs in a coordinate of the surface. We compare the two descriptions and the
linearised equations that belong to them.

## Main definition

* `SeibergWitten.HeegaardPlug.edgeCoord`: the distance from an edge as a coordinate.

## Main result

* `SeibergWitten.HeegaardPlug.IsSheetChart.pageMap_eq`: both descriptions of a sheet.
-/

open Complex Filter HeegaardFloer Manifold Set SymmetricProductSpace Topology
open SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The coordinates of the strip from the left edge for `σ = -1`, from the right one for `σ = 1`. -/
def edgeCoord (σ : ℝ) (z : ℂ) : ℂ := ⟨1 / 2 + σ * (1 / 2 - z.re), z.im⟩

theorem edgeCoord_edgeCoord {σ : ℝ} (hσ : σ ^ 2 = 1) (z : ℂ) :
    edgeCoord σ (edgeCoord σ z) = z := by
  apply Complex.ext
  · simp only [edgeCoord]
    linear_combination (z.re - 1 / 2) * hσ
  · rfl

theorem hasFDerivAt_edgeCoord (σ : ℝ) (z : ℂ) : HasFDerivAt (edgeCoord σ) (reSign (-σ)) z := by
  have h1 := (reSign (-σ)).hasFDerivAt (x := z) |>.const_add ((1 / 2 + σ / 2 : ℝ) : ℂ)
  refine h1.congr_of_eventuallyEq (.of_forall fun x => ?_)
  apply Complex.ext
  · simp [edgeCoord, reSign_apply]
    ring
  · simp [edgeCoord, reSign_apply]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {q : ℂ → SymmetricProductSpace S g} {N₀ : Set (ℂ × ℂ)} {G₀ : ℂ × ℂ → ℂ × S}
  {J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}

/-- Coordinates of a sheet in a coordinate of the surface. -/
private theorem IsSheetChart.exists_hasFDerivAt (h : IsSheetChart q N₀ G₀ J₀) {y₀ : S} {x : ℂ × ℂ}
    (hx : x ∈ N₀) (hxs : (G₀ x).2 ∈ (chartAt ℂ y₀).source) : ∃ A : ℂ →L[ℂ] ℂ,
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ y₀) (G₀ x).2 (A.restrictScalars ℝ) ∧
    ContDiffAt ℝ ∞ (fun x => ((G₀ x).1, chartAt ℂ y₀ (G₀ x).2)) x ∧ ∀ a : ℂ × ℂ,
      let D : ℂ × ℂ := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) G₀ x a
      fderiv ℝ (fun x => ((G₀ x).1, chartAt ℂ y₀ (G₀ x).2)) x a = (D.1, A D.2) := by
  have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ y₀) (G₀ x).2 :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y₀) hxs
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ y₀) (G₀ x).2 :=
    ⟨h1.1, (h1.2.restrict_scalars ℝ).of_le le_top⟩
  have h3 := h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hx)
  obtain ⟨A, hA⟩ := exists_hasMFDerivAt (h1.mdifferentiableAt (by simp))
  refine ⟨A, hA, (h3.fst.contDiffAt).prodMk (h2.comp x h3.snd).contDiffAt, fun a => ?_⟩
  have h4 := (h3.mdifferentiableAt (by simp)).hasMFDerivAt
  have h5 : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (Prod.fst : ℂ × S → ℂ) (G₀ x)
    (.fst ℝ ℂ ℂ) := hasMFDerivAt_fst _
  have h6 : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (Prod.snd : ℂ × S → S) (G₀ x)
    (.snd ℝ ℂ ℂ) := hasMFDerivAt_snd _
  have h7 := hasMFDerivAt_iff_hasFDerivAt.1 (h5.comp x h4)
  have h8 := hasMFDerivAt_iff_hasFDerivAt.1 (hA.comp x (h6.comp x h4))
  exact congrArg (· a) (h7.prodMk h8).fderiv

/-- The coefficient of order zero along a sheet of a disc near an edge, in terms of a complex linear
frame. -/
private theorem IsSheetChart.curveTerm_eq (h : IsSheetChart q N₀ G₀ J₀) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {y₀ : S} {O : Set ℂ} (hO : IsOpen O) {f k : ℂ → ℂ} {u : ℂ} (hu : u ≠ 0)
    (hG : ∀ z ∈ O, (z, 0) ∈ N₀ ∧ (G₀ (z, 0)).2 ∈ (chartAt ℂ y₀).source ∧
      (G₀ (z, 0)).1 = edgeCoord σ z ∧ chartAt ℂ y₀ (G₀ (z, 0)).2 = f (edgeCoord σ z) ∧
      DifferentiableAt ℂ f (edgeCoord σ z) ∧ DifferentiableAt ℝ k (edgeCoord σ z) ∧
      k (edgeCoord σ z) ≠ 0 ∧ ∀ y : ℂ, fderiv ℝ (fun x => ((G₀ x).1, chartAt ℂ y₀ (G₀ x).2)) (z, 0)
        ((0 : ℂ), u * y) = (0, k (edgeCoord σ z) * y)) {z : ℂ} (hz : z ∈ O) (b : ℂ) :
    let ζ := edgeCoord σ z
    curveTerm J₀ z b = -σ * ((I * fderiv ℝ k ζ 1 - fderiv ℝ k ζ I) / k ζ * b) := by
  intro ζ
  let H (x : ℂ × ℂ) : ℂ × ℂ := ((G₀ x).1, chartAt ℂ y₀ (G₀ x).2)
  obtain ⟨hzN, hzs, hG1, hG2, hf, hk, hk0, -⟩ := hG z hz
  obtain ⟨-, -, hH, -⟩ := h.exists_hasFDerivAt hzN hzs
  have hσ0 : σ ≠ 0 := fun h0 => by simp [h0] at hσ
  -- the derivative along the curve
  have h1 : HasFDerivAt (fun x : ℂ => H (x, 0)) ((fderiv ℝ H (z, 0)).comp (.inl ℝ ℂ ℂ)) z :=
    HasFDerivAt.comp (f := fun x : ℂ => (x, (0 : ℂ))) z (hH.differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_prodMk_left z 0)
  have h2 : HasFDerivAt (fun x : ℂ => (edgeCoord σ x, f (edgeCoord σ x))) _ z :=
    (hasFDerivAt_edgeCoord σ z).prodMk
      ((hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp z (hasFDerivAt_edgeCoord σ z))
  have h3 (a : ℂ) : fderiv ℝ H (z, 0) (a, 0) = (reSign (-σ) a, reSign (-σ) a * deriv f ζ) := by
    have h4 : (fun x : ℂ => H (x, 0)) =ᶠ[𝓝 z] fun x => (edgeCoord σ x, f (edgeCoord σ x)) := by
      filter_upwards [hO.mem_nhds hz] with x hx
      exact Prod.ext (hG x hx).2.2.1 (hG x hx).2.2.2.1
    have h5 := congrArg (· a) (h1.unique (h2.congr_of_eventuallyEq h4))
    simpa using h5
  have h4 : ∀ᶠ x in 𝓝 (z, 0), ∀ a, fderiv ℝ H x (J₀ x a) = I • fderiv ℝ H x a := by
    have h5 := (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hzN)).continuousAt.snd
    filter_upwards [h.isOpen.mem_nhds hzN,
      h5.preimage_mem_nhds ((chartAt ℂ y₀).open_source.mem_nhds hzs)] with x hx hxs a
    obtain ⟨A, -, -, hA⟩ := h.exists_hasFDerivAt hx hxs
    have h6 := h.smul_mfderiv x hx a
    refine (hA (J₀ x a)).trans (Eq.trans ?_ (congrArg (I • ·) (hA a)).symm)
    refine (congrArg (fun D : ℂ × ℂ => (D.1, A D.2)) h6).trans ?_
    exact Prod.ext rfl (map_smul A I _)
  have h5 (t : ℂ) : fderiv ℝ H (z, 0) (0, t) = (0, u⁻¹ * k ζ * t) := by
    have h6 := (hG z hz).2.2.2.2.2.2.2 (u⁻¹ * t)
    rw [mul_inv_cancel_left₀ hu] at h6
    exact h6.trans (Prod.ext rfl (by ring))
  have hj : J₀ (z, 0) (1, 0) = (-σ * I, 0) := by
    obtain ⟨⟨j, t⟩, hjt⟩ : ∃ x, x = J₀ (z, 0) (1, 0) := ⟨_, rfl⟩
    have h6 := h4.self_of_nhds (1, 0)
    have h7 : fderiv ℝ H (z, 0) (j, t) = fderiv ℝ H (z, 0) (j, 0) + fderiv ℝ H (z, 0) (0, t) := by
      rw [← map_add]
      simp
    rw [← hjt, h7, h3, h3, h5] at h6
    have h8 : reSign (-σ) j = I * reSign (-σ) 1 := by simpa using congrArg Prod.fst h6
    have h9 : j = -σ * I := by
      rw [reSign_apply, reSign_apply] at h8
      have h9 := congrArg re h8
      have h10 := congrArg im h8
      simp [hσ0] at h9 h10
      apply Complex.ext <;> simp [h9, h10]
    have h10 := congrArg Prod.snd h6
    simp [h8, mul_assoc, hu] at h10
    rw [← hjt, h9, h10.resolve_left hk0]
  have h6 := mul_curveTerm_eq (g := fun x => u⁻¹ * k (edgeCoord σ x)) (hH.of_le (by norm_cast))
    ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hzN)).differentiableAt (by simp)) h4 hj
    (by
      filter_upwards [hO.mem_nhds hz] with x hx b
      have h6 := (hG x hx).2.2.2.2.2.2.2 (u⁻¹ * b)
      rw [mul_inv_cancel_left₀ hu] at h6
      exact h6.trans (Prod.ext rfl (by ring))) (fun a ha => by
        rw [h3, reSign_apply] at ha
        have h6 := congrArg re ha
        have h7 := congrArg im ha
        simp [hσ0] at h6 h7
        exact Complex.ext h6 h7) b
  have h7 : HasFDerivAt (fun x => u⁻¹ * k (edgeCoord σ x)) _ z :=
    (HasFDerivAt.comp (g := k) z hk.hasFDerivAt (hasFDerivAt_edgeCoord σ z)).const_mul u⁻¹
  have h8 : reSign (-σ) 1 = (-σ) • (1 : ℂ) := by rw [reSign_apply]; apply Complex.ext <;> simp
  have h9 : reSign (-σ) (-σ * I) = (-σ) • I := by rw [reSign_apply]; apply Complex.ext <;> simp
  rw [h7.fderiv] at h6
  simp only [smul_apply, ContinuousLinearMap.comp_apply, h8, h9, map_smul] at h6
  simp at h6
  have hk0 : k ζ ≠ 0 := hk0
  refine mul_left_cancel₀ (mul_ne_zero (inv_ne_zero hu) hk0) (h6.trans ?_)
  field_simp
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin n → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- Coordinates along a sheet of a disc in the pages, in a coordinate of the surface. -/
private theorem IsSheetChart.mfderiv_pageMap (h : IsSheetChart q N₀ G₀ J₀)
    (F : PlugField o ι a b c thin T L) {ε μ : ℝ} (hε : ε < 1 / 2) {y₀ : S} {x : ℂ × ℂ} (hx : x ∈ N₀)
    (hxs : (G₀ x).2 ∈ (chartAt ℂ y₀).source) {z : ℂ}
    (hz : (ε - μ : ℝ) + (1 - 2 * ε + 2 * μ : ℝ) * (G₀ x).1 = ε + (1 - 2 * ε : ℝ) * z)
    (hF : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε (chartAt ℂ y₀))
      (z, chartAt ℂ y₀ (G₀ x).2)) {t s : ℂ}
    (ht : fderiv ℝ (fun x => ((G₀ x).1, chartAt ℂ y₀ (G₀ x).2)) x ((0 : ℂ), t) = (0, s)) :
    F.pageMap (narrowPoint ε μ (G₀ x)) = F.pageChart ε (chartAt ℂ y₀) (z, chartAt ℂ y₀ (G₀ x).2) ∧
    mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun x => F.pageMap (narrowPoint ε μ (G₀ x))) x
      ((0 : ℂ), t) = mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε (chartAt ℂ y₀))
        (z, chartAt ℂ y₀ (G₀ x).2) ((0 : ℂ), s) := by
  let φ := chartAt ℂ y₀
  let H (x : ℂ × ℂ) : ℂ × ℂ := ((G₀ x).1, φ (G₀ x).2)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = 1 - 2 * ε := ⟨_, rfl⟩
  have hc₁0 : (c₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith : (0 : ℝ) < c₁).ne'
  let L (x : ℂ × ℂ) : ℂ × ℂ := (c₁⁻¹ * ((1 - 2 * ε + 2 * μ : ℝ) * x.1 - μ), x.2)
  let A : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    ((c₁⁻¹ * (1 - 2 * ε + 2 * μ)) • ContinuousLinearMap.id ℝ ℂ).prodMap (.id ℝ ℂ)
  have hL (x : ℂ × ℂ) : HasFDerivAt L A x := by
    refine (A.hasFDerivAt.add_const ((-(c₁⁻¹ * μ : ℝ) : ℂ), (0 : ℂ))).congr_of_eventuallyEq
      (.of_forall fun x => Prod.ext ?_ ?_)
    · simp [L, A]
      ring
    · simp [L, A]
  have h0 {y : ℂ × ℂ} (hy : (G₀ y).2 ∈ φ.source) :
      F.pageMap (narrowPoint ε μ (G₀ y)) = F.pageChart ε φ (L (H y)) := by
    simp only [PlugField.pageChart, L, H, φ.left_inv hy, narrowPoint, ← hc₁]
    congr 2
    rw [ofReal_inv, mul_inv_cancel_left₀ hc₁0]
    push_cast
    ring
  have h1 : (fun y => F.pageMap (narrowPoint ε μ (G₀ y))) =ᶠ[𝓝 x]
      fun y => F.pageChart ε φ (L (H y)) := by
    have h2 := (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hx)).continuousAt.snd
    filter_upwards [h2.preimage_mem_nhds (φ.open_source.mem_nhds hxs)] with y hy using h0 hy
  have hLx : L (H x) = (z, φ (G₀ x).2) := by
    refine Prod.ext ?_ rfl
    change ((c₁⁻¹ : ℝ) : ℂ) * ((1 - 2 * ε + 2 * μ : ℝ) * (G₀ x).1 - μ) = z
    rw [ofReal_inv, inv_mul_eq_iff_eq_mul₀ hc₁0]
    rw [← hc₁] at hz ⊢
    push_cast at hz ⊢
    linear_combination hz
  refine ⟨(h0 hxs).trans (by rw [hLx]), ?_⟩
  obtain ⟨-, -, hH, -⟩ := h.exists_hasFDerivAt hx hxs
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε φ) (L (H x)) := by
    rwa [hLx]
  have h4 := (h3.hasMFDerivAt.comp x ((hL (H x)).comp x
    (hH.differentiableAt (by simp)).hasFDerivAt).hasMFDerivAt).congr_of_eventuallyEq h1
  refine (congrArg (· ((0 : ℂ), t)) h4.mfderiv).trans ?_
  have h5 : A (fderiv ℝ H x (0, t)) = (0, s) := by
    rw [ht]
    simp [A]
  have h6 (y : ℂ × ℂ) (hy : y = (z, φ (G₀ x).2)) :
      (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε φ) y ((0 : ℂ), s) :
        ℝ × EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε φ) (z, φ (G₀ x).2) ((0 : ℂ), s) := by
    rw [hy]
  exact (congrArg (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε φ) (L (H x))) h5).trans
    (h6 _ hLx)

/-- **Both descriptions of a sheet** near an edge: the coordinates `G₀` with the frame of the
collar, and the graph of the function `f` in a coordinate of the surface with the complex linear
frame `k`. -/
theorem IsSheetChart.pageMap_eq (h : IsSheetChart q N₀ G₀ J₀) {σ ℓ : ℝ} (hσ : σ ^ 2 = 1) {P : ℂ → S}
    {ν : ℂ × ℝ → ℂ} {X : ℂ → ℂ} (hG : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ → (z, 0) ∈ N₀ ∧
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P (X z) ∧ G₀ (z, 0) = (edgeCoord σ z, P (X z)) ∧ ∀ y : ℂ,
        (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) G₀ (z, 0) ((0 : ℂ), y)) =
          (0, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P (X z) (collarFrame ν (X z) y))) {y₀ : S} {O : Set ℂ}
    (hO : IsOpen O) {f k : ℂ → ℂ} {u : ℂ} (hu : u ≠ 0) (hk : ∀ ζ ∈ O, let z := edgeCoord σ ζ
      let φ := chartAt ℂ y₀
      z.re ∈ Ioo 0 ℓ ∧ P (X z) ∈ φ.source ∧ φ (P (X z)) = f ζ ∧ DifferentiableAt ℂ f ζ ∧
      DifferentiableAt ℝ k ζ ∧ k ζ ≠ 0 ∧
        ∀ y : ℂ, fderiv ℝ (fun z => φ (P z)) (X z) (collarFrame ν (X z) (u * y)) = k ζ * y) {ζ : ℂ}
    (hζ : ζ ∈ O) : let z := edgeCoord σ ζ
    curveTerm J₀ z = (-σ) • .mul ℝ ℂ ((I * fderiv ℝ k ζ 1 - fderiv ℝ k ζ I) / k ζ) ∧
    ∀ (F : PlugField o ι a b c thin T L) {ε μ : ℝ} {x : ℂ}, ε < 1 / 2 →
      (ε - μ : ℝ) + (1 - 2 * ε + 2 * μ : ℝ) * ζ = ε + (1 - 2 * ε : ℝ) * x →
      MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε (chartAt ℂ y₀)) (x, f ζ) →
      F.pageMap (narrowPoint ε μ (G₀ (z, 0))) = F.pageChart ε (chartAt ℂ y₀) (x, f ζ) ∧
      ∀ y : ℂ, mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (fun x => F.pageMap (narrowPoint ε μ (G₀ x))) (z, 0) ((0 : ℂ), u * y) =
          mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε (chartAt ℂ y₀)) (x, f ζ)
            ((0 : ℂ), k ζ * y) := by
  intro z
  have he (z : ℂ) : edgeCoord σ (edgeCoord σ z) = z := edgeCoord_edgeCoord hσ z
  have h1 (z : ℂ) (hz : edgeCoord σ z ∈ O) : (z, 0) ∈ N₀ ∧ G₀ (z, 0) = (edgeCoord σ z, P (X z)) ∧
      (G₀ (z, 0)).2 ∈ (chartAt ℂ y₀).source := by
    have h2 := hk _ hz
    rw [he] at h2
    obtain ⟨hzN, -, hG1, -⟩ := hG z h2.1
    exact ⟨hzN, hG1, by rw [hG1]; exact h2.2.1⟩
  have h2 (z : ℂ) (hz : edgeCoord σ z ∈ O) (y : ℂ) :
      fderiv ℝ (fun x => ((G₀ x).1, chartAt ℂ y₀ (G₀ x).2)) (z, 0) ((0 : ℂ), u * y) =
        (0, k (edgeCoord σ z) * y) := by
    obtain ⟨hzN, hG1, hPs⟩ := h1 z hz
    have h2 := hk _ hz
    rw [he] at h2
    obtain ⟨-, hP, -, hG2⟩ := hG z h2.1
    obtain ⟨A, hA, -, hD⟩ := h.exists_hasFDerivAt hzN hPs
    rw [hG1] at hA
    refine (hD _).trans ((congrArg (fun D : ℂ × ℂ => (D.1, A D.2)) (hG2 (u * y))).trans
      (Prod.ext rfl (Eq.trans ?_ (h2.2.2.2.2.2.2 y))))
    have h2 := (hA.comp (X z) hP.hasMFDerivAt).mfderiv
    exact (congrArg (· (collarFrame ν (X z) (u * y)))
      ((mfderiv_eq_fderiv (𝕜 := ℝ)).symm.trans h2) :).symm
  have hec : Continuous (edgeCoord σ) := continuous_iff_continuousAt.2 fun z =>
    (hasFDerivAt_edgeCoord σ z).continuousAt
  obtain ⟨h3, h4, h5⟩ := h1 z (by rw [he]; exact hζ)
  refine ⟨?_, fun F {ε μ x} hε hx hF => ?_⟩
  · ext1 b
    have h6 := h.curveTerm_eq (y₀ := y₀) (f := f) (k := k) hσ (hO.preimage hec) hu (fun z hz => ?_)
      (z := z) (by rw [mem_preimage, he]; exact hζ) b
    · rw [he] at h6
      simpa using h6
    · obtain ⟨h6, h7, h8⟩ := h1 z hz
      have h9 := hk _ hz
      rw [he] at h9
      exact ⟨h6, h8, by rw [h7], by rw [h7]; exact h9.2.2.1, h9.2.2.2.1, h9.2.2.2.2.1,
        h9.2.2.2.2.2.1, h2 z hz⟩
  · have h6 := (hk ζ hζ).2.2.1
    have h7 : chartAt ℂ y₀ (G₀ (z, 0)).2 = f ζ := by rw [h4]; exact h6
    rw [← h7] at hF ⊢
    have h8 (y : ℂ) := h.mfderiv_pageMap F hε h3 h5 (by rw [h4, he]; exact hx) hF
      (h2 z (by rw [he]; exact hζ) y)
    rw [he] at h8
    exact ⟨(h8 0).1, fun y => (h8 y).2⟩

end SeibergWitten.HeegaardPlug
