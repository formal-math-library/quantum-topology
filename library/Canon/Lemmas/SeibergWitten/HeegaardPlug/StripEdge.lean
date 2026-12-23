/-
The surface of a holomorphic disc behind the edges, as a part of a wide strip.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.WallBound
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscSetting
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeWinding
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndEdge
import Canon.Lemmas.SeibergWitten.VortexSurface.WallChart

/-!
# The edges of a wide strip

The surface of a holomorphic disc lies over a strip, which is wider than the one of the disc: it
goes on behind the edges, until the barriers in the handles. We give the linearised equation there
in the coordinate of the strip.

## Main definition

* `SeibergWitten.HeegaardPlug.DiscSetting.IsEdgeSheet`: the surface behind an edge.

## Main results

* `SeibergWitten.HeegaardPlug.Handle.HasLongRay.exists_isCommon`: axes with common charts.
* `SeibergWitten.HeegaardPlug.EdgeAxis.IsCommon.exists_isEdgeSheet`: the surface of each disc has
  such a part behind each edge, with one bound for all small scales, and with the given functions on
  the axis of the handle.
-/

open Complex HeegaardFloer Manifold MeasureTheory Metric Set SymmetricProductSpace
open SeibergWitten.DiscSurface SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ}

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty S] in
/-- **Axes with common charts**, if there is room for a barrier on the ray of the handle. -/
theorem Handle.HasLongRay.exists_isCommon (h : H.HasLongRay l a₀ a₁ b₁) (hw : 0 < w) (hd : 2 < d)
    (o : Manifold.Orientation (𝓡 3) M) (ι : S → M) (a b : Fin g → Circle → S)
    (c : OpenPartialHomeomorph S ℂ) (T L : ℝ) :
    ∃ A : Fin g ⊕ Fin g → EdgeAxis w d, (∀ i j, (A i).point = (A j).point) ∧
      ∀ j, (A j).IsCommon o ι a b c T L H a₀ a₁ b₁ j :=
  exists_endEdge hw hd H h.one_le (by linarith [h.add_le, h.nine_le]) h.lt
    (by linarith [h.add_le_tubeLength, h.nine_le]) h.speed_eq
    fun t ht => h.rate_eq t ⟨ht.1, by linarith [ht.2, h.nine_le]⟩

/-- The part of a wide strip near the edge at the handle `j`, between the distances `x` and `y` from
this edge. Behind the edge they are negative. -/
def edgePart (j : Fin g ⊕ Fin g) (x y : ℝ) : Set ℂ :=
  {z | (edgeCoord (zeroSign j) z).re ∈ Ioo x y}

/-- The surface of the disc behind the edge at the handle `j`, and in the page near this edge. The
point `F₁ z` has the place `z` in the wide strip. -/
structure DiscSetting.IsEdgeSheet (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t)
    (A : EdgeAxis w d) (j : Fin g ⊕ Fin g) (C x₀ x₁ : ℝ) (F₁ : ℂ → ℝ × M)
    (E k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (n n' : ℂ → ℂ) (S₀ : ℂ → ℂ →L[ℝ] ℂ) (B : Set ℝ) (m c' : ℂ → ℝ) :
    Prop where
  injOn : InjOn F₁ (edgePart j (x₁ - 8 * D.μ) (ℓ / 4))
  continuousOn : ContinuousOn F₁ (edgePart j (x₁ - 8 * D.μ) (ℓ / 4))
  isCurveChart : IsCurveChart D.field.isFrame D.u D.v D.σ D.form D.spinor D.radius D.foot C
    (edgePart j (x₁ - 8 * D.μ) (ℓ / 4)) F₁ (fun z => (derivMap D.field.frame D.σ (F₁ z)).comp (E z))
    k' (fun _ => .mul ℝ ℂ (-I)) (fun z => .mul ℝ ℂ (n' z)) (fun z => -S₀ z)
  isWalled : IsWalled C C 1 (4 * D.μ) 1 1 (edgePart j (x₁ - 8 * D.μ) (ℓ / 4)) B m c' S₀
  exists_bound : ∃ M : ℝ, ∀ z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4), |m z| ≤ M ∧ |c' z| ≤ M
  abs_le (z : ℂ) (hz : z ∈ edgePart j x₀ (ℓ / 4)) :
    |m z| ≤ C / (4 * D.μ) ∧ |c' z| ≤ C / (4 * D.μ)
  isBarrier (α : ℝ) (h0 : 0 ≤ α) (hα : 2 * α ≤ ∫ x in a₁..b₁, D.handle.rate x) :
    IsBarrier α (4 * D.μ) univ {x | (edgeCoord (zeroSign j) x).re ∈ B}
      (fun z => m (edgeCoord (zeroSign j) z)) x₀ x₁
  factors (z : ℂ) (hz : z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4)) :
    ‖n z - 1‖ ≤ 1 / 8 ∧ ‖n' z - 1‖ ≤ 1 / 8 ∧ ‖fderiv ℝ n' z I‖ ≤ C ∧
    (z.re ∈ Icc 0 1 → n z = 1 ∧ n' z = 1) ∧ ∀ (b : ℂ) (h : ℍ[ℝ]),
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z (1 : ℂ) = tangentVector D.field.frame (F₁ z) h →
        h * k' z b = -(imQ (D.v (F₁ z).1 (F₁ z).2) *
          derivMap D.field.frame D.σ (F₁ z) (E z (n z * b)))
  contDiffOn_factor : ContDiffOn ℝ ∞ n' (edgePart j (x₁ - 8 * D.μ) (ℓ / 4))
  norm_le (z : ℂ) (hz : z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4)) (b : ℂ) :
    ‖b‖ ≤ C * ‖derivMap D.field.frame D.σ (F₁ z) (E z b)‖ ∧
      ‖derivMap D.field.frame D.σ (F₁ z) (E z b)‖ ≤ C * ‖b‖
  mem_region (z : ℂ) (hz : z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4)) :
    F₁ z ∈ D.region ∧ D.σ (F₁ z).1 (F₁ z).2 = 0 ∧ (F₁ z).2 ∈ (D.field.handle j).target ∪
      D.field.line j '' lineDomain δ D.μ (-δ) (D.field.delay j)
  norm_winding (z : ℂ) (hz : z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4)) : ‖F.winding (F₁ z).2‖ = 1
  mem_support (z : ℂ) (hz : z ∈ edgePart j (x₁ - 8 * D.μ) 0) : (F₁ z).2 ∈ D.support
  page (z : ℂ) (hz : (edgeCoord (zeroSign j) z).re ∈ Ico 0 (ℓ / 4)) :
    let c₁ : ℝ := 1 - 2 * ε
    F₁ z = F.pageMap (ε + c₁ * z, P j (X j (edgeCoord (zeroSign j)
      ((c₁ * z + D.μ) / (c₁ + 2 * D.μ : ℝ)))))
  line (z : ℂ) (hz : (edgeCoord (zeroSign j) z).re ∈
      Ioo (-D.field.delay j / (1 - 2 * ε)) (ℓ / 4)) :
    let c₁ : ℝ := 1 - 2 * ε
    let y : ℝ × ℝ := edgeTime c₁ (edgeCoord (zeroSign j) z)
    let ν' := D.field.turn j
    let V (x : ℝ × ℂ × ℝ) : ℂ × ℝ :=
      if x.2.2 ≤ 0 then (0, 1) else (√(turnSq (ν' x.2) (D.guide j x)))⁻¹ • D.guide j x
    F₁ z = (y.1, D.field.line j (D.curve j y, y.2)) ∧
      m z = edgeMass c₁ d D.μ (D.field.delay j) ν' (D.curve j) V (edgeCoord (zeroSign j) z) ∧
      c' z = -zeroSign j * edgeShear c₁ ν' (D.curve j) (edgeCoord (zeroSign j) z) ∧
      ∀ b : ℂ, tangentVector D.field.frame (F₁ z) (E z b) =
        ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (D.field.line j) (D.curve j y, y.2)
          (guideFrame (zeroSign j) ν' (D.curve j) V y b, (0 : ℝ))) : ℝ × EuclideanSpace ℝ (Fin 3))
  axis (z : ℂ) (hz : (edgeCoord (zeroSign j) z).re ∈
      Ioc (x₁ - 8 * D.μ) (-D.field.delay j / (1 - 2 * ε))) :
    let c₁ : ℝ := 1 - 2 * ε
    let τ : ℝ := (D.field.delay j + c₁ * (edgeCoord (zeroSign j) z).re) / D.μ
    F₁ z = (c₁ * z.im, D.field.handle j (spacePoint (A.point τ, 0))) ∧
      m z = c₁ / D.μ * A.mass D.handle τ ∧
      c' z = -zeroSign j * (c₁ / D.μ * A.shear D.handle τ) ∧ n' z = 1 ∧ ∀ b : ℂ,
        S₀ z b = c' z * (b - conj b) + zeroSign j * m z * I * conj b ∧
        tangentVector D.field.frame (F₁ z) (E z b) =
          let y := A.frame D.handle τ ((D.μ⁻¹ : ℝ) * b)
          ((0, mfderiv (𝓡 3) (𝓡 3) (D.field.handle j) (spacePoint (A.point τ, 0))
            (spacePoint (y.re * I, y.im))) : ℝ × EuclideanSpace ℝ (Fin 3))
  factor_eq_one (z : ℂ) (hz : (edgeCoord (zeroSign j) z).re ∈
      Ioc (x₁ - 8 * D.μ) (-D.field.delay j / (1 - 2 * ε))) : n z = 1
  continuous_point : Continuous A.point
  strictMono : StrictMono A.point
  point_zero : A.point 0 = H.radius 0
  exists_point : ∃ τ ≤ 0, A.point τ = H.tubeLength - 1 / 2
  ray (τ : ℝ) (hτ : A.point τ ≤ H.tubeLength - 1 / 2) :
    A.mass D.handle τ = D.handle.rate (A.point τ) ∧ A.shear D.handle τ = 0 ∧
      (∀ y : ℂ, A.frame D.handle τ y = y.re + zeroSign j * y.im * I) ∧
        ∀ τ' ≤ τ, A.point τ' = A.point τ + (τ' - τ)
  lt_axis : x₀ < -D.field.delay j / (1 - 2 * ε)
  le_place : -(D.field.delay j + C * D.μ) ≤ (1 - 2 * ε) * (x₁ - 8 * D.μ)
  point_barrier : A.point ((D.field.delay j + (1 - 2 * ε) * x₀) / D.μ) = b₁ ∧
    A.point ((D.field.delay j + (1 - 2 * ε) * x₁) / D.μ) = a₁
  exists_isSurfaceChart : ∃ A₁ A' Q : ℂ → ℂ →L[ℝ] ℂ, IsSurfaceChart D.field.isFrame D.v C
    (edgePart j (x₁ - 8 * D.μ) (ℓ / 4)) F₁ E A₁ A' Q ∧
      ∀ z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4), ∀ b,
        A₁ z b = n z * (I * b) ∧ A' z b = -(n z * (n' z * b))

/-- A smaller domain. -/
private theorem isWallOperator_subset {K κ ℓ r τ : ℝ} {p q : ℂ} {V V' : Set ℂ} {B : Set ℝ}
    {m c : ℂ → ℝ} {A A' C : ℂ → ℂ →L[ℝ] ℂ} (h : IsWallOperator K κ ℓ r τ p q V B m c A A' C)
    (hV : V' ⊆ V) : IsWallOperator K κ ℓ r τ p q V' B m c A A' C := by
  obtain ⟨M, N, S, hM, hN, hS, hw, h1⟩ := h.exists_factors
  exact ⟨h.abs_sign, M, N, S, hM.mono hV, hN.mono hV, hS.mono hV,
    { hw with
      contDiffOn_mass := hw.contDiffOn_mass.mono hV
      contDiffOn_shear := hw.contDiffOn_shear.mono hV
      continuousOn := hw.continuousOn.mono hV
      page := fun z hz => hw.page z (hV hz)
      layer := fun z hz => hw.layer z (hV hz)
      mass := fun z hz => hw.mass z (hV hz)
      left := fun z hz => hw.left z (hV hz)
      right := fun z hz => hw.right z (hV hz) }, fun z hz => h1 z (hV hz)⟩

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  [Nonempty S] in
private theorem isOpen_edgePart (j : Fin g ⊕ Fin g) (x y : ℝ) : IsOpen (edgePart j x y) :=
  isOpen_Ioo.preimage (continuous_re.comp (continuous_iff_continuousAt.2 fun z =>
    (hasFDerivAt_edgeCoord _ z).continuousAt))

/-- The surface of each disc goes on behind the edge at the handle `j`, up to a barrier. The bound
is the same for all small scales and all heights of the barrier, and the functions on the axis of
the handle are the given ones. -/
theorem EdgeAxis.IsCommon.exists_isEdgeSheet (hd : 2 < d) {j : Fin g ⊕ Fin g} {A : EdgeAxis w d}
    (hA : A.IsCommon o ι a b c T L H a₀ a₁ b₁ j) {q : ℂ → SymmetricProductSpace S g}
    (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) : ∃ C : ℝ, 1 ≤ C ∧ ∃ t₀ > 0, ∀ {t : ℝ}
      (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t), t ≤ t₀ →
      ∃ (x₀ x₁ : ℝ) (F₁ : ℂ → ℝ × M) (E k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (n n' : ℂ → ℂ)
        (S₀ : ℂ → ℂ →L[ℝ] ℂ) (B : Set ℝ) (m c' : ℂ → ℝ),
        D.IsEdgeSheet A j C x₀ x₁ F₁ E k' n n' S₀ B m c' := by
  have hδ : 0 < δ := h.edge_mem_Ioc.1.trans_le h.edge_le
  obtain ⟨C₀, α₀, hC₀, μ₀, hμ₀, key⟩ := hA.exists_chart (u := 1) (p₁ := 1) (p₂ := 1) h.one_le_bound
    h.exponent_pos h.edge_mem_Ioc.1 h.edge_mem_Ioc.2 h.edge_le
    (fun z hz => ⟨(h.collar j z hz).1, (h.collar j z hz).2.1⟩) (h.isSqueeze j) (h.contDiffOn j)
    (fun z hz => ⟨(h.norm_le j z hz).1, (h.norm_le j z hz).2.2⟩)
    (fun z hz => (h.mem_points_iff j z hz _).2 ⟨j, rfl, rfl⟩) one_ne_zero norm_one norm_one
    ((zeroSign_eq j).symm.imp (fun h => ⟨h, by simp⟩) fun h => ⟨h, by simp⟩)
  obtain ⟨C₁, hC₁⟩ := hA.exists_abs_le
  obtain ⟨C₂, N₀, G₀, J₀, hC₂, -, -, -, μ₂, hμ₂, hedge⟩ := exists_edgeLine (o := o) (ι := ι)
    (a := a) (b := b) (c := c) (T := T) (L := L) (a₀ := a₀) h.circumference_pos (by linarith)
    h.one_le_bound h.exponent_pos.le h.edge_mem_Ioc.1 h.edge_mem_Ioc.2 h.edge_le H
    (fun z hz => ⟨(h.collar j z hz).1, (h.collar j z hz).2.1⟩) (h.isSqueeze j) (h.contDiffOn j)
    (fun z hz => ⟨(h.norm_le j z hz).1, (h.norm_le j z hz).2.2⟩)
    (fun z hz => (h.mem_points_iff j z hz _).2 ⟨j, rfl, rfl⟩)
  obtain ⟨C, hCC⟩ : ∃ C, C = C₀ + |C₁| + C₂ := ⟨_, rfl⟩
  have hC0 : C₀ ≤ C := by linarith [abs_nonneg C₁]
  have hC : 1 ≤ C := hC₀.trans hC0
  have hC4 : 4 * C ≤ 4 * C ^ 6 := by linarith [le_self_pow₀ hC (by norm_num : 6 ≠ 0)]
  have hC6 : C ≤ 4 * C ^ 6 := by linarith
  have hC6' : 1 ≤ 4 * C ^ 6 := hC.trans hC6
  refine ⟨4 * C ^ 6, hC6', min (min (min μ₀ μ₂) ε) (min (ℓ / 8) (1 / (2 * |α₀| + 1))), ?_,
    fun {t} D ht => ?_⟩
  · have := h.mem_Ioc.1
    have := h.edge_mem_Ioc.1
    positivity
  have hS := D.isDiscSection.isCurveSetting
  have hμ := D.pos
  have ht0 : 0 < t := hμ.trans_le D.le
  have hμt := D.le.trans ht
  have hμε : D.μ ≤ ε := hμt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hμ₀₂ : D.μ ≤ min μ₀ μ₂ := hμt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hμℓ : D.μ ≤ ℓ / 8 := hμt.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨F₁, E, B, m, c', A₁, A', Q, x₀, x₁, hF, hW, hbar, hpage, -, -, -, hplace, hall, hln, hx₀D,
    hx₁D, hx₀, hx₁, hax⟩ := key hμ (hμ₀₂.trans (min_le_left _ _)) hμε h.mem_Ioc.2 D.isRaised
      D.radius_le D.isDiscSection.isGuided (D.isDiscSection.curve_eq j) hS.dotProduct_self
      D.isDiscSection.eventually_field_eq
  replace hF := hF.mono hF.isOpen subset_rfl hC0
  replace hW J K₀ κ' hJ (hK : C ≤ K₀) := hW J K₀ κ' hJ (hC0.trans hK)
  replace hx₁D := (neg_le_neg (add_le_add_right (mul_le_mul_of_nonneg_right hC0 hμ.le)
    (D.field.delay j))).trans hx₁D
  obtain ⟨-, _, _, _, _, _, -, -, -, -, hedge, -, -⟩ := hedge hμ (hμ₀₂.trans (min_le_right _ _)) hμε
    h.mem_Ioc.2 D.isRaised.stretch_eq (by
      rw [D.isRaised.radius_eq]
      linarith [h.add_le, h.lt, h.add_le_tubeLength, H.tubeLength_le_core, H.le_radius 0 le_rfl,
        h.nine_le]) (by
      rw [D.isRaised.radius_eq]
      linarith [H.strictMono_radius (by linarith : 0 < d + 1), D.radius_le])
    D.isDiscSection.isGuided (D.isDiscSection.curve_eq j) hS.dotProduct_self
    D.isDiscSection.eventually_field_eq
  set c₁ : ℝ := 1 - 2 * ε with hc₁
  have hc0 : 0 < c₁ := by linarith [h.mem_Ioc.2]
  have ht' : 2 * |α₀| + 1 ≤ t⁻¹ := by
    have h1 := one_div_le_one_div_of_le ht0 (ht.trans ((min_le_right _ _).trans (min_le_right _ _)))
    rwa [one_div_one_div, one_div] at h1
  have hV : edgePart j (x₁ - 8 * D.μ) (ℓ / 4) ⊆
      {z | (edgeCoord (zeroSign j) z).re ∈ Ioo (x₁ - 8 * D.μ) (ℓ / 2)} := fun z hz =>
    ⟨hz.1, hz.2.trans_le (by linarith [h.edge_mem_Ioc.1])⟩
  have hVo := isOpen_edgePart j (x₁ - 8 * D.μ) (ℓ / 4)
  have hW1 := isWallOperator_subset (V' := edgePart j (x₁ - 8 * D.μ) (ℓ / 4))
    (hW univ (4 * C ^ 6) (4 * C ^ 6) isOpen_univ hC6 (by linarith) fun x _ =>
      mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.2 (by
        nlinarith [h.exponent_pos, abs_nonneg x]))) fun z hz => ⟨mem_univ _, hz.2⟩
  have hr' (r : ℝ) (hr : r ∈ Ioc a₀ (H.radius 0)) : r ∈ Ioo 0 D.size := by
    have := H.strictMono_radius (by linarith : 0 < d + 1)
    exact ⟨by linarith [hr.1, h.one_le], by linarith [hr.2, D.radius_le]⟩
  have haxis (r : ℝ) (hr : r ∈ Ioc a₀ (H.radius 0)) :
      D.field.handle j (spacePoint (r, 0)) ∈ (D.field.handle j).target :=
    (D.field.handle j).map_source (D.field.axis_mem_source j (by
      rw [abs_of_pos (hr' r hr).1]
      exact (hr' r hr).2))
  have hmem (z : ℂ) (hz : z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4)) :
      (F₁ z ∈ D.region ∧ D.σ (F₁ z).1 (F₁ z).2 = 0 ∧ (F₁ z).2 ∈ (D.field.handle j).target ∪
        D.field.line j '' lineDomain δ D.μ (-δ) (D.field.delay j)) ∧
          ‖F.winding (F₁ z).2‖ = 1 := by
    obtain ⟨-, h2, h3⟩ := hall z (hV hz)
    have h4 : ‖F.winding (F₁ z).2‖ = 1 ∧ (F₁ z).2 ∈ (D.field.handle j).target ∪
        D.field.line j '' lineDomain δ D.μ (-δ) (D.field.delay j) := by
      rcases lt_or_ge (edgeCoord (zeroSign j) z).re 0 with h5 | h5
      · rcases hplace z ⟨hz.1, h5⟩ with ⟨r, hr, hrz⟩ | ⟨p, hp, hpz⟩
        · rw [← hrz]
          exact ⟨D.field.norm_winding_axis hδ (hr' r hr), .inl (haxis r hr)⟩
        · have h6 : p ∈ lineDomain δ D.μ (-δ) (D.field.delay j) :=
            ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩
          rw [← hpz]
          exact ⟨D.field.norm_winding_line hμ h6, .inr ⟨p, h6, rfl⟩⟩
      · have h6 : 0 < D.field.delay j := D.field.delay_pos hμ (by linarith) j
        obtain ⟨h7, -⟩ := hln z ⟨(div_neg_of_neg_of_pos (neg_neg_of_pos h6) hc0).trans_le h5,
          (hV hz).2⟩
        have h8 : edgeTime c₁ (edgeCoord (zeroSign j) z) =
            (c₁ * z.im, -c₁ * (edgeCoord (zeroSign j) z).re) := rfl
        have h10 : c₁ * (edgeCoord (zeroSign j) z).re ∈ Ico 0 (ℓ / 4) := ⟨mul_nonneg hc0.le h5,
          (mul_le_of_le_one_left h5 (by linarith [h.mem_Ioc.1])).trans_lt hz.2⟩
        have h9 : -c₁ * (edgeCoord (zeroSign j) z).re ∈ Ioc (-ℓ) 0 := by
          constructor <;> linarith [h10.1, h10.2, h.edge_mem_Ioc.1]
        have hp : (D.curve j (edgeTime c₁ (edgeCoord (zeroSign j) z)),
            -c₁ * (edgeCoord (zeroSign j) z).re) ∈ lineDomain δ D.μ (-δ) (D.field.delay j) := by
          rw [h8, D.isDiscSection.curve_eq j _ _ h9]
          refine ⟨⟨by linarith [h9.1, h.edge_le], by linarith [h9.2]⟩, ?_⟩
          rw [max_eq_right h9.2, mul_zero, zero_div, Real.exp_zero, mul_one]
          refine (h.norm_le j _ ?_).1.trans_lt (half_lt_self hδ)
          have h11 : 1 / 2 ≤ 1 - 2 * ε + 2 * D.μ := by linarith [h.mem_Ioc.2]
          rw [div_ofReal_re]
          simp only [add_re, sub_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
          refine ⟨div_pos (by linarith [h10.1]) (by linarith), (div_lt_iff₀ (by linarith)).2 ?_⟩
          nlinarith [h10.2, h.edge_mem_Ioc.1]
        rw [h7]
        exact ⟨D.field.norm_winding_line hμ hp, .inr ⟨_, hp, rfl⟩⟩
    have h5 := D.mem_region (F₁ z) h2 h3 (h4.1.symm ▸ (inv_le_inv₀ one_pos ht0).1 (by
      rw [inv_one]
      linarith [abs_nonneg α₀]))
    exact ⟨⟨h5, (D.isDiscSection.eq_zero_iff _ (D.region_subset h5)
      (norm_ne_zero_iff.1 (h4.1.trans_ne one_ne_zero))).2 h2, h4.2⟩, h4.1⟩
  obtain ⟨k', n, n', S₀, hk, hS₀, hSw, hf⟩ := hF.exists_isCurveChart_of_wall hS hC hVo hV
    (fun z hz => ⟨D.region_subset (hmem z hz).1.1, (hmem z hz).1.2.1⟩) subset_rfl hW1
  have hn' : ContDiffOn ℝ ∞ n' (edgePart j (x₁ - 8 * D.μ) (ℓ / 4)) := by
    obtain ⟨M₁, N₁, _, -, hN₁, -, -, h1⟩ := hW1.exists_factors
    refine hN₁.neg.congr fun z hz => ?_
    obtain ⟨h2, -, -, -, h3⟩ := h1 z hz
    obtain ⟨-, -, -, -, h4⟩ := hf z hz
    have h5 : M₁ z = n z := mul_right_cancel₀ (mul_ne_zero I_ne_zero one_ne_zero)
      ((h3 1).1.symm.trans (h4 1).1.1)
    have h6 : M₁ z ≠ 0 := fun h0 => by
      rw [h0, zero_sub, norm_neg, norm_one] at h2
      norm_num at h2
    have h7 : -(n z * (n' z * 1)) = M₁ z * (N₁ z * 1) :=
      (h4 1).1.2.1.symm.trans (by simp [(h3 1).2.1])
    rw [← h5] at h7
    show n' z = -N₁ z
    refine mul_left_cancel₀ h6 ?_
    linear_combination -h7
  have hz' (z : ℂ) (hz : (edgeCoord (zeroSign j) z).re ∈
      Ioc (x₁ - 8 * D.μ) (-D.field.delay j / c₁)) : z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4) :=
    ⟨hz.1, hz.2.trans_lt ((div_neg_of_neg_of_pos (neg_neg_of_pos
      (D.field.delay_pos hμ (by linarith) j)) hc0).trans (by linarith [h.edge_mem_Ioc.1]))⟩
  have hn (z : ℂ) (hz : (edgeCoord (zeroSign j) z).re ∈
      Ioc (x₁ - 8 * D.μ) (-D.field.delay j / c₁)) : n z = 1 := by
    obtain ⟨-, -, -, h4⟩ := hax z hz
    obtain ⟨-, -, -, -, h5⟩ := hf z (hz' z hz)
    exact mul_right_cancel₀ I_ne_zero (by simpa using ((h5 1).1.1.symm.trans (h4 1).1))
  have hpage0 (z : ℂ) (hz : z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4))
      (h1 : 0 ≤ (edgeCoord (zeroSign j) z).re) : m z = 0 ∧ c' z = 0 := by
    have h2 : z.re ∈ Icc 0 1 := by
      have h3 := hz.2
      have h4 := h.edge_mem_Ioc.2
      cases j <;> simp only [edgeCoord, zeroSign, Sum.elim_inl, Sum.elim_inr] at h1 h3 <;>
        constructor <;> linarith
    obtain ⟨h3, h4, -⟩ := hSw.page z hz h2
    exact ⟨h3, h4⟩
  refine ⟨x₀, x₁, F₁, E, k', n, n', S₀, B, m, c', ?_⟩
  exact {
    injOn := hF.injOn.mono hV
    continuousOn := hF.contMDiffOn.continuousOn.mono hV
    isCurveChart := hk
    isWalled := hSw
    exists_bound := by
      have he (x : ℝ) : (edgeCoord (zeroSign j) (edgeCoord (zeroSign j) x).re).re = x :=
        congrArg re (edgeCoord_edgeCoord (σ := zeroSign j) (by cases j <;> simp [zeroSign]) x)
      have he' : Continuous fun x : ℝ => (edgeCoord (zeroSign j) x).re := by
        simp only [edgeCoord, ofReal_re]
        fun_prop
      obtain ⟨M, hM⟩ := exists_forall_abs_wall_le (K := C) (κ := κ / 4) (ℓ := 1) (r := 4 * D.μ)
        (p := 1) (q := 1) (B := B) (m := m) (c := c') (by linarith)
        (by linarith [h.exponent_pos]) (by linarith)
        (isOpen_lt he' (continuous_const (y := ℓ / 4))) (fun J κ' hJ hκ' h' => by
          obtain ⟨-, -, S', -, -, -, hS', -⟩ := (hW J C κ' hJ le_rfl hκ' fun x hx => by
            simpa [neg_div] using h' x hx).exists_factors
          exact ⟨S', hS'⟩)
        ((isCompact_Icc (a := x₁ - 8 * D.μ) (b := 0)).image he') (by
          rintro _ ⟨x, hx, rfl⟩
          exact (he x).trans_lt (hx.2.trans_lt (by linarith [h.edge_mem_Ioc.1])))
      refine ⟨|M|, fun z hz => ?_⟩
      rcases lt_or_ge (edgeCoord (zeroSign j) z).re 0 with h1 | h1
      · exact (hM z ⟨_, ⟨hz.1.le, h1.le⟩, he z.re⟩).imp (·.trans (le_abs_self M))
          (·.trans (le_abs_self M))
      · rw [(hpage0 z hz h1).1, (hpage0 z hz h1).2, abs_zero]
        exact ⟨abs_nonneg M, abs_nonneg M⟩
    abs_le := fun z hz => by
      have hx : x₁ < x₀ := by
        have h1 := hA.strictMono.lt_iff_lt.1 ((hx₁.trans_lt h.lt).trans_eq hx₀.symm)
        rwa [div_lt_div_iff_of_pos_right hμ, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hc0] at h1
      have hz1 : z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4) := ⟨by linarith [hz.1], hz.2⟩
      have h0 {x k : ℝ} (hk : k ≤ C) (h : |x| ≤ k / D.μ) : |x| ≤ 4 * C ^ 6 / (4 * D.μ) := by
        rw [mul_div_mul_left _ _ four_ne_zero]
        exact h.trans (div_le_div_of_nonneg_right (by linarith) hμ.le)
      have hσ (x : ℝ) : |-zeroSign j * x| = |x| := by cases j <;> simp [zeroSign]
      rcases le_or_gt 0 (edgeCoord (zeroSign j) z).re with h1 | h1
      · rw [(hpage0 z hz1 h1).1, (hpage0 z hz1 h1).2, abs_zero]
        exact ⟨by positivity, by positivity⟩
      rcases lt_or_ge (-D.field.delay j / c₁) (edgeCoord (zeroSign j) z).re with h2 | h2
      · obtain ⟨-, h3, h4, -⟩ := hln z ⟨h2, h1.trans (by linarith [h.edge_mem_Ioc.1])⟩
        have hr : 0 < 1 - 2 * ε + 2 * D.μ := by linarith [h.mem_Ioc.2]
        obtain ⟨l, hl⟩ : ∃ l, l = c₁ / (1 - 2 * ε + 2 * D.μ) := ⟨_, rfl⟩
        have hlr : l * (1 - 2 * ε + 2 * D.μ) = c₁ := by rw [hl, div_mul_cancel₀ _ hr.ne']
        have hl0 : 0 < l := hl ▸ div_pos hc0 hr
        have h5 : (l * edgeCoord (zeroSign j) z).re = l * (edgeCoord (zeroSign j) z).re :=
          re_ofReal_mul _ _
        have h6 : l * (edgeCoord (zeroSign j) z).re < 0 := mul_neg_of_pos_of_neg hl0 h1
        obtain ⟨-, h7, h8⟩ := hedge (l * edgeCoord (zeroSign j) z) (by
          rw [mem_ofPred_eq, h5]
          refine ⟨?_, h6.trans (by linarith [h.edge_mem_Ioc.1, hμℓ])⟩
          have h7 := mul_lt_mul_of_pos_left h2 hl0
          rwa [hl, div_mul_div_comm, mul_comm c₁, mul_div_mul_right _ _ hc0.ne', ← hl] at h7)
          (h5.trans_lt h6)
        obtain ⟨-, h9, h10⟩ := edgeMass_mul l (1 - 2 * ε + 2 * D.μ) d D.μ (D.field.delay j)
          (D.field.turn j) (D.curve j) (fun x => if x.2.2 ≤ 0 then (0, 1)
            else (√(turnSq (D.field.turn j x.2) (D.guide j x)))⁻¹ • D.guide j x)
          (edgeCoord (zeroSign j) z)
        rw [hlr] at h9 h10
        have h11 {x : ℝ} (hx : |x| ≤ C₂ / D.μ) : |l * x| ≤ C₂ / D.μ := by
          rw [abs_mul, abs_of_pos hl0]
          refine (mul_le_of_le_one_left (abs_nonneg x) ?_).trans hx
          exact hl ▸ (div_le_one hr).2 (by linarith)
        have h12 : C₂ ≤ C := by linarith [abs_nonneg C₁]
        rw [h3, ← h9, h4, hσ, ← h10]
        exact ⟨h0 h12 (h11 h7), h0 h12 (h11 h8)⟩
      · obtain ⟨-, h3, h4, -⟩ := hax z ⟨hz1.1, h2⟩
        have h5 : D.field.delay j + c₁ * (edgeCoord (zeroSign j) z).re ≤ 0 := by
          have := (le_div_iff₀ hc0).1 h2
          linarith
        obtain ⟨h6, h7⟩ := hC₁ D.handle D.isRaised _ (div_nonpos_of_nonpos_of_nonneg h5 hμ.le)
          (hx₀.symm.trans_le (hA.strictMono.monotone (by
            gcongr
            exact hz.1.le)))
        have h8 {x : ℝ} (hx : |x| ≤ C₁) : |c₁ / D.μ * x| ≤ C₁ / D.μ := by
          rw [abs_mul, abs_of_pos (div_pos hc0 hμ), div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ hμ.le
          exact (mul_le_of_le_one_left (abs_nonneg x) (by linarith [h.mem_Ioc.1])).trans hx
        have h9 : C₁ ≤ C := by linarith [le_abs_self C₁]
        rw [h3, h4, hσ]
        exact ⟨h0 h9 (h8 h6), h0 h9 (h8 h7)⟩
    isBarrier := fun α h0 hα => hbar α h0 (by
      linarith [D.inv_le_integral, le_abs_self α₀]) (fun _ h _ => h) fun _ _ _ _ => rfl
    factors := fun z hz => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hf z hz
      exact ⟨h1, h2, h3, h4, fun b => (h5 b).2 hz⟩
    contDiffOn_factor := hn'
    norm_le := fun z hz b => by
      have h1 := (hF.mono hVo hV le_rfl).norm_derivMap hS
        (fun z hz => ⟨D.region_subset (hmem z hz).1.1, (hmem z hz).1.2.1⟩) hz b
      exact ⟨h1.1.trans (mul_le_mul_of_nonneg_right hC6 (norm_nonneg _)),
        h1.2.trans (mul_le_mul_of_nonneg_right hC6 (norm_nonneg _))⟩
    mem_region := fun z hz => (hmem z hz).1
    norm_winding := fun z hz => (hmem z hz).2
    mem_support := fun z hz => by
      rcases hplace z hz with ⟨r, hr, hrz⟩ | ⟨p, hp, hpz⟩
      · rw [← hrz]
        exact D.field.handle_subset j (haxis r hr)
      · rw [← hpz]
        exact D.field.line_mem j p ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩ hp.1.1
    page := fun z hz => hpage z ⟨hz.1, hz.2.trans_le (by linarith [h.edge_mem_Ioc.1])⟩
    line := fun z hz => by
      simpa using hln z ⟨hz.1, hz.2.trans_le (by linarith [h.edge_mem_Ioc.1])⟩
    axis := fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := hax z hz
      obtain ⟨-, -, -, -, h5⟩ := hf z (hz' z hz)
      have h6 := hn z hz
      have h7 : n' z = 1 := by
        simpa [h6] using ((h5 1).1.2.1.symm.trans (h4 1).2.1)
      refine ⟨h1, h2, h3, h7, fun b => ⟨?_, by simpa using (h4 b).2.2.2⟩⟩
      simpa [h6] using ((h5 b).1.2.2.symm.trans (h4 b).2.2.1)
    factor_eq_one := hn
    continuous_point := hA.continuous_point
    strictMono := hA.strictMono
    point_zero := hA.point_zero
    exists_point := hA.exists_point
    ray := hA.ray D.isRaised
    lt_axis := hx₀D
    le_place := (neg_le_neg (by gcongr)).trans hx₁D
    point_barrier := ⟨hx₀, hx₁⟩
    exists_isSurfaceChart := ⟨A₁, A', Q, hF.mono hVo hV hC6, fun z hz b => by
      obtain ⟨-, -, -, -, h5⟩ := hf z hz
      exact ⟨(h5 b).1.1, (h5 b).1.2.1⟩⟩ }

end SeibergWitten.HeegaardPlug
