/-
Functions on a wide strip in the tubes of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayFunctions

/-!
# Functions on a wide strip in the tubes of the handles

Far behind the edges of the pages the surface of a holomorphic disc runs in the tubes of the
handles. There the norms in mean square of functions on the wide strip and of their normal and
conormal fields agree up to an absolute constant.

## Main definition

* `SeibergWitten.HeegaardPlug.DiscSetting.IsTubeFunction`

## Main result

* `SeibergWitten.HeegaardPlug.DiscSetting.IsTubeFunction.curveIntegral_le`
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation FloerAnalysis.TR
open HeegaardFloer MeasureTheory Metric SeibergWitten.DiscSurface SeibergWitten.VortexSurface Set
open SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}
  {F : PlugField o ι a b c thin T L} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {f : Fin g ⊕ Fin g → ℂ → ℂ}
  {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
  {R : Fin g ⊕ Fin g → RaySheet w d} {K₁ h r₀ : ℝ} {Z : ∀ j, D.EdgeSheet (R j) K₁ h r₀ j}
  {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {ℓ' ρ N : ℝ} {K' : ℝ → ℝ} {π : ℝ × M → ℂ}
  {Λ Λ' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {A C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}

/-- The function `a` on the wide strip lives behind the edge `j` of the pages, at the places up to
`x`, and has the component of this edge only. -/
structure DiscSetting.IsTubeFunction (Z : ∀ j, D.EdgeSheet (R j) K₁ h r₀ j) (s x : ℝ)
    (j : Fin g ⊕ Fin g) (a : ℂ → EuclideanSpace ℂ (Fin g)) : Prop where
  isPlaneTest (i : Fin g) : IsPlaneTest (D.stripPart Z s i) fun z => a z i
  mem (z : ℂ) (i : Fin g) (h : a z i ≠ 0) :
    j.elim id id = i ∧ (edgeCoord (zeroSign j) z).re ≤ x

namespace DiscSetting.IsTubeFunction

variable {s x : ℝ} {j : Fin g ⊕ Fin g} {a' : ℂ → EuclideanSpace ℂ (Fin g)}

omit [T2Space M] [CompactSpace M] [CompactSpace S] [RiemannSurface S] [Nonempty S] in
/-- The places of a function in the tube of a handle. -/
theorem lt_re (ha : D.IsTubeFunction Z s x j a') {z : ℂ}
    (hz : z ∈ tsupport fun z => a' z (j.elim id id)) :
    (Z j).back - 8 * D.μ < (edgeCoord (zeroSign j) z).re := by
  obtain ⟨h1, h2⟩ := ((ha.isPlaneTest (j.elim id id)).tsupport_subset hz).1
  rcases j with i | i
  · change _ < 1 / 2 + (1 : ℝ) * (1 / 2 - z.re)
    change z.re < 1 - ((Z (.inl i)).back - 8 * D.μ) at h2
    linarith
  · change _ < 1 / 2 + (-1 : ℝ) * (1 / 2 - z.re)
    change (Z (.inr i)).back - 8 * D.μ < z.re at h1
    linarith

omit [T2Space M] [CompactSpace M] [CompactSpace S] in
/-- The points on the surface of a function in the tube of a handle, if the sheets contain all
points with places near the edges of the pages and behind them. -/
theorem map_eq (ha : D.IsTubeFunction Z s x j a') (hZ : D.IsWideLift Z Φ ξ G ℓ' ρ N K' π Λ Λ' A C)
    (hmap : ∀ (j : Fin g ⊕ Fin g) (q : ℝ × M),
      (edgeCoord (zeroSign j) (π q)).re ∈ Ioo ((Z j).back - 8 * D.μ) ℓ' →
      ∃ j', zeroSign j' = zeroSign j ∧
        (edgeCoord (zeroSign j') (π q)).re ∈ Ioo ((Z j').back - 8 * D.μ) ℓ' ∧
        (Z j').map (π q) = q)
    (hx : x < ℓ') {q : ℝ × M} (hq : Λ q (a' (π q)) ≠ 0 ∨ Λ' q (a' (π q)) ≠ 0) :
    (Z j).map (π q) = q ∧ a' (π q) (j.elim id id) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, a' (π q) i ≠ 0 := by
    by_contra! h1
    have h2 : a' (π q) = 0 := PiLp.ext h1
    simp [h2] at hq
  obtain ⟨rfl, h1⟩ := ha.mem _ i hi
  obtain ⟨j', h5, h6, h7⟩ := hmap j q
    ⟨ha.lt_re (subset_tsupport _ hi), h1.trans_lt hx⟩
  have h8 := hZ.sheet_eq j' _ h6 (a' (π q))
  rw [h7] at h8
  have h9 : a' (π q) (j'.elim id id) ≠ 0 := fun h9 => by
    rw [h8.2.1, h8.2.2.1, h9] at hq
    simp at hq
  obtain ⟨h9, -⟩ := ha.mem _ _ h9
  obtain rfl : j' = j := by
    clear * - h5 h9
    rcases j with j | j <;> rcases j' with j' | j'
    · exact congrArg Sum.inl h9.symm
    · norm_num [zeroSign] at h5
    · norm_num [zeroSign] at h5
    · exact congrArg Sum.inr h9.symm
  exact ⟨h7, hi⟩

omit [T2Space M] [CompactSpace M] [CompactSpace S] in
/-- **In the tube of a handle** the norms in mean square of functions on the wide strip and of their
normal and conormal fields agree up to an absolute constant, if the sheet is a chart with an
absolute constant at the places up to `x₁`. -/
theorem curveIntegral_le (ha : D.IsTubeFunction Z s x j a')
    (hZ : D.IsWideLift Z Φ ξ G ℓ' ρ N K' π Λ Λ' A C)
    (hmap : ∀ (j : Fin g ⊕ Fin g) (q : ℝ × M),
      (edgeCoord (zeroSign j) (π q)).re ∈ Ioo ((Z j).back - 8 * D.μ) ℓ' →
      ∃ j', zeroSign j' = zeroSign j ∧
        (edgeCoord (zeroSign j') (π q)).re ∈ Ioo ((Z j').back - 8 * D.μ) ℓ' ∧
        (Z j').map (π q) = q)
    {x₁ : ℝ} (hx₁ : x₁ < -D.field.delay j / (1 - 2 * ε))
    (hchart : IsCurveChart D.field.isFrame D.u D.v D.σ D.form D.spinor D.radius D.foot 64
      {z | (edgeCoord (zeroSign j) z).re ∈ Ioo ((Z j).back - 8 * D.μ) x₁} (Z j).map
      (fun z => derivMap D.field.frame D.σ ((Z j).map z) ∘SL (Z j).frame z) (Z j).value
      (fun _ => ContinuousLinearMap.mul ℝ ℂ (-I))
      (fun z => ContinuousLinearMap.mul ℝ ℂ ((Z j).turn z)) (Z j).term)
    (hx : x < x₁) (hd : 0 ≤ d)
    (hε : ε < 1 / 2) (hℓ' : ℓ' ∈ Ioc 0 (ℓ / 4)) {φ : ℝ → M → ℍ[ℝ]}
    (hφ : Continuous fun p : ℝ × M => φ p.1 p.2)
    (h : (∀ t y, D.σ t y = 0 → φ t y = Λ (t, y) (a' (π (t, y)))) ∨
      ∀ t y, D.σ t y = 0 → φ t y = Λ' (t, y) (a' (π (t, y)))) :
    curveIntegral D.field.frame D.σ D.foot (fun t y => ‖φ t y‖ ^ 2) ≤ 64 * ∫ z, ‖a' z‖ ^ 2 ∧
      ∫ z, ‖a' z‖ ^ 2 ≤ 64 * curveIntegral D.field.frame D.σ D.foot fun t y => ‖φ t y‖ ^ 2 := by
  have htube : x₁ < 0 := hx₁.trans
    (div_neg_of_neg_of_pos (neg_lt_zero.2 (D.field.delay_pos D.pos hd j)) (by linarith))
  set U : Set ℂ := {z | (edgeCoord (zeroSign j) z).re ∈ Ioo ((Z j).back - 8 * D.μ) x₁}
  set a₁ : ℂ → ℂ := fun z => a' z (j.elim id id)
  have h1 : tsupport a₁ ⊆ U := fun z hz => by
    have h2 : tsupport a₁ ⊆ {z | (edgeCoord (zeroSign j) z).re ≤ x} :=
      closure_minimal (fun z hz => (ha.mem z _ hz).2)
        (isClosed_le (continuous_re.comp (contDiff_edgeCoord _).continuous) continuous_const)
    exact ⟨ha.lt_re hz, (h2 hz).trans_lt hx⟩
  have h2 (z : ℂ) : ‖a' z‖ ^ 2 = ‖a₁ z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun i _ hi => ?_
    rw [by_contra fun h3 => hi (ha.mem z i h3).1.symm, norm_zero, zero_pow two_ne_zero]
  have h3 : ∫ z in U, ‖a₁ z‖ ^ 2 = ∫ z, ‖a' z‖ ^ 2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_]
    · simp only [h2]
    · rw [image_eq_zero_of_notMem_tsupport fun h3 => hz (h1 h3), norm_zero, zero_pow two_ne_zero]
  rw [← h3]
  refine hchart.curveIntegral_le φ hφ (tsupport a₁)
    (ha.isPlaneTest _).hasCompactSupport h1 (fun t y h0 hy => ?_) a₁ ?_
  · obtain ⟨h4, h5⟩ := ha.map_eq hZ hmap (hx.trans (htube.trans hℓ'.1)) (q := (t, y)) <| by
      rcases h with h | h <;> rw [h t y h0] at hy
      exacts [.inl hy, .inr hy]
    exact ⟨_, subset_tsupport _ h5, h4⟩
  · have h4 (z : ℂ) (hz : z ∈ U) := hZ.sheet_eq j z ⟨hz.1, hz.2.trans (htube.trans hℓ'.1)⟩ (a' z)
    have h5 (z : ℂ) (hz : z ∈ U) := ((Z j).mem_domain z
      ⟨hz.1, hz.2.trans (htube.trans (hℓ'.1.trans_le hℓ'.2))⟩).2.2.1
    refine h.imp (fun h z hz => ?_) fun h z hz => ?_
    · rw [h _ _ (h5 z hz), Prod.mk.eta, (h4 z hz).1, (h4 z hz).2.1]
      rfl
    · rw [h _ _ (h5 z hz), Prod.mk.eta, (h4 z hz).1, (h4 z hz).2.2.1]

end DiscSetting.IsTubeFunction

end SeibergWitten.HeegaardPlug
