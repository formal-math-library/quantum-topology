
/-
The norms of normal fields in the pages of a plug.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.MotionBound
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageMotion
import Canon.Lemmas.SeibergWitten.HeegaardPlug.QuietLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ThickPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TupleForm
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisDisc
import Canon.Lemmas.SeibergWitten.VortexSurface.TangentModes

/-!
# The norm of normal fields in the pages

In the pages of a plug the normal fields of the surface of a disc are linear forms on the motions of
its tuples. The norm of a field, taken with the density of the surface, is bounded by that of the
form, also near the short orbit and near the branch points of the disc.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_norm_motion_le`: motions of one point.
* `SeibergWitten.HeegaardPlug.PlugField.exists_norm_le_of_isTupleForm`: forms on the motions.
-/

open Complex EmbeddedContact Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR
open HeegaardFloer Manifold Metric FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open SeibergWitten.VortexPosition SeibergWitten.VortexSurface SymmetricProductSpace Topology
open scoped ComplexConjugate ContDiff ENNReal Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Complex linear maps to the quaternions. -/
private theorem apply_smul {v : Fin 3 → ℝ} {L : ℂ × ℂ →L[ℝ] ℍ[ℝ]}
    (hL : ∀ x, L (I • x) = imQ v * L x) (α : ℂ) (x : ℂ × ℂ) :
    L (α • x) = (α.re • (1 : ℍ[ℝ]) + α.im • imQ v) * L x := by
  have h1 : α • x = α.re • x + α.im • (I • x) := by
    conv_lhs => rw [← re_add_im α, add_smul, mul_smul]
    rfl
  rw [h1, map_add, map_smul, map_smul, hL, add_mul, smul_one_mul, smul_mul_assoc]

/-- Two complex vectors are at least as long as their determinant. -/
private theorem exists_mul_norm_le {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {L : ℂ × ℂ →L[ℝ] ℍ[ℝ]}
    (hL : ∀ x, L (I • x) = imQ v * L x) (h1 : L (I, 0) = 1) {κ : ℝ} (hκ : 0 ≤ κ) (s z b : ℂ) :
    ∃ a, κ * ‖L (a, b)‖ ≤ ‖L (κ, s)‖ * ‖L (κ * z, s * z + b)‖ := by
  have hV : imQ v * imQ v = -1 := imQ_mul_self_of_dotProduct_self hv
  let c (α : ℂ) : ℍ[ℝ] := α.re • 1 + α.im • imQ v
  have hc (α : ℂ) (x : ℂ × ℂ) : L (α • x) = c α * L x := apply_smul hL α x
  obtain ⟨a, ha⟩ : ∃ a, L (a, b) = betaPart v v (L (0, b)) := by
    have h2 := (eq_re_add_smul_imQ_of_commute hv (imQ_mul_alphaPart (φ := L (0, b)) hv hv)).1
    set α : ℂ := ⟨(alphaPart v v (L (0, b))).re, imVec (alphaPart v v (L (0, b))) ⬝ᵥ v⟩
    have h3 : alphaPart v v (L (0, b)) = L (α • (I, 0)) := by
      rw [h2, hc, h1, mul_one]
      simp [c, α, ← Quaternion.coe_mul_eq_smul _ (1 : ℍ[ℝ])]
    refine ⟨-(α * I), ?_⟩
    rw [eq_sub_of_add_eq' (alphaPart_add_betaPart v v _), h3, ← map_sub]
    simp
  have hm (α β : ℂ) : c α * star (c β) = c (α * conj β) := by
    simp [c, star_imQ, mul_add, add_mul, hV]
    module
  have h2 : L (κ, s) = c s * L (0, 1) - κ • imQ v := by
    rw [← hc, ← mul_one (imQ v), ← h1, ← hL, ← map_smul, ← map_sub]
    simp
  have h3 : L (0, b) = c b * L (0, 1) := by
    rw [← hc]
    simp
  have h4 : L (0, b) * star (L (κ, s)) = Quaternion.normSq (L (0, 1)) • c (b * conj s) +
      κ • (L (0, b) * imQ v) := by
    rw [← hm, h3, h2, star_sub, star_mul, mul_sub, mul_assoc (c b), ← mul_assoc (L (0, 1)),
      Quaternion.self_mul_star]
    simp [star_imQ, Quaternion.coe_mul_eq_smul]
  have h5 : L (κ * z, s * z + b) = c z * L (κ, s) + L (0, b) := by
    rw [← hc z, ← map_add L]
    simp [mul_comm z]
  obtain ⟨q, hq⟩ : ∃ q, q = L (κ * z, s * z + b) * star (L (κ, s)) := ⟨_, rfl⟩
  have h6 : q + imQ v * q * imQ v = (2 * κ) • (L (a, b) * imQ v) := by
    rw [hq, h5, add_mul, h4, mul_assoc (c z), Quaternion.self_mul_star,
      Quaternion.mul_coe_eq_smul, ha]
    simp [betaPart, c, mul_add, add_mul, mul_assoc, hV]
    module
  have h7 : ‖imQ v‖ = 1 := by
    have h8 := congrArg norm hV
    rw [norm_mul, norm_neg, norm_one] at h8
    nlinarith [norm_nonneg (imQ v)]
  have h8 : ‖star (L (κ, s))‖ = ‖L (κ, s)‖ := by simp
  have h9 := norm_add_le q (imQ v * q * imQ v)
  rw [h6, norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two hκ)] at h9
  simp only [hq, norm_mul, h7, h8, mul_one, one_mul] at h9
  exact ⟨a, by linarith⟩

/-- The part of a quaternion along a complex line. -/
private theorem exists_eq_add_apply_smul {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {L : ℂ × ℂ →L[ℝ] ℍ[ℝ]}
    (hL : ∀ x, L (I • x) = imQ v * L x) {x : ℂ × ℂ} (hx : L x ≠ 0) (w : ℍ[ℝ]) : ∃ α : ℂ,
      w = (1 / 2 : ℝ) • ((w * (L x)⁻¹ + imQ v * (w * (L x)⁻¹) * imQ v) * L x) + L (α • x) := by
  have hV : imQ v * imQ v = -1 := imQ_mul_self_of_dotProduct_self hv
  obtain ⟨q, hq⟩ : ∃ q, q = w * (L x)⁻¹ := ⟨_, rfl⟩
  set c := (1 / 2 : ℝ) • (q - imQ v * q * imQ v) with hc
  have h1 : imQ v * c = c * imQ v := by
    rw [hc, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc _ (imQ v) (imQ v), hV,
      ← mul_assoc, ← mul_assoc, hV]
    simp [add_comm]
  have h2 := (eq_re_add_smul_imQ_of_commute hv h1).1
  rw [← mul_one (c.re : ℍ[ℝ]), Quaternion.coe_mul_eq_smul] at h2
  refine ⟨⟨c.re, imVec c ⬝ᵥ v⟩, ?_⟩
  rw [apply_smul hL, ← h2, hc, ← hq, ← smul_mul_assoc, ← add_mul, ← smul_add, add_add_sub_cancel,
    ← two_smul ℝ, smul_smul, hq]
  simp [hx]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- The pages as complex coordinates. -/
private theorem PlugField.boxQuaternion_pageMap (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : 0 < ε) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {ζ w : ℂ}
    (hζ : ζ.re ∈ Ioo ε (1 - ε)) (hw : w ∈ φ.target) (h0 : φ.symm w ≠ c.symm 0) :
    let f (x : ℂ × ℂ) : ℝ × M := F.pageMap (x.1, φ.symm x.2)
    let B := boxQuaternion F.isFrame f (ζ, w)
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f (ζ, w) ∧ Function.Bijective B ∧
      B (I, 0) = 1 ∧ F.field (f (ζ, w)).2 ⬝ᵥ F.field (f (ζ, w)).2 = 1 ∧
        ∀ x, B (I • x) = imQ (F.field (f (ζ, w)).2) * B x := by
  intro f B
  let U : Set (S × ℝ) := {q ∈ F.page.source | q.2 ∈ Ioo (1 + ε) (2 - ε)}
  let V : Set (ℂ × ℂ) := {x | x.2 ∈ φ.target ∧ (φ.symm x.2, 2 - x.1.re) ∈ U}
  have hf : IsBox (leftMul F.isFrame F.field) V f fun _ => I • ContinuousLinearMap.id ℝ _ :=
    F.toExactField.isBox_discMap F.isSmoothChart_page (fun q hq => hq.1)
      (fun q hq => (hF q hq.1 hq.2).1) (fun q hq => (hF q hq.1 hq.2).2) hφ
  have hV : IsOpen V := by
    have h1 : ContinuousOn (fun x : ℂ × ℂ => (φ.symm x.2, 2 - x.1.re)) (Prod.snd ⁻¹' φ.target) :=
      (φ.continuousOn_symm.comp continuousOn_snd fun _ hx => hx).prodMk (by fun_prop)
    exact h1.isOpen_inter_preimage (φ.open_target.preimage continuous_snd)
      (F.page.open_source.inter (isOpen_Ioo.preimage continuous_snd))
  have hU : (φ.symm w, 2 - ζ.re) ∈ U := ⟨mem_page_source_of_mem_Ioo h0
    ⟨by linarith [hζ.2], by linarith [hζ.1]⟩, by linarith [hζ.2], by linarith [hζ.1]⟩
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f (ζ, w) :=
    hf.contMDiffOn.contMDiffAt (hV.mem_nhds ⟨hw, hU⟩)
  have h2 := isInvertible_boxQuaternion F.isFrame (hf.injective_boxDeriv (ζ, w) ⟨hw, hU⟩)
  refine ⟨h1, ⟨h2.injective, h2.surjective⟩, (boxQuaternion_eq_ofReal (boxDeriv_eq_of_raise
    (h1.mdifferentiableAt (by simp)) fun t => ?_)).trans (by simp), (hF _ hU.1 hU.2).2,
    boxQuaternion_apply hf ⟨hw, hU⟩⟩
  simp [f, raise, PlugField.pageMap, discMap]
  ring

variable [CompactSpace M] [CompactSpace S] [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {x y : SymmetricProductSpace S g} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}

/-- **Motions of one point in the pages** are bounded by the normal velocity of the surface, taken
with its density, and each normal vector is a velocity. -/
theorem PlugField.exists_norm_motion_le (F : PlugField o ι a b c thin T L)
    (hD : IsPlugDiagram a b c T) {ε : ℝ} (hε : ε ∈ Ioc 0 (1 / 4))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) :
    ∃ K : ℝ, ∀ {μ : ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
      {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
      {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, μ ∈ Ioc 0 (ε / 2) →
      IsCurveSetting he τ v Ω σ P B d foot R' →
      ∀ ζ : ℂ, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
        ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r : ℝ), closedBall c' r ⊆ φ.target →
        stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g →
        let s (ζ : ℂ) : ℂ := c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im))
        let G (y : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (y.1, φ.symm y.2))
        let p (ζ : ℂ) : ℝ × M := G (ζ, s ζ)
        φ.symm (s ζ) ≠ c.symm 0 → p ζ ∈ interior Ω → (∀ᶠ ζ' in 𝓝 ζ, σ (p ζ').1 (p ζ').2 = 0) →
        (∀ᶠ x in 𝓝 (p ζ), v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2) →
        ∀ h : ℍ[ℝ], mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ (1 : ℂ) = tangentVector e (p ζ) h →
          (∀ (b : ℂ) (w : ℍ[ℝ]), mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, s ζ) ((0 : ℂ), b) =
            tangentVector e (p ζ) w → ‖pointMotion Ψ u φ c' r (ζ.re, ζ.im) b‖ ≤
              K * (‖h‖ * ‖derivMap e σ (p ζ) w‖)) ∧
          ∀ X, imQ (v (p ζ).1 (p ζ).2) * X = X * imQ (direction he τ (p ζ).2) →
            ∃ (b : ℂ) (w : ℍ[ℝ]), mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, s ζ)
              ((0 : ℂ), b) = tangentVector e (p ζ) w ∧ derivMap e σ (p ζ) w = X := by
  -- finitely many charts of the surface
  have hφ₀ (x : S) : chartAt ℂ x ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S :=
    IsManifold.chart_mem_maximalAtlas x
  choose r₀ hr₀ hr using fun x : S => nhds_basis_closedBall.mem_iff.1
    ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))
  choose C₁ hC₁ using fun x => exists_norm_pointMotion_le h hξ (hφ₀ x) (hr x)
  choose C₂ hC₂ using fun x => F.exists_norm_le_pageMap hD hε hF (hφ₀ x) (hr x)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover
    (fun x => (chartAt ℂ x).symm '' closedBall (chartAt ℂ x x) (r₀ x)) fun x => by
      have h1 := (chartAt ℂ x).symm.image_mem_nhds (mem_chart_target ℂ x)
        (closedBall_mem_nhds _ (hr₀ x))
      rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at h1
  obtain ⟨K, hK⟩ := (t.image fun x => 2 * |C₁ x| * |C₂ x|).exists_le
  refine ⟨K, ?_⟩
  intro μ e he v τ Ω σ P B d foot R' hμ hS ζ hζ φ hφ c' r hc hq s G p h0 hp hσ hev h₁ hh₁
  obtain ⟨x₀, hx₀, w₀, hw₀, hws⟩ := mem_iUnion₂.1 (ht.ge (mem_univ (φ.symm (s ζ))))
  set φ₀ := chartAt ℂ x₀
  have hsφ : s ζ ∈ φ.target := by
    obtain ⟨t, h1, h2, h3, h4⟩ := exists_points_eq_cons_coordinate hq rfl
    rw [show s ζ = φ (φ.symm (s ζ)) from
      (congrArg (c' + ·) (coordinate_eq h1 h2 h3 h4)).trans (add_sub_cancel _ _)]
    exact φ.map_source h2
  have hsφ₀ : φ.symm (s ζ) ∈ φ₀.source := hws ▸ φ₀.map_target (hr x₀ hw₀)
  have hζs : ζ.re ∈ Ioo (0 : ℝ) 1 := by
    constructor <;> nlinarith [hζ.1, hζ.2, hμ.1, hε.2]
  -- the coordinates
  set κ : ℝ := 1 - 2 * ε + 2 * μ
  have hκ : 1 / 2 ≤ κ := by linarith [hε.2, hμ.1]
  set ζ' : ℂ := (ε - μ : ℝ) + κ * ζ with hζ'
  have hζr : ζ'.re ∈ Ioo ε (1 - ε) := by simpa [hζ'] using hζ
  obtain ⟨hf₀, hB, hB1, hv₀, hBv⟩ :=
    F.boxQuaternion_pageMap hε.1 hF (hφ₀ x₀) hζr (hr x₀ hw₀) (hws ▸ h0)
  set f₀ : ℂ × ℂ → ℝ × M := fun x => F.pageMap (x.1, φ₀.symm x.2)
  set L := boxQuaternion F.isFrame f₀ (ζ', w₀)
  -- the derivatives of the maps
  set δ := deriv (φ₀ ∘ φ.symm) (s ζ)
  have hG := (mdifferentiableAt_page F hε (fun x hx hx' => (hF x hx hx').1) hζ hφ hsφ h0).1
  have hG' (z w : ℂ) : mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, s ζ) (z, w) =
      tangentVector e (p ζ) (L (κ * z, δ * w)) := by
    let Θ (y : ℂ × ℂ) : ℂ × ℂ := ((ε - μ : ℝ) + κ * y.1, (φ₀ ∘ φ.symm) y.2)
    have h1 : G =ᶠ[𝓝 (ζ, s ζ)] fun y => f₀ (Θ y) := by
      filter_upwards [continuousAt_snd.eventually ((φ.continuousAt_symm hsφ).eventually_mem
        (φ₀.open_source.mem_nhds hsφ₀))] with y hy
      simp [G, f₀, Θ, φ₀.left_inv hy, narrowPoint, κ]
    have h2 : Θ (ζ, s ζ) = (ζ', w₀) :=
      congrArg (Prod.mk ζ') ((congrArg φ₀ hws.symm).trans (φ₀.right_inv (hr x₀ hw₀)))
    have h3 := (ChartChange.hasStrictDerivAt hφ (hφ₀ x₀) (φ.map_target hsφ) hsφ₀).hasDerivAt
    rw [φ.right_inv hsφ] at h3
    have h4 : HasFDerivAt (𝕜 := ℝ) Θ _ (ζ, s ζ) :=
      (((hasFDerivAt_fst.const_mul _).const_add _).prodMk
        (h3.comp_hasFDerivAt (𝕜 := ℂ) (ζ, s ζ) hasFDerivAt_snd)).restrictScalars ℝ
    have h5 := boxQuaternion_eq_comp (he := F.isFrame) h1 (h2 ▸ hf₀) h4.differentiableAt
    rw [h4.fderiv, h2] at h5
    refine (boxDeriv_eq_mfderiv hG _).symm.trans
      ((tangentVector_boxQuaternion (he := F.isFrame) G _ _).symm.trans ?_)
    rw [h5]
    simp only [tangentVector, hev.self_of_nhds.2]
    rfl
  have hs : DifferentiableAt ℂ s ζ := (contDiffAt_const.add
    (((contMDiffOn_coordinate hφ hc).contMDiffAt ((isOpen_onePoint hc).mem_nhds hq)).comp ζ
      (contMDiffAt_stripForm hhol hζs)).contDiffAt).differentiableAt (by simp)
  have hp' := hG.hasMFDerivAt.comp ζ (f := fun ζ => (ζ, s ζ))
    ((hasFDerivAt_id (𝕜 := ℝ) ζ).prodMk hs.hasDerivAt.complexToReal_fderiv).hasMFDerivAt
  have hpz (z : ℂ) : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ z =
      tangentVector e (p ζ) (L (κ * z, δ * (deriv s ζ * z))) :=
    (DFunLike.congr_fun hp'.mfderiv z).trans (hG' z (deriv s ζ * z))
  have hh : h₁ = L (κ, δ * deriv s ζ) :=
    injective_tangentVector he (hh₁.symm.trans ((hpz 1).trans (by simp)))
  -- normal vectors as motions
  have hn := contMDiff_direction he _ hS.contMDiff_field hS.field_ne_zero
  have hσ0 : σ (p ζ).1 (p ζ).2 = 0 := hσ.self_of_nhds
  have hδ : δ ≠ 0 := by
    have h3 := ChartChange.deriv_ne_zero hφ (hφ₀ x₀) (φ.map_target hsφ) hsφ₀
    rwa [φ.right_inv hsφ] at h3
  have hκ0 : (κ : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : κ ≠ 0)
  have h3 (z : ℂ) : derivMap e σ (p ζ) (L (κ * z, δ * (deriv s ζ * z))) = 0 := by
    refine (derivMap_eq_fderiv (f := p) hS.isNormalSection.contMDiff hp'.mdifferentiableAt
      (hpz z)).trans ?_
    rw [(show (fun ζ => σ (p ζ).1 (p ζ).2) =ᶠ[𝓝 ζ] fun _ => 0 from hσ).fderiv_eq]
    simp
  refine ⟨fun b w hw => ?_, fun X hX => ?_⟩
  · set V := v (p ζ).1 (p ζ).2 with hV
    have hpf : f₀ (ζ', w₀) = p ζ := by
      simp [f₀, p, G, narrowPoint, hws, ζ', κ]
    rw [hpf, ← hev.self_of_nhds.1] at hv₀ hBv
    have hw' : w = L (0, δ * b) :=
      injective_tangentVector he (hw.symm.trans ((hG' 0 b).trans (by simp)))
    have hh0 : h₁ ≠ 0 := fun h0 => hκ0 (congrArg Prod.fst (hB.1 ((hh.symm.trans h0).trans
      (map_zero L).symm)))
    have hh' : derivMap e σ (p ζ) h₁ = 0 := by
      rw [hh]
      simpa using h3 1
    have h4 := normalVector_derivMap hS.isNormalSection hn
      (fun y => dotProduct_direction_self he τ (hS.field_ne_zero y)) hS.contMDiff
      hS.dotProduct_self hσ0 (interior_subset hp) hh' hh0 w
    set X := derivMap e σ (p ζ) w with hX
    obtain ⟨α, hα⟩ := exists_eq_add_apply_smul hv₀ hBv (x := (κ, δ * deriv s ζ)) (hh ▸ hh0) w
    rw [← hh, ← h4] at hα
    obtain ⟨a, ha⟩ := exists_mul_norm_le hv₀ hBv hB1 (κ := κ) (by linarith) (δ * deriv s ζ) (-α)
      (δ * b)
    have h5 : L (κ * -α, δ * deriv s ζ * -α + δ * b) = normalVector e σ (p ζ).1 (p ζ).2 X := by
      refine Eq.trans ?_ (eq_sub_of_add_eq hα.symm).symm
      rw [hw', ← map_sub]
      simp [sub_eq_neg_add, mul_comm α]
    rw [← hh, h5, hS.isNormalSection.norm_normalVector hσ0 (interior_subset hp)
      (hS.isNormalSection.imQ_mul_derivMap hn hS.contMDiff hσ0 w)] at ha
    have h6 := hC₁ x₀ (ζ.re, ζ.im) ⟨⟨hζs.1.le, hζs.2.le⟩, mem_univ _⟩ φ hφ c' r hc hq
      ⟨w₀, hw₀, hws⟩ b
    have h7 := hC₂ x₀ ζ' w₀ hζr hw₀ (hws ▸ h0) (a, δ * b)
    calc ‖pointMotion Ψ u φ c' r (ζ.re, ζ.im) b‖ ≤ |C₁ x₀| * ‖δ * b‖ := by
          grw [h6, ← le_abs_self (C₁ x₀)]
      _ ≤ |C₁ x₀| * (|C₂ x₀| * ‖L (a, δ * b)‖) := by grw [h7, ← le_abs_self (C₂ x₀)]
      _ ≤ |C₁ x₀| * (|C₂ x₀| * (2 * (‖h₁‖ * ‖X‖))) := by
        gcongr
        nlinarith [norm_nonneg (L (a, δ * b))]
      _ = 2 * |C₁ x₀| * |C₂ x₀| * (‖h₁‖ * ‖X‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hK _ (Finset.mem_image_of_mem _ hx₀)) (by positivity)
  · obtain ⟨x, hx⟩ := hB.2 (normalVector e σ (p ζ).1 (p ζ).2 X)
    obtain ⟨z, b, rfl⟩ : ∃ z b : ℂ, x = (κ * z, δ * (deriv s ζ * z) + δ * b) :=
      ⟨x.1 / κ, x.2 / δ - deriv s ζ * (x.1 / κ), Prod.ext (by field_simp) (by field_simp; ring)⟩
    refine ⟨b, L (0, δ * b), by simpa using hG' 0 b, ?_⟩
    rw [← hS.isNormalSection.derivMap_normalVector hn hS.contMDiff hσ0 (interior_subset hp) hX,
      ← hx, ← add_zero (derivMap e σ (p ζ) (L (0, _))), ← h3 z, ← map_add, ← map_add]
    simp [add_comm]

/-- **The norm of a normal field in the pages** is bounded by that of the form on the motions of the
tuple. -/
theorem PlugField.exists_norm_le_of_isTupleForm (F : PlugField o ι a b c thin T L)
    (hD : IsPlugDiagram a b c T) {ε : ℝ} (hε : ε ∈ Ioc 0 (1 / 4))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) :
    ∃ K : ℝ, ∀ {μ : ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
      {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
      {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, μ ∈ Ioc 0 (ε / 2) →
      IsCurveSetting he τ v Ω σ P B d foot R' →
      ∀ ζ : ℂ, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
        ∀ (l : (Fin g → ℂ) →L[ℝ] ℝ) (f : ℝ × M → ℍ[ℝ] → ℍ[ℝ]), F.IsTupleForm ε μ e σ Ψ u ζ l f →
        ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r : ℝ), closedBall c' r ⊆ φ.target →
        stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g →
        let s (ζ : ℂ) : ℂ := c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im))
        let p (ζ : ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (ζ, φ.symm (s ζ)))
        φ.symm (s ζ) ≠ c.symm 0 → p ζ ∈ interior Ω → (∀ᶠ ζ' in 𝓝 ζ, σ (p ζ').1 (p ζ').2 = 0) →
        (∀ᶠ x in 𝓝 (p ζ), v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2) →
        ∀ h : ℍ[ℝ], mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ (1 : ℂ) = tangentVector e (p ζ) h →
          imQ (v (p ζ).1 (p ζ).2) * f (p ζ) h = f (p ζ) h * imQ (direction he τ (p ζ).2) →
            ‖f (p ζ) h‖ ≤ K * (‖h‖ * ‖l‖) := by
  obtain ⟨K, hK⟩ := F.exists_norm_motion_le hD hε hF h hhol hξ
  refine ⟨|K|, fun {μ e he v τ Ω σ P B d foot R'} hμ hS ζ hζ l f hf φ hφ c' r hc hq => ?_⟩
  intro s p h0 hp hσ hev h₁ hh₁ hX
  obtain ⟨h2, h3⟩ := hK hμ hS ζ hζ φ hφ c' r hc hq h0 hp hσ hev h₁ hh₁
  obtain ⟨b, w, hw, hwX⟩ := h3 _ hX
  have h4 := (h2 b w hw).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
  have h5 := hf φ hφ c' r hc hq h0 b h₁ w hh₁ hw
  rw [hwX] at h4 h5
  rw [real_inner_self_eq_norm_sq] at h5
  obtain h6 | h6 := (norm_nonneg (f (p ζ) h₁)).eq_or_lt
  · rw [← h6]
    positivity
  · refine le_of_mul_le_mul_right ?_ h6
    rw [← sq, h5]
    exact ((le_abs_self _).trans (l.le_opNorm _)).trans ((mul_le_mul_of_nonneg_left h4
      (norm_nonneg l)).trans_eq (by ring))

end SeibergWitten.HeegaardPlug
