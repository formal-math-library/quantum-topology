/-
The limits of sections that come to rest.
-/
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen
import Canon.Lemmas.SeibergWitten.MovingPath.AxisChartFamily
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentSection
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscField
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionEnd
import Canon.Lemmas.SeibergWitten.VortexSurface.SteadyLimit
import Canon.Lemmas.SeibergWitten.VortexSurface.TransverseZeros

/-!
# Limits of sections

A section over the product of the line with a three-manifold, with zeros on a surface, may come to
rest with its field. Then its limit at either end is a section for the limit of the field, which
does not depend on the time, if it is transverse at its zeros: these are limits of zeros at late
times, so the condition on the derivatives passes to them.

## Main results

* `SeibergWitten.VortexSurface.IsSteady.exists_tendsto`,
  `SeibergWitten.VortexSurface.IsSteady.tendsto_pathDeriv`: the values and derivatives converge.
* `SeibergWitten.MovingPath.isMovingSectionAt_limit`: the limit is a section.
-/

open Complex Filter Function Manifold Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {σ : ℝ → Y → ℍ[ℝ]}

/-- Injective coordinates of a line of spinors are onto. -/
private theorem exists_apply_eq {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    {π : ℍ[ℝ] →L[ℝ] ℂ} (h : ∀ w, imQ v * w = w * imQ n → π w = 0 → w = 0) (ζ : ℂ) :
    ∃ w, imQ v * w = w * imQ n ∧ π w = ζ := by
  obtain ⟨a, ha⟩ := exists_alphaPart_ne_zero v n
  have hq := imQ_mul_alphaPart (φ := a) hv hn
  obtain ⟨q, hqa⟩ : ∃ q, q = alphaPart v n a := ⟨_, rfl⟩
  rw [← hqa] at ha hq
  let M : ℂ →L[ℝ] ℍ[ℝ] := reCLM.smulRight q + imCLM.smulRight (q * imQ n)
  have hM (z : ℂ) : M z = z.re • q + z.im • (q * imQ n) := rfl
  have hMv (z : ℂ) : imQ v * M z = M z * imQ n := by
    rw [hM, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      ← mul_assoc, hq]
  have hi : Injective (π ∘L M).toLinearMap := (injective_iff_map_eq_zero _).2 fun z hz => by
    have h1 : q * (z.re • 1 + z.im • imQ n) = 0 := by
      rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one]
      exact h _ (hMv z) hz
    have h2 := (mul_eq_zero.1 h1).resolve_left ha
    have h3 : z.re = 0 := by simpa [imQ_re] using congrArg QuaternionAlgebra.re h2
    rw [h3, zero_smul, zero_add, smul_eq_zero] at h2
    refine Complex.ext h3 (h2.resolve_right fun h4 => ?_)
    have h5 := imQ_mul_self_of_dotProduct_self hn
    rw [h4, mul_zero] at h5
    exact one_ne_zero (neg_eq_zero.1 h5.symm)
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.1 hi ζ
  exact ⟨M z, hMv z, hz⟩

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivative at a transverse zero is onto. -/
private theorem exists_pathDeriv_eq {v n : Fin 3 → ℝ} {t : ℝ} {y : Y}
    (h : ∀ w, imQ v * VortexSurface.pathDeriv e σ t y w = VortexSurface.pathDeriv e σ t y w * imQ n)
    (h0 : ∀ w, imQ v * w = w * imQ n → normalVector e σ t y w = 0 → w = 0) {w : ℍ[ℝ]}
    (hw : imQ v * w = w * imQ n) : ∃ a, VortexSurface.pathDeriv e σ t y a = w := by
  obtain ⟨_, ⟨a, rfl⟩, s, hs, hrs⟩ := (LinearMap.range
    (derivMap e σ (t, y)).toLinearMap).exists_add_mem_mem_orthogonal w
  have h1 : derivMap e σ (t, y) a = VortexSurface.pathDeriv e σ t y a := derivMap_apply ..
  refine ⟨a, ?_⟩
  rw [← h1]
  have h2 : s = 0 := h0 s ?_ ?_
  · rw [hrs, h2, add_zero]
    rfl
  · have h3 : s = w - VortexSurface.pathDeriv e σ t y a := by
      rw [← h1, hrs]
      exact (add_sub_cancel_left _ _).symm
    rw [h3, mul_sub, sub_mul, hw, h]
  · refine Finset.sum_eq_zero fun k _ => ?_
    have h3 := Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self
      (derivMap e σ (t, y)).toLinearMap (unit k)) hs
    have h4 : derivMap e σ (t, y) (unit k) = VortexSurface.pathDeriv e σ t y (unit k) :=
      derivMap_apply ..
    rw [← h4]
    exact (congrArg (· • unit k) h3).trans (zero_smul ℝ _)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The extension of a path that comes to rest contains its limit. -/
theorem tendsto_extension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → Y → F} {ς : ℤˣ} {g : ℝ → ℝ → Y → F}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, F) ∞
      fun x : ℝ × ℝ × Y => g x.1 x.2.1 x.2.2)
    (h : ∀ a > 0, ∀ s, g a s = f (s + (ς : ℤ) / a)) (y : Y) :
    Tendsto (fun p : ℝ × Y => f ((ς : ℤ) * p.1) p.2) (atTop ×ˢ 𝓝 y) (𝓝 (g 0 0 y)) := by
  have h1 : Tendsto (fun p : ℝ × Y => (p.1⁻¹, (0 : ℝ), p.2)) (atTop ×ˢ 𝓝 y) (𝓝 (0, 0, y)) :=
    (tendsto_inv_atTop_zero.comp tendsto_fst).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_snd)
  refine ((hg.continuous.tendsto (0, 0, y)).comp h1).congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop 0)] with p hp
  simp only [comp_apply, h _ (inv_pos.2 hp), zero_add, div_inv_eq_mul]

variable [CompactSpace Y] [T2Space Y]

include he in
/-- Paths that come to rest have smooth limits. -/
theorem _root_.SeibergWitten.VortexSurface.IsSteady.exists_tendsto {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : ℝ → Y → F}
    (hf : IsSteady e f) (ς : ℤˣ) : ∃ f' : Y → F, ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ f' ∧
      ∀ y, Tendsto (fun t => f ((ς : ℤ) * t) y) atTop (𝓝 (f' y)) := by
  obtain ⟨g, hg, hg1, -⟩ := hf.exists_extension he ς
  exact ⟨g 0 0, hg.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)),
    fun y => (tendsto_extension hg hg1 y).comp (tendsto_id.prodMk tendsto_const_nhds)⟩

include he in
/-- The derivatives of a path that comes to rest converge to those of its limit. -/
theorem _root_.SeibergWitten.VortexSurface.IsSteady.tendsto_pathDeriv {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {σ : ℝ → Y → F}
    (hσ : IsSteady e σ) {ς : ℤˣ} {y : Y} {σ' : Y → F}
    (h : ∀ᶠ z in 𝓝 y, Tendsto (fun t => σ ((ς : ℤ) * t) z) atTop (𝓝 (σ' z))) {a : ℝ × Y → ℍ[ℝ]}
    {b : ℍ[ℝ]} (ha : Tendsto a (atTop ×ˢ 𝓝 y) (𝓝 b)) :
    Tendsto (fun p : ℝ × Y => VortexSurface.pathDeriv e σ ((ς : ℤ) * p.1) p.2 (a p))
      (atTop ×ˢ 𝓝 y) (𝓝 (VortexSurface.pathDeriv e (fun _ => σ') 0 y b)) := by
  have h1 (f : ℝ → Y → F) (t : ℝ) (y : Y) (w : ℍ[ℝ]) := pathDeriv_eq_sum (e := e) f t y w
  simp only [h1 _ _ _ (a _), h1 _ _ _ b]
  refine tendsto_finsetSum _ fun k _ =>
    (((innerSL ℝ (unit k)).continuous.tendsto b).comp ha).smul ?_
  refine Fin.cases ?_ (fun k => ?_) k
  · obtain ⟨δ, hδ, h2⟩ := hσ.exists_velocity
    obtain ⟨C, hC⟩ := h2 []
    have h3 : VortexSurface.pathDeriv e (fun _ => σ') 0 y (unit 0) = 0 := by
      simp [pathDeriv_unit_zero]
    have h4 : Tendsto (fun p : ℝ × Y => C * Real.exp (-(δ * |((ς : ℤ) * p.1 : ℝ)|)))
        (atTop ×ˢ 𝓝 y) (𝓝 0) := by
      have h5 : Tendsto (fun t : ℝ => C * Real.exp (-(δ * t))) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop hδ)).const_mul C
      refine (h5.comp (tendsto_abs_atTop_atTop.comp tendsto_fst)).congr fun p => ?_
      rcases Int.units_eq_one_or ς with rfl | rfl <;> simp
    rw [h3]
    exact squeeze_zero_norm (fun p => hC ((ς : ℤ) * p.1, p.2) trivial) h4
  · obtain ⟨ρ, hρ, hρ1, -⟩ := hσ.exists_extension he ς
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : ℝ × Y => ρ p.1 0 p.2 :=
      hρ.comp (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd))
    have h3 := (contMDiff_pathDeriv he (f := fun a z => ρ a 0 z) h2
      (unit k.succ)).continuous.tendsto (0, y)
    have h4 : Tendsto (fun p : ℝ × Y => (p.1⁻¹, p.2)) (atTop ×ˢ 𝓝 y) (𝓝 (0, y)) :=
      (tendsto_inv_atTop_zero.comp tendsto_fst).prodMk_nhds tendsto_snd
    have h5 : ρ 0 0 =ᶠ[𝓝 y] σ' := h.mono fun z hz => tendsto_nhds_unique
      ((tendsto_extension hρ hρ1 z).comp (tendsto_id.prodMk tendsto_const_nhds)) hz
    replace h3 := h3.comp h4
    simp only [pathDeriv_unit_succ] at h3 ⊢
    have h6 : frameDeriv e k (ρ 0 0) y = frameDeriv e k σ' y :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] F => L (e k y)) h5.mfderiv_eq
    rw [← h6]
    refine h3.congr' ?_
    filter_upwards [tendsto_fst.eventually (eventually_gt_atTop 0)] with p hp
    simp only [comp_apply, hρ1 _ (inv_pos.2 hp), zero_add, div_inv_eq_mul]

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn

omit [CompactSpace Y] [T2Space Y] in
/-- Near a transverse zero of a section there are zeros at later times. -/
private theorem frequently_eq_zero {v : ℝ → Y → Fin 3 → ℝ} {y : Y}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : v 0 y ⬝ᵥ v 0 y = 1) (hσv : ∀ᶠ p : ℝ × Y in 𝓝 (0, y),
      imQ (v p.1 p.2) * σ p.1 p.2 = σ p.1 p.2 * imQ (direction he u p.2)) (h0 : σ 0 y = 0)
    (h : ∀ w, imQ (v 0 y) * w = w * imQ (direction he u y) →
      ∃ a, a.re = 0 ∧ VortexSurface.pathDeriv e σ 0 y a = w) :
    ∃ᶠ p : ℝ × Y in 𝓝[>] 0 ×ˢ 𝓝 y, σ p.1 p.2 = 0 := by
  intro h1
  rw [← nhdsWithin_univ y, ← nhdsWithin_prod_eq, eventually_nhdsWithin_iff] at h1
  obtain ⟨π, hπ⟩ := exists_lineCoordinate hv1 (hn y)
  -- the directions near the point
  have h2 : ∀ᶠ p : ℝ × Y in 𝓝 (0, y), ‖imQ (v p.1 p.2) - imQ (v 0 y)‖ +
      ‖imQ (direction he u p.2) - imQ (direction he u y)‖ ≤ 1 := by
    have h3 : Continuous fun p : ℝ × Y => imQ (v p.1 p.2) := imQCLM.continuous.comp hv.continuous
    have h4 : Continuous fun p : ℝ × Y => imQ (direction he u p.2) :=
      imQCLM.continuous.comp (hdir.continuous.comp continuous_snd)
    refine ((h3.continuousAt.sub continuousAt_const).norm.add
      (h4.continuousAt.sub continuousAt_const).norm).eventually (Iic_mem_nhds ?_)
    simp
  let L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] :=
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => σ p.1 p.2) (0, y)
  have hL : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => σ p.1 p.2) (0, y) L :=
    (hσ.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
      fun p : ℝ × Y => (p.1, π (σ p.1 p.2)) := contMDiff_fst.prodMk (π.contMDiff.comp hσ)
  have h4 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
      (fun p : ℝ × Y => (p.1, π (σ p.1 p.2))) (0, y)
        ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).prod (π ∘L L)) :=
    HasMFDerivAt.prodMk (hasMFDerivAt_fst _) (π.hasMFDerivAt.comp _ hL)
  have h5 : Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
      (fun p : ℝ × Y => (p.1, π (σ p.1 p.2))) (0, y)) := by
    rw [h4.mfderiv]
    rintro ⟨r, ζ⟩
    obtain ⟨w, hw, hwζ⟩ := exists_apply_eq hv1 (hn y) (fun w => hπ (v 0 y) (direction he u y) w
      (hn y) (by simp)) (ζ - π (L (r, 0)))
    obtain ⟨a, ha, haw⟩ := h w hw
    rw [pathDeriv_eq_mfderiv hL] at haw
    obtain ⟨b, hb⟩ : ∃ b : ℝ × EuclideanSpace ℝ (Fin 3), b = tangentVector e (0, y) a := ⟨_, rfl⟩
    have hb1 : b.1 = 0 := (congrArg Prod.fst hb).trans ha
    refine ⟨((r, 0) + b : ℝ × EuclideanSpace ℝ (Fin 3)), Prod.ext ?_ ?_⟩
    · exact (congrArg (r + ·) hb1).trans (add_zero r)
    · refine (congrArg π (map_add L (r, 0) b)).trans ?_
      rw [map_add, hb]
      exact (congrArg (π (L (r, 0)) + ·) ((congrArg π haw).trans hwζ)).trans (add_sub_cancel _ _)
  have h6 := Manifold.map_nhds_eq_of_surjective_mfderiv (h3.contMDiffAt.of_le (by simp)) h5
    BoundarylessManifold.isInteriorPoint
  have h7 := h6 ▸ image_mem_map ((h1.and h2).and hσv)
  simp only [h0, map_zero] at h7
  obtain ⟨a, ha, ha0⟩ := (((Continuous.prodMk_left (0 : ℂ)).tendsto' (0 : ℝ) (0, 0) rfl).eventually
    h7 |>.filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi 0))).exists
  obtain ⟨p, ⟨⟨h8, h9⟩, h10⟩, h11⟩ := ha
  obtain ⟨rfl, h12⟩ := Prod.ext_iff.1 h11
  exact h8 ⟨ha0, trivial⟩ (hπ _ _ _ (hn _) h9 h10 h12)

/-- **The limit of a section** that comes to rest is a section, if its zeros are transverse. -/
theorem isMovingSectionAt_limit {v : ℝ → Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e}
    {S : Set (ℝ × Y)} (hv : IsSteady e v) (hσ : IsSteady e σ) {ς : ℤˣ} {y : Y}
    (h : ∀ᶠ z in 𝓝 y, ∀ t, v t z ⬝ᵥ v t z = 1 ∧ IsMovingSectionAt he u T 0 S v σ (t, z))
    {v' : Y → Fin 3 → ℝ} {σ' : Y → ℍ[ℝ]}
    (hς : ∀ᶠ z in 𝓝 y, Tendsto (fun t => v ((ς : ℤ) * t) z) atTop (𝓝 (v' z)) ∧
      Tendsto (fun t => σ ((ς : ℤ) * t) z) atTop (𝓝 (σ' z)))
    (h0 : ∀ᶠ z in 𝓝 y, σ' z = 0 → IsTransverseAt he u v' (fun _ => σ') (0, z)) :
    IsMovingSectionAt he u T 0 (univ ×ˢ {z | σ' z = 0}) (fun _ => v') (fun _ => σ') (0, y) := by
  obtain ⟨g, hg, hg1, hg0⟩ := hv.exists_extension he ς
  obtain ⟨ρ, hρ, hρ1, hρ0⟩ := hσ.exists_extension he ς
  have hsnd : Tendsto (fun q : ℝ × Y => q.2) (𝓝 (0, y)) (𝓝 y) := continuousAt_snd
  have h1 : ∀ᶠ z in 𝓝 y, g 0 0 z = v' z ∧ ρ 0 0 z = σ' z := hς.mono fun z hz =>
    ⟨tendsto_nhds_unique ((tendsto_extension hg hg1 z).comp (tendsto_id.prodMk tendsto_const_nhds))
      hz.1, tendsto_nhds_unique ((tendsto_extension hρ hρ1 z).comp
        (tendsto_id.prodMk tendsto_const_nhds)) hz.2⟩
  have h2 : ∀ᶠ z in 𝓝 y, ∀ a, imQ (g a 0 z) * ρ a 0 z = ρ a 0 z * imQ (direction he u z) := by
    filter_upwards [h] with z hz a
    have h3 (t : ℝ) := (hz t).2.eventually_imQ_mul.self_of_nhds
    rcases lt_or_ge 0 a with ha | ha
    · rw [hg1 a ha, hρ1 a ha]
      exact h3 _
    · rw [hg0 a ha, hρ0 a ha]
      have h4 := (tendsto_extension hg hg1 z).comp (tendsto_id.prodMk (tendsto_const_nhds (x := z)))
      have h5 := (tendsto_extension hρ hρ1 z).comp (tendsto_id.prodMk (tendsto_const_nhds (x := z)))
      exact tendsto_nhds_unique (((imQCLM.continuous.tendsto _).comp h4).mul h5)
        ((h5.mul_const _).congr fun t => (h3 _).symm)
  have hgu : ∀ᶠ z in 𝓝 y, g 0 0 z ⬝ᵥ g 0 0 z = 1 := h.mono fun z hz =>
    tendsto_nhds_unique ((((by fun_prop : Continuous fun w : Fin 3 → ℝ => w ⬝ᵥ w).tendsto _).comp
      ((tendsto_extension hg hg1 z).comp (tendsto_id.prodMk tendsto_const_nhds))).congr
        fun t => (hz _).1) tendsto_const_nhds
  have hstat (t : ℝ) (z : Y) (w : ℍ[ℝ]) : VortexSurface.pathDeriv e (fun _ => ρ 0 0) t z w =
      VortexSurface.pathDeriv e (fun _ => ρ 0 0) 0 z w := by
    simp only [VortexSurface.pathDeriv, deriv_const]
  have hcomp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℝ → ℝ → Y → F}
      (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, F) ∞
        fun x : ℝ × ℝ × Y => k x.1 x.2.1 x.2.2) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : ℝ × Y => k p.1 0 p.2 :=
    hk.comp (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd))
  have hcomp0 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℝ → ℝ → Y → F}
      (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, F) ∞
        fun x : ℝ × ℝ × Y => k x.1 x.2.1 x.2.2) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : ℝ × Y => k 0 0 p.2 :=
    hk.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_snd))
  have htr : ∀ᶠ z in 𝓝 y, ρ 0 0 z = 0 → IsTransverseAt he u (g 0 0) (fun _ => ρ 0 0) (0, z) := by
    filter_upwards [h0, h1.eventually_nhds] with z hz hz1 hz0
    have h3 : Tendsto (fun q : ℝ × Y => q.2) (𝓝 (0, z)) (𝓝 z) := continuousAt_snd
    have h4 := (hz (hz1.self_of_nhds.2 ▸ hz0)).congr (τ := fun _ => ρ 0 0)
      ((h3.eventually hz1).mono fun q hq => hq.2)
    intro w hw
    exact h4 w (by rwa [← hz1.self_of_nhds.1])
  have h3 : ∀ᶠ z in 𝓝 y, ρ 0 0 z = 0 → ∀ w,
      VortexSurface.defect e (g 0 0) (fun _ => ρ 0 0) 0 z w = 0 := by
    filter_upwards [h.eventually_nhds, hς.eventually_nhds, htr, h1.eventually_nhds,
      h2.eventually_nhds, hgu] with z a1 a2 a3 a4 a5 a6 hz w
    have b1 : Tendsto (fun q : ℝ × Y => q.2) (𝓝 (0, z)) (𝓝 z) := continuousAt_snd
    -- zeros at late times
    have b2 : ∃ᶠ p : ℝ × Y in 𝓝[>] 0 ×ˢ 𝓝 z, ρ p.1 0 p.2 = 0 := by
      refine frequently_eq_zero hdir hn (σ := fun a z => ρ a 0 z) (v := fun a z => g a 0 z)
        (hcomp hρ) (hcomp hg) a6 ((b1.eventually a5).mono fun q hq => hq q.1) hz fun w hw => ?_
      obtain ⟨b, hb⟩ := exists_pathDeriv_eq (e := e) (σ := fun _ => ρ 0 0) (t := 0) (y := z)
        (fun w => imQ_mul_pathDeriv hdir (v := fun _ => g 0 0) (σ := fun _ => ρ 0 0) (p := (0, z))
          (hcomp0 hg) ((hcomp0 hρ).mdifferentiableAt (by simp))
            ((b1.eventually a5).mono fun q hq => hq 0) hz w)
        (a3 hz) hw
      refine ⟨⟨0, b.imI, b.imJ, b.imK⟩, rfl, ?_⟩
      rw [← hb]
      simp [VortexSurface.pathDeriv]
    have b3 : ∃ᶠ p : ℝ × Y in atTop ×ˢ 𝓝 z, σ ((ς : ℤ) * p.1) p.2 = 0 := by
      refine (tendsto_inv_nhdsGT_zero.prodMap tendsto_id).frequently
        ((b2.and_eventually (tendsto_fst.eventually self_mem_nhdsWithin)).mono fun p hp => ?_)
      have b4 := hp.1
      rw [hρ1 _ hp.2, zero_add, div_eq_mul_inv] at b4
      exact b4
    -- the limit
    have b4 := tendsto_extension hg hg1 z
    have b5 : ∀ᶠ x in 𝓝 z, Tendsto (fun t => σ ((ς : ℤ) * t) x) atTop (𝓝 (ρ 0 0 x)) := by
      filter_upwards [a2, a4] with x hx hx'
      exact hx'.2 ▸ hx.2
    have b6 : Tendsto (fun p : ℝ × Y => VortexSurface.defect e (v ((ς : ℤ) * p.1)) σ
        ((ς : ℤ) * p.1) p.2 w) (atTop ×ˢ 𝓝 z)
          (𝓝 (VortexSurface.defect e (g 0 0) (fun _ => ρ 0 0) 0 z w)) :=
      (hσ.tendsto_pathDeriv (he := he) b5 (((imQCLM.continuous.tendsto _).comp b4).mul_const w)).add
        (((imQCLM.continuous.tendsto _).comp b4).mul
          (hσ.tendsto_pathDeriv (he := he) b5 tendsto_const_nhds))
    refine isClosed_singleton.mem_of_frequently_of_tendsto ((b3.and_eventually
      (tendsto_snd.eventually a1)).mono fun p hp => ?_) b6
    have b7 := (hp.2 ((ς : ℤ) * p.1)).2
    exact b7.eventually_defect.self_of_nhds
      (by simpa using b7.eventually_eq_zero_iff.self_of_nhds.1 hp.1) w
  have h4 : IsMovingSectionAt he u T 0 (univ ×ˢ {z | ρ 0 0 z = 0}) (fun _ => g 0 0)
      (fun _ => ρ 0 0) (0, y) := by
    refine ⟨.of_forall fun q => hcomp0 hρ q, (hsnd.eventually h2).mono fun q hq => hq 0,
      .of_forall fun q => by simp, (hsnd.eventually h3).mono fun q hq hqS w => ?_, fun hy => ?_,
      fun i t hk => absurd rfl hk⟩
    · have h5 := hq hqS.2 w
      rwa [VortexSurface.defect, ← hstat q.1, ← hstat q.1] at h5
    · by_contra! h5
      obtain ⟨a, ha⟩ := exists_alphaPart_ne_zero (g 0 0 y) (direction he u y)
      refine ha (htr.self_of_nhds hy.2 _ (imQ_mul_alphaPart hgu.self_of_nhds (hn y)) ?_)
      simp [normalVector, h5]
  refine (h4.congr (τ := fun _ => σ') ?_).congr_field ?_
  · exact (hsnd.eventually h1).mono fun q hq => hq.2.symm
  · exact (hsnd.eventually h1).mono fun q hq => ⟨hq.1.symm, by simp [hq.2]⟩

end SeibergWitten.MovingPath
