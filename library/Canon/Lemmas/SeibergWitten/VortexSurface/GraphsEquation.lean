/-
Integrals of the deformed equation over several surfaces near holomorphic curves.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscFunction
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphsIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphsValues

/-!
# Integrals of the deformed equation over several surfaces

A function on finitely many surfaces near holomorphic curves gives a normal field. We write the
integrals of its deformed equation over the zeros of a normal section, against a conormal spinor, as
integrals over the surfaces.

## Main result

* `SeibergWitten.VortexSurface.exists_field_curveIntegral_eq`.
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold MeasureTheory
open MonopoleFloer Set SeibergWitten.LargeField Topology
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

universe u

namespace SeibergWitten.VortexSurface

/-- Products at a point of a surface. -/
private theorem sq_le_and_abs_le {x y : ℍ[ℝ]} {c r : ℂ} {a M p : ℝ} (hM : 1 ≤ M) (ha0 : 0 ≤ a)
    (ha1 : 1 ≤ M * a) (ha2 : a ≤ M) (hc : ‖c‖ ≤ M * ‖x‖) (hx : ‖x‖ ≤ M * ‖c‖) (hy : ‖y‖ ≤ M * ‖r‖)
    (hp : p = ‖x‖ ^ 2 + ⟪x, y⟫) :
    ‖c‖ ^ 2 ≤ M ^ 3 * (a * ‖x‖ ^ 2) ∧ |a * p - a * ‖x‖ ^ 2| ≤ M ^ 3 * (‖c‖ * ‖r‖) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  constructor
  · calc ‖c‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by gcongr
      _ = M ^ 2 * ‖x‖ ^ 2 * 1 := by ring
      _ ≤ M ^ 2 * ‖x‖ ^ 2 * (M * a) := by gcongr
      _ = _ := by ring
  · calc |a * p - a * ‖x‖ ^ 2| = a * |⟪x, y⟫| := by
          rw [hp, mul_add, add_sub_cancel_left, abs_mul, abs_of_nonneg ha0]
      _ ≤ M * (‖x‖ * ‖y‖) := by
          gcongr
          exact abs_real_inner_le_norm x y
      _ ≤ M * (M * ‖c‖ * (M * ‖r‖)) := by gcongr
      _ = _ := by ring

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {E : TangentBundle (𝓡 3) Y → Y} {n : ℕ} (G : Fin n → NormalGraph α J (leftMul he v) E)
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} (hσ : IsNormalSection he u (fun _ => v) Ω σ P B)
  {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hd : IsRetraction e σ d foot R)

include hu hu0 hv hv1 hσ hd

variable (hG : Pairwise fun i j => Disjoint ((G i).map '' (G i).curve.interior)
  ((G j).map '' (G j).curve.interior)) [MeasurableSpace Y] [BorelSpace Y]

include hG

/-- Functions on the surfaces as normal fields, and integrals over the zeros. -/
theorem exists_field_curveIntegral_eq (hdc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
      ‖alphaPart (v y) (direction he u y) (pathDeriv e σ t y h)‖)) {Z : Set (ℝ × Y)}
    (hZΩ : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ Z → p ∈ Ω)
    (hZσ : ∀ k, ∀ z ∈ (G k).curve.interior, (G k).map z ∈ Z → (G k).map z ∈ interior Ω ∧
      ∀ᶠ z' in 𝓝 z, σ ((G k).map z').1 ((G k).map z').2 = 0)
    {β : ℝ × Y → ℝ} (hβ : ∀ p, β p ∈ Icc 0 1) (hβZ : ∀ k, ∀ z ∈ (G k).curve.interior,
      (∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, |deriv φ t| ≤ 1) ∧
        ∀ᶠ q in 𝓝 ((G k).map z), β q = φ q.1) ∧
      ((G k).map z ∉ Z → ∀ᶠ q in 𝓝 ((G k).map z), β q = 0)) {M : ℝ} (hM : 1 ≤ M)
    (hMC : ∀ k, ∀ z ∈ (G k).curve.interior, 1 ≤ M * graphArea (G k) z ∧ graphArea (G k) z ≤ M ∧
      (∀ g, ‖graphOperator α J (leftMul he v) E (G k).curve (G k).frame (G k).field (G k).function g
        z‖ ≤ M * ‖fieldJet (G k).field g z‖) ∧
      (∀ a, |(curveDeriv (moved E (G k).curve (frameSection α J (G k).curve (G k).frame
        (G k).function ())) z ((G k).field z * a)).1| ≤ M * ‖a‖) ∧
      ‖graphPart α J (leftMul he v) E (G k).curve (G k).frame (G k).field (G k).function 0 z‖ ≤ M ∧
      ((G k).map z ∈ interior Ω → (∀ᶠ z' in 𝓝 z, σ ((G k).map z').1 ((G k).map z').2 = 0) → ∀ c,
        ‖discDeriv α J E (G k).curve (G k).frame σ (G k).function z c‖ ≤ M * ‖c‖ ∧
          ‖graphSpinor (G k) z σ c‖ ≤ M * ‖c‖ ∧ ‖c‖ ≤ M * ‖graphSpinor (G k) z σ c‖))
    {x : ℝ → Y → ℍ[ℝ]} (hx : IsTestField univ x) {Q : Set (graphsCurve G).Domain}
    {c : (graphsCurve G).Domain → ℂ} (hQ : IsCompact Q) (hQC : Q ⊆ (graphsCurve G).interior)
    (hcs : tsupport c ⊆ Q) (hxQ : ∀ t y, σ t y = 0 → x t y ≠ 0 →
      (t, y) ∈ (onSum (.refl _) fun k => (G k).map) '' Q)
    (hQx : ∀ k z, toSum (.refl _) (fun k => (G k).curve) k z ∈ Q → (G k).map z ∈ Z ∧
      β ((G k).map z) = 1 ∧ x ((G k).map z).1 ((G k).map z).2 =
        graphSpinor (G k) z σ (c (toSum (.refl _) (fun k => (G k).curve) k z)))
    {g : (graphsCurve G).Domain → ℂ}
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g (graphsCurve G).interior)
    (hgs : tsupport g ⊆ (graphsCurve G).interior) {θ : ℝ → ℝ} (hθ : Continuous θ) (δ : ℝ) {m : ℕ}
    (s : Fin m → ℝ) {H : Fin m → ℝ → Y → ℍ[ℝ]} (hH : ∀ i, IsTestField univ (H i))
    {X r : (graphsCurve G).Domain → ℂ} (hX : X = onSum (.refl _) fun k => (G k).field)
    (hr : ∀ z, r z = surfaceOperator (graphsCurve G) X 0 g z - graphsTerm G δ θ z (fieldJet X g z) +
      ∑ i, s i • onSum (.refl _) (fun k => graphUnknown (G k) (H i)) z - c z) :
    let μ := (surfaceMetric (isSurfaceField_graphs G)).volume
    ∃ (η w w' : ℝ → Y → ℍ[ℝ]) (Q' : Set (surface (graphsCurve G)))
      (F F' : surface (graphsCurve G) → ℝ), (IsTestField univ η ∧
      IsTestField (curveRegion σ d foot Z) (spread σ d foot η) ∧
      (∀ t y, imQ (v y) * η t y = η t y * imQ (direction he u y)) ∧ IsTestField univ w ∧
      IsTestField univ w' ∧ (∀ t y,
        w t y = curveOperator he u P B σ (normalField he u (fun _ => v) σ d foot η) t y ∧
        w' t y = curveOperator he u P B σ (normalField he u (fun _ => v) σ d foot fun s' z =>
          η s' z * imQ (direction he u z)) t y)) ∧
      (MeasurableSet Q' ∧ (∀ z ∉ Q', c z = 0) ∧ IntegrableOn F Q' μ ∧ IntegrableOn F' Q' μ ∧
        ∀ z ∈ Q', ‖c z‖ ^ 2 ≤ M ^ 3 * F z ∧ |F' z - F z| ≤ M ^ 3 * (‖c z‖ * ‖r z‖)) ∧
      curveIntegral e σ foot (fun t y => ‖x t y‖ ^ 2) = ∫ z in Q', F z ∂μ ∧
      curveIntegral e σ foot (fun t y => ⟪x t y, w t y - θ t • ((1 / 2 : ℝ) • (w t y + w' t y *
        imQ (direction he u y)) + δ • η t y)⟫) + ∑ i, s i * curveIntegral e σ foot (fun t y =>
          ⟪comodeForm e (direction he u y) σ t y (x t y), H i t y⟫) = ∫ z in Q', F' z ∂μ ∧
      (Integrable (fun z : surface (graphsCurve G) => ‖fieldJet X g z‖ ^ 2) μ →
        curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2 + ‖w t y‖ ^ 2 + ‖w' t y‖ ^ 2) ≤
          27 * M ^ 5 * (1 + M) ^ 2 * ∫ z : surface (graphsCurve G), ‖fieldJet X g z‖ ^ 2 ∂μ) ∧
      ∀ h, IsTestField univ h → (∀ k, ∀ z ∈ (G k).curve.interior,
        h ((G k).map z).1 ((G k).map z).2 ≠ 0 → β ((G k).map z) = 1) →
        curveIntegral e σ foot (fun t y =>
            ⟪star (normalVector e σ t y (η t y)) * imQ (v y), h t y⟫) =
          ∫ z : surface (graphsCurve G), ⟪onSum (.refl _) (fun k => graphEquation (G k) h) z.1,
            g z⟫ ∂μ := by
  intro μ
  subst hX
  let ι (k : Fin n) : (G k).curve.Domain → (graphsCurve G).Domain :=
    toSum (.refl _) (fun k => (G k).curve) k
  obtain ⟨Q', η, w, w', hQ', hQC', hη, hηs, hηv, hw, hw', hww, hηQ, hηg⟩ := exists_field_graphs hu
    hu0 hv hv1 G hσ hd hG hdc hZΩ hZσ hβ hβZ hg hgs hM fun k z hz => by
      obtain ⟨-, -, h1, h2, h3, h4⟩ := hMC k z hz
      exact ⟨h1, h2, h3, fun hΩ h0 c => ⟨(h4 hΩ h0 c).1, (h4 hΩ h0 c).2.1⟩⟩
  let Q₂ : Set (graphsCurve G).Domain := Q ∪ Q'
  have hQ₂C : Q₂ ⊆ (graphsCurve G).interior := union_subset hQC hQC'
  have hQ₂σ (k : Fin n) (z : (G k).curve.Domain) (hz : ι k z ∈ Q₂) : z ∈ (G k).curve.interior ∧
      (G k).map z ∈ interior Ω ∧ ∀ᶠ z' in 𝓝 z, σ ((G k).map z').1 ((G k).map z').2 = 0 :=
    have h1 : z ∈ (G k).curve.interior := toSum_mem_interior.1 (hQ₂C hz)
    ⟨h1, hz.elim (fun h => hZσ k z h1 (hQx k z h).1) fun h => hZσ k z h1 ((hηg k z).1 h)⟩
  have hI {φ : ℝ → Y → ℝ} (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2)
      (hφQ : ∀ t y, σ t y = 0 → φ t y ≠ 0 → (t, y) ∈ (onSum (.refl _) fun k => (G k).map) '' Q₂) :
      ∃ f : surface (graphsCurve G) → ℝ, (∀ k z hz, f ⟨ι k z, hz⟩ =
        graphArea (G k) z * φ ((G k).map z).1 ((G k).map z).2) ∧
        IntegrableOn f {z : surface (graphsCurve G) | (z : (graphsCurve G).Domain) ∈ Q₂} μ ∧
          curveIntegral e σ foot φ =
            ∫ z in {z : surface (graphsCurve G) | (z : (graphsCurve G).Domain) ∈ Q₂}, f z ∂μ :=
    ⟨_, fun k z _ => onSum_toSum z fun k z => graphArea (G k) z *
      φ ((G k).map z).1 ((G k).map z).2, curveIntegral_eq_integral_graphs hu hu0 hv hv1 G hG hσ hd
        (hQ.union hQ')
        hQ₂C (fun ⟨k, z⟩ hz => ⟨(hQ₂σ k z hz).2.1, eventually_nhds_toSum.2 (hQ₂σ k z hz).2.2⟩) hφ
          hφQ⟩
  have hxQ' (t : ℝ) (y : Y) (h0 : σ t y = 0) (h : x t y ≠ 0) :
      (t, y) ∈ (onSum (.refl _) fun k => (G k).map) '' Q₂ :=
    image_mono subset_union_left (hxQ t y h0 h)
  have hn := contMDiff_direction he u hu hu0
  have hnc : Continuous fun p : ℝ × Y => imQ (direction he u p.2) :=
    imQCLM.continuous.comp (hn.continuous.comp continuous_snd)
  have hQm : MeasurableSet {z : surface (graphsCurve G) | (z : (graphsCurve G).Domain) ∈ Q₂} :=
    ((hQ.union hQ').isClosed.preimage continuous_subtype_val).measurableSet
  obtain ⟨f₀, f0, i0, e0⟩ := hI (φ := fun t y => ‖x t y‖ ^ 2) (hx.1.continuous.norm.pow 2)
    fun t y h0 h => hxQ' t y h0 fun h1 => h (by simp [h1])
  obtain ⟨f₁, f1, i1, e1⟩ := hI (φ := fun t y => ⟪x t y, w t y - θ t • ((1 / 2 : ℝ) • (w t y +
      w' t y * imQ (direction he u y)) + δ • η t y)⟫) (hx.1.continuous.inner (hw.1.continuous.sub
        ((hθ.comp continuous_fst).smul (((hw.1.continuous.add (hw'.1.continuous.mul hnc)).const_smul
          (1 / 2 : ℝ)).add (hη.1.continuous.const_smul δ)))))
    fun t y h0 h => hxQ' t y h0 fun h1 => h (by simp [h1])
  choose f₂ f2 i2 e2 using fun i : Fin m => hI (φ := fun t y =>
    ⟪comodeForm e (direction he u y) σ t y (x t y), H i t y⟫)
    ((contMDiff_comodeForm hn hσ.contMDiff hx.1).continuous.inner (hH i).1.continuous)
    fun t y h0 h => hxQ' t y h0 fun h1 => h (by simp [h1, comodeForm])
  refine ⟨η, w, w', _, f₀, fun z => f₁ z + ∑ i, s i * f₂ i z, ⟨hη, hηs, hηv, hw, hw', hww⟩, ⟨hQm,
    fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (.inl (hcs h)), i0,
    i1.add (integrable_finsetSum Finset.univ fun i _ => ((i2 i).const_mul (s i))), ?_⟩, e0, ?_, ?_,
    ?_⟩
  · rintro ⟨⟨k, z⟩, hz'⟩ hzQ
    obtain ⟨hz, hΩ, h0⟩ := hQ₂σ k z hzQ
    show ‖c (ι k z)‖ ^ 2 ≤ M ^ 3 * f₀ ⟨ι k z, hz'⟩ ∧ |(f₁ ⟨ι k z, hz'⟩ +
      ∑ i, s i * f₂ i ⟨ι k z, hz'⟩) - f₀ ⟨ι k z, hz'⟩| ≤ M ^ 3 * (‖c (ι k z)‖ * ‖r (ι k z)‖)
    have h2 (i : Fin m) := f2 i k z hz'
    rw [f0 k z hz', f1 k z hz']
    simp only [h2, mul_left_comm (s _), ← Finset.mul_sum]
    rw [← mul_add]
    by_cases hq : ι k z ∈ Q
    · obtain ⟨h4, h5, h6⟩ := hQx k z hq
      obtain ⟨ha1, ha2, -, -, -, h7⟩ := hMC k z hz
      have h7 := h7 hΩ h0
      refine sq_le_and_abs_le hM (Real.sqrt_nonneg _) ha1 ha2 (h6 ▸ (h7 _).2.2) (h6 ▸ (h7 _).2.1)
        (h7 _).2.1 ?_
      exact ((hηg k z).2.2 hz hΩ h0).2.2 h5 h6 (hr (toSum (.refl _) (fun k => (G k).curve) k z))
    · have h4 : c (ι k z) = 0 := image_eq_zero_of_notMem_tsupport fun h => hq (hcs h)
      have h5 : x ((G k).map z).1 ((G k).map z).2 = 0 := by
        by_contra h5
        obtain ⟨⟨j, z'⟩, hjQ, h6⟩ := hxQ _ _ h0.self_of_nhds h5
        have h7 : z' ∈ (G j).curve.interior := toSum_mem_interior.1 (hQC hjQ)
        obtain rfl | hjk := eq_or_ne j k
        · obtain rfl := (G j).injOn h7 hz h6
          exact hq hjQ
        · exact (disjoint_left.1 (hG hjk) (mem_image_of_mem _ h7) ⟨z, hz, h6.symm⟩).elim
      rw [h4, h5]
      simp [comodeForm]
  · simp only [e1, e2, ← integral_const_mul]
    rw [← integral_finsetSum Finset.univ fun i _ => (i2 i).const_mul (s i), ← integral_add i1]
    exact integrable_finsetSum Finset.univ fun i _ => (i2 i).const_mul (s i)
  · intro hgi
    obtain ⟨f₄, f4, i4, e4⟩ := hI (φ := fun t y => ‖η t y‖ ^ 2 + ‖w t y‖ ^ 2 + ‖w' t y‖ ^ 2)
      (((hη.1.continuous.norm.pow 2).add (hw.1.continuous.norm.pow 2)).add
        (hw'.1.continuous.norm.pow 2)) fun t y h0 h => image_mono subset_union_right (hηQ t y h0 h)
    rw [e4, ← integral_const_mul]
    refine (setIntegral_mono_on i4 (hgi.const_mul _).integrableOn hQm ?_).trans
      (setIntegral_le_integral (hgi.const_mul _) (.of_forall fun z => ?_))
    · rintro ⟨⟨k, z⟩, hz'⟩ hzQ
      obtain ⟨hz, hΩ, h0⟩ := hQ₂σ k z hzQ
      have h1 := ((hηg k z).2.2 hz hΩ h0).2.1
      have h2 := (hMC k z hz).2.1
      have h3 : fieldJet (onSum (.refl _) fun k => (G k).field) g
          (toSum (.refl _) (fun k => (G k).curve) k z) = fieldJet (G k).field (g ∘
            toSum (.refl _) (fun k => (G k).curve) k) z :=
        fieldJet_toSum (C := fun k => (G k).curve) (X := fun k => (G k).field) g z
      refine (f4 k z hz').trans_le ?_
      show _ ≤ 27 * M ^ 5 * (1 + M) ^ 2 * ‖fieldJet (onSum (.refl _) fun k => (G k).field) g
        (toSum (.refl _) (fun k => (G k).curve) k z)‖ ^ 2
      rw [h3]
      refine (mul_le_mul h2 h1 (by positivity) (by linarith)).trans_eq ?_
      ring
    · simp only [Pi.zero_apply]
      positivity
  · intro h hh hhβ
    obtain ⟨f₃, f3, i3, e3⟩ := hI (φ := fun t y =>
      ⟪star (normalVector e σ t y (η t y)) * imQ (v y), h t y⟫)
      (((continuous_star.comp (contMDiff_normalVector he hσ.contMDiff hη.1).continuous).mul
        (imQCLM.continuous.comp (hv.continuous.comp continuous_snd))).inner hh.1.continuous)
      fun t y h0 h => image_mono subset_union_right (hηQ t y h0 fun h1 => h (by
        have h2 : η t y = 0 := by
          rw [← norm_eq_zero, ← sq_eq_zero_iff]
          linarith [sq_nonneg ‖η t y‖, sq_nonneg ‖w t y‖, sq_nonneg ‖w' t y‖]
        simp [h2, normalVector]))
    have h4 (k : Fin n) (z : (G k).curve.Domain) (hz : z ∈ (G k).curve.interior) :
        ⟪graphEquation (G k) h z, g (ι k z)⟫ =
          ⟪graphEquation (G k) h z, β ((G k).map z) * g (ι k z)⟫ := by
      by_cases h5 : h ((G k).map z).1 ((G k).map z).2 = 0
      · have h6 : graphEquation (G k) h z = 0 := by
          simp only [graphEquation, h5]
          simp
          rfl
        rw [h6, inner_zero_left, inner_zero_left]
      · rw [hhβ k z hz h5, ofReal_one, one_mul]
    refine e3.trans ((setIntegral_congr_fun hQm fun z hzQ => ?_).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hzQ => ?_))
    · obtain ⟨⟨k, z⟩, hz⟩ := z
      obtain ⟨hz, hΩ, h0⟩ := hQ₂σ k z hzQ
      refine Eq.trans ?_ (h4 k z hz).symm
      rw [← inner_normalVector_graphEquation hu hu0 hv hv1 (G k) hσ hz hΩ h0,
        ← ((hηg k z).2.2 hz hΩ h0).1]
      exact f3 k z _
    · obtain ⟨⟨k, z⟩, hz⟩ := z
      refine (h4 k z (toSum_mem_interior.1 hz)).trans ?_
      rw [(hηg k z).2.1 fun h => hzQ (.inr h), inner_zero_right]

end SeibergWitten.VortexSurface
