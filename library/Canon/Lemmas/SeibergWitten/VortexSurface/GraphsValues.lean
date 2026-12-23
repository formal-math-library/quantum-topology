/-
Conormal spinors and normal fields on several surfaces near holomorphic curves.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphSpinor
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphsField
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphsJet

/-!
# Conormal spinors and normal fields on several surfaces

Let finitely many disjoint surfaces near holomorphic curves carry zeros of a normal section.
Conormal spinors with compact support are functions on these surfaces, and functions on the
surfaces, cut off at certain times, give normal fields.

## Main results

* `SeibergWitten.VortexSurface.exists_function_graphs`: conormal spinors as functions.
* `SeibergWitten.VortexSurface.exists_field_graphs`: functions as normal fields.
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold MeasureTheory
open MonopoleFloer Set SeibergWitten.LargeField Topology
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

universe u

namespace SeibergWitten.VortexSurface

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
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

/-- Conormal spinors as functions on the surfaces. -/
theorem exists_function_graphs {Z : Set (ℝ × Y)}
    (hZW : ∀ p ∈ Z, σ p.1 p.2 = 0 → ∃ k, p ∈ (G k).map '' (G k).curve.interior)
    (hZ : ∀ k, ∀ z ∈ (G k).curve.interior, (G k).map z ∈ Z → (G k).map z ∈ interior Ω ∧
      ∀ᶠ z' in 𝓝 z, σ ((G k).map z').1 ((G k).map z').2 = 0) {x : ℝ → Y → ℍ[ℝ]}
    (hx : IsTestField univ x) (hxs : IsTestField (curveRegion σ d foot Z) (spread σ d foot x))
    (hxc : IsConormal he u (fun _ => v) σ x) : ∃ (Q : Set (graphsCurve G).Domain)
      (c : (graphsCurve G).Domain → ℂ), IsCompact Q ∧ Q ⊆ (graphsCurve G).interior ∧
      Continuous c ∧ tsupport c ⊆ Q ∧ (∀ t y, σ t y = 0 → x t y ≠ 0 →
        (t, y) ∈ (onSum (.refl _) fun k => (G k).map) '' Q) ∧
      ∀ k z, toSum (.refl _) (fun k => (G k).curve) k z ∈ Q → (G k).map z ∈ Z ∧
        x ((G k).map z).1 ((G k).map z).2 =
          graphSpinor (G k) z σ (c (toSum (.refl _) (fun k => (G k).curve) k z)) := by
  have (k : Fin n) := (G k).t2Space
  choose Q c hQ hQC hc hcs hQx hxQ using fun k => exists_function_graphSpinor hu hu0 hv hv1 (G k)
    hσ hd (hZ k) hx hxs hxc
  let ι (k : Fin n) : (G k).curve.Domain → (graphsCurve G).Domain :=
    toSum (.refl _) (fun k => (G k).curve) k
  let Q₁ : Set (graphsCurve G).Domain := ⋃ k, ι k '' Q k
  have hQ₁ : IsCompact Q₁ := isCompact_iUnion fun k => (hQ k).image isOpenEmbedding_toSum.continuous
  have hQ₁' (k : Fin n) (z : (G k).curve.Domain) : ι k z ∈ Q₁ ↔ z ∈ Q k := by
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨k, z, h, rfl⟩⟩
    obtain ⟨j, z', hz', hj⟩ := mem_iUnion.1 h
    obtain rfl : j = k := congrArg Sigma.fst hj
    rwa [← isOpenEmbedding_toSum.injective hj]
  refine ⟨Q₁, onSum (.refl _) c, hQ₁, fun ⟨k, z⟩ hz =>
    toSum_mem_interior.2 (hQC k z ((hQ₁' k z).1 hz)).1, continuous_sigma hc, closure_minimal
      (fun ⟨k, z⟩ hz => (hQ₁' k z).2 (hcs k (subset_tsupport _ hz))) hQ₁.isClosed,
    fun t y h0 h => ?_, fun k z hz => ⟨(hQC k z ((hQ₁' k z).1 hz)).2, hxQ k z ((hQ₁' k z).1 hz)⟩⟩
  obtain ⟨k, z, hz, hzt⟩ := hZW (t, y) (mem_of_tsupport_spread hd hxs.2.2 h0 (subset_tsupport _
    (by simpa [spread_of_eq_zero hd h0] using h))) h0
  exact ⟨ι k z, (hQ₁' k z).2 (hQx k z hz (by rwa [hzt]) (by rwa [hzt])), hzt⟩

variable [CompactSpace Y] (hG : Pairwise fun i j => Disjoint ((G i).map '' (G i).curve.interior)
  ((G j).map '' (G j).curve.interior))

include hG

/-- Functions on the surfaces, cut off at certain times, as normal fields. -/
theorem exists_field_graphs (hdc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
      ‖alphaPart (v y) (direction he u y) (pathDeriv e σ t y h)‖)) {Z : Set (ℝ × Y)}
    (hZΩ : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ Z → p ∈ Ω)
    (hZσ : ∀ k, ∀ z ∈ (G k).curve.interior, (G k).map z ∈ Z → (G k).map z ∈ interior Ω ∧
      ∀ᶠ z' in 𝓝 z, σ ((G k).map z').1 ((G k).map z').2 = 0)
    {β : ℝ × Y → ℝ} (hβ : ∀ p, β p ∈ Icc 0 1) (hβZ : ∀ k, ∀ z ∈ (G k).curve.interior,
      (∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, |deriv φ t| ≤ 1) ∧
        ∀ᶠ q in 𝓝 ((G k).map z), β q = φ q.1) ∧
      ((G k).map z ∉ Z → ∀ᶠ q in 𝓝 ((G k).map z), β q = 0))
    {g : (graphsCurve G).Domain → ℂ}
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g (graphsCurve G).interior)
    (hgs : tsupport g ⊆ (graphsCurve G).interior) {M : ℝ} (hM : 1 ≤ M)
    (hMC : ∀ k, ∀ z ∈ (G k).curve.interior,
      (∀ g, ‖graphOperator α J (leftMul he v) E (G k).curve (G k).frame (G k).field (G k).function g
        z‖ ≤ M * ‖fieldJet (G k).field g z‖) ∧
      (∀ a, |(curveDeriv (moved E (G k).curve (frameSection α J (G k).curve (G k).frame
        (G k).function ())) z ((G k).field z * a)).1| ≤ M * ‖a‖) ∧
      ‖graphPart α J (leftMul he v) E (G k).curve (G k).frame (G k).field (G k).function 0 z‖ ≤ M ∧
      ((G k).map z ∈ interior Ω → (∀ᶠ z' in 𝓝 z, σ ((G k).map z').1 ((G k).map z').2 = 0) → ∀ c,
        ‖discDeriv α J E (G k).curve (G k).frame σ (G k).function z c‖ ≤ M * ‖c‖ ∧
          ‖graphSpinor (G k) z σ c‖ ≤ M * ‖c‖)) :
    let X : (graphsCurve G).Domain → ℂ := onSum (.refl _) fun k => (G k).field
    ∃ (Q : Set (graphsCurve G).Domain) (η w w' : ℝ → Y → ℍ[ℝ]), IsCompact Q ∧
      Q ⊆ (graphsCurve G).interior ∧ IsTestField univ η ∧
      IsTestField (curveRegion σ d foot Z) (spread σ d foot η) ∧
      (∀ t y, imQ (v y) * η t y = η t y * imQ (direction he u y)) ∧ IsTestField univ w ∧
      IsTestField univ w' ∧ (∀ t y,
        w t y = curveOperator he u P B σ (normalField he u (fun _ => v) σ d foot η) t y ∧
        w' t y = curveOperator he u P B σ (normalField he u (fun _ => v) σ d foot fun s' z =>
          η s' z * imQ (direction he u z)) t y) ∧
      (∀ t y, σ t y = 0 → ‖η t y‖ ^ 2 + ‖w t y‖ ^ 2 + ‖w' t y‖ ^ 2 ≠ 0 →
        (t, y) ∈ (onSum (.refl _) fun k => (G k).map) '' Q) ∧
      ∀ k z, let ι := toSum (.refl _) (fun k => (G k).curve) k
        let W := (G k).map z
        (ι z ∈ Q → (G k).map z ∈ Z) ∧ (ι z ∉ Q → β W * g (ι z) = 0) ∧
        (z ∈ (G k).curve.interior → W ∈ interior Ω →
          (∀ᶠ z' in 𝓝 z, σ ((G k).map z').1 ((G k).map z').2 = 0) →
          η W.1 W.2 = discDeriv α J E (G k).curve (G k).frame σ (G k).function z
            (β W * g (ι z)) ∧ ‖η W.1 W.2‖ ^ 2 + ‖w W.1 W.2‖ ^ 2 + ‖w' W.1 W.2‖ ^ 2 ≤
              27 * M ^ 4 * (1 + M) ^ 2 * ‖fieldJet (G k).field (g ∘ ι) z‖ ^ 2 ∧
          (β W = 1 → ∀ {θ : ℝ → ℝ} {δ : ℝ} {m : ℕ} {s : Fin m → ℝ} {H : Fin m → ℝ → Y → ℍ[ℝ]}
            {x : ℍ[ℝ]} {c r : ℂ}, x = graphSpinor (G k) z σ c →
            r = surfaceOperator (graphsCurve G) X 0 g (ι z) - graphsTerm G δ θ (ι z)
              (fieldJet X g (ι z)) + ∑ i, s i • onSum (.refl _) (fun k => graphUnknown (G k) (H i))
                (ι z) - c →
            ⟪x, w W.1 W.2 - θ W.1 • ((1 / 2 : ℝ) • (w W.1 W.2 + w' W.1 W.2 * imQ (direction he u
              W.2)) + δ • η W.1 W.2)⟫ + ∑ i, s i * ⟪comodeForm e (direction he u W.2) σ W.1 W.2 x,
                H i W.1 W.2⟫ = ‖x‖ ^ 2 + ⟪x, graphSpinor (G k) z σ r⟫)) := by
  have (k : Fin n) := (G k).t2Space
  let ι (k : Fin n) : (G k).curve.Domain → (graphsCurve G).Domain :=
    toSum (.refl _) (fun k => (G k).curve) k
  let W : (graphsCurve G).Domain → ℝ × Y := onSum (.refl _) fun k => (G k).map
  let g' : (graphsCurve G).Domain → ℂ := fun z => β (W z) * g z
  have hg' (k : Fin n) (z : (G k).curve.Domain) (hz : z ∈ (G k).curve.interior) :
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g' ∘ ι k) z ∧ ‖fieldJet (G k).field (g' ∘ ι k) z‖ ≤
          (1 + M) * ‖fieldJet (G k).field (g ∘ ι k) z‖ ∧
        (β ((G k).map z) = 1 → fieldJet (G k).field (g' ∘ ι k) z =
          fieldJet (G k).field (g ∘ ι k) z) := by
    obtain ⟨⟨φ, hφ, hφ1, hβφ⟩, -⟩ := hβZ k z hz
    exact norm_fieldJet_mul_le (G k) hz hβ hφ hφ1 hβφ (hMC k z hz).2.1
      ((contMDiffOn_sumCurve.1 hg k).contMDiffAt (isOpen_punctured.mem_nhds hz))
  have hgC : tsupport g' ⊆ (graphsCurve G).interior :=
    (closure_mono fun z hz => right_ne_zero_of_mul hz).trans hgs
  have hgZ (k : Fin n) (z : (G k).curve.Domain) (hz : ι k z ∈ tsupport g') :
      z ∈ (G k).curve.interior ∧ (G k).map z ∈ Z := by
    have h1 : z ∈ (G k).curve.interior := toSum_mem_interior.1 (hgC hz)
    refine ⟨h1, ?_⟩
    by_contra h2
    refine notMem_tsupport_iff_eventuallyEq.2 (eventually_nhds_toSum.2 ?_) hz
    filter_upwards [((G k).contMDiffOn_map.contMDiffAt (isOpen_punctured.mem_nhds
      h1)).continuousAt.eventually ((hβZ k z h1).2 h2)] with z' h3
    show (β ((G k).map z') : ℂ) * _ = 0
    rw [h3, ofReal_zero, zero_mul]
  have hgσ (k : Fin n) (z : (G k).curve.Domain) (hz : ι k z ∈ tsupport g') :=
    hZσ k z (hgZ k z hz).1 (hgZ k z hz).2
  let N : Set (ℝ × Y) := W '' tsupport g'
  obtain ⟨η, hη, hηs, hηv, hηN, hηg⟩ := exists_isTestField_graphs hu hu0 hv hv1 hσ hd G hG hdc
    (Z := Z ∩ N) (fun p hp h => hZΩ p hp h.1)
    (contMDiffOn_sumCurve.2 fun k z hz => (hg' k z hz).1.contMDiffWithinAt) hgC
    fun ⟨k, z⟩ hz => ⟨⟨⟨(hgZ k z hz).2, ⟨k, z⟩, hz, rfl⟩, (hgσ k z hz).1⟩,
      eventually_nhds_toSum.2 (hgσ k z hz).2⟩
  have hn := contMDiff_direction he u hu hu0
  have hv' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.2 :=
    hv.comp contMDiff_snd
  let η' (t : ℝ) (y : Y) : ℍ[ℝ] := η t y * imQ (direction he u y)
  have hη' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η' p.1 p.2 :=
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.comp_contMDiff hη.1).clm_apply
      (imQCLM.contDiff.comp_contMDiff (hn.comp contMDiff_snd))
  have hηs' : IsTestField (curveRegion σ d foot (Z ∩ N) ∩ Ω) (spread σ d foot η') := by
    have h1 (p : ℝ × Y) (hp : spread σ d foot η' p.1 p.2 ≠ 0) : spread σ d foot η p.1 p.2 ≠ 0 :=
      smul_ne_zero (left_ne_zero_of_smul hp) (left_ne_zero_of_mul (right_ne_zero_of_smul hp))
    exact ⟨contMDiff_spread hσ.contMDiff hd hη', hηs.2.1.mono h1, (closure_mono h1).trans hηs.2.2⟩
  have hw {η : ℝ → Y → ℍ[ℝ]} (h : IsTestField (curveRegion σ d foot (Z ∩ N) ∩ Ω)
      (spread σ d foot η)) : let w := curveOperator he u P B σ (normalField he u (fun _ => v) σ d
        foot η)
      IsTestField univ w ∧ ∀ t y, σ t y = 0 → w t y ≠ 0 → (t, y) ∈ N := by
    intro w
    have h1 := isTestField_curveOperator hn hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor
      (isTestField_normalField (v := fun _ => v) hn hv' h)
    refine ⟨⟨h1.1, h1.2.1, subset_univ _⟩, fun t y h0 h2 => ?_⟩
    have h3 : (t, y) ∈ Function.support fun p : ℝ × Y => w p.1 p.2 := h2
    have h3 : ‖σ t y‖ < d → foot (t, y) ∈ Z ∩ N := (h1.2.2 (subset_tsupport _ h3)).1
    rw [h0, norm_zero, hd.eq_self (t, y) h0] at h3
    exact (h3 hd.pos).2
  refine ⟨tsupport g', η, _, _, (isClosed_tsupport g').isCompact, hgC, hη,
    ⟨hηs.1, hηs.2.1, hηs.2.2.trans fun p hp hpd => (hp.1 hpd).1⟩, hηv, (hw hηs).1, (hw hηs').1,
    fun t y => ⟨rfl, rfl⟩, fun t y h0 h => ?_, fun k z => ⟨fun h => (hgZ k z h).2,
      fun h => image_eq_zero_of_notMem_tsupport (f := g') h, fun hz hΩ h0 => ?_⟩⟩
  · by_contra h1
    have h2 : η t y = 0 := not_not.1 fun h2 => h1 (hηN t y h0 h2)
    have h3 := not_not.1 fun h2 => h1 ((hw hηs).2 t y h0 h2)
    have h4 := not_not.1 fun h2 => h1 ((hw hηs').2 t y h0 h2)
    exact h (by rw [h2, h3, h4, norm_zero]; ring)
  · obtain ⟨h1, h2, h3⟩ := hg' k z hz
    obtain ⟨h4, -, h5, h6⟩ := hMC k z hz
    have h7 : ∀ᶠ z' in 𝓝 z, η ((G k).map z').1 ((G k).map z').2 =
        discDeriv α J E (G k).curve (G k).frame σ (G k).function z' ((g' ∘ ι k) z') := by
      filter_upwards [h0, isOpen_punctured.mem_nhds hz] with z h7 h8 using hηg k z h8 h7
    have h8 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g' ∘ ι k) (G k).curve.interior := fun z hz =>
      (hg' k z hz).1.contMDiffWithinAt
    have h9 : IsTestField Ω (spread σ d foot η) :=
      ⟨hηs.1, hηs.2.1, hηs.2.2.trans inter_subset_right⟩
    refine ⟨h7.self_of_nhds, ?_, fun hβ1 => ?_⟩
    · refine (norm_values_le hu hu0 hv hv1 (G k) hσ hd hz hΩ h0 h8 hη.1 h9 hηv h7 hM
        ((h4 _).trans (by gcongr)) ((norm_fst_le (fieldJet (G k).field (g' ∘ ι k) z)).trans h2) h5
          (h6 hΩ h0)).trans_eq ?_
      ring
    · intro θ δ m s H x c r hx hr
      have h10 (i : Fin m) : onSum (.refl _) (fun k => graphUnknown (G k) (H i))
          (toSum (.refl _) (fun k => (G k).curve) k z) = graphUnknown (G k) (H i) z :=
        onSum_toSum (C := fun k => (G k).curve) z fun k => graphUnknown (G k) (H i)
      simp only [h10] at hr
      refine inner_value_eq hu hu0 hv hv1 (G k) hσ hd hz hΩ h0 h8 hη.1 h9 hηv h7 hx ?_
      rw [surfaceOperator_zero_eq _ _ hz, h3 hβ1, ← surfaceOperator_zero_eq _ (g ∘ ι k) hz,
        hr, add_sub_cancel, surfaceOperator_graphs G g hz]

end SeibergWitten.VortexSurface
