/-
Conormal spinors along a surface in the normal discs of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ConormalProduct
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscDerivative
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalField
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Conormal spinors as functions on a surface

The values of the linearised equation of a holomorphic curve are conormal. A tangent vector of the
curve takes conormal spinors to the line bundle, and the derivative along the normal discs is an
isomorphism of the complex numbers with the line bundle. So conormal spinors are functions on the
surface.

## Main results

* `SeibergWitten.VortexSurface.IsConormal.mul_mem_lineSpace`: tangent vectors take conormal spinors
  to the line bundle.
* `SeibergWitten.VortexSurface.exists_function_of_isConormal`: the function of a conormal spinor.
* `SeibergWitten.VortexSurface.norm_sub_le_of_mul_eq`: distances of conormal spinors.
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold MonopoleFloer Set
open FurtherProofs.InstantonKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

universe u

namespace SeibergWitten.VortexSurface

/-- The line bundle is complex. -/
theorem imQ_mul_mem_lineSpace {v n : Fin 3 → ℝ} {q : ℍ[ℝ]} (hq : q ∈ lineSpace v n) :
    imQ v * q ∈ lineSpace v n := by
  show imQ v * (imQ v * q) = imQ v * q * imQ n
  rw [mul_assoc (imQ v) q, show imQ v * q = q * imQ n from hq]

/-- A product in a subspace is determined by its scalar products. -/
theorem mul_eq_of_inner_eq {V : Submodule ℝ ℍ[ℝ]} {h a q : ℍ[ℝ]} (ha : h * a ∈ V) (hq : q ∈ V)
    (hw : ∀ w ∈ V, ⟪a, star h * w⟫ = ⟪q, w⟫) : h * a = q := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  have h1 (b : ℍ[ℝ]) : ⟪a, star h * b⟫ = ⟪h * a, b⟫ := by
    simp only [Quaternion.inner_def, star_mul, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    ring
  have h2 := hw _ (V.sub_mem ha hq)
  rw [h1] at h2
  rw [inner_sub_left, h2, sub_self]

/-- Distances of spinors that are given by numbers. -/
theorem norm_sub_le_of_mul_eq {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {h a w : ℍ[ℝ]} {x y : ℂ}
    {D : ℂ →L[ℝ] ℍ[ℝ]} {K : ℝ} (hK : 0 ≤ K) (hD : ∀ x, ‖D x‖ ≤ K * ‖x‖) (hh : 1 ≤ K * ‖h‖)
    (hx : h * a = imQ v * D (I * x)) (hy : imQ v * D (I * y) = h * w) :
    ‖a - w‖ ≤ K ^ 2 * ‖x - y‖ := by
  have h1 : ‖h‖ * ‖a - w‖ ≤ K * ‖x - y‖ := by
    rw [← norm_mul, mul_sub, hx, ← hy, ← mul_sub, ← map_sub, ← mul_sub, norm_mul, norm_imQ hv,
      one_mul]
    refine (hD _).trans_eq ?_
    rw [norm_mul, norm_I, one_mul]
  calc ‖a - w‖ ≤ K * ‖h‖ * ‖a - w‖ := le_mul_of_one_le_left (norm_nonneg _) hh
    _ = K * (‖h‖ * ‖a - w‖) := by ring
    _ ≤ K * (K * ‖x - y‖) := by gcongr
    _ = _ := by ring

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)

include hn hn1 hv hv1 hσ

variable {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {C : Parametrisation Y}
  [T1Space C.Domain] [IsManifold 𝓘(ℂ) ω C.Domain] {b : C.Domain → ℝ × Space} {X : C.Domain → ℂ}
  {E : TangentBundle (𝓡 3) Y → Y} {r₁ : ℝ} {ι : Type*} {x₀ : ι → Y} {κ : ι → ℂ → C.Domain}
  {U : ι → Set ℂ} {f : C.Domain → ℂ}
  (hbox : ∀ j, IsNormalBox α J E C b X r₁ (x₀ j) (κ j) (U j))
  (hcover : C.interior ⊆ ⋃ j, κ j '' U j)
  (hC : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ C.map C.interior)
  (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f C.interior)
  {r' : ℝ} (hr' : r' < r₁) (hfr : ∀ z ∈ C.interior, ‖fieldJet X f z‖ ≤ r')
  {W : C.Domain → ℝ × Y} (hW : W = (moved E C (frameSection α J C b f ())).map)
  {ς : C.Domain → ℤˣ} {q : C.Domain → ℤ} (hX : IsSurfaceField C ς q X)
  {K : ℝ} (hK : ∀ z ∈ C.interior, ∀ (x : ℂ × ℂ) (h : ℍ[ℝ]), normalDeriv α J E C b X z (f z) x =
      tangentVector e (W z) h → ‖h‖ ≤ K * ‖x‖ ∧ ‖x‖ ≤ K * ‖h‖)

include hbox hcover hC hf hr' hfr hW hX hK

/-- **Conormal spinors as functions on the surface.** -/
theorem exists_function_of_isConormal {w : ℝ → Y → ℍ[ℝ]}
    (hw : Continuous fun p : ℝ × Y => w p.1 p.2) (hwc : IsConormal he u v σ w)
    {Q : Set C.Domain} (hQ : IsClosed Q) {V : Set C.Domain} (hV : IsOpen V) (hVC : V ⊆ C.interior)
    (hVσ : ∀ z ∈ V, W z ∈ Ω ∧ σ (W z).1 (W z).2 = 0) (hQV : Q ⊆ V)
    (hQw : ∀ z ∈ V, z ∉ Q → w (W z).1 (W z).2 = 0) :
    ∃ G : C.Domain → ℂ, Continuous G ∧ tsupport G ⊆ Q ∧ ∀ z ∈ V, ∀ h : ℍ[ℝ],
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (X z) = tangentVector e (W z) h →
        imQ (v (W z).1 (W z).2) * discDeriv α J E C b σ f z (I * G z) = h * w (W z).1 (W z).2 := by
  classical
  have hfr1 (z : C.Domain) (hz : z ∈ C.interior) : ‖f z‖ < r₁ :=
    (norm_fst_le (fieldJet X f z)).trans_lt ((hfr z hz).trans_lt hr')
  have hWs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ W C.interior :=
    hW ▸ contMDiffOn_moved hbox hcover hC hf hfr1
  have hs (z : C.Domain) : ∃ h, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (X z) =
      tangentVector e (W z) h := by
    obtain ⟨h, hh⟩ := surjective_tangentVector (he := he) (p := W z)
      (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (X z))
    exact ⟨h, hh.symm⟩
  choose h hh using hs
  have hhc := continuousOn_of_mfderiv_field_eq hX he hWs fun z _ => hh z
  have h0 (z : C.Domain) (hz : z ∈ V) : ∀ᶠ z' in 𝓝 z, σ (W z').1 (W z').2 = 0 :=
    (hV.eventually_mem hz).mono fun z' hz' => (hVσ z' hz').2
  have hD (z : C.Domain) (hz : z ∈ V) := norm_discDeriv_le hbox hcover hC hf hn hn1 hv hv1 hσ hr'
    hfr hW (hVC hz) (hK z (hVC hz)) (hVσ z hz).1 (h0 z hz)
  set τ : C.Domain → ℍ[ℝ] := fun z => -(imQ (v (W z).1 (W z).2) * (h z * w (W z).1 (W z).2))
  have hτ (z : C.Domain) (hz : z ∈ V) :
      τ z ∈ lineSpace (v (W z).1 (W z).2) (direction he u (W z).2) := by
    have h1 := derivMap_eq_zero_of_mfderiv_eq ((hWs.contMDiffAt (isOpen_punctured.mem_nhds
      (hVC hz))).mdifferentiableAt (by simp)) hσ.contMDiff (h0 z hz) (hh z)
    exact Submodule.neg_mem _ (imQ_mul_mem_lineSpace
      (hwc.mul_mem_lineSpace hn hn1 hv hv1 hσ (hVσ z hz).2 (hVσ z hz).1 h1))
  have hτc : ContinuousOn τ V := by
    have h1 := hWs.continuousOn.mono hVC
    exact ((imQCLM.continuous.comp hv.continuous).comp_continuousOn h1 |>.mul
      ((hhc.mono hVC).mul (hw.comp_continuousOn h1))).neg
  have hDc : ContinuousOn (discDeriv α J E C b σ f) V :=
    (contMDiffOn_discDeriv hbox hcover hC hf hfr1 hσ.contMDiff).continuousOn.mono hVC
  choose x hx using fun z (hz : z ∈ V) => (hD z hz).2.2 (τ z) (hτ z hz)
  have hx0 (z : C.Domain) (hz : z ∈ V) (hzQ : z ∉ Q) : x z hz = 0 := by
    have h1 := ((hD z hz).2.1 (x z hz)).2
    have h2 : τ z = 0 := by simp only [τ, hQw z hz hzQ, mul_zero, neg_zero]
    rw [hx, h2, norm_zero, mul_zero] at h1
    exact norm_le_zero_iff.1 h1
  let G (z : C.Domain) : ℂ := if hz : z ∈ V then -I * x z hz else 0
  have hG (z : C.Domain) (hz : z ∈ V) : I * G z = x z hz := by
    simp only [G, dif_pos hz]
    linear_combination (-x z hz) * I_mul_I
  have hG0 (z : C.Domain) (hz : z ∉ Q) : G z = 0 := by
    by_cases hzV : z ∈ V
    · simp only [G, dif_pos hzV, hx0 z hzV hz, mul_zero]
    · exact dif_neg hzV
  refine ⟨G, continuous_iff_continuousAt.2 fun z => ?_, ?_, fun z hz h' hh' => ?_⟩
  · by_cases hz : z ∈ V
    · have h1 : ContinuousAt (fun z' => K * (1 + 2 * r') *
          ‖τ z' - discDeriv α J E C b σ f z' (I * G z)‖) z :=
        ((hτc.continuousAt (hV.mem_nhds hz)).sub ((hDc.continuousAt (hV.mem_nhds hz)).clm_apply
          continuousAt_const)).norm.const_mul _
      rw [ContinuousAt, hG z hz, hx, sub_self, norm_zero, mul_zero] at h1
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
        ?_ h1)
      filter_upwards [hV.mem_nhds hz] with z' hz'
      have h2 := ((hD z' hz').2.1 (I * G z' - I * G z)).2
      rwa [← mul_sub, norm_mul, norm_I, one_mul, mul_sub, map_sub, hG z' hz', hx, hG z hz] at h2
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [hQ.isOpen_compl.mem_nhds fun h => hz (hQV h)] with z' hz'
      exact (hG0 z' hz').symm
  · exact closure_minimal (fun z hz => by_contra fun h => hz (hG0 z h)) hQ
  · obtain ⟨T, hT⟩ := exists_linearEquiv_tangentVector he (W z)
    have h1 : h' = h z := T.injective (by rw [hT, hT, ← hh, ← hh'])
    rw [hG z hz, hx, h1, mul_neg, ← mul_assoc, imQ_mul_self_of_dotProduct_self (hv1 _ _),
      neg_one_mul, neg_neg]

end SeibergWitten.VortexSurface
