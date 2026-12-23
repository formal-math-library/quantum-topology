/-
Bounded normal fields of a regular surface that solve the linearised equation.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.BoundedKernel
import Canon.Lemmas.EmbeddedContact.Nearby.OnlySolutionPersists
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisTangent
import Canon.Lemmas.SeibergWitten.VortexPosition.TimeField
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.ImmersedSection

/-!
# The kernel of the linearised equation of a regular surface

Let a surface be a graph over a holomorphic curve whose linearised equation is regular: its
solutions are determined by one linear form. The direction of time is a solution. So if it is not
tangent to the surface everywhere, it is the only bounded solution, up to multiples and tangent
vectors.

## Main results

* `SeibergWitten.VortexPosition.IsNormalSolution.exists_function`: the functions on the curve.
* `SeibergWitten.VortexPosition.IsNormalSolution.exists_eq_sub`: **bounded normal solutions**.
* `SeibergWitten.VortexPosition.IsAxisChart.exists_eq_of_surface`: tangent vectors of the surface.
-/

open Complex EmbeddedContact EmbeddedContact.Ends FarFloer.Taubes Filter Function Manifold
open MeasureTheory Metric SeibergWitten.LargeField Set
open SeibergWitten.VortexSurface (leftMul tangentVector)
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

universe u

namespace SeibergWitten.VortexPosition

/-- Derivatives in terms of the jet. -/
private theorem norm_mfderiv_apply_le {M : Type u} {C : Parametrisation M} {X f : C.Domain → ℂ}
    {r' : ℝ} {z : C.Domain} (h : ‖fieldJet X f z‖ ≤ r') (c : ℂ) :
    ‖(show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (X z * c)‖ ≤ 2 * r' * ‖c‖ := by
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
  have h1 : ‖L (X z)‖ ≤ r' := ((norm_fst_le _).trans (norm_snd_le _)).trans h
  have h2 : ‖L (I * X z)‖ ≤ r' := ((norm_snd_le _).trans (norm_snd_le _)).trans h
  have h3 : X z * c = c.re • X z + c.im • (I * X z) := by
    conv_lhs => rw [← re_add_im c]
    simp only [real_smul]
    ring
  rw [h3, map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h4 := mul_le_mul (abs_re_le_norm c) h1 (norm_nonneg _) (norm_nonneg c)
  have h5 := mul_le_mul (abs_im_le_norm c) h2 (norm_nonneg _) (norm_nonneg c)
  linarith

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {C : Parametrisation Y}
  {b : C.Domain → ℝ × Space} {X : C.Domain → ℂ} {E : TangentBundle (𝓡 3) Y → Y} {r : ℝ}
  {v : Y → Fin 3 → ℝ} [T2Space C.Domain] {n : ℕ} {x₀ : Fin n → Y} {κ : Fin n → ℂ → C.Domain}
  {U : Fin n → Set ℂ} {f : C.Domain → ℂ}
  (hC : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ C.map C.interior)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hbox : ∀ j, IsNormalBox α J E C b X r (x₀ j) (κ j) (U j))
  (hcover : C.interior ⊆ ⋃ j, κ j '' U j) (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f C.interior)

section Kernel

variable [IsManifold 𝓘(ℂ) ω C.Domain] {ς : C.Domain → ℤˣ} {q : C.Domain → ℤ}
  (hX : IsSurfaceField C ς q X) (hfr : ∃ r' < r, ∀ z ∈ C.interior, ‖fieldJet X f z‖ ≤ r')
  {W : C.Domain → ℝ × Y} (hW : W = (moved E C (frameSection α J C b f ())).map) {Z : Set (ℝ × Y)}
  (hWZ : ∀ z ∈ C.interior, W z ∈ Z)

include hC hv hv1 hbox hcover hf hX hfr hW hWZ

/-- A bounded normal field that solves the linearised equation is a function on the curve. -/
theorem IsNormalSolution.exists_function {V : ℝ × Y → ℍ[ℝ]}
    (hV : IsNormalSolution he v Z V) (hb : ∃ M, ∀ p, ‖V p‖ ≤ M) : ∃ h : C.Domain → ℂ,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h C.interior ∧ (∃ K, ∀ z ∈ C.interior, ‖h z‖ ≤ K) ∧
      (∀ z ∈ C.interior, surfaceOperator C X 0 h z =
        fderiv ℝ (graphTerm α J (leftMul he v) E C b X z) (fieldJet X f z) (fieldJet X h z)) ∧
      ∀ z ∈ C.interior, ∃ c, normalDeriv α J E C b X z (f z)
        (c, (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (X z * c) + h z) =
          tangentVector e (W z) (V (W z)) := by
  obtain ⟨-, K, hK⟩ := VortexSurface.exists_norm_graphTerm_le (he := he) hv hX hbox hcover hf hfr
  obtain ⟨r', hr', hfr'⟩ := hfr
  have hfn (z : C.Domain) (hz : z ∈ C.interior) : ‖f z‖ < r :=
    ((norm_fst_le (fieldJet X f z)).trans (hfr' z hz)).trans_lt hr'
  have h1 (z : C.Domain) (hz : z ∈ C.interior) : ∃ h c, normalDeriv α J E C b X z (f z)
      (c, (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (X z * c) + h) =
        tangentVector e (W z) (V (W z)) := by
    obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcover hz)
    obtain ⟨x, hx⟩ := ((hbox j).isInvertible_normalDeriv hζ (hfn _ hz)).surjective
      (tangentVector e (W (κ j ζ)) (V (W (κ j ζ))))
    exact ⟨x.2 - _, x.1, by rw [add_sub_cancel]; exact hx⟩
  choose! h hh using h1
  obtain ⟨M, hM⟩ := hb
  have h2 (z : C.Domain) (hz : z ∈ C.interior) :=
    hV.surfaceOperator_eq hC hv hv1 hbox hcover hf hfn hW hWZ hh hz
  refine ⟨h, fun z hz => (h2 z hz).1.contMDiffWithinAt, ⟨K * M + 2 * r' * (K * M), fun z hz => ?_⟩,
    fun z hz => (h2 z hz).2, hh⟩
  obtain ⟨c, hc⟩ := hh z hz
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK z hz).1
  have hr0 : 0 ≤ r' := (norm_nonneg _).trans (hfr' z hz)
  have h3 := ((hK z hz).2 _ (V (W z)) (by rw [hc, hW]; rfl)).2.trans
    (mul_le_mul_of_nonneg_left (hM (W z)) hK0)
  have h4 := (norm_mfderiv_apply_le (hfr' z hz) c).trans
    (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans h3) (by positivity))
  have h5 := norm_sub_le_of_le ((norm_snd_le _).trans h3) h4
  rwa [add_sub_cancel_left] at h5

variable [CompactSpace C.Domain]

/-- **Bounded normal solutions** along a regular surface are multiples of the direction of time, up
to tangent vectors, if that is not always tangent. -/
theorem IsNormalSolution.exists_eq_sub {θ : C.Domain → ℂ} (hθ : Continuous θ)
    (hθs : tsupport θ ⊆ C.interior) (hR : IsRegularTerm hX θ fun z =>
      fderiv ℝ (graphTerm α J (leftMul he v) E C b X z) (fieldJet X f z))
    (h1 : ∃ z ∈ C.interior, ∀ c, normalDeriv α J E C b X z (f z)
      (c, (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (X z * c)) ≠ tangentVector e (W z) 1)
    {V : ℝ × Y → ℍ[ℝ]} (hV : IsNormalSolution he v Z V) (hb : ∃ M, ∀ p, ‖V p‖ ≤ M) :
    ∃ a : ℝ, ∀ z ∈ C.interior, ∃ c, normalDeriv α J E C b X z (f z)
      (c, (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (X z * c)) =
        tangentVector e (W z) (V (W z) - a) := by
  obtain ⟨hB, K, hK⟩ := VortexSurface.exists_norm_graphTerm_le (he := he) hv hX hbox hcover hf hfr
  obtain ⟨h, hs, hb, he', hh⟩ := hV.exists_function hC hv hv1 hbox hcover hf hX hfr hW hWZ hb
  obtain ⟨h', hs', hb', he'', hh'⟩ := (hV.one hv hv1).exists_function hC hv hv1 hbox hcover hf hX
    hfr hW hWZ ⟨1, fun p => norm_one.le⟩
  have hi {h : C.Domain → ℂ} (hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h C.interior) :
      Integrable (fun z : surface C => (θ z * h z).re) (surfaceMetric hX).volume := by
    have k1 : Continuous fun z : surface C => h z :=
      hs.continuousOn.comp_continuous continuous_subtype_val fun z => z.2
    exact (continuous_re.comp ((hθ.comp continuous_subtype_val).mul
      k1)).integrable_of_hasCompactSupport (((hasCompactSupport_surface hθs).mul_right).comp_left
        zero_re)
  set S' := ∫ z : surface C, (θ z * h' z).re ∂(surfaceMetric hX).volume with hS'
  have h2 : S' ≠ 0 := fun h2 => by
    obtain ⟨z, hz, h3⟩ := h1
    obtain ⟨c, hc⟩ := hh' z hz
    rw [hR.eq_zero_of_norm_le hX hB ⟨K, fun z hz => (hK z hz).1⟩ hθ hθs hs' hb' he'' h2 hz,
      add_zero] at hc
    exact h3 c hc
  set a := (∫ z : surface C, (θ z * h z).re ∂(surfaceMetric hX).volume) / S' with ha
  have hd {h : C.Domain → ℂ} (hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h C.interior) {z : C.Domain}
      (hz : z ∈ C.interior) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z :=
    (hs.contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt (by simp)
  have h3 {z : C.Domain} (hz : z ∈ C.interior) :
      fieldJet X (h - a • h') z = fieldJet X h z - a • fieldJet X h' z := by
    rw [fieldJet_sub (hd hs hz) ((hd hs' hz).const_smul a)]
    have k1 := const_smul_mfderiv (hd hs' hz) a
    exact congrArg (fieldJet X h z - ·) (Prod.ext rfl (Prod.ext (DFunLike.congr_fun k1 (X z))
      (DFunLike.congr_fun k1 (I * X z))))
  have h4 {z : C.Domain} (hz : z ∈ C.interior) : (h - a • h') z = 0 := by
    have k1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (h - a • h') C.interior :=
      hs.sub ((contMDiffOn_const (I' := 𝓘(ℝ)) (c := a)).smul hs')
    refine hR.eq_zero_of_norm_le hX hB ⟨K, fun z hz => (hK z hz).1⟩ hθ hθs k1 ?_ (fun z hz => ?_) ?_
      hz
    · obtain ⟨A, hA⟩ := hb
      obtain ⟨A', hA'⟩ := hb'
      refine ⟨A + |a| * A', fun z hz => norm_sub_le_of_le (hA z hz) ?_⟩
      rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hA' z hz) (abs_nonneg a)
    · have k1 := he' z hz
      have k2 := he'' z hz
      rw [surfaceOperator_zero_eq X _ hz] at k1 k2 ⊢
      rw [h3 hz, map_sub, map_smul, ← k1, ← k2]
      simp only [Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, real_smul]
      ring
    · have k1 (z : surface C) :
          (θ z * (h - a • h') z).re = (θ z * h z).re - a * (θ z * h' z).re := by
        rw [Pi.sub_apply, Pi.smul_apply, mul_sub, sub_re, mul_smul_comm, smul_re, smul_eq_mul]
      simp only [k1]
      rw [integral_sub (hi hs) ((hi hs').const_mul a), integral_const_mul, ← hS', ha,
        div_mul_cancel₀ _ h2, sub_self]
  refine ⟨a, fun z hz => ?_⟩
  obtain ⟨c, hc⟩ := hh z hz
  obtain ⟨c', hc'⟩ := hh' z hz
  refine ⟨c - a • c', ?_⟩
  have k1 : V (W z) - (a : ℍ[ℝ]) = (1 : ℝ) • V (W z) + (-a) • (1 : ℍ[ℝ]) := by
    rw [one_smul, neg_smul, ← sub_eq_add_neg]
    congr 1
    ext <;> simp
  have k2 : h z = a • h' z := sub_eq_zero.1 (h4 hz)
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
  have k3 : (c - a • c', L (X z * (c - a • c'))) =
      (1 : ℝ) • (c, L (X z * c) + h z) + (-a) • (c', L (X z * c') + h' z) := by
    have m1 : X z * (c - a • c') = X z * c - a • (X z * c') := by rw [mul_sub, mul_smul_comm]
    rw [m1, map_sub, map_smul, k2]
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] <;> module
  refine (congrArg _ k3).trans ((map_add _ _ _).trans ?_)
  rw [map_smul, map_smul, hc, hc']
  exact (VortexSurface.tangentVector_smul_add_smul _ _ _ _ _).symm.trans (congrArg _ k1.symm)

end Kernel

include hC hv hv1 hbox hcover hf in
/-- **Tangent vectors of the surface** are tangent in coordinates along it. -/
theorem IsAxisChart.exists_eq_of_surface (hfr : ∀ z ∈ C.interior, ‖f z‖ < r) {W : C.Domain → ℝ × Y}
    (hW : W = (moved E C (frameSection α J C b f ())).map) {Z : Set (ℝ × Y)}
    (hWZ : ∀ z ∈ C.interior, W z ∈ Z) {K : ℝ} {Ψ : ℂ × ℂ → ℝ × Y} {J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (h : IsAxisChart he v K Z Ψ J') {z : C.Domain} (hz : z ∈ C.interior) (hΨ : Ψ 0 = W z) {c : ℂ}
    {w : ℍ[ℝ]} (hw : normalDeriv α J E C b X z (f z)
      (c, (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (X z * c)) = tangentVector e (W z) w) :
    ∃ a, boxQuaternion he Ψ 0 (a, 0) = w := by
  obtain ⟨j, ζ, hζ, hζz⟩ := mem_iUnion.1 (hcover hz)
  obtain ⟨k, β, Ω, W', hk, h0, hk0, hβ, hWo, h0W, hQ, hd⟩ :=
    exists_isBox_normalDiscs hC (Flat.isInvariantStructure_leftMul_of_dotProduct (he := he) hv hv1)
      (hbox j) hζ (hfr _ (hζz ▸ hz))
  rw [hζz] at hk0 h0W
  subst hk0
  set Q : ℂ × ℂ → ℝ × Y := fun q => (constantMove α J E C b q.2).map (k q.1)
  have hQW (y : ℂ) : Q (y, f (k y)) = W (k y) := by rw [hW]; rfl
  have hfk := hf.contMDiffAt (isOpen_punctured.mem_nhds hz)
  have hkd := hk.contMDiffOn.contMDiffAt (hk.isOpen.mem_nhds h0)
  have h1 : fderiv ℝ (fun y => f (k y)) 0 c =
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (k 0)) (X (k 0) * c) := by
    rw [← mfderiv_eq_fderiv]
    refine (DFunLike.congr_fun (mfderiv_comp 0 (hfk.mdifferentiableAt (by simp))
      (hkd.mdifferentiableAt (by simp))) c).trans
        (congrArg (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (k 0)) ?_)
    refine (hk.mfderiv_apply h0 c).trans ?_
    rw [hβ, map_one, one_mul, mul_comm]
  obtain ⟨a, ha⟩ := h.exists_eq_of_graph hQ hWo (f := fun y => f (k y)) h0W (hΨ.trans (hQW 0).symm)
    ((hfk.comp 0 hkd).contDiffAt.differentiableAt (by simp)) (by
      filter_upwards [hk.isOpen.mem_nhds h0] with y hy
      rw [hQW]
      exact hWZ _ (hk.mem_interior hy)) c
  refine ⟨a, ha.trans (VortexSurface.injective_tangentVector he (p := Q (0, f (k 0))) ?_)⟩
  rw [tangentVector_boxQuaternion, (hd _ h0W).2]
  dsimp only
  rw [h1, hβ, map_one, one_mul, hw, hQW]

end SeibergWitten.VortexPosition
