/-
The band around a point of a surface, as a framed link of the thickened punctured surface.
-/
import Canon.Lemmas.QuantumRep.TorusBands
import Canon.Lemmas.Skein.CircleBand

/-!
# The band around a point of a surface

Every point of a smooth surface is the centre of a closed disc inside a chart, and the band of
height `[-1, 1]` over the boundary circle of the disc is a framed link of the thickening of the
surface punctured at the point.  These are the data of the relation that gives a curve around a
marked point the scalar of its colour, so the relation is not empty at any point of any surface.

## Main results

* `QuantumRep.exists_framedLink_band_around_of_notMem_closure`: the closed disc and the band
  around a marked point that is not a limit of the other marked points.
* `QuantumRep.exists_framedLink_band_around`: the closed disc and the band around a point.
-/

open Set Function
open scoped Manifold ContDiff

namespace QuantumRep

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- **The band around a marked point.**  Let `x₀` be a point of a smooth surface `S` that is not
in the closure of the other points of the set `P`, as every point of a finite set is.  Then `x₀`
is the centre `e 0` of a closed disc, the image of the closed unit disc of `ℂ` under a map `e`
that is continuous and injective on it, which contains no point of the closure of `P` other than
`x₀`, and such that the band of height `[-1, 1]` over the boundary circle of the disc is a framed
link of the thickening of the surface punctured along `P`: some framed link `K` has the shadow
`e(S¹) × [-1, 1]`. -/
theorem exists_framedLink_band_around_of_notMem_closure {P : Set S} {x₀ : S}
    (hx : x₀ ∉ closure (P \ {x₀})) :
    ∃ (e : ℂ → S) (K : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)),
      e 0 = x₀ ∧ ContinuousOn e (Metric.closedBall 0 1) ∧ InjOn e (Metric.closedBall 0 1) ∧
        e '' Metric.closedBall 0 1 ∩ closure P ⊆ {x₀} ∧
        shadow K = (e '' Metric.sphere 0 1) ×ˢ Icc (-1) 1 := by
  set φ := chartAt (EuclideanSpace ℝ (Fin 2)) x₀ with hφ
  set c := φ x₀ with hc
  have hct : c ∈ φ.target := mem_chart_target _ x₀
  -- a neighbourhood of `c` in the chart whose preimage misses the other marked points
  have hopen : IsOpen (φ.target ∩ φ.symm ⁻¹' (closure (P \ {x₀}))ᶜ) :=
    φ.isOpen_inter_preimage_symm isClosed_closure.isOpen_compl
  have hmem : c ∈ φ.target ∩ φ.symm ⁻¹' (closure (P \ {x₀}))ᶜ := by
    refine ⟨hct, ?_⟩
    change φ.symm (φ x₀) ∉ closure (P \ {x₀})
    rwa [φ.left_inv (mem_chart_source _ x₀)]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen c hmem
  set δ : ℝ := ε / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let β : ℂ → EuclideanSpace ℝ (Fin 2) := fun z => c + δ • ι z
  have hβ : ContDiff ℝ ∞ β := contDiff_const.add (ι.contDiff.const_smul δ)
  have hmaps' : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      β z ∈ φ.target ∩ φ.symm ⁻¹' (closure (P \ {x₀}))ᶜ := by
    intro z hz
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : β z - c = δ • ι z := add_sub_cancel_left _ _
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hδ0, ι.norm_map]
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    nlinarith
  have hmaps : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, β z ∈ φ.target := fun z hz => (hmaps' z hz).1
  have hβinj : Injective β := by
    intro z w h
    have h1 : δ • ι z = δ • ι w := add_left_cancel h
    exact ι.injective (smul_right_injective _ hδ0.ne' h1)
  let e : ℂ → S := fun z => φ.symm (β z)
  -- a left inverse of `e`, defined on the whole surface
  let ψ : S → ℂ := fun x => ι.symm (δ⁻¹ • (φ x - c))
  have hψe : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ψ (e z) = z := by
    intro z hz
    change ι.symm (δ⁻¹ • (φ (φ.symm (β z)) - c)) = z
    rw [φ.right_inv (hmaps z hz)]
    have h1 : β z - c = δ • ι z := add_sub_cancel_left _ _
    rw [h1, smul_smul, inv_mul_cancel₀ hδ0.ne', one_smul, ι.symm_apply_apply]
  have he0 : e 0 = x₀ := by
    change φ.symm (c + δ • ι 0) = x₀
    rw [map_zero, smul_zero, add_zero]
    exact φ.left_inv (mem_chart_source _ x₀)
  have hec : ContinuousOn e (Metric.closedBall 0 1) :=
    φ.continuousOn_symm.comp hβ.continuous.continuousOn hmaps
  have hei : InjOn e (Metric.closedBall 0 1) := by
    intro z hz w hw h
    rw [← hψe z hz, ← hψe w hw, h]
  -- the disc meets the closure of the marked points at most in its centre
  have hclosure : closure P ⊆ closure (P \ {x₀}) ∪ {x₀} := by
    have h1 : P ⊆ P \ {x₀} ∪ {x₀} := fun y hy => by
      by_cases h : y = x₀
      · exact Or.inr h
      · exact Or.inl ⟨hy, h⟩
    calc closure P ⊆ closure (P \ {x₀} ∪ {x₀}) := closure_mono h1
      _ = closure (P \ {x₀}) ∪ {x₀} := by rw [closure_union, closure_singleton]
  have hcap : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, e z ∈ closure P → e z = x₀ := by
    intro z hz h
    rcases hclosure h with h1 | h1
    · exact absurd h1 (hmaps' z hz).2
    · exact h1
  -- the boundary circle as a curve
  let γ : ℝ → S := fun t => e (Skein.CircleBand.curve t)
  have hcurve : ∀ t, Skein.CircleBand.curve t ∈ Metric.closedBall (0 : ℂ) 1 := fun t => by
    rw [mem_closedBall_zero_iff, Skein.CircleBand.norm_curve]
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t => β (Skein.CircleBand.curve t) :=
      contMDiff_iff_contDiff.2 (hβ.comp Skein.CircleBand.contDiff_curve)
    exact (contMDiffOn_chart_symm (I := 𝓡 2) (x := x₀)).comp_contMDiff h1
      fun t => hmaps _ (hcurve t)
  have hψγ : ∀ t, ψ (γ t) = Skein.CircleBand.curve t := fun t => hψe _ (hcurve t)
  have hsrc : ∀ t, γ t ∈ φ.source := fun t => φ.map_target (hmaps _ (hcurve t))
  have hψd : ∀ t, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) ψ (γ t) := by
    intro t
    have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ φ (γ t) :=
      (contMDiffOn_chart (I := 𝓡 2) (x := x₀)).contMDiffAt (φ.open_source.mem_nhds (hsrc t))
    have h2 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => ι.symm (δ⁻¹ • (w - c)) :=
      ι.symm.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul δ⁻¹)
    have h3 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ (γ t) :=
      (contMDiff_iff_contDiff.2 h2).contMDiffAt.comp (γ t) h1
    exact h3.mdifferentiableAt (by simp)
  have himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t ≠ 0 := by
    intro t h0
    apply Skein.CircleBand.mfderiv_curve_ne_zero t
    have h1 : Skein.CircleBand.curve = ψ ∘ γ := funext fun s => (hψγ s).symm
    rw [h1, mfderiv_comp t (hψd t) (hγ.mdifferentiableAt (by simp)), h0]
    exact ContinuousLinearMap.comp_zero _
  have hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k := by
    intro t t' h
    apply Skein.CircleBand.curve_eq_imp
    rw [← hψγ t, ← hψγ t', h]
  have hP : ∀ t, γ t ∈ punctured P := by
    intro t
    rw [mem_punctured]
    intro h
    have h0 : γ t = x₀ := hcap _ (hcurve t) h
    have h1 : Skein.CircleBand.curve t = 0 := by
      rw [← hψγ t, h0, ← he0]
      exact hψe 0 (Metric.mem_closedBall_self zero_le_one)
    have h2 := Skein.CircleBand.norm_curve t
    rw [h1, norm_zero] at h2
    exact zero_ne_one h2
  obtain ⟨K, hK⟩ := exists_framedLink_shadow_eq_prod_Icc (P := P) hγ
    (fun t => congrArg e (Skein.CircleBand.periodic_curve t)) himm hinj
    (fun t => BoundarylessManifold.isInteriorPoint) hP (a := -1) (b := 1) (by norm_num)
  refine ⟨e, K, he0, hec, hei, ?_, ?_⟩
  · rintro _ ⟨⟨z, hz, rfl⟩, h⟩
    exact hcap z hz h
  · rw [hK]
    congr 1
    change range (e ∘ Skein.CircleBand.curve) = _
    rw [range_comp, Skein.CircleBand.range_curve]
    congr 1
    ext z
    simp

/-- **The band around a point.**  Every point `x₀` of a smooth surface `S` is the centre `e 0`
of a closed disc, the image of the closed unit disc of `ℂ` under a map `e` that is continuous and
injective on it, such that the band of height `[-1, 1]` over the boundary circle of the disc is a
framed link of the thickening of the surface punctured at `x₀`: some framed link `K` has the
shadow `e(S¹) × [-1, 1]`. -/
theorem exists_framedLink_band_around (x₀ : S) :
    ∃ (e : ℂ → S)
      (K : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured ({x₀} : Set S) × ℝ)),
      e 0 = x₀ ∧ ContinuousOn e (Metric.closedBall 0 1) ∧ InjOn e (Metric.closedBall 0 1) ∧
        shadow K = (e '' Metric.sphere 0 1) ×ˢ Icc (-1) 1 := by
  obtain ⟨e, K, he0, hec, hei, -, hK⟩ :=
    exists_framedLink_band_around_of_notMem_closure (P := ({x₀} : Set S)) (x₀ := x₀)
      (by simp)
  exact ⟨e, K, he0, hec, hei, hK⟩

end QuantumRep
