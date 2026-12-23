/-
On the flat three-torus: the constant two-forms dual to the third coordinate circle, and the
chambers of the trivial spin-c structure for an orienting form dual to the zero class.
-/
import Canon.Lemmas.SeibergWitten.HalfTurnPillow
import Canon.Lemmas.SeibergWitten.TorusZeroClass

/-!
# Chambers of the three-torus and the class of the third coordinate circle

* `SeibergWitten.isPeriodDual_frameTwoForm_torusFrame`: on the flat three-torus with its
  standard orientation the constant form `r dq₀ ∧ dq₁` is Poincaré dual to `r` times the class
  of the third coordinate circle.
* `SeibergWitten.chamber_flatTorus_eq_empty_of_isPeriodDual_zero`: for the spin-c structure of
  the third coordinate field, whose class vanishes, a form `μ` which is dual to a multiple of
  the zero class selects no chamber: if `η₀` lies on the wall, so does `η₀ + μ`.
-/

open scoped Manifold ContDiff Real Matrix
open Set MeasureTheory Manifold Manifold.FlatTorus Module AlgebraicTopology

noncomputable section

namespace SeibergWitten

/-- **The constant forms dual to the multiples of the third coordinate circle.**  On the flat
three-torus with its standard orientation and its coordinate frame `e`, the two-form
`r dq₀ ∧ dq₁`, whose only component is `r` on the fields `e 0, e 1`, is Poincaré dual to `r`
times the class of the third coordinate circle, for every real number `r`. -/
theorem isPeriodDual_frameTwoForm_torusFrame
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ) (r : ℝ) :
    Manifold.IsPeriodDual (𝓡 3) (FlatTorus.orientation 3)
      (frameTwoForm he fun _ => ![0, 0, r]) r
      (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
        (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 2 0))) := by
  refine ⟨inferInstance, inferInstance, finrank_euclideanSpace_fin.symm, fun F α hF _ hα => ?_⟩
  have hF1 : ContDiff ℝ 1 (F ∘ proj) :=
    ((contMDiff_iff_contDiff_comp_proj F).1 hF).of_le (by simp)
  have hval : ∀ q : FlatTorus 3, ∑ k : Fin 3,
      angularForm (𝓡 3) F q (fun _ => torusFrame k q) *
        frameTwoForm he (fun _ => ![0, 0, r]) q
          ![torusFrame (k + 1) q, torusFrame (k + 2) q] =
      r * angularForm (𝓡 3) F q (fun _ => torusFrame 2 q) := by
    intro q
    simp only [frameTwoForm_apply_succ, Fin.sum_univ_three]
    simp
    ring
  have hc : Continuous fun q => angularForm (𝓡 3) F q (fun _ => torusFrame 2 q) :=
    (contMDiff_angularForm_frame he hF 2).continuous
  rw [integral_wedgeOne_eq_integral_frameVolume (𝓡 3) (FlatTorus.orientation 3) he
    (orientation_torusFrame 3) _ _ (by
      simp only [hval]
      rw [frameVolume_torusFrame_eq_haar]
      exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul
        r)]
  simp only [hval]
  rw [integral_const_mul, frameVolume_torusFrame_eq_haar,
    integral_haar_eq_integral_unitBox hc.aestronglyMeasurable]
  congr 1
  have h := integral_logDeriv_coord_mul hF1 hα 2 (g := fun _ => (1 : ℝ)) continuous_const
    (fun _ _ => rfl)
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show angularForm (𝓡 3) F (proj x) (fun _ => torusFrame 2 (proj x)) = _
  rw [angularForm_apply_frame, frameDeriv_torusFrame_proj]

/-- **A form dual to a multiple of the zero class selects no chamber.**  On the flat
three-torus with its standard orientation, let `e` be a smooth frame which is positively
oriented at every point and `u` a smooth vector field without zeros which is homologous to the
third coordinate field, whose class `c(σ)` vanishes.  If the two-form `μ` is Poincaré dual to
a multiple of the zero class, then for every `η₀` both chambers `SeibergWitten.chamber` for
`μ` and `η₀` are empty: where `η₀` lies on the wall, its three periods vanish, and those of
`η₀ + μ` vanish as well, so that `η₀ + μ` lies on the wall. -/
theorem chamber_flatTorus_eq_empty_of_isPeriodDual_zero
    {e : Fin 3 → (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = (FlatTorus.orientation 3).toFun x)
    {u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) (FlatTorus 3)))) (hu0 : ∀ x, u x ≠ 0)
    (h : SmoothEulerStructure.Homologous (𝓡 3) u (torusFrame (2 : Fin 3))) (k : ℕ)
    {μ η₀ : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} {r : ℝ}
    (hd : Manifold.IsPeriodDual (𝓡 3) (FlatTorus.orientation 3) μ r 0) (s : ℤˣ) :
    chamber he u k μ η₀ s = ∅ := by
  have hframe := isLocalFrameOn_torusFrame (d := 3)
  have hcl : closedTwoForms he k = closedTwoForms hframe k :=
    closedTwoForms_eq_of_frames he hframe k
  have hP : ∀ ξ : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ,
      ξ ∈ restrictedPerturbations he u k ↔ ξ ∈ closedTwoForms hframe k ∧
        ∃ i : Fin 3, ∫ q, ξ q ![torusFrame (i + 1) q, torusFrame (i + 2) q] ∂haar 3 ≠ 0 := by
    intro ξ
    rw [restrictedPerturbations_flatTorus_eq_of_homologous he ho hu hu0 (contMDiff_torusFrame 2)
      (torusFrame_ne_zero 2) h k, mem_restrictedPerturbations_torusFrame_iff hframe 2 k ξ]
  have hint : ∀ {ξ : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} (i : Fin 3),
      ξ ∈ closedTwoForms hframe k → Integrable (fun q : FlatTorus 3 =>
        ξ q ![torusFrame (i + 1) q, torusFrame (i + 2) q]) (haar 3) := by
    intro ξ i hξ
    have h2 := (hξ.1 (i + 1) (i + 2)).memLp
    rw [frameVolume_torusFrame_eq_haar] at h2
    exact h2.integrable (by norm_num)
  refine eq_empty_of_forall_notMem fun ζ hζ => ?_
  obtain ⟨hη₀, hη₀', hηm, -, -⟩ := hζ
  rw [hcl] at hη₀
  obtain ⟨hηmc, i, hi⟩ := (hP _).1 hηm
  have hμ : μ ∈ closedTwoForms hframe k := by
    have h1 := sub_mem_closedTwoForms hηmc hη₀
    rwa [add_sub_cancel_left] at h1
  obtain ⟨α, hα, -⟩ := exists_windingHom_torusPhase_single (d := 3) i
  have hμ0 := integral_eq_of_isPeriodDual_flatTorus hframe hμ i hα hd
  rw [map_zero, Int.cast_zero, mul_zero] at hμ0
  have hη₀0 : ∫ q, η₀ q ![torusFrame (i + 1) q, torusFrame (i + 2) q] ∂haar 3 = 0 :=
    not_not.mp fun hne => hη₀' ((hP η₀).2 ⟨hη₀, i, hne⟩)
  refine hi ?_
  have hadd : ∫ q, (η₀ + μ) q ![torusFrame (i + 1) q, torusFrame (i + 2) q] ∂haar 3 =
      (∫ q, η₀ q ![torusFrame (i + 1) q, torusFrame (i + 2) q] ∂haar 3) +
        ∫ q, μ q ![torusFrame (i + 1) q, torusFrame (i + 2) q] ∂haar 3 :=
    integral_add (hint i hη₀) (hint i hμ)
  rw [hadd, hη₀0, hμ0, add_zero]

end SeibergWitten
