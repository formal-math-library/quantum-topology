/-
On the flat three-torus the two-forms dual to a multiple of the zero class lie on the wall of
the trivial spin-c structure.
-/
import Canon.Lemmas.Manifold.AngularFormFrame
import Canon.Lemmas.Manifold.Integral.FrameVolumeIntegrable
import Canon.Lemmas.Manifold.TorusPeriod
import Canon.Lemmas.SeibergWitten.TorusExactForms
import Canon.Lemmas.SeibergWitten.TorusGaugeGroup
import Canon.Lemmas.SeibergWitten.TorusWallClass

/-!
# Periods of the two-forms of the three-torus which are dual to a homology class

On the flat three-torus with its standard orientation, the wedge product with the coordinate
one-form `dqⱼ`, the angular form of the character `exp (2 π i qⱼ)`, reads off a period of a
closed two-form: its integral over the coordinate two-torus transverse to the `j`-th
coordinate.

## Main results

* `SeibergWitten.integral_eq_of_isPeriodDual_flatTorus`: a closed two-form of class `L²_k` which
  is Poincaré dual to `r` times a class `c` has the periods `r * αⱼ c`, for the classes `αⱼ` of
  the coordinate characters.
* `SeibergWitten.notMem_restrictedPerturbations_flatTorus_of_isPeriodDual_zero`: for a
  positively oriented frame and a smooth field homologous to a coordinate field, a two-form
  dual to a multiple of the zero class is not a restricted perturbation: it lies on the wall.
-/

open scoped Manifold ContDiff Real Matrix
open Set MeasureTheory Manifold Manifold.FlatTorus Module AlgebraicTopology

noncomputable section

namespace SeibergWitten

/-- The angular form of the character of frequency `n` of the flat three-torus is `∑ nᵢ dqᵢ`:
on the `l`-th coordinate field it takes the value `n l`. -/
theorem angularForm_torusPhase_apply_torusFrame (n : Fin 3 → ℤ) (l : Fin 3) (q : FlatTorus 3) :
    angularForm (𝓡 3) (torusPhase n) q (fun _ => torusFrame l q) = n l := by
  have h1 : starRingEnd ℂ (torusPhase n q) * torusPhase n q = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_torusPhase]
    simp
  have h2 : starRingEnd ℂ (torusPhase n q) * (2 * π * (n l) * Complex.I * torusPhase n q) =
      ((2 * π * (n l) : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination (2 * (π : ℂ) * (n l) * Complex.I) * h1
  rw [angularForm_apply_frame, frameDeriv_torusPhase, h2, Complex.im_ofReal_mul, Complex.I_im,
    mul_one]
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  field_simp

/-- **The periods of a two-form, from its dual class.**  On the flat three-torus with its
standard orientation and its coordinate frame `e`, let `η` be a closed two-form of class `L²_k`
which is Poincaré dual to `r` times the homology class `c`, and let `α` be the class of the
coordinate character `exp (2 π i qⱼ)`.  Then the period of `η` over the coordinate two-torus
transverse to the `j`-th coordinate, the integral of `η (e (j + 1), e (j + 2))`, is
`r * α c`. -/
theorem integral_eq_of_isPeriodDual_flatTorus
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ) {k : ℕ}
    {η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms he k) {r : ℝ}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))} (j : Fin 3)
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) →+ ℤ}
    (hα : IsWindingHom (torusPhase (Pi.single j 1 : Fin 3 → ℤ)) α)
    (hd : Manifold.IsPeriodDual (𝓡 3) (FlatTorus.orientation 3) η r c) :
    ∫ q, η q ![torusFrame (j + 1) q, torusFrame (j + 2) q] ∂haar 3 = r * α c := by
  have h := hd.2.2.2 (torusPhase (Pi.single j 1 : Fin 3 → ℤ)) α
    ((contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase _)) hα.2.1 hα
  have hval : ∀ q : FlatTorus 3, ∑ l : Fin 3,
      angularForm (𝓡 3) (torusPhase (Pi.single j 1 : Fin 3 → ℤ)) q (fun _ => torusFrame l q) *
        η q ![torusFrame (l + 1) q, torusFrame (l + 2) q] =
      η q ![torusFrame (j + 1) q, torusFrame (j + 2) q] := by
    intro q
    simp only [angularForm_torusPhase_apply_torusFrame]
    rw [Finset.sum_eq_single j (fun l _ hl => by simp [Pi.single_eq_of_ne hl])
      (fun hj => absurd (Finset.mem_univ j) hj)]
    simp
  have hint : Integrable (fun q : FlatTorus 3 =>
      η q ![torusFrame (j + 1) q, torusFrame (j + 2) q]) (frameVolume (torusFrame (d := 3))) := by
    have h2 := (hη.1 (j + 1) (j + 2)).memLp
    rw [frameVolume_torusFrame_eq_haar] at h2 ⊢
    exact h2.integrable (by norm_num)
  rw [integral_wedgeOne_eq_integral_frameVolume (𝓡 3) (FlatTorus.orientation 3) he
    (orientation_torusFrame 3) _ _ (by simpa only [hval] using hint)] at h
  simp only [hval] at h
  rwa [frameVolume_torusFrame_eq_haar] at h

/-- **The forms dual to a multiple of the zero class lie on the wall.**  On the flat three-torus
with its standard orientation, let `e` be a smooth frame which is positively oriented at every
point, orthonormal for any metric, and `u` a smooth vector field without zeros which is
homologous to the third coordinate field, whose class `c(σ)` vanishes.  A two-form which is
Poincaré dual to a multiple of the zero class is not a restricted perturbation for `e` and `u`:
if it is closed, its three periods vanish, as those of the wall do. -/
theorem notMem_restrictedPerturbations_flatTorus_of_isPeriodDual_zero
    {e : Fin 3 → (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = (FlatTorus.orientation 3).toFun x)
    {u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) (FlatTorus 3)))) (hu0 : ∀ x, u x ≠ 0)
    (h : SmoothEulerStructure.Homologous (𝓡 3) u (torusFrame (2 : Fin 3))) (k : ℕ)
    {η : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} {r : ℝ}
    (hd : Manifold.IsPeriodDual (𝓡 3) (FlatTorus.orientation 3) η r 0) :
    η ∉ restrictedPerturbations he u k := by
  have hframe := isLocalFrameOn_torusFrame (d := 3)
  rw [restrictedPerturbations_flatTorus_eq_of_homologous he ho hu hu0 (contMDiff_torusFrame 2)
    (torusFrame_ne_zero 2) h k, mem_restrictedPerturbations_torusFrame_iff hframe 2 k η]
  rintro ⟨hη, i, hi⟩
  obtain ⟨α, hα, -⟩ := exists_windingHom_torusPhase_single (d := 3) i
  refine hi ?_
  rw [integral_eq_of_isPeriodDual_flatTorus hframe hη i hα hd, map_zero, Int.cast_zero, mul_zero]

end SeibergWitten
