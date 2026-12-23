/-
The augmentation of the Kauffman bracket skein module twisted by a winding sign.
-/
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Skein.PuncturedPlaneScalar
import Canon.Lemmas.Skein.TorusEvenSign

/-!
# The augmentation twisted by a sign

Let `u` be a continuous complex function without zeros on a Hausdorff oriented manifold `M`, and
let `A ^ 3 = -1`.  The function sending a framed link with `k` components to its sign for `u`
(`Skein.FramedLink.sqrtSign`) times `(A + A⁻¹) ^ k` respects isotopy and both skein relations:
the sign is the same for the three links of a skein triple and is not changed by a trivial
component, and the powers of `A + A⁻¹` are the values of the augmentation
(`Skein.SkeinModule.augmentation`).  At `A = -1` the value is `± (-2) ^ k`; for a constant `u`
it is the augmentation itself.  When `A + A⁻¹ = 1` it is the sign functional
`Skein.SkeinModule.sqrtSignHom`.

Two such functionals, for a function `u` and for the constant `1`, tell classes of curves
apart at every parameter with `A ^ 3 = -1` at which no number `2 (A + A⁻¹) ^ k` vanishes, in
particular at `A = -1` over the complex numbers.

## Main results

* `Skein.SkeinModule.signAugmentation`: the functional; `signAugmentation_mk`: its values.
* `Skein.TorusEven.curveClass_longitude_notMem_evenSubmodule_of_pow_three`: the class of the
  longitude `{1} × Circle` is not an even skein of the torus.
* `Surface.PuncturedPlane.curveClass_unitCircle_notMem_span_one_of_pow_three`: the class of the
  unit circle of the punctured plane is not a scalar multiple of the unit.
-/

open Set Function SqrtSection
open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)

/-- **The augmentation twisted by a sign.**  If `A ^ 3 = -1` and `u` is a continuous complex
function without zeros on the Hausdorff oriented manifold `M`, the function sending a framed
link `L` to its sign for `u` times the value `(A + A⁻¹) ^ k` of the augmentation, `k` being the
number of components of `L`, induces a linear map from the skein module to the ring of
coefficients. -/
def signAugmentation (u : M → ℂ) (hu : Continuous u) (hne : ∀ x, u x ≠ 0)
    (hA : (A : R) ^ 3 = -1) : SkeinModule o R A →ₗ[R] R :=
  lift o R A (fun L => ((L.sqrtSign u : ℤ) : R) * augmentation o R A hA (mk o R A L))
    (fun L L' h => by rw [h.sqrtSign_eq hu hne, mk_eq_of_isotopic o R A h])
    (fun Lp L0 Li h => by
      obtain ⟨h0, hi⟩ := h.sqrtSign_eq hu hne
      rw [h0, hi, mk_skeinTriple o R A h, map_add, map_smul, map_smul]
      simp only [smul_eq_mul]
      ring)
    (fun L L' h => by
      rw [h.sqrtSign_eq hu hne, mk_trivialUnion o R A h, map_neg, map_smul]
      simp only [smul_eq_mul]
      ring)

/-- The twisted augmentation sends the class of a framed link with `k` components to its sign
times `(A + A⁻¹) ^ k`. -/
theorem signAugmentation_mk (u : M → ℂ) (hu : Continuous u) (hne : ∀ x, u x ≠ 0)
    (hA : (A : R) ^ 3 = -1) (L : FramedLink I M) :
    signAugmentation o R A u hu hne hA (mk o R A L) =
      ((L.sqrtSign u : ℤ) : R) * ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ L.numComponentsB := by
  unfold signAugmentation
  rw [lift_mk, augmentation_mk]

end SkeinModule

namespace TorusEven

/-- **The class of the longitude of the torus is not an even skein, when `A ^ 3 = -1`.**  Let
`A ^ 3 = -1` and let no number `2 (A + A⁻¹) ^ k` vanish in the ring of coefficients, as at
`A = -1` over the complex numbers.  The twisted augmentations for the coordinate of the second
factor and for the constant `1` agree on the class of every even diagram of the torus, whose
sign is `1` for both, and differ on the class of the longitude `{1} × Circle`, whose signs are
`-1` and `1`. -/
theorem curveClass_longitude_notMem_evenSubmodule_of_pow_three {R : Type*} [CommRing R] (A : Rˣ)
    (hA : (A : R) ^ 3 = -1)
    (h2 : ∀ k : ℕ, (2 : R) * ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ k ≠ 0) :
    curveClass Surface.torusOrientation R A {p : Circle × Circle | p.1 = 1} ∉
      evenSubmodule Surface.torusOrientation R A := by
  have hne : ∀ p : (Circle × Circle) × ℝ, ((p.1.2 : Circle) : ℂ) ≠ 0 :=
    fun p => Circle.coe_ne_zero p.1.2
  have hc : Continuous fun p : (Circle × Circle) × ℝ => ((p.1.2 : Circle) : ℂ) :=
    continuous_snd_coe.comp continuous_fst
  have hker : ∀ x ∈ evenSubmodule Surface.torusOrientation R A,
      SkeinModule.signAugmentation (thickenedOrientation Surface.torusOrientation) R A
          (fun p : (Circle × Circle) × ℝ => ((p.1.2 : Circle) : ℂ)) hc hne hA x =
        SkeinModule.signAugmentation (thickenedOrientation Surface.torusOrientation) R A
          (fun _ : (Circle × Circle) × ℝ => (1 : ℂ)) continuous_const
          (fun _ => one_ne_zero) hA x := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨α, hα, rfl⟩
      rw [curveClass_of_boundaryless]
      rw [SkeinModule.signAugmentation_mk, SkeinModule.signAugmentation_mk,
        FramedLink.sqrtSign_one]
      congr 2
      by_cases h : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × Circle) × ℝ),
          IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b ∧ α ×ˢ Icc (-1 : ℝ) 1 = bandSet b
      · exact sqrtSign_eq_one_of_isEvenDiagram hα _ (FramedLink.coe_ofSet h)
      · have e : FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (α ×ˢ Icc (-1 : ℝ) 1) =
            ∅ := by
          unfold FramedLink.ofSet
          rw [dif_neg h]
        rw [e, FramedLink.sqrtSign_empty]
    · rw [map_zero, map_zero]
    · intro x y _ _ hx hy
      rw [map_add, map_add, hx, hy]
    · intro r x _ hx
      rw [map_smul, map_smul, hx]
  intro hmem
  have h := hker _ hmem
  have hcurve : torusCurve 0 1 = {p : Circle × Circle | p.1 = 1} := by
    rw [setOf_fst_eq_one]
    unfold torusCurve
    simp
  have hcoe := coe_ofSet_torusCurve_prod_Icc (p := 0) (q := 1) isCoprime_one_right
    (by norm_num : (-1 : ℝ) < 1)
  rw [hcurve, setOf_fst_eq_one] at hcoe
  rw [curveClass_of_boundaryless] at h
  rw [setOf_fst_eq_one, SkeinModule.signAugmentation_mk, SkeinModule.signAugmentation_mk,
    FramedLink.sqrtSign_one, sqrtSign_eq_neg_one_of_coe_eq_range_one _ hcoe] at h
  refine h2 (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
    ((range fun z : Circle => ((1 : Circle), z)) ×ˢ Icc (-1 : ℝ) 1)).numComponentsB ?_
  push_cast at h
  linear_combination -h

end TorusEven

end Skein

namespace Surface.PuncturedPlane

/-- **The class of the unit circle of the punctured plane is not a scalar, when `A ^ 3 = -1`.**
Let `A ^ 3 = -1` and let no number `2 (A + A⁻¹) ^ k` vanish in the ring of coefficients, as at
`A = -1` over the complex numbers.  The twisted augmentations for the coordinate `z` and for the
constant `1` agree on the unit of the skein algebra and differ on the class of the unit circle,
along which `z` has no continuous square root. -/
theorem curveClass_unitCircle_notMem_span_one_of_pow_three {R : Type*} [CommRing R] (A : Rˣ)
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) opens) (hA : (A : R) ^ 3 = -1)
    (h2 : ∀ k : ℕ, (2 : R) * ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ k ≠ 0) :
    Skein.curveClass o R A {z : opens | ‖(z : ℂ)‖ = 1} ∉
      Submodule.span R {(1 : Skein.SkeinAlgebra o R A)} := by
  rw [← range_unitCircle, Submodule.mem_span_singleton]
  rintro ⟨r, hr⟩
  have hint : ∀ x ∈ range unitCircle, 𝓘(ℝ, ℂ).IsInteriorPoint x := fun x _ => isInteriorPoint x
  rw [Skein.curveClass_of_forall_isInteriorPoint o R A hint, Skein.SkeinAlgebra.one_def] at hr
  have hcoe := Skein.coe_ofSet_range_prod_Icc unitCircle unitCircle_injective
    contMDiff_unitCircle mfderiv_unitCircle_ne_zero (fun _ => isInteriorPoint _)
    (by norm_num : (-1 : ℝ) < 1)
  have hconn : IsConnected (range unitCircle ×ˢ Icc (-1 : ℝ) 1) :=
    (isConnected_range unitCircle.continuous).prod (isConnected_Icc (by norm_num))
  have hcl : IsClosed (range unitCircle ×ˢ Icc (-1 : ℝ) 1) :=
    ((isCompact_range unitCircle.continuous).prod isCompact_Icc).isClosed
  have hsign : ∀ u₀ : opens → ℂ,
      (Skein.FramedLink.ofSet (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
        (range unitCircle ×ˢ Icc (-1 : ℝ) 1)).sqrtSign (fun p => u₀ p.1) =
          Skein.pieceSign u₀ (range unitCircle) := by
    intro u₀
    rw [Skein.FramedLink.sqrtSign_eq_prod _
      (C := fun _ : Unit => range unitCircle ×ˢ Icc (-1 : ℝ) 1)
      (fun _ => hconn) (fun _ => hcl) (fun i j h => absurd (Subsingleton.elim i j) h)
      (by rw [hcoe, iUnion_const])]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_unit, pow_one]
    exact Skein.pieceSign_eq_of_iff (hasSqrtOn_prod_Icc_iff (by norm_num : (-1 : ℝ) ≤ 1))
  have h1 := congrArg (Skein.SkeinModule.signAugmentation (Skein.thickenedOrientation o) R A
    (fun p : opens × ℝ => (fun _ : opens => (1 : ℂ)) p.1) continuous_const
    (fun _ => one_ne_zero) hA) hr
  have h3 := congrArg (Skein.SkeinModule.signAugmentation (Skein.thickenedOrientation o) R A
    (fun p : opens × ℝ => (fun z : opens => (z : ℂ)) p.1)
    (continuous_subtype_val.comp continuous_fst) (fun p => coe_ne_zero p.1) hA) hr
  rw [map_smul, Skein.SkeinModule.signAugmentation_mk, Skein.SkeinModule.signAugmentation_mk,
    hsign fun _ => 1, Skein.FramedLink.sqrtSign_empty, Skein.FramedLink.numComponents_empty,
    Skein.pieceSign_of_hasSqrtOn ⟨fun _ => 1, continuousOn_const, fun _ _ => by simp⟩] at h1
  rw [map_smul, Skein.SkeinModule.signAugmentation_mk, Skein.SkeinModule.signAugmentation_mk,
    hsign fun z => (z : ℂ), Skein.FramedLink.sqrtSign_empty,
    Skein.FramedLink.numComponents_empty,
    Skein.pieceSign_of_not_hasSqrtOn not_hasSqrtOn_range_unitCircle] at h3
  refine h2 (Skein.FramedLink.ofSet (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
    (range unitCircle ×ˢ Icc (-1 : ℝ) 1)).numComponentsB ?_
  simp only [smul_eq_mul, Int.cast_one, Int.cast_neg, pow_zero, mul_one, one_mul] at h1 h3
  linear_combination h3 - h1

end Surface.PuncturedPlane
