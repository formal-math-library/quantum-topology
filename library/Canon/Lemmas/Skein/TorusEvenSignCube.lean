/-
A curve of the torus whose class is not an even skein, at parameters with cube `-1`.
-/
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Skein.TorusEvenSign

/-!
# The class of a curve of the torus which is not an even skein, when `A ^ 3 = -1`

`Canon.Lemmas.Skein.TorusEvenSign` shows that the class of the longitude `{1} × Circle` of the
torus is not an even skein when `A + A⁻¹ = 1`.  That excludes the parameters `1`, `-1` and the
square roots of `-1`, at which Frohman, Kania-Bartoszynska and Lê compare the skein algebra with
its even part.  This file treats the parameters with `A ^ 3 = -1`, among them `A = -1`.

For such a parameter the augmentation sends a framed link with `k` components to
`(A + A⁻¹) ^ k` (`Skein.SkeinModule.augmentation`).  The three links of a skein triple have the
same sign for a complex function without zeros, and a trivial component does not change the sign
(`Canon.Lemmas.Skein.SqrtSign`), so the product of the sign and the augmentation is again a
linear functional on the skein module.  The functionals for the coordinate of the second factor
of the torus and for the constant function agree on every even diagram, and on the longitude
they are `-(A + A⁻¹)` and `A + A⁻¹` times the same power.

## Main results

* `Skein.SkeinModule.sqrtSignAugmentation`, `sqrtSignAugmentation_mk`: the augmentation twisted
  by the sign for a function without zeros, and its values.
* `Skein.TorusEven.curveClass_longitude_notMem_evenSubmodule_of_cube`: the class of the longitude
  is not an even skein of the torus, when `A ^ 3 = -1` in a domain in which `2 ≠ 0` and
  `A + A⁻¹ ≠ 0`; `curveClass_longitude_notMem_evenSubmodule_neg_one`: the case `A = -1` over the
  complex numbers.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)

/-- **The augmentation twisted by a sign.**  If `A ^ 3 = -1` and `u` is a continuous complex
function without zeros on the Hausdorff oriented manifold `M`, the function sending a framed link
with `k` components and sign `s` for `u` to `s * (A + A⁻¹) ^ k` respects isotopy and both skein
relations: the sign is the same for the links of a skein triple and is not changed by a trivial
component, and the powers of `A + A⁻¹` satisfy the relations because the augmentation is well
defined.  So it induces a linear map from the skein module to the ring of coefficients. -/
def sqrtSignAugmentation (u : M → ℂ) (hu : Continuous u) (hne : ∀ x, u x ≠ 0)
    (hA : (A : R) ^ 3 = -1) : SkeinModule o R A →ₗ[R] R :=
  lift o R A
    (fun L => ((L.sqrtSign u : ℤ) : R) * ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ L.numComponentsB)
    (fun L L' h => by rw [h.sqrtSign_eq hu hne, h.numComponents_eq])
    (fun Lp L0 Li h => by
      obtain ⟨h0, hi⟩ := h.sqrtSign_eq hu hne
      have key := congrArg (augmentation o R A hA) (mk_skeinTriple o R A h)
      simp only [map_add, map_smul, augmentation_mk, smul_eq_mul] at key
      rw [h0, hi, smul_eq_mul, smul_eq_mul]
      linear_combination ((Lp.sqrtSign u : ℤ) : R) * key)
    (fun L L' h => by
      have key := congrArg (augmentation o R A hA) (mk_trivialUnion o R A h)
      simp only [map_neg, map_smul, augmentation_mk, smul_eq_mul] at key
      rw [h.sqrtSign_eq hu hne, smul_eq_mul]
      linear_combination ((L.sqrtSign u : ℤ) : R) * key)

/-- The twisted augmentation sends the class of a framed link with `k` components and sign `s`
to `s * (A + A⁻¹) ^ k`. -/
theorem sqrtSignAugmentation_mk (u : M → ℂ) (hu : Continuous u) (hne : ∀ x, u x ≠ 0)
    (hA : (A : R) ^ 3 = -1) (L : FramedLink I M) :
    sqrtSignAugmentation o R A u hu hne hA (mk o R A L) =
      ((L.sqrtSign u : ℤ) : R) * ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ L.numComponentsB :=
  lift_mk o R A _ _ _ _ L

end SkeinModule

namespace TorusEven

/-- **A curve of the torus whose class is not an even skein, when `A ^ 3 = -1`.**  Let the ring
of coefficients be a domain in which `2 ≠ 0`, and let `A ^ 3 = -1` and `A + A⁻¹ ≠ 0`.  The class
of the longitude `{1} × Circle` in the skein algebra of the torus is not an even skein: the
augmentation twisted by the sign for the coordinate of the second factor agrees with the
augmentation on the class of every even diagram, and the two differ on the class of the
longitude. -/
theorem curveClass_longitude_notMem_evenSubmodule_of_cube {R : Type*} [CommRing R] [IsDomain R]
    (A : Rˣ) (hA : (A : R) ^ 3 = -1) (hδ : (A : R) + ((A⁻¹ : Rˣ) : R) ≠ 0) (h2 : (2 : R) ≠ 0) :
    curveClass Surface.torusOrientation R A {p : Circle × Circle | p.1 = 1} ∉
      evenSubmodule Surface.torusOrientation R A := by
  have hu : Continuous fun p : (Circle × Circle) × ℝ => ((p.1.2 : Circle) : ℂ) :=
    continuous_snd_coe.comp continuous_fst
  have hne : ∀ p : (Circle × Circle) × ℝ, ((p.1.2 : Circle) : ℂ) ≠ 0 :=
    fun p => Circle.coe_ne_zero p.1.2
  have hker : ∀ x ∈ evenSubmodule Surface.torusOrientation R A,
      SkeinModule.sqrtSignAugmentation (thickenedOrientation Surface.torusOrientation) R A
          (fun p : (Circle × Circle) × ℝ => ((p.1.2 : Circle) : ℂ)) hu hne hA x =
        SkeinModule.sqrtSignAugmentation (thickenedOrientation Surface.torusOrientation) R A
          (fun _ : (Circle × Circle) × ℝ => (1 : ℂ)) continuous_const (fun _ => one_ne_zero)
          hA x := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨α, hα, rfl⟩
      rw [curveClass_of_boundaryless]
      rw [SkeinModule.sqrtSignAugmentation_mk, SkeinModule.sqrtSignAugmentation_mk,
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
  rw [setOf_fst_eq_one, SkeinModule.sqrtSignAugmentation_mk, SkeinModule.sqrtSignAugmentation_mk,
    FramedLink.sqrtSign_one, sqrtSign_eq_neg_one_of_coe_eq_range_one _ hcoe] at h
  push_cast at h
  have h0 : (2 : R) * ((A : R) + ((A⁻¹ : Rˣ) : R)) ^
      (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        ((range fun z : Circle => ((1 : Circle), z)) ×ˢ Icc (-1 : ℝ) 1)).numComponentsB = 0 := by
    linear_combination -h
  rcases mul_eq_zero.1 h0 with h0 | h0
  · exact h2 h0
  · exact pow_ne_zero _ hδ h0

/-- **At `A = -1` over the complex numbers** the class of the longitude `{1} × Circle` in the
skein algebra of the torus is not an even skein. -/
theorem curveClass_longitude_notMem_evenSubmodule_neg_one :
    curveClass Surface.torusOrientation ℂ (-1) {p : Circle × Circle | p.1 = 1} ∉
      evenSubmodule Surface.torusOrientation ℂ (-1) := by
  refine curveClass_longitude_notMem_evenSubmodule_of_cube (-1 : ℂˣ) ?_ ?_ two_ne_zero
  · simp only [Units.val_neg, Units.val_one]
    norm_num
  · simp only [inv_neg, inv_one, Units.val_neg, Units.val_one]
    norm_num

end TorusEven

end Skein
