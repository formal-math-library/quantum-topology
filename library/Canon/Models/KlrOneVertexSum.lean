import Canon.Models.KlrOneVertexValues
import Canon.RepresentationTheory.Categorification.KLR.GradedDirectSum

noncomputable section

namespace KlrOneVertexSum

open CategoryTheory SimpleGraph SimpleGraph.GradedKlrModule KlrOneVertexZero KlrOneVertexValues

/-- `E ⊕ E`, graded componentwise.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35 (direct sums in `R(ν)-pmod`).
-/
abbrev EE : G₁.GradedKlrModule.{0} ℚ 0 := directSum (fun _ : Fin 2 => E)

/-- The inclusion of the first summand, `x ↦ (x, 0)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
-/
def inl : E ⟶ EE :=
  ⟨DirectSum.lof R0 (Fin 2) (fun _ => E.carrier) 0, fun _ _ hx =>
    of_mem_directSumGrading (fun _ : Fin 2 => E) hx⟩

/-- The projection on the second summand, `(x, y) ↦ y`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
-/
def pr2 : EE ⟶ E :=
  ⟨DirectSum.component R0 (Fin 2) (fun _ => E.carrier) 1, fun _ _ hx => hx 1⟩

/-- The `j`-th component of a vector of `E ⊕ E`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
-/
abbrev cpt (j : Fin 2) : EE.carrier →ₗ[R0] E.carrier :=
  DirectSum.component R0 (Fin 2) (fun _ => E.carrier) j

/-- `inl x` has first component `x`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
-/
theorem inl_apply_zero (x : E.carrier) : cpt 0 (inl.hom x) = x :=
  DirectSum.component.lof_self R0 (M := fun _ : Fin 2 => E.carrier) 0 x

/-- `inl x` has second component `0`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
-/
theorem inl_apply_one (x : E.carrier) : cpt 1 (inl.hom x) = 0 :=
  (DirectSum.component.of R0 (1 : Fin 2) (0 : Fin 2) x).trans (dif_neg (by decide))

/-- `pr2` reads the second component.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
-/
theorem pr2_apply (x : EE.carrier) : pr2.hom x = cpt 1 x := rfl

/-- `E ⊕ E` is finitely generated over `R(∅)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
-/
theorem EE_finite : Module.Finite R0 EE.carrier :=
  directSum_finite _ fun _ => (G₁.klrEmptyMod ℚ).property

/-- `inl` is injective.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
-/
theorem inl_injective : Function.Injective inl.hom := fun x y h => by
  rw [← inl_apply_zero x, h, inl_apply_zero]

/-- `pr2` is onto.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
-/
theorem pr2_surjective : Function.Surjective pr2.hom := fun y =>
  ⟨DirectSum.lof R0 (Fin 2) (fun _ => E.carrier) 1 y,
    DirectSum.component.lof_self R0 (M := fun _ : Fin 2 => E.carrier) 1 y⟩

/-- `range inl = ker pr2`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
-/
theorem range_inl_eq_ker_pr2 : LinearMap.range inl.hom = LinearMap.ker pr2.hom := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact inl_apply_one y
  · intro hx
    have h1 : cpt 1 x = 0 := LinearMap.mem_ker.1 hx
    refine ⟨cpt 0 x, DirectSum.ext_component R0 fun j => ?_⟩
    match j with
    | 0 => exact inl_apply_zero (cpt 0 x)
    | 1 => exact (inl_apply_one (cpt 0 x)).trans h1.symm

/-- `(c • id) ≫ (c' • id) = (c' c) • id` on `E`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36 (`P_∅ = k`).
-/
theorem scalarEnd_comp (c c' : ℚ) : scalarEnd c ≫ scalarEnd c' = scalarEnd (c' * c) :=
  Hom.ext (LinearMap.ext fun x => (mul_assoc c' c (show ℚ from x)).symm)

/-- `1 • id = id` on `E`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36.
-/
theorem scalarEnd_one_eq_id : scalarEnd 1 = 𝟙 E :=
  Hom.ext (LinearMap.ext fun x => one_mul (show ℚ from x))

/-- For `c ≠ 0`, `c • id : E → E` is onto.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36.
-/
theorem scalarEnd_surjective {c : ℚ} (hc : c ≠ 0) : Function.Surjective (scalarEnd c).hom :=
  fun y => ⟨(show ℚ from y) / c, mul_div_cancel₀ (show ℚ from y) hc⟩

/-- `c • id` as a map of `R(∅)-mod`, on `P_∅`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36.
-/
abbrev scalarMod (c : ℚ) : G₁.klrEmptyMod ℚ ⟶ G₁.klrEmptyMod ℚ := ObjectProperty.homMk (scalarEnd c)

/-- `E` as a retract of itself through `i = c • id`, `r = c⁻¹ • id` (`c ≠ 0`), in `R(∅)-mod`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36.
-/
def scalarRetract {c : ℚ} (hc : c ≠ 0) : Retract (G₁.klrEmptyMod ℚ) (G₁.klrEmptyMod ℚ) where
  i := ObjectProperty.homMk (scalarEnd c)
  r := ObjectProperty.homMk (scalarEnd c⁻¹)
  retract := ObjectProperty.hom_ext _ <| (scalarEnd_comp c c⁻¹).trans <| by
    rw [inv_mul_cancel₀ hc, scalarEnd_one_eq_id]
    rfl

end KlrOneVertexSum
