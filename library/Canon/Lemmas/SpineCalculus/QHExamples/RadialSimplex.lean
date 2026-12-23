/-
Simplices of the 3-sphere by radial projection from bases of `ℝ⁴`.
-/
import Canon.Lemmas.SpineCalculus.DoubledSphereOrientation

/-!
# Simplices by radial projection

The four vectors `(-1, -1, -1, ±1)`, `(1, 0, 0, ±1)`, `(0, 1, 0, ±1)`, `(0, 0, 1, ±1)` of `ℝ⁴`,
projected to the sphere, give at the pole `(0, 0, 0, ±1)` the class of the tetrahedron of the
doubled tetrahedron at that pole: joining the two before projecting never passes the pole away
from the barycentre. With the sign `-1` the four vectors are a positive basis, with `1` a negative
one.

## Main results

* `SpineCalculus.DoubledSphere.ofSimplex_radial`: the two simplices have one class.
* `SpineCalculus.DoubledSphere.det_cone_true`, `det_cone_false`: the signs of the bases.
-/

noncomputable section

open AlgebraicTopology Set

namespace SpineCalculus.DoubledSphere

/-- The four vectors around the ray of a pole. -/
def cone (s : Bool) : Fin 4 → EuclideanSpace ℝ (Fin 4) :=
  ![!₂[-1, -1, -1, sign s], !₂[1, 0, 0, sign s], !₂[0, 1, 0, sign s], !₂[0, 0, 1, sign s]]

/-- The determinant of the four vectors. -/
theorem det_cone (s : Bool) : (Matrix.of fun i j => cone s i j).det = -4 * sign s := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, cone, Fin.succAbove]
  ring

/-- The four vectors of sign `-1` are a positive basis. -/
theorem det_cone_true : 0 < (Matrix.of fun i j => cone true i j).det := by
  rw [det_cone, sign, if_pos rfl]; norm_num

/-- The four vectors of sign `1` are a negative basis. -/
theorem det_cone_false : (Matrix.of fun i j => cone false i j).det < 0 := by
  rw [det_cone, sign, if_neg (by decide)]; norm_num

/-- Between the tetrahedron and the four vectors, before projecting. -/
def joined (s : Bool) (p : stdSimplex ℝ (Fin 4) × unitInterval) : EuclideanSpace ℝ (Fin 4) :=
  (1 - (p.2 : ℝ)) • vec s p.1.1 + (p.2 : ℝ) • ∑ i, p.1.1 i • cone s i

/-- The coordinates between the tetrahedron and the four vectors. -/
theorem joined_apply (s : Bool) (x : stdSimplex ℝ (Fin 4)) (t : unitInterval) :
    joined s (x, t) = !₂[x.1 1 - x.1 0, x.1 2 - x.1 0, x.1 3 - x.1 0,
      sign s * ((1 - (t : ℝ)) * least x.1 + t)] := by
  have hs := x.2.2
  rw [Fin.sum_univ_four] at hs
  ext i
  fin_cases i <;> simp [joined, vec, cone, Fin.sum_univ_four]
  all_goals first
    | linear_combination ((t : ℝ) * sign s) * hs
    | ring

/-- The first three coordinates vanish only at the barycentre. -/
theorem eq_barycenter_of_joined {s : Bool} {x : stdSimplex ℝ (Fin 4)} {t : unitInterval}
    (h : ∀ i : Fin 3, joined s (x, t) i.castSucc = 0) : x = stdSimplex.barycenter := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rw [joined_apply] at h0 h1 h2
  simp at h0 h1 h2
  have hs := x.2.2
  rw [Fin.sum_univ_four] at hs
  refine Subtype.ext (funext fun i => ?_)
  rw [barycenter_val]
  fin_cases i <;> simp <;> linarith

/-- The joining never passes through zero. -/
theorem joined_ne_zero (s : Bool) (x : stdSimplex ℝ (Fin 4)) (t : unitInterval) :
    joined s (x, t) ≠ 0 := by
  intro h
  obtain rfl := eq_barycenter_of_joined (s := s) (x := x) (t := t) fun i => by rw [h]; rfl
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  rw [joined_apply] at h3
  have := t.2.1
  cases s <;> simp [sign, least] at h3 <;> linarith

/-- The joining is continuous. -/
theorem continuous_joined (s : Bool) : Continuous (joined s) := by
  have ht : Continuous fun p : stdSimplex ℝ (Fin 4) × unitInterval => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hx : ∀ j : Fin 4, Continuous fun p : stdSimplex ℝ (Fin 4) × unitInterval => p.1.1 j :=
    fun j => (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
  have hl : Continuous fun p : stdSimplex ℝ (Fin 4) × unitInterval => least p.1.1 :=
    continuous_least.comp (continuous_subtype_val.comp continuous_fst)
  rw [show joined s = fun p => !₂[p.1.1 1 - p.1.1 0, p.1.1 2 - p.1.1 0, p.1.1 3 - p.1.1 0,
    sign s * ((1 - (p.2 : ℝ)) * least p.1.1 + p.2)] from funext fun p => joined_apply s p.1 p.2]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  exacts [(hx 1).sub (hx 0), (hx 2).sub (hx 0), (hx 3).sub (hx 0),
    (((continuous_const.sub ht).mul hl).add ht).const_mul _]

/-- The projection to the sphere of `joined`. -/
def radialHomotopy (s : Bool) : C(stdSimplex ℝ (Fin 4) × unitInterval, S3) where
  toFun p := ⟨‖joined s p‖⁻¹ • joined s p, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (joined_ne_zero s p.1 p.2))]⟩
  continuous_toFun := Continuous.subtype_mk (((continuous_joined s).norm.inv₀ fun p =>
    norm_ne_zero_iff.2 (joined_ne_zero s p.1 p.2)).smul (continuous_joined s)) _

/-- The four vectors projected to the sphere, as a singular simplex. -/
def radial (s : Bool) : C(stdSimplex ℝ (Fin 4), S3) :=
  (radialHomotopy s).comp ⟨fun x => (x, 1), by fun_prop⟩

/-- The radial simplex is the normalised combination of the four vectors. -/
theorem coe_radial (s : Bool) (x : stdSimplex ℝ (Fin 4)) :
    (radial s x : EuclideanSpace ℝ (Fin 4)) =
      ‖∑ i, x.1 i • cone s i‖⁻¹ • ∑ i, x.1 i • cone s i := by
  show ‖joined s (x, 1)‖⁻¹ • joined s (x, 1) = _
  simp [joined]

/-- The two simplices have one class at the pole. -/
theorem ofSimplex_radial (s : Bool) :
    relativeHomology.ofSimplex ℤ univ ({toSphere s stdSimplex.barycenter}ᶜ : Set S3)
        (subset_univ _) 3 (radial s) =
      relativeHomology.ofSimplex ℤ univ ({toSphere s stdSimplex.barycenter}ᶜ : Set S3)
        (subset_univ _) 3 (cell s) := by
  have hmaps : ∀ (f : C(stdSimplex ℝ (Fin 4), S3))
      (hf : MapsTo f ({stdSimplex.barycenter}ᶜ : Set (stdSimplex ℝ (Fin 4)))
        ({toSphere s stdSimplex.barycenter}ᶜ : Set S3)),
      (relativeHomology.map ℤ f (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hf 3).hom
        (relativeHomology.ofSimplex ℤ univ
          ({stdSimplex.barycenter}ᶜ : Set (stdSimplex ℝ (Fin 4))) (subset_univ _) 3
          (ContinuousMap.id _)) =
        relativeHomology.ofSimplex ℤ univ ({toSphere s stdSimplex.barycenter}ᶜ : Set S3)
          (subset_univ _) 3 f := fun f hf =>
    relativeHomology.map_ofSimplex ℤ (subset_univ _) 3 f (subset_univ _) (mapsTo_univ _ _) hf
      (ContinuousMap.id _) (fun _ => mem_univ _)
      (isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ 2 _ (fun _ => mem_univ _)
        fun i x => ne_barycenter ⟨i, stdFace_apply_self i x⟩)
  have h0 : ∀ x, radialHomotopy s (x, 0) = cell s x := fun x => Subtype.ext (by
    simp [radialHomotopy, cell, toSphere, joined])
  have h1 : ∀ x, radialHomotopy s (x, 1) = radial s x := fun _ => rfl
  have hH : ∀ x ∈ ({stdSimplex.barycenter}ᶜ : Set (stdSimplex ℝ (Fin 4))), ∀ t,
      radialHomotopy s (x, t) ∈ ({toSphere s stdSimplex.barycenter}ᶜ : Set S3) := by
    intro x hx t h
    refine hx (eq_barycenter_of_joined (s := s) (t := t) fun i => ?_)
    have e := congrArg (fun p : S3 => (p : EuclideanSpace ℝ (Fin 4)) i.castSucc) h
    have hn := norm_ne_zero_iff.2 (joined_ne_zero s x t)
    fin_cases i <;> simpa [radialHomotopy, toSphere, vec, barycenter_val, hn] using e
  have hf : MapsTo (cell s) ({stdSimplex.barycenter}ᶜ : Set (stdSimplex ℝ (Fin 4)))
      ({toSphere s stdSimplex.barycenter}ᶜ : Set S3) := fun x hx => h0 x ▸ hH x hx 0
  have hg : MapsTo (radial s) ({stdSimplex.barycenter}ᶜ : Set (stdSimplex ℝ (Fin 4)))
      ({toSphere s stdSimplex.barycenter}ᶜ : Set S3) := fun x hx => h1 x ▸ hH x hx 1
  rw [← hmaps _ hg, ← hmaps _ hf,
    relativeHomology.map_eq_of_homotopy ℤ hf hg (radialHomotopy s) h0 h1 hH 3]

end SpineCalculus.DoubledSphere
