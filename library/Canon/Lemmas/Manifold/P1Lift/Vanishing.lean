import Canon.CobordismProgram.TangentialStructure
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ComplexSections
import Canon.Lemmas.ComparisonTheorems.FramingNumber.TwoSections
import Canon.Lemmas.Manifold.P1Lift.PlaneFibration
import Canon.Lemmas.RelativeCohomology.Forget
import Canon.FurtherNotions.PontryaginClass

/-!
# The first Pontryagin class of a family of framed planes

A family of oriented planes of dimension three with complex frames is a real vector bundle with a
trivialisation of its complexification, so its first Pontryagin class is zero.

## Main result

* `Manifold.P1Fibre.firstPontryaginClass_eq_zero`
-/

open AlgebraicTopology Bundle CobordismProgram Module Set TopCat ComparisonTheorems.FramingNumber

noncomputable section

namespace Manifold.P1Fibre

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

variable {Y : Type} [TopologicalSpace Y] (x : C(Y, FramedPlane))

/-- The map to `BO(3)` beneath a family of framed planes. -/
abbrev unoriented : C(Y, infiniteGrassmannian 3) :=
  (orientedGrassmannianCover 3).hom.comp (plane.comp x)

/-- A coordinate of the frame of a family of framed planes. -/
def oneForm (y : Y) (i : Fin 3) : TangentialFibre (unoriented x) y →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (x y).map ⟨TangentialFibre.vec v, TangentialFibre.vec_mem v⟩ i
      map_add' := fun v w => congrFun ((x y).map.map_add ⟨_, TangentialFibre.vec_mem v⟩
        ⟨_, TangentialFibre.vec_mem w⟩) i
      map_smul' := fun c v => congrFun ((x y).map.map_smul c ⟨_, TangentialFibre.vec_mem v⟩) i }

/-- The coordinates of a frame are independent. -/
theorem linearIndependent_oneForm (y : Y) : LinearIndependent ℂ (oneForm x y) := by
  obtain ⟨b, hb⟩ := (x y).plane.2.2
  obtain ⟨r, hr, h⟩ := (x y).det_mem b hb
  refine LinearIndependent.of_comp
    ({ toFun := fun φ j => φ (b j), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      (TangentialFibre (unoriented x) y →L[ℝ] ℂ) →ₗ[ℂ] Fin 3 → ℂ) ?_
  exact Matrix.linearIndependent_rows_of_det_ne_zero
    (A := Matrix.of fun i j => (x y).map (b j) i) (h.trans_ne (Complex.ofReal_ne_zero.2 hr.ne'))

/-- **The first Pontryagin class of a family of framed planes is zero.** -/
theorem firstPontryaginClass_eq_zero [CompactSpace Y] [T2Space Y] {c : singularCohomologyB ℤ Y ℤ 4}
    (hc : IsFirstPontryaginClass (EuclideanSpace ℝ (Fin 3)) (TangentialFibre (unoriented x)) c) :
    c = 0 := by
  obtain ⟨ι, _, u, hu, hs⟩ := exists_spanning_sections (X := Y) (F := EuclideanSpace ℝ (Fin 3))
    (E := TangentialFibre (unoriented x))
  have hφ (i : Fin 3) (a : ι) : Continuous fun y => oneForm x y i (u a y) :=
    (continuous_apply i).comp (continuous_eval x.continuous
      (fun m => (continuous_apply m).comp
        ((TangentialFibre.continuous_vec (unoriented x)).comp (hu a)))
      fun y => TangentialFibre.vec_mem (u a y))
  let s (i : Fin 3) (y : Y) : Complexified (TangentialFibre (unoriented x) y) :=
    sharp (fun a => u a y) (oneForm x y i)
  have hcont (i : Fin 3) := continuous_sharp hu (g := id) continuous_id (hφ i)
  have hli (y : Y) : LinearIndependent ℂ fun i => s i y :=
    linearIndependent_sharp (hs y) (linearIndependent_oneForm x y) fun _ => rfl
  have hli₂ (y : Y) : LinearIndependent ℂ ![s 0 y, s 1 y] := by
    convert (hli y).comp ![0, 1] (by decide) using 1
    exact funext fun i => by fin_cases i <;> rfl
  obtain ⟨e, he, -⟩ := exists_relative_chernClass_of_two
    ((finrank_complexified (EuclideanSpace ℝ (Fin 3))).trans finrank_euclideanSpace_fin) hc
    (ContinuousMap.id Y) (hcont 0) (hcont 1) (fun y => (hli y).ne_zero 0) (A := univ)
    fun y _ => hli₂ y
  have h0 := relativeCohomology.map_restrict_forget ℤ ℤ univ 4 e
  have h1 : relativeCohomology.forget ℤ Y ℤ univ 4 e = 0 := by
    have h2 := congrArg (singularCohomologyB.map ℤ ℤ 4
      (⟨fun y => ⟨y, mem_univ y⟩, by fun_prop⟩ : C(Y, (univ : Set Y)))) h0
    rw [map_zero, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp] at h2
    exact (LinearMap.congr_fun (singularCohomologyB.map_id ℤ ℤ 4) _).symm.trans h2
  rw [h1, singularCohomologyB.map_id] at he
  exact neg_eq_zero.1 he.symm

end Manifold.P1Fibre
