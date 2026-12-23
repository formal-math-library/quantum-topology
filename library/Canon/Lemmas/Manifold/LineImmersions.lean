/-
Immersions of disjoint unions of lines and curves in surfaces, and straight lines in the plane.
-/
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Straight lines in the plane as immersions

* `Manifold.mfderiv_sumElimLine_inl`, `Manifold.mfderiv_sumElimLine_inr`: the differential of a
  map of a disjoint union of two one-dimensional manifolds into a surface.
* `Manifold.planeLine v`: the straight line through the origin of the plane in the direction
  `v`, parametrised linearly.
* `Manifold.planeCross`, `Manifold.doubleLine`, `Manifold.threeLines`: two lines which cross, one
  line taken twice, and three lines through one point.
* `Manifold.planeCube v`: the same line parametrised by the cube, whose derivative vanishes at
  the origin.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section Sum

variable {A B : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) A]
  [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {f : A → S} {g : B → S}

/-- The differential of `f ⊔ g` at a point of the first manifold is that of `f`. -/
theorem mfderiv_sumElimLine_inl (hf : ContMDiff (𝓡 1) (𝓡 2) ∞ f) (hg : ContMDiff (𝓡 1) (𝓡 2) ∞ g)
    (x : A) :
    (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) (𝓡 2) (Sum.elim f g) (Sum.inl x)) =
      (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) (𝓡 2) f x) := by
  have h := mfderiv_comp x ((hf.sumElim hg).mdifferentiableAt (by simp) (x := Sum.inl x))
    ((ContMDiff.inl (M' := B) (I := 𝓡 1) (n := ∞)).mdifferentiableAt (by simp) (x := x))
  rw [Sum.elim_comp_inl, mfderiv_sumInl (p := (Sum.inl x : A ⊕ B))] at h
  exact h.symm

/-- The differential of `f ⊔ g` at a point of the second manifold is that of `g`. -/
theorem mfderiv_sumElimLine_inr (hf : ContMDiff (𝓡 1) (𝓡 2) ∞ f) (hg : ContMDiff (𝓡 1) (𝓡 2) ∞ g)
    (y : B) :
    (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) (𝓡 2) (Sum.elim f g) (Sum.inr y)) =
      (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) (𝓡 2) g y) := by
  have h := mfderiv_comp y ((hf.sumElim hg).mdifferentiableAt (by simp) (x := Sum.inr y))
    ((ContMDiff.inr (M := A) (I := 𝓡 1) (n := ∞)).mdifferentiableAt (by simp) (x := y))
  rw [Sum.elim_comp_inr, mfderiv_sumInr] at h
  exact h.symm

end Sum

/-- The straight line through the origin in the direction `v`. -/
def planeLine (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight v

/-- The point of the line at a parameter. -/
theorem planeLine_apply (v : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 1)) :
    planeLine v x = x 0 • v :=
  rfl

/-- A straight line is smooth. -/
theorem contMDiff_planeLine (v : EuclideanSpace ℝ (Fin 2)) :
    ContMDiff (𝓡 1) (𝓡 2) ∞ (planeLine v) :=
  (planeLine v).contDiff.contMDiff

/-- The differential of a straight line is the line itself. -/
theorem mfderiv_planeLine (v : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 1)) :
    (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
      mfderiv (𝓡 1) (𝓡 2) (planeLine v) x) = planeLine v := by
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]

/-- A straight line is injective when its direction is not zero. -/
theorem injective_planeLine {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    Function.Injective (planeLine v) := fun x y h => by
  ext i
  obtain rfl := Subsingleton.elim i 0
  exact smul_left_injective ℝ hv h

/-- The range of a straight line is spanned by its direction. -/
theorem range_planeLine (v : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.range (planeLine v).toLinearMap = Submodule.span ℝ {v} := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨EuclideanSpace.single 0 1, by simp [planeLine]⟩

/-- Two lines whose directions have a determinant other than zero span the plane. -/
theorem range_planeLine_sup_eq_top {v w : EuclideanSpace ℝ (Fin 2)}
    (h : v 0 * w 1 - v 1 * w 0 ≠ 0) :
    LinearMap.range (planeLine v).toLinearMap ⊔ LinearMap.range (planeLine w).toLinearMap = ⊤ := by
  rw [eq_top_iff, range_planeLine, range_planeLine]
  intro p _
  rw [Submodule.mem_sup]
  refine ⟨_, Submodule.smul_mem _ ((p 0 * w 1 - p 1 * w 0) / (v 0 * w 1 - v 1 * w 0))
    (Submodule.mem_span_singleton_self v), _,
    Submodule.smul_mem _ ((v 0 * p 1 - v 1 * p 0) / (v 0 * w 1 - v 1 * w 0))
    (Submodule.mem_span_singleton_self w), ?_⟩
  ext i
  fin_cases i
  all_goals
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
    ring

/-- The line in the direction `v`, parametrised by the cube. -/
def planeCube (v : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  (x 0) ^ 3 • v

/-- The line parametrised by the cube is smooth. -/
theorem contMDiff_planeCube (v : EuclideanSpace ℝ (Fin 2)) :
    ContMDiff (𝓡 1) (𝓡 2) ∞ (planeCube v) :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow 3).smul contDiff_const).contMDiff

/-- The line parametrised by the cube is injective when its direction is not zero. -/
theorem injective_planeCube {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    Function.Injective (planeCube v) := fun x y h => by
  ext i
  obtain rfl := Subsingleton.elim i 0
  exact (Odd.strictMono_pow (R := ℝ) ⟨1, rfl⟩).injective (smul_left_injective ℝ hv h)

/-- The differential of the line parametrised by the cube vanishes at the origin. -/
theorem mfderiv_planeCube_zero (v : EuclideanSpace ℝ (Fin 2)) :
    (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
      mfderiv (𝓡 1) (𝓡 2) (planeCube v) 0) = 0 := by
  rw [mfderiv_eq_fderiv]
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    (x := (0 : EuclideanSpace ℝ (Fin 1)))).pow 3 |>.smul_const v
  exact (h.congr_fderiv (by ext; simp)).fderiv

/-! ### Two and three lines -/

/-- The two axes of the plane. -/
def planeCross : EuclideanSpace ℝ (Fin 1) ⊕ EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
  Sum.elim (planeLine (EuclideanSpace.single 0 1)) (planeLine (EuclideanSpace.single 1 1))

/-- The first axis of the plane, taken twice. -/
def doubleLine : EuclideanSpace ℝ (Fin 1) ⊕ EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
  Sum.elim (planeLine (EuclideanSpace.single 0 1)) (planeLine (EuclideanSpace.single 0 1))

/-- The two axes and the diagonal of the plane. -/
def threeLines :
    EuclideanSpace ℝ (Fin 1) ⊕ (EuclideanSpace ℝ (Fin 1) ⊕ EuclideanSpace ℝ (Fin 1)) →
      EuclideanSpace ℝ (Fin 2) :=
  Sum.elim (planeLine (EuclideanSpace.single 0 1)) (Sum.elim
    (planeLine (EuclideanSpace.single 1 1))
    (planeLine (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)))

/-- A disjoint union of two lines is smooth and its differential is injective. -/
theorem immersion_sumElim_planeLine {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (hw : w ≠ 0) :
    ContMDiff (𝓡 1) (𝓡 2) ∞ (Sum.elim (planeLine v) (planeLine w)) ∧
      ∀ x, Function.Injective (mfderiv (𝓡 1) (𝓡 2) (Sum.elim (planeLine v) (planeLine w)) x) := by
  refine ⟨(contMDiff_planeLine v).sumElim (contMDiff_planeLine w), ?_⟩
  rintro (x | x) a b h
  · have e := (mfderiv_sumElimLine_inl (contMDiff_planeLine v) (contMDiff_planeLine w) x).trans
      (mfderiv_planeLine v x)
    exact injective_planeLine hv
      ((DFunLike.congr_fun e a).symm.trans (h.trans (DFunLike.congr_fun e b)))
  · have e := (mfderiv_sumElimLine_inr (contMDiff_planeLine v) (contMDiff_planeLine w) x).trans
      (mfderiv_planeLine w x)
    exact injective_planeLine hw
      ((DFunLike.congr_fun e a).symm.trans (h.trans (DFunLike.congr_fun e b)))

/-- A unit coordinate vector is not zero. -/
theorem single_one_ne_zero (i : Fin 2) : (EuclideanSpace.single i (1 : ℝ)) ≠ 0 := fun h => by
  simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u i) h

/-- The diagonal direction is not zero. -/
theorem single_add_single_ne_zero :
    (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
  fun h => by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h

/-- No point of the plane is on a line of a disjoint union of two more than once on each. -/
theorem encard_preimage_sumElim_planeLine_le {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (hw : w ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    (Sum.elim (planeLine v) (planeLine w) ⁻¹' {p}).encard ≤ 2 := by
  have h : Sum.elim (planeLine v) (planeLine w) ⁻¹' {p} =
      Sum.inl '' (planeLine v ⁻¹' {p}) ∪ Sum.inr '' (planeLine w ⁻¹' {p}) := by
    ext (a | b) <;> simp
  rw [h]
  refine (Set.encard_union_le _ _).trans ((add_le_add (Set.encard_le_one_iff.2 ?_)
    (Set.encard_le_one_iff.2 ?_)).trans (one_add_one_eq_two (R := ℕ∞)).le)
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact congrArg Sum.inl (injective_planeLine hv (ha.trans hb.symm))
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact congrArg Sum.inr (injective_planeLine hw (ha.trans hb.symm))

end Manifold
