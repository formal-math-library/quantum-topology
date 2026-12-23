import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The covering of the torus and of the thickened torus by Euclidean space

Maps out of the circle `Circle`, the torus `Circle × Circle` and the thickened torus
`(Circle × Circle) × ℝ` are most easily written in the coordinates of the universal covering
`x ↦ Circle.exp x`.  This file provides the analytic facts that make this possible.

## Main definitions and results

* `SmoothCover.HasSmoothSections`: a map admits, through every point of its codomain, a section
  which is smooth at that point.
* `SmoothCover.HasSmoothSections.contMDiff_of_comp`: descent of smoothness: `f` is smooth as soon
  as `f ∘ π` is; `SmoothCover.HasSmoothSections.contMDiff_of_lift`: a map covered by a smooth map
  is smooth.
* `SmoothCover.hasSmoothSections_circleExp`: `Circle.exp` has smooth sections, and so have
  products of such maps (`HasSmoothSections.prodMap`).
* `SmoothCover.torus`, `SmoothCover.thickTorus`: the coverings `ℝ × ℝ → Circle × Circle` and
  `(ℝ × ℝ) × ℝ → (Circle × Circle) × ℝ`, with their smoothness, sections, fibres and
  differentials.
-/

open scoped Manifold ContDiff

namespace SmoothCover

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace 𝕜 EX] {HX : Type*} [TopologicalSpace HX]
  {IX : ModelWithCorners 𝕜 EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {EY : Type*} [NormedAddCommGroup EY] [NormedSpace 𝕜 EY] {HY : Type*} [TopologicalSpace HY]
  {IY : ModelWithCorners 𝕜 EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {EX' : Type*} [NormedAddCommGroup EX'] [NormedSpace 𝕜 EX'] {HX' : Type*} [TopologicalSpace HX']
  {IX' : ModelWithCorners 𝕜 EX' HX'} {X' : Type*} [TopologicalSpace X'] [ChartedSpace HX' X']
  {EY' : Type*} [NormedAddCommGroup EY'] [NormedSpace 𝕜 EY'] {HY' : Type*} [TopologicalSpace HY']
  {IY' : ModelWithCorners 𝕜 EY' HY'} {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace HY' Y']
  {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace 𝕜 EZ] {HZ : Type*} [TopologicalSpace HZ]
  {IZ : ModelWithCorners 𝕜 EZ HZ} {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z]
  {n : ℕ∞ω}

variable (IX IY n) in
/-- The map `π : X → Y` has smooth sections: for every point `y₀` of `Y` there is a section
`σ : Y → X` of `π` (on all of `Y`, with no regularity away from `y₀`) that is `C^n` at `y₀`. -/
def HasSmoothSections (π : X → Y) : Prop :=
  ∀ y₀ : Y, ∃ σ : Y → X, (∀ y, π (σ y) = y) ∧ ContMDiffAt IY IX n σ y₀

/-- A map with smooth sections is surjective. -/
theorem HasSmoothSections.surjective {π : X → Y} (hπ : HasSmoothSections IX IY n π) :
    Function.Surjective π := fun y => by
  obtain ⟨σ, hσ, -⟩ := hπ y
  exact ⟨σ y, hσ y⟩

/-- Descent of smoothness along a map with smooth sections: if `f ∘ π` is `C^n`, so is `f`. -/
theorem HasSmoothSections.contMDiff_of_comp {π : X → Y} (hπ : HasSmoothSections IX IY n π)
    {f : Y → Z} (hf : ContMDiff IX IZ n (f ∘ π)) : ContMDiff IY IZ n f := by
  intro y₀
  obtain ⟨σ, hσ, hσ'⟩ := hπ y₀
  have h : f = (f ∘ π) ∘ σ := by
    funext y
    simp [hσ y]
  rw [h]
  exact (hf (σ y₀)).comp y₀ hσ'

/-- A map `F : Y → Y'` that is covered by a smooth map `G : X → X'` (along `π` and a smooth
`π'`) is smooth, provided `π` has smooth sections. -/
theorem HasSmoothSections.contMDiff_of_lift {π : X → Y} (hπ : HasSmoothSections IX IY n π)
    {π' : X' → Y'} (hπ' : ContMDiff IX' IY' n π') {F : Y → Y'} {G : X → X'}
    (hG : ContMDiff IX IX' n G) (h : ∀ x, F (π x) = π' (G x)) : ContMDiff IY IY' n F := by
  apply hπ.contMDiff_of_comp
  have : F ∘ π = π' ∘ G := funext h
  rw [this]
  exact hπ'.comp hG

/-- The identity has smooth sections. -/
theorem hasSmoothSections_id : HasSmoothSections IX IX n (id : X → X) :=
  fun _ => ⟨id, fun _ => rfl, contMDiffAt_id⟩

/-- A product of two maps with smooth sections has smooth sections. -/
theorem HasSmoothSections.prodMap {π : X → Y} {π' : X' → Y'}
    (hπ : HasSmoothSections IX IY n π) (hπ' : HasSmoothSections IX' IY' n π') :
    HasSmoothSections (IX.prod IX') (IY.prod IY') n (Prod.map π π') := by
  rintro ⟨y₀, y₀'⟩
  obtain ⟨σ, hσ, hσs⟩ := hπ y₀
  obtain ⟨σ', hσ', hσs'⟩ := hπ' y₀'
  exact ⟨Prod.map σ σ', fun y => Prod.ext (hσ y.1) (hσ' y.2), hσs.prodMap hσs'⟩

/-- The differential of a product of two maps with bijective differentials is bijective. -/
theorem bijective_mfderiv_prodMap {f : X → Y} {g : X' → Y'} {p : X × X'}
    (hf : MDifferentiableAt IX IY f p.1) (hg : MDifferentiableAt IX' IY' g p.2)
    (h1 : Function.Bijective (mfderiv IX IY f p.1))
    (h2 : Function.Bijective (mfderiv IX' IY' g p.2)) :
    Function.Bijective (mfderiv (IX.prod IX') (IY.prod IY') (Prod.map f g) p) := by
  rw [mfderiv_prodMap hf hg]
  exact Function.Bijective.prodMap h1 h2

end General

section Circle

variable {n : ℕ∞ω}

/-- `Circle.exp` has smooth sections: branches of the argument. -/
theorem hasSmoothSections_circleExp : HasSmoothSections 𝓘(ℝ, ℝ) (𝓡 1) n Circle.exp :=
  fun z₀ => ⟨Manifold.circleSection z₀, Manifold.circleExp_circleSection z₀,
    Manifold.contMDiffAt_circleSection z₀⟩

/-- `Circle.exp` is differentiable. -/
theorem mdifferentiableAt_circleExp (t : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
  (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero

/-- The differential of `Circle.exp` is bijective at every point: `Circle.exp` is a local
diffeomorphism. -/
theorem mfderiv_circleExp_bijective (t : ℝ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t
  have hL : L ≠ 0 := Manifold.mfderiv_circleExp_ne_zero t
  have hinj : Function.Injective L :=
    Manifold.injective_of_ne_zero_of_finrank_eq_one (by simp) hL
  have hdim : Module.finrank ℝ ℝ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by simp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := L.toLinearMap)).mp hinj⟩

/-- The covering `ℝ × ℝ → Circle × Circle`, `(x, y) ↦ (exp (i x), exp (i y))`, of the torus. -/
noncomputable def torus : ℝ × ℝ → Circle × Circle := Prod.map Circle.exp Circle.exp

/-- The covering `(ℝ × ℝ) × ℝ → (Circle × Circle) × ℝ` of the thickened torus:
`((x, y), h) ↦ ((exp (i x), exp (i y)), h)`. -/
noncomputable def thickTorus : (ℝ × ℝ) × ℝ → (Circle × Circle) × ℝ := Prod.map torus id

theorem torus_apply (p : ℝ × ℝ) : torus p = (Circle.exp p.1, Circle.exp p.2) := rfl

theorem thickTorus_apply (p : (ℝ × ℝ) × ℝ) :
    thickTorus p = ((Circle.exp p.1.1, Circle.exp p.1.2), p.2) := rfl

/-- The covering of the torus is smooth. -/
theorem contMDiff_torus :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) n torus :=
  contMDiff_circleExp.prodMap contMDiff_circleExp

/-- The covering of the thickened torus is smooth. -/
theorem contMDiff_thickTorus :
    ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) n
      thickTorus :=
  contMDiff_torus.prodMap contMDiff_id

/-- The covering of the torus has smooth sections. -/
theorem hasSmoothSections_torus :
    HasSmoothSections (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) n torus :=
  hasSmoothSections_circleExp.prodMap hasSmoothSections_circleExp

/-- Two points of the plane have the same image on the torus exactly when they differ by a
vector of the lattice `2πℤ × 2πℤ`. -/
theorem torus_eq_iff {p q : ℝ × ℝ} :
    torus p = torus q ↔ ∃ m k : ℤ, p.1 = q.1 + m * (2 * Real.pi) ∧ p.2 = q.2 + k * (2 * Real.pi) := by
  rw [torus_apply, torus_apply, Prod.mk.injEq, Circle.exp_eq_exp, Circle.exp_eq_exp]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨k, hk⟩⟩
    exact ⟨m, k, hm, hk⟩
  · rintro ⟨m, k, hm, hk⟩
    exact ⟨⟨m, hm⟩, ⟨k, hk⟩⟩

/-- The covering of the torus is differentiable. -/
theorem mdifferentiableAt_torus (p : ℝ × ℝ) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) torus p :=
  (contMDiff_torus (n := 1)).mdifferentiableAt one_ne_zero

/-- The differential of the covering of the torus is bijective at every point. -/
theorem mfderiv_torus_bijective (p : ℝ × ℝ) :
    Function.Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) torus p) :=
  bijective_mfderiv_prodMap (mdifferentiableAt_circleExp p.1) (mdifferentiableAt_circleExp p.2)
    (mfderiv_circleExp_bijective p.1) (mfderiv_circleExp_bijective p.2)

/-- The differential of the covering of the thickened torus is bijective at every point. -/
theorem mfderiv_thickTorus_bijective (p : (ℝ × ℝ) × ℝ) :
    Function.Bijective (mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) thickTorus p) := by
  refine bijective_mfderiv_prodMap (mdifferentiableAt_torus p.1) mdifferentiableAt_id
    (mfderiv_torus_bijective p.1) ?_
  rw [mfderiv_id]
  exact Function.bijective_id

end Circle

end SmoothCover
