import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The cotangent plane of the complex line

The plane `ℂ × ℂ` with coordinates `(q, p)`, its form `dp ∧ dq`, the form `dq`, the coordinate
changes `(q, p) ↦ (q + t p, p)` and the generating functions of the diagonal `p = q` in them.

## Main definitions

* `FarTopology.SkeinFloer.LineModel.symplecticForm`, `LineModel.coordForm`: the two forms.
* `FarTopology.SkeinFloer.LineModel.shear`: the coordinate change.
* `FarTopology.SkeinFloer.LineModel.diagonalGen`: the generating function.

## Main results

* `FarTopology.SkeinFloer.LineModel.exists_parametrisation_plane`,
  `LineModel.exists_parametrisation_line`: the plane is a symplectic manifold and each line
  `p = m q + b` is a Lagrangian on which `dq` is a volume form.
-/

open Set

noncomputable section

namespace FarTopology.SkeinFloer.LineModel

/-- The form `dp ∧ dq` on the plane with coordinates `(q, p)`. -/
def symplecticForm : LinearMap.BilinForm ℂ (ℂ × ℂ) :=
  LinearMap.mk₂ ℂ (fun a b => a.2 * b.1 - b.2 * a.1)
    (fun a a' b => by simp; ring) (fun c a b => by simp; ring)
    (fun a b b' => by simp; ring) (fun c a b => by simp; ring)

/-- The value of `dp ∧ dq` on two vectors. -/
@[simp] theorem symplecticForm_apply (a b : ℂ × ℂ) :
    symplecticForm a b = a.2 * b.1 - b.2 * a.1 :=
  rfl

/-- The form is alternating. -/
theorem symplecticForm_isAlt : symplecticForm.IsAlt := fun a => by simp

/-- The form `dq`, as an alternating form of degree one. -/
def coordForm : (ℂ × ℂ) [⋀^Fin 1]→ₗ[ℂ] ℂ :=
  AlternatingMap.ofSubsingleton ℂ (ℂ × ℂ) ℂ (0 : Fin 1) (LinearMap.fst ℂ ℂ ℂ)

/-- The value of `dq` on a vector. -/
@[simp] theorem coordForm_apply (v : Fin 1 → ℂ × ℂ) : coordForm v = (v 0).1 :=
  rfl

/-- Parameters, a coordinate and a momentum. -/
abbrev Point (d : ℕ) : Type := (Fin d → ℂ) × (Fin 1 → ℂ) × (Fin 1 → ℂ)

variable {d : ℕ} (σ : (Fin d → ℂ) → ℂ)

/-- The change of coordinates `(q, p) ↦ (q + t p, p)`, with `t` a function of the parameters. -/
def shear (x : Point d) : ℂ × ℂ :=
  (x.2.1 0 + σ x.1 * x.2.2 0, x.2.2 0)

/-- Each change of coordinates is injective. -/
theorem shear_injective (t : Fin d → ℂ) {a b : (Fin 1 → ℂ) × (Fin 1 → ℂ)}
    (h : shear σ (t, a) = shear σ (t, b)) : a = b := by
  simp only [shear, Prod.mk.injEq] at h
  obtain ⟨h₁, h₂⟩ := h
  rw [h₂, add_left_inj] at h₁
  exact Prod.ext (funext fun i => by rwa [Subsingleton.elim i 0])
    (funext fun i => by rwa [Subsingleton.elim i 0])

/-- Each change of coordinates is onto. -/
theorem shear_surjective (t : Fin d → ℂ) (z : ℂ × ℂ) :
    shear σ (t, fun _ => z.1 - σ t * z.2, fun _ => z.2) = z := by
  simp [shear]

/-- The value of a derivative on a vector is the derivative along the line. -/
theorem fderiv_apply_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x v : E} {d : F}
    (hf : DifferentiableAt ℂ f x) (h : HasDerivAt (fun s : ℂ => f (x + s • v)) d 0) :
    fderiv ℂ f x v = d :=
  (hf.hasFDerivAt.hasLineDerivAt v).unique h

/-- A function `σ` which is analytic makes the changes of coordinates analytic. -/
theorem analyticAt_shear {x : Point d} (hσ : AnalyticAt ℂ σ x.1) :
    AnalyticAt ℂ (shear σ) x := by
  have h₁ : AnalyticAt ℂ (fun y : Point d => y.2.1 0) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt x
  have h₂ : AnalyticAt ℂ (fun y : Point d => y.2.2 0) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
      ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt x
  exact (h₁.add ((hσ.comp_of_eq analyticAt_fst rfl).mul h₂)).prod h₂

/-- The derivative of a change of coordinates on a coordinate and momentum direction. -/
theorem fderiv_shear {x : Point d} (hσ : AnalyticAt ℂ σ x.1) (a : (Fin 1 → ℂ) × (Fin 1 → ℂ)) :
    fderiv ℂ (shear σ) x (0, a) = (a.1 0 + σ x.1 * a.2 0, a.2 0) := by
  refine fderiv_apply_eq (analyticAt_shear σ hσ).differentiableAt ?_
  have hid := hasDerivAt_id (0 : ℂ)
  have h₁ := ((hid.mul_const (a.1 0 + σ x.1 * a.2 0)).const_add (x.2.1 0 + σ x.1 * x.2.2 0)).prodMk
    ((hid.mul_const (a.2 0)).const_add (x.2.2 0))
  exact HasDerivAt.congr_of_eventuallyEq (HasDerivAt.congr_deriv h₁ (by simp))
    (.of_forall fun s => by simp [shear, mul_add]; ring)

/-- The generating function `q ^ 2 / (2 (1 - t))` of the diagonal in the coordinates of `t`. -/
def diagonalGen (z : (Fin d → ℂ) × (Fin 1 → ℂ)) : ℂ :=
  z.2 0 ^ 2 * (2 * (1 - σ z.1))⁻¹

/-- The generating function is analytic away from `t = 1`. -/
theorem analyticAt_diagonalGen {z : (Fin d → ℂ) × (Fin 1 → ℂ)} (hσ : AnalyticAt ℂ σ z.1)
    (hz : σ z.1 ≠ 1) : AnalyticAt ℂ (diagonalGen σ) z := by
  have h₁ : AnalyticAt ℂ (fun y : (Fin d → ℂ) × (Fin 1 → ℂ) => y.2 0) z :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
      (ContinuousLinearMap.snd ℂ _ _)).analyticAt z
  exact (h₁.pow 2).mul ((analyticAt_const.mul (analyticAt_const.sub
    (hσ.comp_of_eq analyticAt_fst rfl))).inv (by
      simpa [sub_eq_zero] using fun h : (1 : ℂ) = σ z.1 => hz h.symm))

/-- Its derivative in the coordinate direction. -/
theorem fderiv_diagonalGen {z : (Fin d → ℂ) × (Fin 1 → ℂ)} (hσ : AnalyticAt ℂ σ z.1)
    (hz : σ z.1 ≠ 1) :
    fderiv ℂ (diagonalGen σ) z (0, Pi.single 0 1) = z.2 0 / (1 - σ z.1) := by
  refine fderiv_apply_eq (analyticAt_diagonalGen σ hσ hz).differentiableAt ?_
  have h := (HasDerivAt.pow ((hasDerivAt_id (0 : ℂ)).const_add (z.2 0)) 2).mul_const
    (2 * (1 - σ z.1))⁻¹
  have h1 : (1 : ℂ) - σ z.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  refine HasDerivAt.congr_deriv
    (HasDerivAt.congr_of_eventuallyEq h (.of_forall fun s => by simp [diagonalGen])) ?_
  simp [id]
  field_simp

/-- The coordinates are an open map: the image of a domain is open. -/
theorem isOpen_image_shear (t : Fin d → ℂ) {A : Set ((Fin 1 → ℂ) × (Fin 1 → ℂ))}
    (hA : IsOpen A) : IsOpen ((fun a => shear σ (t, a)) '' A) := by
  have h : (fun a => shear σ (t, a)) '' A =
      (fun z : ℂ × ℂ => ((fun _ => z.1 - σ t * z.2, fun _ => z.2) :
        (Fin 1 → ℂ) × (Fin 1 → ℂ))) ⁻¹' A := by
    ext z
    refine ⟨?_, fun hz => ⟨_, hz, shear_surjective σ t z⟩⟩
    rintro ⟨a, ha, rfl⟩
    rwa [mem_preimage, shear_injective σ t (shear_surjective σ t (shear σ (t, a)))]
  rw [h]
  exact hA.preimage (by fun_prop)

open Filter Topology in
/-- The plane is parametrised near each point by translated coordinates, in which the form is
constant and non-degenerate. -/
theorem exists_parametrisation_plane (x : ℂ × ℂ) :
    ∃ χ : (Fin 1 → ℂ) × (Fin 1 → ℂ) → ℂ × ℂ,
      (AnalyticAt ℂ χ 0 ∧ χ 0 = x ∧ Function.Injective (fderiv ℂ χ 0) ∧
        (∀ᶠ z in 𝓝 0, χ z ∈ (univ : Set (ℂ × ℂ))) ∧ 𝓝[univ] x ≤ map χ (𝓝 0)) ∧
      (∀ u v, AnalyticAt ℂ
        (fun z => symplecticForm (fderiv ℂ χ z u) (fderiv ℂ χ z v)) 0) ∧
      (∀ u v w, fderiv ℂ (fun z => symplecticForm (fderiv ℂ χ z v) (fderiv ℂ χ z w)) 0 u +
        fderiv ℂ (fun z => symplecticForm (fderiv ℂ χ z w) (fderiv ℂ χ z u)) 0 v +
        fderiv ℂ (fun z => symplecticForm (fderiv ℂ χ z u) (fderiv ℂ χ z v)) 0 w = 0) ∧
      ∀ u, (∀ v, symplecticForm (fderiv ℂ χ 0 u) (fderiv ℂ χ 0 v) = 0) → u = 0 := by
  let E : ((Fin 1 → ℂ) × (Fin 1 → ℂ)) ≃L[ℂ] ℂ × ℂ :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).prodCongr
      (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ)
  let h : ((Fin 1 → ℂ) × (Fin 1 → ℂ)) ≃ₜ ℂ × ℂ :=
    E.toHomeomorph.trans (Homeomorph.addLeft x)
  have hd : ∀ z, fderiv ℂ (fun z => x + E z) z = E.toContinuousLinearMap := fun z =>
    (E.hasFDerivAt.const_add x).fderiv
  refine ⟨fun z => x + E z, ⟨analyticAt_const.add (E.toContinuousLinearMap.analyticAt 0),
    by simp, by rw [hd]; exact E.injective, .of_forall fun _ => mem_univ _, ?_⟩,
    fun u v => by simp only [hd]; exact analyticAt_const, fun u v w => by simp [hd],
    fun u hu => E.injective ?_⟩
  · rw [nhdsWithin_univ, show (fun z => x + E z) = h from rfl, h.map_nhds_eq 0,
      show h 0 = x from by simp [h]]
  · have h1 := hu (E.symm (0, 1))
    have h2 := hu (E.symm (1, 0))
    simp only [hd, ContinuousLinearEquiv.coe_coe, E.apply_symm_apply, symplecticForm_apply] at h1 h2
    rw [map_zero]
    exact Prod.ext (by simpa using h1) (by simpa using h2)

open Filter Topology in
/-- Each line `p = m q + b` is parametrised near each of its points by `q`, on whose tangent the
form vanishes and `dq` does not. -/
theorem exists_parametrisation_line {S : Set (ℂ × ℂ)} (m b : ℂ)
    (hS : ∀ z, z ∈ S ↔ z.2 = m * z.1 + b) {x : ℂ × ℂ} (hx : x ∈ S) :
    ∃ σ : (Fin 1 → ℂ) → ℂ × ℂ,
      (AnalyticAt ℂ σ 0 ∧ σ 0 = x ∧ Function.Injective (fderiv ℂ σ 0) ∧
        (∀ᶠ z in 𝓝 0, σ z ∈ S) ∧ 𝓝[S] x ≤ map σ (𝓝 0)) ∧
      (∀ u v, symplecticForm (fderiv ℂ σ 0 u) (fderiv ℂ σ 0 v) = 0) ∧
      coordForm (fun j => fderiv ℂ σ 0 (Pi.single j 1)) ≠ 0 := by
  let P : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  let L : (Fin 1 → ℂ) →L[ℂ] ℂ × ℂ := P.prod (m • P)
  have hd : fderiv ℂ (fun z => x + L z) 0 = L := (L.hasFDerivAt.const_add x).fderiv
  have hx' := (hS x).1 hx
  have hinj : Function.Injective L := fun u v huv => funext fun i => by
    rw [Subsingleton.elim i 0]
    exact congrArg Prod.fst huv
  refine ⟨fun z => x + L z, ⟨analyticAt_const.add (L.analyticAt 0), by simp,
    (by rw [hd]; exact hinj),
    .of_forall fun z => (hS _).2 (by simp [L, P, hx']; ring), fun A hA => ?_⟩,
    fun u v => (by simp only [hd]; simp [L, P]; ring), by simp only [hd]; simp [L, P]⟩
  have ht : Tendsto (fun z : ℂ × ℂ => fun _ : Fin 1 => z.1 - x.1) (𝓝[S] x) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) x 0 (by funext; simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually (Filter.mem_map.1 hA), self_mem_nhdsWithin] with z hz hzS
  have hzx : x + L (fun _ => z.1 - x.1) = z := by
    have := (hS z).1 hzS
    refine Prod.ext (by simp [L, P]) ?_
    simp [L, P, hx', this]
    ring
  exact hzx ▸ hz

end FarTopology.SkeinFloer.LineModel

end
