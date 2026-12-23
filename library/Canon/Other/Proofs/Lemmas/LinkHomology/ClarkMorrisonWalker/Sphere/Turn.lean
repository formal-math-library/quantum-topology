import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.IsotopyLaws
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Turning an isotopy in the sphere along a moving point

Left multiplication by the conjugate of a unit quaternion `p` is a rotation of the sphere that
takes `p` to the pole, the unit. If a moving point misses the stages of an isotopy and is at the
pole at both ends, rotating each stage by it gives an isotopy between the same links that misses
the pole.

## Main definitions

* `SphereIsotopy.IsPolePath`, `SphereIsotopy.turn`;
* `SphereIsotopy.IsIsotopicOff`: isotopic through isotopies that miss the pole.
-/

noncomputable section

open scoped ContDiff
open Function

namespace Canon

namespace SphereTurn

/-- Four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The pole that stereographic projection sends to infinity. -/
def pole : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1

/-- The product of the conjugate of the quaternion `p` with `x`, the fourth coordinate being the
real part. -/
def turnPoint (p x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[p 3 * x 0 - x 3 * p 0 - (p 1 * x 2 - p 2 * x 1),
    p 3 * x 1 - x 3 * p 1 - (p 2 * x 0 - p 0 * x 2),
    p 3 * x 2 - x 3 * p 2 - (p 0 * x 1 - p 1 * x 0),
    p 0 * x 0 + p 1 * x 1 + p 2 * x 2 + p 3 * x 3]

theorem sq_norm (x : E4) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp

theorem norm_pole : ‖pole‖ = 1 := by simp [pole]

theorem norm_turnPoint (p x : E4) : ‖turnPoint p x‖ = ‖p‖ * ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, sq_norm, sq_norm, sq_norm]
  simp [turnPoint]
  ring

theorem turnPoint_pole_left (x : E4) : turnPoint pole x = x := by
  ext i
  fin_cases i <;> simp [turnPoint, pole]

theorem turnPoint_self {p : E4} (hp : ‖p‖ = 1) : turnPoint p p = pole := by
  have h : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by rw [← sq_norm, hp, one_pow]
  ext i
  fin_cases i <;> simp [turnPoint, pole] <;> first | linear_combination h | ring

theorem turnPoint_eq_pole_iff {p x : E4} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) :
    turnPoint p x = pole ↔ x = p := by
  refine ⟨fun h => ?_, fun h => by rw [h, turnPoint_self hp]⟩
  have h3 : p 0 * x 0 + p 1 * x 1 + p 2 * x 2 + p 3 * x 3 = 1 := by
    have := congrArg (fun z : E4 => z 3) h
    simpa [turnPoint, pole] using this
  have hp2 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by rw [← sq_norm, hp, one_pow]
  have hx2 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by rw [← sq_norm, hx, one_pow]
  have h0 : ‖x - p‖ ^ 2 = 0 := by
    rw [sq_norm]
    simp only [PiLp.sub_apply]
    linear_combination hx2 + hp2 - 2 * h3
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 h0))

theorem turnPoint_turnPoint {p : E4} (hp : ‖p‖ = 1) (q x : E4) :
    turnPoint (turnPoint p q) (turnPoint p x) = turnPoint q x := by
  have h : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by rw [← sq_norm, hp, one_pow]
  ext i
  fin_cases i <;> simp [turnPoint]
  · linear_combination (q 3 * x 0 - x 3 * q 0 - (q 1 * x 2 - q 2 * x 1)) * h
  · linear_combination (q 3 * x 1 - x 3 * q 1 - (q 2 * x 0 - q 0 * x 2)) * h
  · linear_combination (q 3 * x 2 - x 3 * q 2 - (q 0 * x 1 - q 1 * x 0)) * h
  · linear_combination (q 0 * x 0 + q 1 * x 1 + q 2 * x 2 + q 3 * x 3) * h

theorem contDiff_turnPoint : ContDiff ℝ ∞ fun z : E4 × E4 => turnPoint z.1 z.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [turnPoint] <;> fun_prop

/-- Turning, as a linear map. -/
def turnLinear (p : E4) : E4 →L[ℝ] E4 :=
  LinearMap.toContinuousLinearMap
    { toFun := turnPoint p
      map_add' := fun x y => by ext i; fin_cases i <;> simp [turnPoint] <;> ring
      map_smul' := fun a x => by ext i; fin_cases i <;> simp [turnPoint] <;> ring }

theorem turnLinear_apply (p x : E4) : turnLinear p x = turnPoint p x := rfl

end SphereTurn

namespace SphereLink

/-- The link does not pass through the pole. -/
def AvoidsPole (L : SphereLink) : Prop := ∀ i t, L.curve i t ≠ SphereTurn.pole

end SphereLink

namespace SphereIsotopy

open SphereTurn

variable {L₀ L₁ : SphereLink}

/-- A moving point of the sphere that rests at the pole at both ends. -/
structure IsRestingPath (p : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop where
  smooth : ContDiff ℝ ∞ p
  norm_eq : ∀ s, ‖p s‖ = 1
  eq_of_nonpos : ∀ s, s ≤ 0 → p s = pole
  eq_of_one_le : ∀ s, 1 ≤ s → p s = pole

/-- A moving point that rests at the pole at both ends and misses the stages of the isotopy. -/
structure IsPolePath (f : SphereIsotopy L₀ L₁) (p : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop
    extends IsRestingPath p where
  ne_curve : ∀ i s t, f.curve i s t ≠ p s

/-- No stage of the isotopy passes through the pole. -/
def AvoidsPole (f : SphereIsotopy L₀ L₁) : Prop := ∀ i s t, f.curve i s t ≠ pole

theorem AvoidsPole.isPolePath {f : SphereIsotopy L₀ L₁} (h : f.AvoidsPole) :
    f.IsPolePath fun _ => pole :=
  ⟨⟨contDiff_const, fun _ => norm_pole, fun _ _ => rfl, fun _ _ => rfl⟩, h⟩

theorem AvoidsPole.left {f : SphereIsotopy L₀ L₁} (h : f.AvoidsPole) : L₀.AvoidsPole :=
  fun i t => congrFun (f.start_eq i 0 le_rfl) t ▸ h i 0 t

/-- The isotopy turned so that the moving point is at the pole. -/
def turn (f : SphereIsotopy L₀ L₁) {p : ℝ → EuclideanSpace ℝ (Fin 4)} (hp : IsRestingPath p) :
    SphereIsotopy L₀ L₁ where
  curve i s t := turnPoint (p s) (f.curve i s t)
  norm_curve i s t := by rw [norm_turnPoint, hp.norm_eq, f.norm_curve, one_mul]
  smooth i := contDiff_turnPoint.comp ((hp.smooth.comp contDiff_fst).prodMk (f.smooth i))
  periodic i s t := congrArg (turnPoint (p s)) (f.periodic i s t)
  deriv_ne_zero i s t := by
    have hd : DifferentiableAt ℝ (f.curve i s) t :=
      (((f.smooth i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) t
    have h := (turnLinear (p s)).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
    rw [show (fun t => turnPoint (p s) (f.curve i s t)) = ⇑(turnLinear (p s)) ∘ f.curve i s
      from rfl, h.deriv, turnLinear_apply]
    refine fun h0 => f.deriv_ne_zero i s t (norm_eq_zero.1 ?_)
    have := congrArg norm h0
    rwa [norm_turnPoint, hp.norm_eq, one_mul, norm_zero] at this
  eq_imp i j s t t' h := by
    refine f.eq_imp i j s t t' (sub_eq_zero.1 (norm_eq_zero.1 ?_))
    have h' := congrArg norm (sub_eq_zero.2 h)
    rwa [← turnLinear_apply, ← turnLinear_apply, ← map_sub, turnLinear_apply, norm_turnPoint,
      hp.norm_eq, one_mul, norm_zero] at h'
  start_eq i s hs := funext fun t => by
    rw [hp.eq_of_nonpos s hs, turnPoint_pole_left, f.start_eq i s hs]
  component := f.component
  reparam := f.reparam
  final_eq i s t hs := by rw [hp.eq_of_one_le s hs, turnPoint_pole_left, f.final_eq i s t hs]

theorem avoidsPole_turn (f : SphereIsotopy L₀ L₁) {p : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hp : f.IsPolePath p) : (f.turn hp.toIsRestingPath).AvoidsPole := fun i s t h =>
  hp.ne_curve i s t ((turnPoint_eq_pole_iff (hp.norm_eq s) (f.norm_curve i s t)).1 h)

/-- Two isotopies are joined by a smooth family of isotopies that miss the pole. -/
def IsIsotopicOff (f g : SphereIsotopy L₀ L₁) : Prop :=
  f.IsIsotopicIn {pole}ᶜ g

theorem IsIsotopicOff.of_curve_eq {f g : SphereIsotopy L₀ L₁} (h : f.curve = g.curve)
    (hf : f.AvoidsPole) : f.IsIsotopicOff g :=
  IsIsotopicIn.of_curve_eq h hf

/-- Turning a smooth family of isotopies along a smooth family of moving points. -/
theorem isIsotopicOff_turn {F : ℝ → SphereIsotopy L₀ L₁}
    {p : ℝ → ℝ → EuclideanSpace ℝ (Fin 4)} (hp : ∀ u, (F u).IsPolePath (p u))
    (hpc : ContDiff ℝ ∞ (uncurry p)) (hc : ∀ u, (F u).component = (F 0).component)
    (hF : ∀ i, ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => (F z.1).curve i z.2.1 z.2.2) :
    ((F 0).turn (hp 0).toIsRestingPath).IsIsotopicOff ((F 1).turn (hp 1).toIsRestingPath) :=
  ⟨fun u => (F u).turn (hp u).toIsRestingPath, rfl, rfl, hc, fun i => contDiff_turnPoint.comp
    ((hpc.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk (hF i)),
    fun u => (F u).avoidsPole_turn (hp u)⟩

theorem AvoidsPole.trans {L₂ : SphereLink} {f : SphereIsotopy L₀ L₁} {g : SphereIsotopy L₁ L₂}
    (hf : f.AvoidsPole) (hg : g.AvoidsPole) : (f.trans g).AvoidsPole :=
  StaysIn.trans (U := {pole}ᶜ) hf hg

theorem avoidsPole_refl {L : SphereLink} (hL : L.AvoidsPole) :
    (SphereIsotopy.refl L).AvoidsPole :=
  fun i _ t => hL i t

end SphereIsotopy

end Canon

end
