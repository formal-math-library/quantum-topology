/-
Circle bundles with a connection, and those of line bundles over the moduli space.
-/
import Canon.QuantumRep.SUn.Prequantum.LineBundle

/-!
# Circle bundles with a connection

## Main definitions

* `FurtherTheory.Faithful.IsCircleConnection`: circle bundles with a connection.
* `Supplements.ModuliLineBundle.irrAction`: the rotations of the circle bundle of a line bundle
  over the irreducible locus of the moduli space of flat connections.

## Main result

* `Supplements.ModuliLineBundle.isCircleConnection`: these circle bundles have a connection.
-/

open QuantumRep.SUn
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheory.Faithful

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {P M : Type*} [TopologicalSpace P] [ChartedSpace F P]
  [IsManifold 𝓘(ℝ, F) ∞ P] [TopologicalSpace M] [ChartedSpace E M]

/-- A circle bundle with a connection: the rotations `r` act smoothly on `P`, their orbits are the
fibres of the submersion `π`, and the invariant one-form `θ` has the value one on the rotations. -/
structure IsCircleConnection (r : ℝ → P → P) (π : P → M)
    (θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ) : Prop where
  contMDiff_rotation : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ fun q : ℝ × P => r q.1 q.2
  contMDiff_proj : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ π
  surjective_proj : ∀ p, Function.Surjective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p)
  proj_eq_iff : ∀ p q, π p = π q ↔ ∃ t, r t p = q
  rotation_add : ∀ s t p, r (s + t) p = r s (r t p)
  exp_eq_of_rotation_eq : ∀ s t p, r s p = r t p → Circle.exp s = Circle.exp t
  contMDiff_form : ∀ X : Π p : P, TangentSpace 𝓘(ℝ, F) p,
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle 𝓘(ℝ, F) P)) →
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ fun p => θ p (X p)
  form_rotation : ∀ t p, θ (r t p) (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => r s p) t (1 : ℝ)) = 1
  form_invariant : ∀ t p v, θ (r t p) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (r t) p v) = θ p v

end FurtherTheory.Faithful

namespace Supplements.ModuliLineBundle

open FurtherTheory.Faithful FlatConnection

variable {g n : ℕ} {d : ZMod n} (L : ModuliLineBundle g n d)

/-- The rotations of the circle bundle over the irreducible locus. -/
@[reducible] def irrAction :
    MulAction Circle {p : L.Total // L.proj p ∈ irreducibleModuli g n d} where
  smul c p := ⟨c • p.1, ((L.proj_eq_iff _ _).2 ⟨c, rfl⟩) ▸ p.2⟩
  one_smul p := Subtype.ext (one_smul Circle p.1)
  mul_smul a b p := Subtype.ext (mul_smul a b p.1)

attribute [local instance] irrAction

/-- **The circle bundle of a line bundle** over the irreducible locus of the moduli space. -/
theorem isCircleConnection : letI := (moduliAtlas L.two_le_genus n d).1
    IsCircleConnection (F := EuclideanSpace ℝ (Fin (moduliDim g n + 1)))
      (E := EuclideanSpace ℝ (Fin (moduliDim g n)))
      (fun (t : ℝ) (p : {p : L.Total // L.proj p ∈ irreducibleModuli g n d}) => Circle.exp t • p)
      (fun p => (⟨L.proj p.1, p.2⟩ : irreducibleModuli g n d)) L.θ := by
  let := (moduliAtlas L.two_le_genus n d).1
  have hadd : ∀ (s t : ℝ) (p : {p : L.Total // L.proj p ∈ irreducibleModuli g n d}),
      Circle.exp (s + t) • p = Circle.exp s • Circle.exp t • p := fun s t p => by
    rw [Circle.exp_add, mul_smul]
  refine ⟨L.contMDiff_rotation, L.contMDiff_proj, L.surjective_mfderiv_proj, fun p q => ?_, hadd,
    fun s t p hp => ?_, L.contMDiff_θ, fun t p => ?_, L.θ_invariant⟩
  · rw [Subtype.mk_eq_mk, L.proj_eq_iff]
    refine ⟨fun ⟨c, hc⟩ => ?_, fun ⟨t, ht⟩ => ⟨Circle.exp t, congr_arg Subtype.val ht⟩⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective c
    exact ⟨t, Subtype.ext hc⟩
  · have h1 : Circle.exp s • p.1 = Circle.exp t • p.1 := congr_arg Subtype.val hp
    exact (inv_mul_eq_one.1 (L.free ((Circle.exp t)⁻¹ * Circle.exp s) p.1
      (by rw [mul_smul, h1, inv_smul_smul]))).symm
  · have he : (fun τ => Circle.exp τ • p) =
        (fun τ => Circle.exp τ • Circle.exp t • p) ∘ fun τ : ℝ => τ - t := by
      funext τ
      rw [Function.comp_apply, ← hadd, sub_add_cancel]
    have hd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun τ : ℝ => τ - t) t (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id t).sub_const t).hasMFDerivAt
    have hrp : ContMDiff 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) ∞ fun τ => Circle.exp τ • Circle.exp t • p :=
      L.contMDiff_rotation.comp (contMDiff_id.prodMk contMDiff_const)
    have hc := (hrp.mdifferentiableAt (by simp) (x := t - t)).hasMFDerivAt.comp
      (f := fun τ : ℝ => τ - t) t hd
    have h1 : ∀ τ : ℝ, τ = 0 → L.θ (Circle.exp t • p) (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1))
        (fun σ => Circle.exp σ • Circle.exp t • p) τ (1 : ℝ)) = 1 := by
      rintro τ rfl
      exact L.θ_vertical (Circle.exp t • p)
    rw [he, hc.mfderiv]
    exact h1 _ (sub_self t)

end Supplements.ModuliLineBundle
