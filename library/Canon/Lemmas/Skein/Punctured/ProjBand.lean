/-
Bands of the once-punctured torus covered by bands of the plane.
-/
import Canon.Lemmas.Skein.Punctured.Cover
import Canon.Lemmas.Skein.CoverBand

/-!
# Bands of the once-punctured torus covered by bands of the plane

The map `Skein.Punctured.proj` covers the once-punctured torus by the plane without the integer
lattice.  A family of bands of the plane modulo the lattice (`Skein.IsBandFamilyMod`) which
avoids the lattice is carried by it to a family of bands of the punctured torus.

## Main results

* `Skein.Punctured.injective_mfderiv_proj_comp_iff'`: the image under `proj` of a smooth map off
  the lattice is immersed exactly where the map is.
* `Skein.Punctured.isBandFamily_proj_comp`: bands of the plane modulo the lattice which avoid
  the lattice cover bands of the punctured torus.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

/-- The image under `proj` of a smooth map off the lattice has injective differential exactly
where the differential of the map is injective. -/
theorem injective_mfderiv_proj_comp_iff' {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E' → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (h : ∀ x, f x ∉ lattice) (x : E') :
    Function.Injective (mfderiv 𝓘(ℝ, E') ((𝓡 1).prod (𝓡 1)) (fun x => proj (f x)) x) ↔
      Function.Injective (fderiv ℝ f x) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hg : MDifferentiableAt 𝓘(ℝ, E') ((𝓡 1).prod (𝓡 1)) (fun x => proj (f x)) x :=
    (contMDiff_proj_comp hf.contMDiff h).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1))
      (Subtype.val : Surface.puncturedTorus → Circle × Circle) (proj (f x)) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have h1 : mfderiv 𝓘(ℝ, E') ((𝓡 1).prod (𝓡 1)) (fun x => pexp (f x)) x =
      mfderiv 𝓘(ℝ, E') ((𝓡 1).prod (𝓡 1)) (fun x => proj (f x)) x := by
    have he : (fun x => pexp (f x)) = Subtype.val ∘ fun x => proj (f x) :=
      funext fun x => (coe_proj_of_notMem (h x)).symm
    rw [he, mfderiv_comp x hval hg, Manifold.mfderiv_opens_subtype_val]
    exact ContinuousLinearMap.id_comp _
  have hfd : DifferentiableAt ℝ f x := hf.differentiable (by simp) x
  have hd : DifferentiableAt ℝ (fun x => (2 * Real.pi) • f x) x := hfd.fun_const_smul _
  have h2 : mfderiv 𝓘(ℝ, E') ((𝓡 1).prod (𝓡 1)) (fun x => pexp (f x)) x =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) SmoothCover.torus ((2 * Real.pi) • f x)).comp
        (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, ℝ × ℝ) (fun x => (2 * Real.pi) • f x) x) :=
    mfderiv_comp x (Cover.mdifferentiableAt_torus _) hd.mdifferentiableAt
  have hB : Function.Injective (fderiv ℝ (fun x => (2 * Real.pi) • f x) x) ↔
      Function.Injective (fderiv ℝ f x) := by
    rw [fderiv_fun_const_smul hfd]
    constructor
    · intro hi a b hab
      refine hi ?_
      simp only [FunLike.coe_smul, Pi.smul_apply, hab]
    · intro hi a b hab
      simp only [FunLike.coe_smul, Pi.smul_apply] at hab
      exact hi (smul_right_injective _ hpi hab)
  rw [← h1, h2, mfderiv_eq_fderiv]
  exact (Function.Injective.of_comp_iff (Cover.bijective_mfderiv_torus _).1 _).trans hB

/-- A family of bands of the plane modulo the lattice which avoids the lattice covers a family
of bands of the punctured torus. -/
theorem isBandFamily_proj_comp {n : ℕ} {B : Fin n → ℝ × ℝ → ℝ × ℝ}
    (hB : IsBandFamilyMod lattice B) (hoff : ∀ i p, B i p ∉ lattice) :
    IsBandFamily ((𝓡 1).prod (𝓡 1)) fun i p => proj (B i p) := by
  obtain ⟨h1, h2, h3, h4⟩ := hB
  refine ⟨fun i => contMDiff_proj_comp (h1 i).contMDiff (hoff i), fun i s t => ?_,
    fun i s t ht => ?_, fun i j s t s' t' ht ht' h => ?_,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · exact (proj_eq_proj_iff (hoff i _) (hoff i _)).2 (h2 i s t)
  · exact (injective_mfderiv_proj_comp_iff' (h1 i) (hoff i) (s, t)).2 (h3 i s t ht)
  · exact h4 i j s t s' t' ht ht' ((proj_eq_proj_iff (hoff i _) (hoff j _)).1 h)

end Skein.Punctured
