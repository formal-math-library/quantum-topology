import Canon.Lemmas.Links3.Manifold.DefiningFunction
import Canon.Other.Proofs.Lemmas.Knot.Alexander.DefiningFunction

/-!
# Defining functions of surfaces in space

The proof of Alexander's theorem describes a compact surface in `ℂ × ℝ` by a function defined near
the whole surface.  Such functions are the official local defining functions whose domain contains
the surface.  The two versions carry them along diffeomorphisms in the same way, and the height has
the same critical points.

## Main results

* `Published3.Links.SurfaceEquations.equivLocal`: the correspondence.
* `Published3.Links.SurfaceEquations.equivLocal_map`: images under diffeomorphisms.
* `Published3.Links.SurfaceEquations.isCritical_iff`: critical points of the height.
-/

namespace Published3.Links.SurfaceEquations

open Canon.Alexander
open scoped Manifold ContDiff

variable {S : Set (ℂ × ℝ)}

/-- **Defining functions** of a set in space are the official local defining functions whose domain
contains the set. -/
noncomputable def equivLocal :
    DefiningFunction S ≃ {f : LocalDefiningFunction 𝓘(ℝ, ℂ × ℝ) ℝ S // S ⊆ f.domain} where
  toFun u := ⟨.ofContDiffOn u.dom u.isOpen_dom u.toFun u.contDiffOn u.mem_iff fun x hx h0 =>
    LinearMap.surjective (f := (fderiv ℝ u.toFun x : ℂ × ℝ →ₗ[ℝ] ℝ)) fun h =>
      u.fderiv_ne_zero x ((u.mem_iff x hx).2 h0) (ContinuousLinearMap.coe_injective h),
    u.subset_dom⟩
  invFun f :=
    { toFun := f.1.toFun
      dom := f.1.domain
      isOpen_dom := f.1.isOpen_domain
      subset_dom := f.2
      contDiffOn := f.1.contDiffOn
      mem_iff := f.1.mem_iff
      fderiv_ne_zero := fun x hx h0 => by
        obtain ⟨v, hv⟩ := f.1.surjective_fderiv (f.2 hx) hx 1
        simp [h0] at hv }
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Images under diffeomorphisms** agree. -/
theorem equivLocal_map (u : DefiningFunction S) (Φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) :
    (equivLocal (u.map Φ)).1 = (equivLocal u).1.map Φ := rfl

/-- **Critical points of the height** on the surface agree. -/
theorem isCritical_iff (u : DefiningFunction S) {x : ℂ × ℝ} (hx : x ∈ S) :
    u.IsCritical x ↔ IsCriticalPointOn Prod.snd S x :=
  ((equivLocal u).1.isCriticalPointOn_snd_iff (u.subset_dom hx) hx).symm

end Published3.Links.SurfaceEquations
