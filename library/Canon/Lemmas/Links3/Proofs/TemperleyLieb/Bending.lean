/-
Bending Temperley–Lieb diagrams agrees with unbending planar matchings.
-/
import Canon.Lemmas.Links3.Proofs.TemperleyLieb.Algebra
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Cable.KinkRemoval
import Canon.Published3.TemperleyLieb.Bending

/-!
# Bending strands, twice

`Canon.PlanarMatching.unbend` turns a planar matching of `N + N` points on one line into one of two
rows of `N` points. It is the official bending `Published3.TemperleyLieb.bend`, from `0` and `N + N`
points to `N` and `N` points. The linear extensions agree as well.

## Main results

* `Published3.Links.TemperleyLieb.unbend_toMatching`: the two maps of diagrams agree.
* `Published3.Links.TemperleyLieb.unbendHom_homEquiv`: their linear extensions agree.
-/

noncomputable section

open CategoryTheory TemperleyLiebB

namespace Published3.Links.TemperleyLieb

variable {N : ℕ}

/-- The two ways to number the ends of a strip along its boundary agree. -/
theorem boundaryPosition_eq {m n : ℕ} (x : Fin m ⊕ Fin n) :
    Canon.PlanarMatching.boundaryPosition x = boundaryPos x := by
  rcases x with i | j <;> rfl

/-- The two ways to carry the points of one line to the two edges of a strip agree. -/
theorem bendPoints_inr (i : Fin (N + N)) :
    Published3.TemperleyLieb.bendPoints (zero_add (N + N)) (.inr i) =
      Canon.PlanarMatching.unbentPoint N i := by
  refine (Published3.TemperleyLieb.boundaryEquiv N N).injective (Fin.ext ?_)
  rw [Published3.TemperleyLieb.val_boundaryEquiv, Published3.TemperleyLieb.val_boundaryEquiv,
    Published3.TemperleyLieb.boundaryPos_bendPoints, ← boundaryPosition_eq, ← boundaryPosition_eq,
    Canon.PlanarMatching.boundaryPosition_unbentPoint]

/-- **Bending diagrams**: unbending the planar matching of an official diagram of `N + N` points on
the top edge gives the planar matching of the bent diagram. -/
theorem unbend_toMatching (D : Diagram 0 (N + N)) :
    (Diagram.toMatching D).unbend =
      Diagram.toMatching (Published3.TemperleyLieb.bend (zero_add (N + N)) D) := by
  refine Canon.PlanarMatching.ext (funext fun x => ?_)
  obtain ⟨i, rfl⟩ := (Canon.PlanarMatching.unbentPoint N).surjective x
  rw [Canon.PlanarMatching.unbend_partner, ← bendPoints_inr, ← bendPoints_inr,
    ← Canon.BoxSum.partner_inr]
  exact congrArg _ (congrArg D.1 ((Equiv.symm_apply_apply _ _).symm))

universe u

variable {k : Type u} [CommRing k] (δ : k)

/-- **Bending morphisms**: the linear map `Canon.TL.unbendHom` is the official duality isomorphism
from `Hom(0, N + N)` to `Hom(N, N)`. -/
theorem unbendHom_homEquiv (f : TLCat.obj k δ 0 ⟶ TLCat.obj k δ (N + N)) :
    Canon.TL.unbendHom δ N (homEquiv δ 0 (N + N) f) =
      homEquiv δ N N (Published3.TemperleyLieb.bendHom (zero_add (N + N)) f) := by
  let L : (Diagram 0 (N + N) →₀ k) →ₗ[k] (Canon.TLCat.of δ N ⟶ Canon.TLCat.of δ N) :=
    Canon.TL.unbendHom δ N ∘ₗ (homEquiv δ 0 (N + N)).toLinearMap
  let R : (Diagram 0 (N + N) →₀ k) →ₗ[k] (Canon.TLCat.of δ N ⟶ Canon.TLCat.of δ N) :=
    (homEquiv δ N N).toLinearMap ∘ₗ
      (Published3.TemperleyLieb.bendHom (δ := δ) (zero_add (N + N))).toLinearMap
  suffices h : L = R from LinearMap.congr_fun h f
  refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
  refine (congrArg (Canon.TL.unbendHom δ N) (homEquiv_diagram δ D)).trans ?_
  rw [Canon.TL.unbendHom_diagram, unbend_toMatching]
  refine (homEquiv_diagram δ _).symm.trans (congrArg (homEquiv δ N N) ?_)
  exact (Finsupp.domLCongr_single (Published3.TemperleyLieb.bend (zero_add (N + N))) D 1).symm

end Published3.Links.TemperleyLieb
