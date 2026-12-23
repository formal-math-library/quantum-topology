import Canon.Lemmas.MainEquivalence.LeviDatum.StandardForm
import Canon.Lemmas.MainEquivalence.LeviWeights.GroupContraction

/-!
# The contraction of a parabolic subgroup onto a Levi subgroup

A parabolic subgroup with a Levi subgroup and a retraction onto it, given by a one-parameter group,
contracts onto the Levi subgroup, as it is isomorphic to an attractor.

## Main results

* `SatakeTheory.MainEquivalence.GroupContraction.nonempty_of_equiv`: isomorphic groups.
* `MainEquivalence.IsLeviDatum.nonempty_groupContraction`: the contraction.
-/

universe u

open CategoryTheory HopfAlgebra PositiveGradedBialgebra DerivedGeometry SatakeTheory.Parabolic

namespace SatakeTheory.MainEquivalence

variable {k B B' C C' : Type u} [CommRing k] [CommRing B] [HopfAlgebra k B] [CommRing B']
  [HopfAlgebra k B'] [CommRing C] [HopfAlgebra k C] [CommRing C'] [HopfAlgebra k C']
  {ι : B →ₐc[k] C} {π : C →ₐc[k] B} {z : C →ₐc[k] AddMonoidAlgebra k ℤ} {ι' : B' →ₐc[k] C'}
  {π' : C' →ₐc[k] B'} {z' : C' →ₐc[k] AddMonoidAlgebra k ℤ}

/-- **Contractions go along isomorphisms** of groups. -/
theorem GroupContraction.nonempty_of_equiv (c : GroupContraction ι π z) (e : B ≃ₐc[k] B')
    (e' : C ≃ₐc[k] C') (hι : ∀ b, ι' (e b) = e' (ι b)) (hπ : ∀ a, π' (e' a) = e (π a))
    (hz : ∀ a, z' (e' a) = z a) : Nonempty (GroupContraction ι' π' z') := by
  let E (R : CommAlgCat.{u} k) := pointsPrecomp (e : B →ₐc[k] B') R
  let F (R : CommAlgCat.{u} k) := pointsPrecomp (e.symm : B' →ₐc[k] B) R
  let E' (R : CommAlgCat.{u} k) := pointsPrecomp (e' : C →ₐc[k] C') R
  let F' (R : CommAlgCat.{u} k) := pointsPrecomp (e'.symm : C' →ₐc[k] C) R
  have hF {R : CommAlgCat.{u} k} (p : Points k B' R) : F R (E R p) = p :=
    Units.ext (WithConv.ext (AlgHom.ext fun b => congrArg p.1.ofConv (e.apply_symm_apply b)))
  have hF' {R : CommAlgCat.{u} k} (p : Points k C' R) : F' R (E' R p) = p :=
    Units.ext (WithConv.ext (AlgHom.ext fun b => congrArg p.1.ofConv (e'.apply_symm_apply b)))
  have h₁ {R : CommAlgCat.{u} k} (u : Points k (AddMonoidAlgebra k ℤ) R) :
      pointsPrecomp z' R u = F' R (pointsPrecomp z R u) :=
    Units.ext (WithConv.ext (AlgHom.ext fun b => congrArg u.1.ofConv
      ((congrArg z' (e'.apply_symm_apply b)).symm.trans (hz _))))
  have h₂ {R : CommAlgCat.{u} k} (p : Points k B R) :
      pointsPrecomp π' R (F R p) = F' R (pointsPrecomp π R p) :=
    Units.ext (WithConv.ext (AlgHom.ext fun b => congrArg p.1.ofConv (e.injective
      ((e.apply_symm_apply _).trans ((congrArg π' (e'.apply_symm_apply b)).symm.trans (hπ _))))))
  have h₃ {R : CommAlgCat.{u} k} (p : Points k C R) :
      F R (pointsPrecomp ι R p) = pointsPrecomp ι' R (F' R p) :=
    Units.ext (WithConv.ext (AlgHom.ext fun b => congrArg p.1.ofConv (e'.injective
      ((hι _).symm.trans ((congrArg ι' (e.apply_symm_apply b)).trans
        (e'.apply_symm_apply _).symm)))))
  exact ⟨{
    elem := fun {R} s u p => F R (c.elem s u (E R p))
    elem_mul := fun s u v p q => by rw [map_mul, c.elem_mul, map_mul]
    pointsMap_elem := fun {R S} f s u p => congrArg (F S) (c.pointsMap_elem f s u (E R p))
    elem_one := fun p => by rw [c.elem_one, hF]
    elem_zero := fun p => by rw [c.elem_zero, h₃, ← h₂, hF]
    pointsPrecomp_elem := fun s u p => by
      rw [h₂, c.pointsPrecomp_elem, twistElement, map_mul, ← h₁, ← h₂, hF, twistElement]
    central := fun R u m => by
      have h := (c.central R u (E' R m)).map (F' R)
      rwa [hF', ← h₁] at h }⟩

end SatakeTheory.MainEquivalence

namespace MainEquivalence

open SatakeTheory.MainEquivalence

variable {k H Λ A B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] B}
  {ρ : B →ₐc[k] A} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}

/-- **A parabolic subgroup contracts onto a Levi subgroup.** -/
theorem IsLeviDatum.nonempty_groupContraction (hD : IsLeviDatum φ l π ι ρ ζ) :
    Nonempty (GroupContraction ι ρ ζ) := by
  obtain ⟨e, e', h, h', hρ⟩ := hD.exists_bialgEquiv
  refine (parabolicContraction φ l).nonempty_of_equiv e e' (fun b => ?_) hρ fun b => ?_
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact (congrArg ι (h a)).trans (h' a).symm
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact (congrArg ζ (h' a)).trans (DFunLike.congr_fun hD.comp_comp_eq a)

end MainEquivalence
