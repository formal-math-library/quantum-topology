import Canon.Lemmas.MainEquivalence.Centre.PointCharacters
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.Projectors

/-!
# The characters of a finite centre

A finite diagonalisable group over an algebraically closed field of characteristic zero is the dual
of its character group. So all characters of its points come from the character group, and all
characters of a finite centre come from the torus.

## Main results

* `SatakeTheory.MainEquivalence.exists_eq_pointCharacter`: the characters of the points.
* `SatakeTheory.MainEquivalence.exists_eq_centreCharacter`: the characters of the centre.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LanglandsStatement
open scoped MonObj

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- A point at which all characters are `1` is the unit. -/
theorem eq_one_of_forall_pointCharacter {A : Type u} [AddCommGroup A]
    {z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ hopfGroup k (AddMonoidAlgebra k A)}
    (h : ∀ χ : A, pointCharacter χ z = 1) : z = 1 := by
  refine (cancel_epi (toUnit ((Spec (.of k)).asOver (Spec (.of k))))).1
    (algHomEquivSpec.symm.injective
      (AddMonoidAlgebra.algHom_ext (fun χ => ?_) (Subsingleton.elim _ _)))
  have h' := congrArg Units.val ((h χ).trans (map_one (pointCharacter χ)).symm)
  rwa [val_pointCharacter, val_pointCharacter] at h'

variable [IsAlgClosed k] [CharZero k]

/-- **Characters of points.** The characters of the points of a finite diagonalisable group are its
characters. -/
theorem exists_eq_pointCharacter {A : Type u} [AddCommGroup A] [Finite A]
    (χ : (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ hopfGroup k (AddMonoidAlgebra k A)) →* kˣ) :
    ∃ a : A, χ = pointCharacter a := by
  let ζ := (MonoidHom.mk' (fun a : Multiplicative A => pointCharacter (k := k) a.toAdd)
    fun _ _ => pointCharacter_add _ _).flip
  have hζ : Function.Bijective ζ := ⟨(injective_iff_map_eq_one ζ).2 fun z hz =>
      eq_one_of_forall_pointCharacter fun a => DFunLike.congr_fun hz (.ofAdd a),
    fun f => (exists_pointCharacter_eq f).imp fun z hz => MonoidHom.ext fun a => hz a.toAdd⟩
  let e := MulEquiv.ofBijective ζ hζ
  refine ⟨(CommGroup.monoidHomMonoidHomEquiv (Multiplicative A) k
    (χ.comp e.symm.toMonoidHom)).toAdd, MonoidHom.ext fun z => ?_⟩
  have h := CommGroup.apply_monoidHomMonoidHomEquiv k (ζ z) (χ.comp e.symm.toMonoidHom)
  exact (congrArg χ (e.symm_apply_apply z)).symm.trans h.symm

/-- **Characters of the centre.** Each character of a finite centre comes from the torus. -/
theorem exists_eq_centreCharacter {H Λ : Type u} [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.Pinning k H Λ}
    [Finite (Λ ⧸ AddSubgroup.closure P.simpleRoots)] (χ : CentrePoints P →* kˣ) :
    ∃ x, χ = centreCharacter P x :=
  let ⟨a, ha⟩ := exists_eq_pointCharacter χ
  (QuotientAddGroup.mk_surjective a).imp fun _ hx => ha.trans (congrArg pointCharacter hx.symm)

end SatakeTheory.MainEquivalence

end
