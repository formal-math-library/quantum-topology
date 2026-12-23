import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.ChainFactorization.ClassicalCharacterVariety
import Canon.CharacterVariety.Character
import Canon.CharacterVariety.CharRing
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup
import Canon.Skein.CharacterVariety.RepresentationIdeal
import Canon.Skein.Graph.SkeinAlgebra

/-!
# The universal representation rings of a group in `SL₂` agree

The library has three forms of the coordinate ring of the representations of a group in `SL₂`.
`CharacterVariety.RepRing k Γ` and `Skein.SLRepRing k n Γ` have one generic matrix for every
element of the group; for `n = 2` they are quotients of one polynomial ring by the same ideal.
`ChainFactorization.ClassicalCharacterVariety.RepRing H g` is the ring of functions on the
representations of the group of a closed surface of genus `g` in the affine group with the
functions `H`; for `SL₂` it is the ring `CharacterVariety.RepRing ℂ` of the surface group.  The
characters of the representations in `SL₂(ℂ)` are those of `Skein.slCharacter`.

## Main statements

* `SharedLemmasB.span_repRelations`: the two ideals are equal.
* `SharedLemmasB.existsUnique_repRing_equiv_slRepRing`: the first two rings agree.
* `SharedLemmasB.existsUnique_repRing_equiv_surfaceGroup`: the first and the third ring agree for a
  surface group.
* `SharedLemmasB.characterSet_eq_range_slCharacter`: the two forms of the characters agree.
-/

open Matrix CharacterVariety AffineGroup
open scoped commutatorElement

noncomputable section

namespace SharedLemmasB

section Polynomials

variable (k : Type*) [CommRing k] (Γ : Type*) [Group Γ]

/-- **The relations.** The entries of `X(γ) X(δ) - X(γ δ)` and the elements `det X(γ) - 1`
generate the ideal that the entries of `X(γ δ) - X(γ) X(δ)` and the same elements generate. -/
theorem span_repRelations : Ideal.span (repRelations k Γ) = Skein.slRepIdeal k 2 Γ := by
  have key : ∀ γ δ i j, (MvPolynomial.X (γ * δ, i, j) : MvPolynomial (Γ × Fin 2 × Fin 2) k) -
      ∑ l, MvPolynomial.X (γ, i, l) * MvPolynomial.X (δ, l, j) =
      -(genericMatrix k Γ γ * genericMatrix k Γ δ - genericMatrix k Γ (γ * δ)) i j := by
    intro γ δ i j
    rw [Matrix.sub_apply, Matrix.mul_apply, neg_sub]
    rfl
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro p (⟨γ, δ, i, j, rfl⟩ | ⟨γ, rfl⟩)
    · exact (Ideal.neg_mem_iff _).1
        (Ideal.subset_span (Or.inl ⟨γ, δ, i, j, (key γ δ i j).symm⟩))
    · exact Ideal.subset_span (Or.inr ⟨γ, rfl⟩)
  · rintro p (⟨γ, δ, i, j, rfl⟩ | ⟨γ, rfl⟩)
    · rw [key]
      exact (Ideal.neg_mem_iff _).2 (Ideal.subset_span (Or.inl ⟨γ, δ, i, j, rfl⟩))
    · exact Ideal.subset_span (Or.inr ⟨γ, rfl⟩)

/-- **The representation rings of a group.** The ring `CharacterVariety.RepRing k Γ` is the ring
`Skein.SLRepRing k 2 Γ`: there is exactly one isomorphism of algebras that carries the universal
matrix of every element `γ` to the matrix of the classes of the indeterminates `x (γ, i, j)`. -/
theorem existsUnique_repRing_equiv_slRepRing :
    ∃! e : RepRing k Γ ≃ₐ[k] Skein.SLRepRing k 2 Γ, ∀ γ i j,
      e (RepRing.univMatrix k Γ γ i j) =
        Ideal.Quotient.mk (Skein.slRepIdeal k 2 Γ) (MvPolynomial.X (γ, i, j)) := by
  refine ⟨Ideal.quotientEquivAlgOfEq k (span_repRelations k Γ), fun γ i j => rfl, ?_⟩
  intro e he
  have h : e.toAlgHom = (Ideal.quotientEquivAlgOfEq k (span_repRelations k Γ)).toAlgHom :=
    RepRing.algHom_ext_univMatrix k Γ fun γ => Matrix.ext fun i j => he γ i j
  exact AlgEquiv.ext fun x => DFunLike.congr_fun h x

/-- **Characters.** The set of the `SL₂(ℂ)`-characters of a group consists of the functions
`Skein.slCharacter` of its representations. -/
theorem characterSet_eq_range_slCharacter :
    characterSet Γ =
      Set.range fun ρ : Γ →* Matrix.SpecialLinearGroup (Fin 2) ℂ => Skein.slCharacter ρ :=
  rfl

end Polynomials

section SurfaceGroups

open HopfAlgebra SpecialLinearFunctions ChainFactorization ClassicalCharacterVariety

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The matrix of a point of `SL₂` has determinant one. -/
theorem det_mapMatrix_generic (p : Points ℂ (SpecialLinearFunctions ℂ 2) A) :
    (p.hom.mapMatrix (generic ℂ 2)).det = 1 := by
  rw [← AlgHom.map_det, det_generic, map_one]

/-- The matrix of a product of points is the product of the matrices. -/
theorem mapMatrix_mul_hom (p q : Points ℂ (SpecialLinearFunctions ℂ 2) A) :
    (p * q).hom.mapMatrix (generic ℂ 2) =
      p.hom.mapMatrix (generic ℂ 2) * q.hom.mapMatrix (generic ℂ 2) := by
  ext i j
  have h : Bialgebra.comulAlgHom ℂ (SpecialLinearFunctions ℂ 2) (entry ℂ 2 i j) =
    comulAlg ℂ 2 (entry ℂ 2 i j) := rfl
  rw [Matrix.mul_apply]
  show (p * q).hom (entry ℂ 2 i j) = ∑ l, p.hom (entry ℂ 2 i l) * q.hom (entry ℂ 2 l j)
  rw [Points.mul_hom, AlgHom.comp_apply, AlgHom.comp_apply, h, comulAlg_entry]
  simp

/-- The points of `SL₂` with values in a commutative algebra `A`, given by the coordinate ring of
`SL₂`, are the matrices of determinant one with entries in `A`. -/
def slPointsEquiv :
    Points ℂ (SpecialLinearFunctions ℂ 2) A ≃* Matrix.SpecialLinearGroup (Fin 2) A where
  toFun p := ⟨p.hom.mapMatrix (generic ℂ 2), det_mapMatrix_generic p⟩
  invFun N := Points.of (lift N.1 N.2)
  left_inv p := Points.ext fun x => DFunLike.congr_fun
    (algHom_ext fun i j => lift_entry _ (det_mapMatrix_generic p) i j :
      lift _ (det_mapMatrix_generic p) = p.hom) x
  right_inv N := Subtype.ext (Matrix.ext fun i j => lift_entry N.1 N.2 i j)
  map_mul' p q := Subtype.ext (mapMatrix_mul_hom p q)

variable (g : ℕ)

/-- The relator of the surface group is the product of the commutators of the generators. -/
theorem lift_relator {G : Type*} [Group G] (ρ : Fin g ⊕ Fin g → G) :
    FreeGroup.lift ρ (SurfaceGroup.relator g) = commutatorProduct ρ := by
  have h : SurfaceGroup.relator g =
      commutatorProduct (FreeGroup.of : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g)) := rfl
  rw [h, map_commutatorProduct]
  simp

/-- The tautological representation of the surface group in the ring of functions on its
representations. -/
def surfaceRep : SurfaceGroup g →*
    Matrix.SpecialLinearGroup (Fin 2)
      (ClassicalCharacterVariety.RepRing (SpecialLinearFunctions ℂ 2) g) :=
  PresentedGroup.toGroup (f := fun i => slPointsEquiv (repPoint (SpecialLinearFunctions ℂ 2) g i))
    (by
      rintro _ rfl
      rw [lift_relator]
      have h := map_commutatorProduct
        (slPointsEquiv (A := ClassicalCharacterVariety.RepRing (SpecialLinearFunctions ℂ 2)
          g)).toMonoidHom (repPoint (SpecialLinearFunctions ℂ 2) g)
      rw [commutatorProduct_repPoint, map_one] at h
      exact h.symm)

/-- The tautological representation takes each generator to its matrix of coordinate functions. -/
theorem surfaceRep_of (i : Fin g ⊕ Fin g) :
    surfaceRep g (PresentedGroup.of i) =
      slPointsEquiv (repPoint (SpecialLinearFunctions ℂ 2) g i) :=
  PresentedGroup.toGroup.of _

/-- The generators of the surface group satisfy its relation. -/
theorem commutatorProduct_of :
    commutatorProduct (PresentedGroup.of : Fin g ⊕ Fin g → SurfaceGroup g) = 1 := by
  rw [← lift_relator]
  have h : FreeGroup.lift (PresentedGroup.of : Fin g ⊕ Fin g → SurfaceGroup g) =
      PresentedGroup.mk {SurfaceGroup.relator g} :=
    FreeGroup.ext_hom _ _ fun i => FreeGroup.lift_apply_of
  rw [h]
  exact PresentedGroup.one_of_mem (rels := {SurfaceGroup.relator g}) rfl

/-- Algebra maps out of the ring of functions on the representations of a surface agree when they
agree at the entries of the tautological matrices. -/
theorem repRing_ext {B : Type*} [CommRing B] [Algebra ℂ B]
    {φ ψ : ClassicalCharacterVariety.RepRing (SpecialLinearFunctions ℂ 2) g →ₐ[ℂ] B}
    (h : ∀ i a b, φ ((repPoint (SpecialLinearFunctions ℂ 2) g i).hom (entry ℂ 2 a b)) =
      ψ ((repPoint (SpecialLinearFunctions ℂ 2) g i).hom (entry ℂ 2 a b))) : φ = ψ := by
  have h' : ∀ i, φ.comp (repPoint (SpecialLinearFunctions ℂ 2) g i).hom =
      ψ.comp (repPoint (SpecialLinearFunctions ℂ 2) g i).hom := fun i =>
    algHom_ext fun a b => h i a b
  exact (AlgHom.cancel_right (Ideal.Quotient.mkₐ_surjective ℂ
      (relationIdeal (SpecialLinearFunctions ℂ 2) g) :
    Function.Surjective (ClassicalCharacterVariety.RepRing.mk (SpecialLinearFunctions ℂ 2) g))).1
    (PiTensorProduct.algHom_ext fun i => AlgHom.ext fun x => DFunLike.congr_fun (h' i) x)

/-- **The representation rings of a surface group.** For the group of the closed surface of genus
`g`, the ring `CharacterVariety.RepRing ℂ` is the ring of functions on the representations in
`SL₂` of `ChainFactorization.ClassicalCharacterVariety`: there is exactly one isomorphism of
algebras that carries the universal matrices of the standard generators to the matrices of the
tautological points. -/
theorem existsUnique_repRing_equiv_surfaceGroup :
    ∃! e : CharacterVariety.RepRing ℂ (SurfaceGroup g) ≃ₐ[ℂ]
        ClassicalCharacterVariety.RepRing (SpecialLinearFunctions ℂ 2) g,
      ∀ i a b, e (RepRing.univMatrix ℂ (SurfaceGroup g) (PresentedGroup.of i) a b) =
        (repPoint (SpecialLinearFunctions ℂ 2) g i).hom (entry ℂ 2 a b) := by
  have ext1 : ∀ {B : Type} [CommRing B] [Algebra ℂ B]
      {φ ψ : CharacterVariety.RepRing ℂ (SurfaceGroup g) →ₐ[ℂ] B},
      (∀ i a b, φ (RepRing.univMatrix ℂ (SurfaceGroup g) (PresentedGroup.of i) a b) =
        ψ (RepRing.univMatrix ℂ (SurfaceGroup g) (PresentedGroup.of i) a b)) → φ = ψ := by
    intro B _ _ φ ψ h
    have hom : (Matrix.SpecialLinearGroup.map φ.toRingHom).comp (RepRing.univRep ℂ _) =
        (Matrix.SpecialLinearGroup.map ψ.toRingHom).comp (RepRing.univRep ℂ _) :=
      PresentedGroup.ext fun i => Subtype.ext (Matrix.ext fun a b => h i a b)
    exact RepRing.algHom_ext_univMatrix ℂ _ fun γ =>
      congrArg Subtype.val (DFunLike.congr_fun hom γ)
  let ρ : Fin g ⊕ Fin g → Points ℂ (SpecialLinearFunctions ℂ 2)
      (CharacterVariety.RepRing ℂ (SurfaceGroup g)) := fun i =>
    slPointsEquiv.symm (RepRing.univRep ℂ (SurfaceGroup g) (PresentedGroup.of i))
  have hρ : commutatorProduct ρ = 1 := by
    have h := map_commutatorProduct (slPointsEquiv.symm.toMonoidHom.comp
      (RepRing.univRep ℂ (SurfaceGroup g))) PresentedGroup.of
    rw [commutatorProduct_of, map_one] at h
    exact h.symm
  have hF : ∀ i a b, RepRing.liftHom (surfaceRep g)
      (RepRing.univMatrix ℂ (SurfaceGroup g) (PresentedGroup.of i) a b) =
      (repPoint (SpecialLinearFunctions ℂ 2) g i).hom (entry ℂ 2 a b) := by
    intro i a b
    have h := congrFun (congrFun (RepRing.map_liftHom_univMatrix (k := ℂ) (surfaceRep g)
      (PresentedGroup.of i)) a) b
    rw [surfaceRep_of] at h
    exact h
  have hG : ∀ i a b, repLift ρ hρ
      ((repPoint (SpecialLinearFunctions ℂ 2) g i).hom (entry ℂ 2 a b)) =
      RepRing.univMatrix ℂ (SurfaceGroup g) (PresentedGroup.of i) a b := by
    intro i a b
    have h := congrArg (fun p => p.hom (entry ℂ 2 a b)) (map_framedLift_universalPoint ρ i)
    exact h.trans (lift_entry _ (RepRing.univRep ℂ _ (PresentedGroup.of i)).2 a b)
  refine ⟨AlgEquiv.ofAlgHom (RepRing.liftHom (surfaceRep g)) (repLift ρ hρ)
    (repRing_ext g fun i a b => ?_) (ext1 fun i a b => ?_), hF, ?_⟩
  · rw [AlgHom.comp_apply, hG, hF, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, hF, hG, AlgHom.id_apply]
  · intro e he
    have h : e.toAlgHom = RepRing.liftHom (surfaceRep g) :=
      ext1 fun i a b => (he i a b).trans (hF i a b).symm
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x

end SurfaceGroups

end SharedLemmasB
