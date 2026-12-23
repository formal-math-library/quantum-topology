import Canon.Lemmas.Links2.Proofs.StatedTangle.CornerArc
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.BandsOf
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.SkeinAlgebra
import Canon.Lemmas.Skein.ReducedStatedHom

/-!
# The two reduced stated skein algebras are isomorphic

Both definitions divide a stated skein algebra by the ideal of the bad arcs at the boundary
punctures.  The bad arcs of the two definitions agree, so the isomorphism of the stated skein
algebras descends to the quotients.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.Tangles

open Canon.Skein (StatedSkeinAlgebra ReducedStatedSkeinAlgebra IsBadArc)
open Published2.Links.MarkedSurface (puncturedOrientation)

variable {S : Canon.MarkedSurface} {R : Type*} [CommRing R] {u : Rˣ}

/-- A surface without boundary has no bad arcs. -/
theorem not_isBadArc (hS : S.boundary = ∅) (α : Canon.Skein.StatedTangle S.punctured) :
    ¬IsBadArc S α := by
  rintro ⟨⟨p, hp, ψ, -, -, -, -, he⟩, -⟩
  obtain ⟨_, ⟨e, rfl⟩, -⟩ := he.superset (mem_insert _ _)
  have := α.isTangleBand.end_boundary e.1 e.2
  exact hS.le ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 this)

/-- **The classes of the bad arcs agree.** -/
theorem image_badArcs (hS : S.IsPuncturedBordered ∨ S.boundary = ∅) :
    skeinEquiv R u S.puncturedOrientation ''
      {x | ∃ α, IsBadArc S α ∧ x = .mk S.puncturedOrientation u α} =
      Skein.StatedSkein.badArcs (.ofOther S.puncturedOrientation) R u := by
  rcases hS with hS | hS
  · ext y
    constructor
    · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
      obtain ⟨T, hT⟩ := exists_isThickening α
      exact ⟨T, (Published2.Links.StatedTangle.exists_isBadArc_iff hS hT.isBandsOf.represents).1
        ⟨α, hα, .refl _⟩, skeinEquiv_mk hT.represents⟩
    · rintro ⟨T, hT, rfl⟩
      obtain ⟨α, hα⟩ := Published2.Links.StatedTangle.exists_represents_left T
      obtain ⟨β, hβ, hi⟩ := (Published2.Links.StatedTangle.exists_isBadArc_iff hS hα).2 hT
      exact ⟨_, ⟨β, hβ, rfl⟩, skeinEquiv_mk ((represents_iff S.puncturedOrientation).2
        (hα.of_isotopic hi (.refl _)))⟩
  · rw [eq_empty_of_forall_notMem (s := {x | ∃ α, IsBadArc S α ∧ x =
      StatedSkeinAlgebra.mk (R := R) S.puncturedOrientation u α}) fun x ⟨α, hα, _⟩ =>
        not_isBadArc hS α hα, image_empty]
    refine (eq_empty_of_forall_notMem ?_).symm
    rintro _ ⟨T, ⟨T₀, ⟨ψ, -, hψ, -⟩, -⟩, -⟩
    refine Skein.not_isOrientedCorner_of_boundary_eq_empty _ (eq_empty_of_forall_notMem
      fun x hx => ?_) ψ hψ
    exact hS.le ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hx)

variable (S R u)

/-- The homomorphism to the official reduced algebra. -/
def toReduced : StatedSkeinAlgebra (R := R) S.puncturedOrientation u →ₐ[R]
    Skein.ReducedStatedSkein (.ofOther S.puncturedOrientation) R u :=
  (Skein.ReducedStatedSkein.ofStatedSkein _ R u).comp
    (skeinEquiv R u S.puncturedOrientation).toAlgHom

/-- The homomorphism to the reduced algebra of the proofs. -/
def ofReduced : Skein.StatedSkein (.ofOther S.puncturedOrientation) R u →ₐ[R]
    ReducedStatedSkeinAlgebra (R := R) S u :=
  (ReducedStatedSkeinAlgebra.quotientMap S u).comp
    (skeinEquiv R u S.puncturedOrientation).symm.toAlgHom

variable {S R u}

/-- The value of the homomorphism to the official reduced algebra. -/
theorem toReduced_apply (x : StatedSkeinAlgebra (R := R) S.puncturedOrientation u) :
    toReduced S R u x = Skein.ReducedStatedSkein.ofStatedSkein _ R u
      (skeinEquiv R u S.puncturedOrientation x) :=
  rfl

/-- The homomorphism to the official reduced algebra undoes the inverse of the isomorphism. -/
theorem toReduced_symm (x : Skein.StatedSkein (.ofOther S.puncturedOrientation) R u) :
    toReduced S R u ((skeinEquiv R u S.puncturedOrientation).symm x) =
      Skein.ReducedStatedSkein.ofStatedSkein _ R u x :=
  congrArg (Skein.ReducedStatedSkein.ofStatedSkein _ R u)
    ((skeinEquiv R u S.puncturedOrientation).apply_symm_apply x)

/-- The homomorphism to the reduced algebra of the proofs undoes the isomorphism. -/
theorem ofReduced_skeinEquiv (x : StatedSkeinAlgebra (R := R) S.puncturedOrientation u) :
    ofReduced S R u (skeinEquiv R u S.puncturedOrientation x) =
      ReducedStatedSkeinAlgebra.quotientMap S u x :=
  congrArg (ReducedStatedSkeinAlgebra.quotientMap S u)
    ((skeinEquiv R u S.puncturedOrientation).symm_apply_apply x)

/-- The relations of the reduced algebra of the proofs hold in the official one. -/
theorem toReduced_eq (hS : S.IsPuncturedBordered ∨ S.boundary = ∅)
    ⦃x y : StatedSkeinAlgebra (R := R) S.puncturedOrientation u⦄
    (h : Canon.Skein.badArcRelation S u x y) : toReduced S R u x = toReduced S R u y := by
  obtain ⟨h, rfl⟩ := h
  rw [map_zero]
  exact (RingCon.eq _).2 ((TwoSidedIdeal.mem_iff _ _).1 (TwoSidedIdeal.subset_span
    ((image_badArcs hS).subset (mem_image_of_mem _ h))))

/-- The relations of the official reduced algebra hold in the one of the proofs. -/
theorem ringCon_le_ker (hS : S.IsPuncturedBordered ∨ S.boundary = ∅) :
    (TwoSidedIdeal.span (Skein.StatedSkein.badArcs (.ofOther S.puncturedOrientation) R u)).ringCon ≤
      RingCon.ker (ofReduced S R u).toRingHom := fun x y hxy => by
  have hle : TwoSidedIdeal.span
      (Skein.StatedSkein.badArcs (.ofOther S.puncturedOrientation) R u) ≤
      TwoSidedIdeal.ker (ofReduced S R u).toRingHom := by
    rw [TwoSidedIdeal.span_le, ← image_badArcs hS]
    rintro _ ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    exact (TwoSidedIdeal.mem_ker _).2
      ((ofReduced_skeinEquiv _).trans (ReducedStatedSkeinAlgebra.mk_eq_zero S hα))
  have h1 := (TwoSidedIdeal.mem_ker _).1 (hle ((TwoSidedIdeal.rel_iff _ x y).1 hxy))
  rw [map_sub, sub_eq_zero] at h1
  exact h1

/-- The homomorphism between the reduced algebras. -/
def reducedHom (hS : S.IsPuncturedBordered ∨ S.boundary = ∅) :
    ReducedStatedSkeinAlgebra (R := R) S u →ₐ[R]
      Skein.ReducedStatedSkein (.ofOther S.puncturedOrientation) R u :=
  RingQuot.liftAlgHom R ⟨toReduced S R u, toReduced_eq hS⟩

/-- The homomorphism at the class of an element of the stated skein algebra. -/
theorem reducedHom_quotientMap (hS : S.IsPuncturedBordered ∨ S.boundary = ∅)
    (x : StatedSkeinAlgebra (R := R) S.puncturedOrientation u) :
    reducedHom hS (ReducedStatedSkeinAlgebra.quotientMap S u x) = toReduced S R u x :=
  RingQuot.liftAlgHom_mkAlgHom_apply R _ (toReduced_eq hS) x

/-- The homomorphism back. -/
def reducedInv (hS : S.IsPuncturedBordered ∨ S.boundary = ∅) :
    Skein.ReducedStatedSkein (.ofOther S.puncturedOrientation) R u →ₐ[R]
      ReducedStatedSkeinAlgebra (R := R) S u :=
  RingCon.liftₐ _ (ofReduced S R u) (ringCon_le_ker hS)

/-- One composite is the identity. -/
theorem reducedHom_comp_reducedInv (hS : S.IsPuncturedBordered ∨ S.boundary = ∅) :
    (reducedHom (R := R) (u := u) hS).comp (reducedInv hS) = AlgHom.id R _ :=
  AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := RingCon.mk'_surjective _ x
    exact (reducedHom_quotientMap hS _).trans (toReduced_symm x)

/-- The other composite is the identity. -/
theorem reducedInv_comp_reducedHom (hS : S.IsPuncturedBordered ∨ S.boundary = ∅) :
    (reducedInv hS).comp (reducedHom (R := R) (u := u) hS) = AlgHom.id R _ :=
  RingQuot.ringQuot_ext' R _ _ (AlgHom.ext fun x =>
    (congrArg (reducedInv hS) (reducedHom_quotientMap hS x)).trans (ofReduced_skeinEquiv x))

/-- **The reduced stated skein algebras are isomorphic.** -/
def reducedSkeinEquiv (hS : S.IsPuncturedBordered ∨ S.boundary = ∅) :
    ReducedStatedSkeinAlgebra (R := R) S u ≃ₐ[R]
      Skein.ReducedStatedSkein (.ofOther S.puncturedOrientation) R u :=
  AlgEquiv.ofAlgHom (reducedHom hS) (reducedInv hS) (reducedHom_comp_reducedInv hS)
    (reducedInv_comp_reducedHom hS)

/-- The isomorphism is the homomorphism. -/
theorem reducedSkeinEquiv_apply (hS : S.IsPuncturedBordered ∨ S.boundary = ∅)
    (x : ReducedStatedSkeinAlgebra (R := R) S u) : reducedSkeinEquiv hS x = reducedHom hS x :=
  rfl

/-- **The isomorphism on classes of tangles.** -/
theorem reducedSkeinEquiv_mk (hS : S.IsPuncturedBordered ∨ S.boundary = ∅)
    {α : Canon.Skein.StatedTangle S.punctured} {T : Skein.StatedSurfaceTangle (𝓡∂ 2) S.punctured}
    (h : Represents α T) : reducedSkeinEquiv hS (ReducedStatedSkeinAlgebra.mk S u α) =
      Skein.ReducedStatedSkein.ofStatedSkein (.ofOther S.puncturedOrientation) R u
        (.mk (.ofOther S.puncturedOrientation) R u T) := by
  rw [reducedSkeinEquiv_apply, ← skeinEquiv_mk h, ← toReduced_apply]
  exact reducedHom_quotientMap hS (.mk S.puncturedOrientation u α)

end Published3.Links.Tangles
