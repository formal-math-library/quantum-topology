import Canon.Lemmas.Port.Notions.CharacterVariety.Representation
import Mathlib.GroupTheory.PresentedGroup

/-!
# The representation ring of a one-relator group in coordinates

For a word `r` in the free group on a type `σ` and a field `k` the representations of `⟨σ | r⟩`
over `k`-algebras are the zeros of an ideal of the polynomial ring in the entries of one matrix for
every generator: the equations `det = 1` and the entries of the relator matrix minus those of the
identity. Over `ℂ` the quotient is the representation ring of the group.
-/

open Matrix MvPolynomial
open scoped MatrixGroups

namespace Port.CharacterVariety.Relator

universe u v w

variable (k : Type w) [Field k] (σ : Type u)

/-- Polynomials in the entries of one `2 × 2` matrix for every generator. -/
abbrev EntryRing : Type max u w := MvPolynomial (σ × Fin 2 × Fin 2) k

variable {σ}

/-- The matrix of indeterminates of a generator. -/
noncomputable def entryMatrix (i : σ) : Matrix (Fin 2) (Fin 2) (EntryRing k σ) :=
  Matrix.of fun a b => X (i, a, b)

variable (σ) in
/-- The equations saying that all determinants are `1`. -/
noncomputable def detIdeal : Ideal (EntryRing k σ) :=
  Ideal.span (Set.range fun i : σ => (entryMatrix k i).det - 1)

/-- The tuple of generic matrices of determinant `1`. -/
noncomputable def genericTuple (i : σ) : SL(2, EntryRing k σ ⧸ detIdeal k σ) :=
  ⟨(Ideal.Quotient.mk (detIdeal k σ)).mapMatrix (entryMatrix k i), by
    rw [← RingHom.map_det, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (detIdeal k σ)), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨i, rfl⟩⟩

/-- A polynomial representing an entry of the matrix of a word in the generic tuple. -/
noncomputable def wordLift (r : FreeGroup σ) (a b : Fin 2) : EntryRing k σ :=
  Function.surjInv Ideal.Quotient.mk_surjective
    ((FreeGroup.lift (genericTuple k) r : Matrix (Fin 2) (Fin 2) (EntryRing k σ ⧸ detIdeal k σ))
      a b)

/-- The ideal of the representations of `⟨σ | r⟩` in the ring of matrix entries. -/
noncomputable def relatorIdeal (r : FreeGroup σ) : Ideal (EntryRing k σ) :=
  detIdeal k σ ⊔ Ideal.span (Set.range fun p : Fin 2 × Fin 2 =>
    wordLift k r p.1 p.2 - (1 : Matrix (Fin 2) (Fin 2) (EntryRing k σ)) p.1 p.2)

variable {R : Type v} [CommRing R] [Algebra k R]

/-- The point of the space of matrix entries given by a tuple in `SL₂`. -/
noncomputable def evalTuple (ρ : σ → SL(2, R)) : EntryRing k σ →ₐ[k] R :=
  aeval fun x : σ × Fin 2 × Fin 2 => (ρ x.1 : Matrix (Fin 2) (Fin 2) R) x.2.1 x.2.2

variable {k}

@[simp]
theorem evalTuple_X (ρ : σ → SL(2, R)) (i : σ) (a b : Fin 2) :
    evalTuple k ρ (X (i, a, b)) = (ρ i : Matrix (Fin 2) (Fin 2) R) a b := by
  simp [evalTuple]

theorem evalTuple_entryMatrix (ρ : σ → SL(2, R)) (i : σ) :
    (evalTuple k ρ).mapMatrix (entryMatrix k i) = (ρ i : Matrix (Fin 2) (Fin 2) R) := by
  ext a b
  exact evalTuple_X ρ i a b

theorem detIdeal_le_ker (ρ : σ → SL(2, R)) : detIdeal k σ ≤ RingHom.ker (evalTuple k ρ) := by
  rw [detIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, AlgHom.map_det, evalTuple_entryMatrix,
    (ρ i).2, sub_self]

/-- The point of the product of copies of `SL₂` given by a tuple. -/
noncomputable def evalQuotient (ρ : σ → SL(2, R)) : EntryRing k σ ⧸ detIdeal k σ →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (evalTuple k ρ) fun _ h => detIdeal_le_ker ρ h

theorem map_evalQuotient_genericTuple (ρ : σ → SL(2, R)) (i : σ) :
    Matrix.SpecialLinearGroup.map
      (evalQuotient (k := k) ρ : EntryRing k σ ⧸ detIdeal k σ →+* R) (genericTuple k i) = ρ i := by
  ext a b
  change evalQuotient (k := k) ρ (Ideal.Quotient.mk _ (X (i, a, b))) = _
  exact (Ideal.Quotient.lift_mk _ _ _).trans (evalTuple_X ρ i a b)

/-- A tuple evaluates the lifted entries of a word to the entries of its word matrix. -/
theorem evalTuple_wordLift (ρ : σ → SL(2, R)) (r : FreeGroup σ) (a b : Fin 2) :
    evalTuple k ρ (wordLift k r a b) =
      (FreeGroup.lift ρ r : Matrix (Fin 2) (Fin 2) R) a b := by
  have h : (Matrix.SpecialLinearGroup.map
      (evalQuotient (k := k) ρ : EntryRing k σ ⧸ detIdeal k σ →+* R)).comp
        (FreeGroup.lift (genericTuple k)) = FreeGroup.lift ρ := by
    ext i : 1
    simp [map_evalQuotient_genericTuple]
  rw [← h]
  change _ = evalQuotient (k := k) ρ _
  rw [← Function.surjInv_eq Ideal.Quotient.mk_surjective
    ((FreeGroup.lift (genericTuple k) r : Matrix (Fin 2) (Fin 2) (EntryRing k σ ⧸ detIdeal k σ))
      a b)]
  exact (Ideal.Quotient.lift_mk _ _ _).symm

/-- A tuple satisfying the relator kills the ideal of the representations. -/
theorem relatorIdeal_le_ker {r : FreeGroup σ} {ρ : σ → SL(2, R)}
    (h : FreeGroup.lift ρ r = 1) : relatorIdeal k r ≤ RingHom.ker (evalTuple k ρ) := by
  refine sup_le (detIdeal_le_ker ρ) (Ideal.span_le.2 ?_)
  rintro _ ⟨⟨a, b⟩, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, evalTuple_wordLift, h, sub_eq_zero]
  by_cases hab : a = b <;> simp [Matrix.one_apply, hab]

/-- The tuple of `SL₂` matrices of a point killing the determinant equations. -/
noncomputable def pointTuple (φ : EntryRing k σ →ₐ[k] R) (hφ : detIdeal k σ ≤ RingHom.ker φ)
    (i : σ) : SL(2, R) :=
  ⟨φ.mapMatrix (entryMatrix k i), by
    have h : φ ((entryMatrix k i).det - 1) = 0 := hφ (Ideal.subset_span ⟨i, rfl⟩)
    rwa [map_sub, map_one, AlgHom.map_det, sub_eq_zero] at h⟩

/-- A point killing the determinant equations is the evaluation at its tuple. -/
theorem evalTuple_pointTuple (φ : EntryRing k σ →ₐ[k] R) (hφ : detIdeal k σ ≤ RingHom.ker φ) :
    evalTuple k (pointTuple φ hφ) = φ :=
  MvPolynomial.algHom_ext fun x => evalTuple_X _ x.1 x.2.1 x.2.2

theorem detIdeal_le_relatorIdeal (r : FreeGroup σ) : detIdeal k σ ≤ relatorIdeal k r :=
  le_sup_left

/-- At a point of the ideal of the representations the relator matrix is the identity. -/
theorem lift_pointTuple_eq_one {r : FreeGroup σ} (φ : EntryRing k σ →ₐ[k] R)
    (hφ : relatorIdeal k r ≤ RingHom.ker φ) :
    FreeGroup.lift (pointTuple φ ((detIdeal_le_relatorIdeal r).trans hφ)) r = 1 := by
  ext a b
  have h : φ (wordLift k r a b - (1 : Matrix (Fin 2) (Fin 2) (EntryRing k σ)) a b) = 0 :=
    hφ (Ideal.mem_sup_right (Ideal.subset_span ⟨(a, b), rfl⟩))
  rw [← evalTuple_pointTuple φ ((detIdeal_le_relatorIdeal r).trans hφ), map_sub,
    evalTuple_wordLift, sub_eq_zero] at h
  refine h.trans ?_
  by_cases hab : a = b <;> simp [Matrix.one_apply, hab]

variable (r : FreeGroup σ)

/-- The representations of the generators in the coordinate ring of the one-relator group. -/
noncomputable def quotientTuple : σ → SL(2, EntryRing ℂ σ ⧸ relatorIdeal ℂ r) :=
  pointTuple (Ideal.Quotient.mkₐ ℂ _)
    ((detIdeal_le_relatorIdeal r).trans (le_of_eq Ideal.mk_ker.symm))

theorem lift_quotientTuple : FreeGroup.lift (quotientTuple r) r = 1 :=
  lift_pointTuple_eq_one _ (le_of_eq Ideal.mk_ker.symm)

/-- The representation of the one-relator group over the quotient ring. -/
noncomputable def quotientRepresentation :
    PresentedGroup {r} →* SL(2, EntryRing ℂ σ ⧸ relatorIdeal ℂ r) :=
  PresentedGroup.toGroup (f := quotientTuple r) (by simp [lift_quotientTuple r])

/-- The universal representation at the generators. -/
noncomputable def universalTuple (i : σ) : SL(2, representationRing (PresentedGroup {r})) :=
  universalRepresentation (PresentedGroup {r}) (PresentedGroup.of i)

theorem lift_universalTuple : FreeGroup.lift (universalTuple r) r = 1 := by
  have h : FreeGroup.lift (universalTuple r) =
      (universalRepresentation (PresentedGroup {r})).comp (PresentedGroup.mk {r}) := by
    ext i : 1
    simp [universalTuple, PresentedGroup.of]
  rw [h, MonoidHom.comp_apply, PresentedGroup.one_of_mem (Set.mem_singleton r), map_one]

/-- The coordinate description maps to the representation ring. -/
noncomputable def toRepresentationRing :
    EntryRing ℂ σ ⧸ relatorIdeal ℂ r →ₐ[ℂ] representationRing (PresentedGroup {r}) :=
  Ideal.Quotient.liftₐ _ (evalTuple ℂ (universalTuple r)) fun _ h =>
    relatorIdeal_le_ker (lift_universalTuple r) h

theorem toRepresentationRing_mk (f : EntryRing ℂ σ) :
    toRepresentationRing r (Ideal.Quotient.mk _ f) = evalTuple ℂ (universalTuple r) f :=
  Ideal.Quotient.lift_mk _ _ _

theorem map_toRepresentationRing_quotientRepresentation (g : PresentedGroup {r}) :
    Matrix.SpecialLinearGroup.map (toRepresentationRing r :
        EntryRing ℂ σ ⧸ relatorIdeal ℂ r →+* representationRing (PresentedGroup {r}))
      (quotientRepresentation r g) = universalRepresentation (PresentedGroup {r}) g := by
  refine DFunLike.congr_fun (f := (Matrix.SpecialLinearGroup.map _).comp (quotientRepresentation r))
    (g := universalRepresentation _) (PresentedGroup.ext fun i => ?_) g
  ext a b
  rw [MonoidHom.comp_apply, quotientRepresentation, PresentedGroup.toGroup.of]
  change toRepresentationRing r (Ideal.Quotient.mk _ (X (i, a, b))) = _
  rw [toRepresentationRing_mk, evalTuple_X]
  rfl

/-- The representation ring of a one-relator group is the quotient of the ring of entries of its
generators by the relator ideal. -/
noncomputable def representationRingEquiv :
    representationRing (PresentedGroup {r}) ≃ₐ[ℂ] EntryRing ℂ σ ⧸ relatorIdeal ℂ r :=
  AlgEquiv.ofAlgHom (evalRepresentation (quotientRepresentation r)) (toRepresentationRing r)
    (Ideal.Quotient.algHom_ext _ <| MvPolynomial.algHom_ext fun ⟨i, a, b⟩ => by
      change evalRepresentation (quotientRepresentation r)
        (toRepresentationRing r (Ideal.Quotient.mk _ (X (i, a, b)))) = _
      rw [toRepresentationRing_mk, evalTuple_X, universalTuple, quotientRepresentation]
      refine (evalRepresentation_universalMatrix _ _ a b).trans ?_
      rw [PresentedGroup.toGroup.of]
      rfl)
    (Ideal.Quotient.algHom_ext _ <| MvPolynomial.algHom_ext fun ⟨g, a, b⟩ => by
      change toRepresentationRing r (evalRepresentation (quotientRepresentation r)
        (universalMatrix (PresentedGroup {r}) g a b)) = _
      rw [evalRepresentation_universalMatrix]
      exact congrFun (congrFun (congrArg Subtype.val
        (map_toRepresentationRing_quotientRepresentation r g)) a) b)

end Port.CharacterVariety.Relator
