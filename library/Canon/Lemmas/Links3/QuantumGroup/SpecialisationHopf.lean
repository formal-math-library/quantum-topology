import Canon.Lemmas.Checks.QuantumGroup.IntegralHopf
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecialization

/-!
# The specialisation of the De Concini–Kac form as a base change

The specialisation of the De Concini–Kac form at `v = ζ` is the base change of the form along the
homomorphism from the Laurent polynomials to the field that sends `v` to `ζ`.
-/

noncomputable section

open QuantumGroup QuantumGroup.Uq TensorProduct

namespace Published3.DeConciniKac

variable {I : Type*} (k : Type*) [Field k] (C : CartanDatum I) (ζ : kˣ)

/-- The reduction of the De Concini–Kac form is linear over the Laurent polynomials, which act on
the specialisation by their values at `ζ`. -/
def reduction :
    letI := fieldSpecializationAlgebra k k ζ
    letI : Algebra (laurentSubalgebra k k) (deConciniKacSpecialization k C ζ) :=
      Algebra.compHom _ (algebraMap (laurentSubalgebra k k) k)
    deConciniKacForm k k (RootDatum.rootLattice C) →ₐ[laurentSubalgebra k k]
      deConciniKacSpecialization k C ζ :=
  letI := fieldSpecializationAlgebra k k ζ
  letI : Algebra (laurentSubalgebra k k) (deConciniKacSpecialization k C ζ) :=
    Algebra.compHom _ (algebraMap (laurentSubalgebra k k) k)
  { toRingHom := (deConciniKacSpecialization.mk k C ζ).toRingHom
    commutes' := fun c => deConciniKacSpecialization.mk_scalar k C ζ c }

/-- In the base change along `v ↦ ζ` a Laurent polynomial is its value at `ζ`. -/
theorem includeRight_algebraMap (c : laurentSubalgebra k k) :
    letI := fieldSpecializationAlgebra k k ζ
    (Algebra.TensorProduct.includeRight (R := laurentSubalgebra k k) (A := k)
      (B := deConciniKacForm k k (RootDatum.rootLattice C))) (algebraMap _ _ c) =
        algebraMap k _ (deConciniKacSpecialization.evalAt k ζ c) :=
  letI := fieldSpecializationAlgebra k k ζ
  AlgHom.commutes _ c

/-- The inclusion of the De Concini–Kac form in its base change along `v ↦ ζ`, over the field. -/
def inclusion :
    letI := fieldSpecializationAlgebra k k ζ
    deConciniKacFormBase k (RootDatum.rootLattice C) →ₐ[k]
      k ⊗[laurentSubalgebra k k] deConciniKacForm k k (RootDatum.rootLattice C) :=
  letI := fieldSpecializationAlgebra k k ζ
  { toRingHom := (Algebra.TensorProduct.includeRight (R := laurentSubalgebra k k) (A := k)
      (B := deConciniKacForm k k (RootDatum.rootLattice C))).toRingHom
    commutes' := fun c => (includeRight_algebraMap k C ζ (algebraMap k _ c)).trans
      (congrArg _ ((deConciniKacSpecialization.evalAt k ζ).commutes c)) }

/-- The inclusion respects the relation `v = ζ`. -/
theorem inclusion_eq ⦃a b : deConciniKacFormBase k (RootDatum.rootLattice C)⦄
    (h : deConciniKacSpecializationRel k (RootDatum.rootLattice C) ζ a b) :
    inclusion k C ζ a = inclusion k C ζ b := by
  obtain ⟨rfl, rfl⟩ := h
  refine Eq.trans ?_ ((inclusion k C ζ).commutes (ζ : k)).symm
  refine (includeRight_algebraMap k C ζ
    ⟨RatFunc.X, Algebra.subset_adjoin (Set.mem_insert _ _)⟩).trans (congrArg _ ?_)
  exact adjoinUnitEval_unit _ RatFunc.transcendental_X ζ

/-- The map from the specialisation to the base change. -/
def ofSpecialization :
    letI := fieldSpecializationAlgebra k k ζ
    deConciniKacSpecialization k C ζ →ₐ[k]
      k ⊗[laurentSubalgebra k k] deConciniKacForm k k (RootDatum.rootLattice C) :=
  RingQuot.liftAlgHom k ⟨inclusion k C ζ, inclusion_eq k C ζ⟩

theorem ofSpecialization_mk (x : deConciniKacFormBase k (RootDatum.rootLattice C)) :
    ofSpecialization k C ζ (deConciniKacSpecialization.mk k C ζ x) = inclusion k C ζ x :=
  RingQuot.liftAlgHom_mkAlgHom_apply k (inclusion k C ζ) (inclusion_eq k C ζ) x

/-- The map from the base change to the specialisation. -/
def toSpecialization :
    letI := fieldSpecializationAlgebra k k ζ
    k ⊗[laurentSubalgebra k k] deConciniKacForm k k (RootDatum.rootLattice C) →ₐ[k]
      deConciniKacSpecialization k C ζ :=
  letI := fieldSpecializationAlgebra k k ζ
  letI : Algebra (laurentSubalgebra k k) (deConciniKacSpecialization k C ζ) :=
    Algebra.compHom _ (algebraMap (laurentSubalgebra k k) k)
  haveI : IsScalarTower (laurentSubalgebra k k) k (deConciniKacSpecialization k C ζ) :=
    IsScalarTower.of_algebraMap_eq' rfl
  Algebra.TensorProduct.lift (Algebra.ofId k _) (reduction k C ζ) fun c _ => Algebra.commutes c _

theorem toSpecialization_inclusion (x : deConciniKacFormBase k (RootDatum.rootLattice C)) :
    toSpecialization k C ζ (inclusion k C ζ x) = deConciniKacSpecialization.mk k C ζ x := by
  let := fieldSpecializationAlgebra k k ζ
  let : Algebra (laurentSubalgebra k k) (deConciniKacSpecialization k C ζ) :=
    Algebra.compHom _ (algebraMap (laurentSubalgebra k k) k)
  have : IsScalarTower (laurentSubalgebra k k) k (deConciniKacSpecialization k C ζ) :=
    IsScalarTower.of_algebraMap_eq' rfl
  refine (Algebra.TensorProduct.lift_tmul (Algebra.ofId k (deConciniKacSpecialization k C ζ))
    (reduction k C ζ) (fun c _ => Algebra.commutes c _) 1 x).trans ?_
  rw [map_one, one_mul]
  rfl

/-- The base change of the De Concini–Kac form along `v ↦ ζ` is its specialisation at `v = ζ`. -/
def baseChangeEquiv :
    letI := fieldSpecializationAlgebra k k ζ
    k ⊗[laurentSubalgebra k k] deConciniKacForm k k (RootDatum.rootLattice C) ≃ₐ[k]
      deConciniKacSpecialization k C ζ :=
  letI := fieldSpecializationAlgebra k k ζ
  AlgEquiv.ofAlgHom (toSpecialization k C ζ) (ofSpecialization k C ζ)
    (RingQuot.ringQuot_ext' k _ _ (AlgHom.ext fun x =>
      (congrArg _ (ofSpecialization_mk k C ζ x)).trans (toSpecialization_inclusion k C ζ x)))
    (Algebra.TensorProduct.ext (by ext) (AlgHom.ext fun x =>
      (congrArg (ofSpecialization k C ζ) (toSpecialization_inclusion k C ζ x)).trans
        (ofSpecialization_mk k C ζ x)))

end Published3.DeConciniKac
