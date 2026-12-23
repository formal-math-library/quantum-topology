import Mathlib.Analysis.Complex.Basic
import Canon.Other.Proofs.Category.PositiveDimensions
import Canon.Other.Proofs.Category.SuperVector
import Canon.Other.Proofs.Category.Unitary
import Canon.Other.Proofs.Lemmas.Category.BicharacterLine
import Canon.Other.Proofs.Lemmas.Category.PointedBraided

/-!
# Centralizers and unitarity of pointed braided categories

In `PointedBraided β` two objects centralize each other when the symmetrised bicharacter is `1`
on their degrees. For a finite group the values
of a bicharacter in `ℂ` are roots of unity, the conjugate transpose is then a unitary structure,
and all simple objects have dimension one. The sign bicharacter of a group of order two gives
super vector spaces.
-/

universe v u

open CategoryTheory MonoidalCategory ComplexConjugate

namespace Canon.PointedBraided

open GradedVect (matrix homMk)
open VecG (monomial monomialIso monomial_comp_monomial monomial_congr id_eq_monomial
  matrix_monomial)

section Field

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] (β : A →* A →* kˣ)

/-- Two objects centralize each other exactly when the symmetrised bicharacter is trivial on
their degrees. -/
theorem centralizes_iff (X Y : GradedVect k A) :
    Centralizes (C := PointedBraided β) X Y ↔
      ∀ s t, β (X.degree s) (Y.degree t) * β (Y.degree t) (X.degree s) = 1 := by
  classical
  show (braiding β X Y).hom ≫ (braiding β Y X).hom = 𝟙 (VecG.tensorObj X Y) ↔ _
  simp only [braiding, monomialIso]
  erw [monomial_comp_monomial]
  rw [id_eq_monomial]
  refine ⟨fun h s t => Units.ext ?_, fun h => monomial_congr _ _ (fun p => rfl) fun p => ?_⟩
  · have h' := congrArg (fun f => matrix f (s, t) (s, t)) h
    have h'' := ((matrix_monomial _ _ _ _ _).symm.trans h').trans (matrix_monomial _ _ _ _ _)
    simpa using h''
  · simpa using congrArg Units.val (h p.1 p.2)

/-- Two lines centralize each other exactly when the symmetrised bicharacter is trivial on
them. -/
theorem centralizes_single_iff (g h : A) :
    Centralizes (single β g) (single β h) ↔ β g h * β h g = 1 :=
  (centralizes_iff β (GradedVect.single g) (GradedVect.single h)).trans
    ⟨fun H => H PUnit.unit PUnit.unit, fun H _ _ => H⟩

/-- An object is transparent exactly when the symmetrised bicharacter is trivial against all of
its degrees. -/
theorem muegerCentre_iff_degree (X : GradedVect k A) :
    muegerCentre (PointedBraided β) X ↔ ∀ s h, β (X.degree s) h * β h (X.degree s) = 1 := by
  refine muegerCentre_iff.trans ⟨fun H s h => ?_, fun H Y => ?_⟩
  · exact (centralizes_iff β X (GradedVect.single h)).1 (H (single β h)) s PUnit.unit
  · exact (centralizes_iff β X Y).2 fun s t => H s _

/-- A line is transparent exactly when the symmetrised bicharacter is trivial against it. -/
theorem muegerCentre_single_iff (g : A) :
    muegerCentre (PointedBraided β) (single β g) ↔ ∀ h, β g h * β h g = 1 :=
  (muegerCentre_iff_degree β (GradedVect.single g)).trans
    ⟨fun H => H PUnit.unit, fun H _ => H⟩

/-- A line of order two with self-braiding `-1` is a fermion. -/
theorem isFermion_single (g : A) (hg : g * g = 1) (hs : β g g = -1) :
    IsFermion (single β g) where
  simple := simple_single β g
  tensor_self := ⟨tensorSingleIso β g g ≪≫ eqToIso (congrArg (single β) hg)⟩
  braiding_self := by
    classical
    show (braiding β (GradedVect.single g) (GradedVect.single g)).hom =
      -𝟙 (VecG.tensorObj (GradedVect.single g) (GradedVect.single g))
    refine GradedVect.hom_ext fun s t => ?_
    obtain ⟨⟨⟩, ⟨⟩⟩ := s
    obtain ⟨⟨⟩, ⟨⟩⟩ := t
    show matrix _ _ _ = -(matrix (𝟙 (VecG.tensorObj (GradedVect.single g)
      (GradedVect.single g) : GradedVect k A)) _ _)
    rw [VecG.matrix_id_apply_self]
    simp [braiding, matrix_monomial, hs]

end Field

section Complex

variable {A : Type u} [CommGroup A] (β : A →* A →* ℂˣ) {X Y Z : GradedVect ℂ A}

/-- The adjoint of a morphism of based graded spaces: the conjugate transpose of its matrix. -/
noncomputable def adjoint (f : X ⟶ Y) : Y ⟶ X :=
  homMk (fun t s => conj (matrix f s t)) fun t s h => by
    simp [GradedVect.matrix_eq_zero f (Ne.symm h)]

omit [CommGroup A] in
theorem matrix_adjoint_apply (f : X ⟶ Y) (t : Y.Index) (s : X.Index) :
    matrix (adjoint f) t s = conj (matrix f s t) :=
  rfl

omit [CommGroup A] in
/-- The adjoint of a monomial isomorphism with scalars of modulus one is its inverse. -/
theorem adjoint_monomialIso {e : X.Index ≃ Y.Index} {he} {c : X.Index → ℂˣ}
    (hc : ∀ s, conj (c s : ℂ) = ((c s)⁻¹ : ℂˣ)) :
    adjoint (monomialIso e he c).hom = (monomialIso e he c).inv := by
  classical
  ext t s
  rw [matrix_adjoint_apply]
  simp only [monomialIso, matrix_monomial]
  by_cases h : e s = t
  · subst h
    simp [hc]
  · rw [if_neg h, if_neg fun h' => h (by rw [← h', e.apply_symm_apply]), map_zero]

omit [CommGroup A] in
theorem adjoint_comp (f : X ⟶ Y) (g : Y ⟶ Z) : adjoint (f ≫ g) = adjoint g ≫ adjoint f := by
  ext u s
  simp [Matrix.mul_apply, matrix_adjoint_apply, mul_comm]

omit [CommGroup A] in
theorem adjoint_adjoint (f : X ⟶ Y) : adjoint (adjoint f) = f := by
  ext s t
  simp [matrix_adjoint_apply]

omit [CommGroup A] in
theorem adjoint_add (f g : X ⟶ Y) : adjoint (f + g) = adjoint f + adjoint g := by
  ext t s
  simp [matrix_adjoint_apply]

omit [CommGroup A] in
theorem adjoint_smul (z : ℂ) (f : X ⟶ Y) : adjoint (z • f) = conj z • adjoint f := by
  ext t s
  simp [matrix_adjoint_apply]

omit [CommGroup A] in
theorem eq_zero_of_adjoint_comp_self (f : X ⟶ Y) (h : adjoint f ≫ f = 0) : f = 0 := by
  ext s t
  have h' : ∑ r, conj (matrix f r t) * matrix f r t = 0 := by
    simpa [Matrix.mul_apply, matrix_adjoint_apply] using congrArg (fun q => matrix q t t) h
  simp only [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum,
    Complex.ofReal_eq_zero] at h'
  rw [Finset.sum_eq_zero_iff_of_nonneg fun r _ => Complex.normSq_nonneg _] at h'
  simpa using h' s (Finset.mem_univ s)

theorem adjoint_tensorHom {X' Y' : GradedVect ℂ A} (f : X ⟶ Y) (g : X' ⟶ Y') :
    adjoint (VecG.tensorHom f g) = VecG.tensorHom (adjoint f) (adjoint g) := by
  ext p q
  simp [matrix_adjoint_apply]

variable [Finite A]

/-- The values of a bicharacter of a finite group have modulus one. -/
theorem conj_apply (g h : A) : conj (β g h : ℂ) = ((β g h)⁻¹ : ℂˣ) := by
  have hp : (β g h : ℂ) ^ orderOf g = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, ← map_pow, pow_orderOf_eq_one, map_one,
      MonoidHom.one_apply, Units.val_one]
  rw [Units.val_inv_eq_inv_val, Complex.inv_def, Complex.normSq_eq_norm_sq,
    Complex.norm_eq_one_of_pow_eq_one hp (orderOf_pos g).ne']
  simp

/-- The conjugate transpose is a unitary structure. -/
noncomputable def unitaryStructure : UnitaryStructure (PointedBraided β) where
  dagger {X Y} f := adjoint (X := X) (Y := Y) f
  dagger_comp f g := adjoint_comp f g
  dagger_dagger f := adjoint_adjoint f
  dagger_add f g := adjoint_add f g
  dagger_smul z f := adjoint_smul z f
  eq_zero_of_dagger_comp_self f h := eq_zero_of_adjoint_comp_self f h
  dagger_tensorHom f g := adjoint_tensorHom f g
  dagger_associator X Y Z := adjoint_monomialIso fun _ => by simp
  dagger_leftUnitor X := adjoint_monomialIso fun _ => by simp
  dagger_rightUnitor X := adjoint_monomialIso fun _ => by simp
  dagger_braiding X Y := adjoint_monomialIso fun _ => conj_apply β _ _

/-- Pointed braided categories of finite groups over `ℂ` are unitary. -/
theorem isUnitary : IsUnitary (PointedBraided β) :=
  ⟨unitaryStructure β⟩

/-- All simple objects have dimension one. -/
theorem hasPositiveDimensions : HasPositiveDimensions (PointedBraided β) := fun X _ => by
  obtain ⟨g, ⟨e⟩⟩ := (isSplittingFamily_single β).exists_iso_of_simple X
  refine ⟨1, one_pos, ?_⟩
  rw [catDim_congr e, Complex.ofReal_one]
  exact endScalar_eq_iff.1 (qdim_single β g)

end Complex

end Canon.PointedBraided

namespace Canon.Test

open PointedBraided

/-- In the graded spaces of the sign pairing everything is transparent and the simple objects
are the unit and the odd line. -/
theorem superSign_isSuperVectorCategory :
    IsSuperVectorCategory (PointedBraided (superSign ℂ)) where
  symmetric X Y := (centralizes_iff _ X Y).2 fun _ _ => superSign_mul_swap _ _
  exists_fermion := by
    refine ⟨single _ (.ofAdd 1), isFermion_single _ _ (by decide) ?_, fun X _ => ?_⟩
    · change (-1 : ℂˣ) ^ ((1 : ZMod 2) * 1).val = -1
      rw [mul_one, ZMod.val_one, pow_one]
    · obtain ⟨g, ⟨e⟩⟩ := (isSplittingFamily_single (superSign ℂ)).exists_iso_of_simple X
      obtain rfl | rfl := (by decide : ∀ y : Multiplicative (ZMod 2), y = 1 ∨ y = .ofAdd 1) g
      · exact Or.inl ⟨e⟩
      · exact Or.inr ⟨e⟩

end Canon.Test
