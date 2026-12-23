import Canon.MatrixFactorization.Hmf
import Canon.Lemmas.MatrixFactorization.KoszulSum
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Quotient.Preadditive

/-!
# The shifts on the homotopy category `hmf` of graded factorizations

Whatever the degrees of the variables, the shift `⟨1⟩` and the grading shifts `{k}` of graded
factorizations respect homotopies and the finiteness of the cohomology, so they act on the
homotopy category of all graded factorizations and on its full subcategory `hmf`. The
factorization with the empty basis is a zero object of `hmf`.

## Main definitions

* `MatrixFactorization.Weighted.shiftObj`, `MatrixFactorization.Weighted.gradingShiftObj`: the
  shift `M⟨1⟩` and the grading shift `M{k}` of a graded factorization `M`.
* `MatrixFactorization.Weighted.shift`, `MatrixFactorization.Weighted.gradingShift`: the two
  shifts as functors on graded factorizations.
* `MatrixFactorization.Weighted.homotopyShift`,
  `MatrixFactorization.Weighted.homotopyGradingShift`: the functors they induce on the homotopy
  category of all graded factorizations.
* `MatrixFactorization.hmfShift`, `MatrixFactorization.hmfGradingShift`: the functors they
  induce on `hmf`.
* `MatrixFactorization.hmfOf`, `MatrixFactorization.hmfClass`: the object of `hmf` that a graded
  factorization with finite-dimensional cohomology is, and the class of a homomorphism.
-/

open CategoryTheory Limits

namespace MatrixFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}

namespace Weighted

section GradedMap

variable {M N : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M] [AddCommGroup N]
  [Module (MvPolynomial ι ℚ) N] {G H : Type} {b : Module.Basis G (MvPolynomial ι ℚ) M}
  {pb : G → ZMod 2} {db : G → ℤ} {c : Module.Basis H (MvPolynomial ι ℚ) N} {pc : H → ZMod 2}
  {dc : H → ℤ} {f : M →ₗ[MvPolynomial ι ℚ] N} {ε : ZMod 2} {k : ℤ}

/-- A map that shifts parity by `ε` for given parities of the basis elements does so for the
opposite parities, whatever the degrees of the variables. -/
theorem isGradedMap_parity_add_one (hf : IsGradedMap b pb db c pc dc f ε k wt) :
    IsGradedMap b (fun g => pb g + 1) db c (fun h => pc h + 1) dc f ε k wt := by
  intro g h
  refine ⟨fun hne => (hf g h).1 fun e => hne ?_, (hf g h).2⟩
  show pc h + 1 = pb g + 1 + ε
  rw [e]
  ring

/-- A map of degree `k` for given degrees of the basis elements has degree `k` for the degrees
raised by `j`, whatever the degrees of the variables. -/
theorem isGradedMap_deg_add (hf : IsGradedMap b pb db c pc dc f ε k wt) (j : ℤ) :
    IsGradedMap b pb (fun g => db g + j) c pc (fun h => dc h + j) f ε k wt := by
  intro g h
  refine ⟨(hf g h).1, ?_⟩
  have e : db g + j + k - (dc h + j) = db g + k - dc h := by ring
  rw [e]
  exact (hf g h).2

end GradedMap

/-- The shift `M⟨1⟩` of a graded factorization `M`, the variables having any degrees: the module,
the basis and the degrees of the basis elements are those of `M`, the two parities are exchanged,
so that `M⟨1⟩⁰ = M¹` and `M⟨1⟩¹ = M⁰`, and the differential is the negative of that of `M`. -/
noncomputable def shiftObj (M : Weighted ι n w wt) : Weighted ι n w wt :=
  of
    { carrier := M.fac.carrier
      Gen := M.fac.Gen
      basis := M.fac.basis
      parity := fun g => M.fac.parity g + 1
      deg := M.fac.deg
      d := -M.fac.d
      d_graded := isGradedMap_parity_add_one M.fac.d_graded.neg
      d_sq := fun m => by simp [M.fac.d_sq] }

/-- The grading shift `M{k}` of a graded factorization `M`, the variables having any degrees:
the module, the basis, the parities and the differential are those of `M`, and the degree of
every basis element is raised by `k`. -/
noncomputable def gradingShiftObj (M : Weighted ι n w wt) (k : ℤ) : Weighted ι n w wt :=
  of
    { carrier := M.fac.carrier
      Gen := M.fac.Gen
      basis := M.fac.basis
      parity := M.fac.parity
      deg := fun g => M.fac.deg g + k
      d := M.fac.d
      d_graded := isGradedMap_deg_add M.fac.d_graded k
      d_sq := M.fac.d_sq }

/-- Shifting twice gives the factorization back. -/
theorem shiftObj_shiftObj (M : Weighted ι n w wt) : shiftObj (shiftObj M) = M := by
  obtain ⟨carrier, Gen, basis, parity, deg, d, hg, hs⟩ := M
  have hp : (fun g => parity g + 1 + 1) = parity := by
    funext g
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [add_assoc, h2, add_zero]
  have hd : - -d = d := neg_neg d
  unfold shiftObj of fac
  congr 1

/-- The shift `⟨1⟩` as a functor on the graded factorizations: a factorization goes to its shift
and a homomorphism to the same map of the underlying modules. -/
noncomputable def shift (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ) :
    Weighted ι n w wt ⥤ Weighted ι n w wt where
  obj := shiftObj
  map {M N} f := ⟨f.1, isGradedMap_parity_add_one f.2.1, by
    show f.1 ∘ₗ (-M.fac.d) = (-N.fac.d) ∘ₗ f.1
    rw [LinearMap.comp_neg, LinearMap.neg_comp, f.2.2]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The grading shift `{k}` as a functor on the graded factorizations: a factorization goes to
its grading shift and a homomorphism to the same map of the underlying modules. -/
noncomputable def gradingShift (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ) (k : ℤ) :
    Weighted ι n w wt ⥤ Weighted ι n w wt where
  obj M := gradingShiftObj M k
  map f := ⟨f.1, isGradedMap_deg_add f.2.1 k, f.2.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The shift `⟨1⟩` preserves the homotopy relation. -/
theorem Homotopic.shift {M N : Weighted ι n w wt} {f g : M ⟶ N} (h : Homotopic f g) :
    Homotopic ((shift ι n w wt).map f) ((shift ι n w wt).map g) := by
  obtain ⟨h, hh, e⟩ := h
  refine ⟨-h, isGradedMap_parity_add_one hh.neg, ?_⟩
  show f.1 - g.1 = (-h) ∘ₗ (-M.fac.d) + (-N.fac.d) ∘ₗ (-h)
  rw [e]
  simp

/-- The grading shifts preserve the homotopy relation. -/
theorem Homotopic.gradingShift {M N : Weighted ι n w wt} {f g : M ⟶ N} (h : Homotopic f g)
    (k : ℤ) :
    Homotopic ((gradingShift ι n w wt k).map f) ((gradingShift ι n w wt k).map g) := by
  obtain ⟨h, hh, e⟩ := h
  exact ⟨h, isGradedMap_deg_add hh k, e⟩

/-- The reduced differential of `M⟨1⟩` is the negative of that of `M`. -/
theorem dBar_shiftObj (M : Weighted ι n w wt) : (shiftObj M).dBar = -M.dBar :=
  reduce_neg M.fac.basis M.fac.basis M.fac.d

/-- The quotient functor to the homotopy category of graded factorizations is additive. -/
instance functor_additive : (Quotient.functor (homotopyRel ι n w wt)).Additive :=
  Quotient.functor_additive (homotopyRel ι n w wt) (fun _ _ _ _ _ _ h h' => Homotopic.add h h')

/-- The shift `⟨1⟩` on the homotopy category of all graded factorizations: the class of a
homomorphism goes to the class of the same map of the underlying modules. -/
noncomputable def homotopyShift (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ) :
    HomotopyCategory ι n w wt ⥤ HomotopyCategory ι n w wt :=
  CategoryTheory.Quotient.lift _ (shift ι n w wt ⋙ Quotient.functor _)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (Homotopic.shift h)

/-- The grading shift `{k}` on the homotopy category of all graded factorizations. -/
noncomputable def homotopyGradingShift (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ)
    (k : ℤ) : HomotopyCategory ι n w wt ⥤ HomotopyCategory ι n w wt :=
  CategoryTheory.Quotient.lift _ (gradingShift ι n w wt k ⋙ Quotient.functor _)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (Homotopic.gradingShift h k)

instance homotopyShift_additive : (homotopyShift ι n w wt).Additive where
  map_add {M N f g} := by
    obtain ⟨f, rfl⟩ := (Quotient.functor (homotopyRel ι n w wt)).map_surjective f
    obtain ⟨g, rfl⟩ := (Quotient.functor (homotopyRel ι n w wt)).map_surjective g
    rfl

instance homotopyGradingShift_additive (k : ℤ) : (homotopyGradingShift ι n w wt k).Additive where
  map_add {M N f g} := by
    obtain ⟨f, rfl⟩ := (Quotient.functor (homotopyRel ι n w wt)).map_surjective f
    obtain ⟨g, rfl⟩ := (Quotient.functor (homotopyRel ι n w wt)).map_surjective g
    rfl

/-- Endomorphisms with the same kernel and the same range have finite-dimensional cocycles
modulo coboundaries together. -/
theorem finiteDimensional_quot_of_ker_eq {V : Type} [AddCommGroup V] [Module ℚ V]
    {δ δ' : V →ₗ[ℚ] V} (hk : LinearMap.ker δ = LinearMap.ker δ')
    (hr : LinearMap.range δ = LinearMap.range δ')
    (h : FiniteDimensional ℚ
      (↥(LinearMap.ker δ) ⧸ (LinearMap.range δ).submoduleOf (LinearMap.ker δ))) :
    FiniteDimensional ℚ
      (↥(LinearMap.ker δ') ⧸ (LinearMap.range δ').submoduleOf (LinearMap.ker δ')) := by
  have key : ∀ K K' R R' : Submodule ℚ V, K = K' → R = R' →
      FiniteDimensional ℚ (↥K ⧸ R.submoduleOf K) →
        FiniteDimensional ℚ (↥K' ⧸ R'.submoduleOf K') := by
    rintro K _ R _ rfl rfl h
    exact h
  exact key _ _ _ _ hk hr h

/-- The shift `⟨1⟩` of a factorization with finite-dimensional cohomology has
finite-dimensional cohomology. -/
theorem finiteDimensional_cohomology_shiftObj (M : Weighted ι n w wt)
    (h : FiniteDimensional ℚ M.cohomology) : FiniteDimensional ℚ (shiftObj M).cohomology :=
  finiteDimensional_quot_of_ker_eq (δ := M.dBar) (δ' := (shiftObj M).dBar)
    (by
      rw [dBar_shiftObj]
      exact (LinearMap.ker_neg _).symm)
    (by
      rw [dBar_shiftObj]
      exact (LinearMap.range_neg _).symm) h

/-- A grading shift of a factorization with finite-dimensional cohomology has finite-dimensional
cohomology. -/
theorem finiteDimensional_cohomology_gradingShiftObj (M : Weighted ι n w wt)
    (h : FiniteDimensional ℚ M.cohomology) (k : ℤ) :
    FiniteDimensional ℚ (gradingShiftObj M k).cohomology :=
  h

/-- The graded factorization with the empty basis, the variables having any degrees. -/
noncomputable def zeroObj (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ) :
    Weighted ι n w wt :=
  of
    { carrier := PUnit
      Gen := Empty
      basis := Module.Basis.empty PUnit
      parity := fun e => e.elim
      deg := fun e => e.elim
      d := 0
      d_graded := fun g => g.elim
      d_sq := fun _ => Subsingleton.elim _ _ }

/-- The factorization with the empty basis is a zero object of the homotopy category of all
graded factorizations. -/
theorem isZero_functor_obj_zeroObj :
    IsZero ((Quotient.functor (homotopyRel ι n w wt)).obj (zeroObj ι n w wt)) := by
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id]
  have h : 𝟙 (zeroObj ι n w wt) = 0 :=
    Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _)
  rw [h, CategoryTheory.Functor.map_zero]

/-- The factorization with the empty basis has finite-dimensional cohomology. -/
theorem finiteDimensional_cohomology_zeroObj :
    FiniteDimensional ℚ (zeroObj ι n w wt).cohomology :=
  @finiteDimensional_quot_of_finite _ (inferInstanceAs (Finite Empty)) _

instance hasZeroObject_homotopyCategory : HasZeroObject (HomotopyCategory ι n w wt) :=
  ⟨⟨_, isZero_functor_obj_zeroObj⟩⟩

end Weighted

/-- The shift `⟨1⟩` on the homotopy category `hmf_w` of graded factorizations with
finite-dimensional cohomology: a factorization goes to its shift and the class of a homomorphism
to the class of the same map of the underlying modules. -/
noncomputable def hmfShift (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ) :
    hmf ι n w wt ⥤ hmf ι n w wt :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Weighted.homotopyShift ι n w wt)
    fun X => Weighted.finiteDimensional_cohomology_shiftObj X.obj.as X.property

/-- The grading shift `{k}` on the homotopy category `hmf_w` of graded factorizations with
finite-dimensional cohomology: a factorization goes to its grading shift by `k` and the class of
a homomorphism to the class of the same map of the underlying modules. -/
noncomputable def hmfGradingShift (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ)
    (k : ℤ) : hmf ι n w wt ⥤ hmf ι n w wt :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Weighted.homotopyGradingShift ι n w wt k)
    fun X => Weighted.finiteDimensional_cohomology_gradingShiftObj X.obj.as X.property k

instance hmfShift_additive : (hmfShift ι n w wt).Additive where
  map_add {M N f g} := by
    apply ObjectProperty.hom_ext
    exact (Weighted.homotopyShift ι n w wt).map_add

instance hmfGradingShift_additive (k : ℤ) : (hmfGradingShift ι n w wt k).Additive where
  map_add {M N f g} := by
    apply ObjectProperty.hom_ext
    exact (Weighted.homotopyGradingShift ι n w wt k).map_add

/-- The shift `⟨1⟩` and the grading shifts commute on `hmf_w`. -/
noncomputable def hmfShiftCompGradingShiftIso (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ)
    (wt : ι → ℤ) (k : ℤ) :
    hmfShift ι n w wt ⋙ hmfGradingShift ι n w wt k ≅
      hmfGradingShift ι n w wt k ⋙ hmfShift ι n w wt :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    obtain ⟨f, rfl⟩ := ObjectProperty.homMk_surjective f
    obtain ⟨f, rfl⟩ := (Quotient.functor (Weighted.homotopyRel ι n w wt)).map_surjective f
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The object of `hmf_w` that a graded factorization with finite-dimensional cohomology is. -/
noncomputable def hmfOf (M : GradedFactorization ι n w wt)
    (h : FiniteDimensional ℚ (Weighted.of M).cohomology) : hmf ι n w wt :=
  ⟨(Quotient.functor _).obj (Weighted.of M), h⟩

/-- The class in `hmf_w` of a homomorphism of graded factorizations. -/
noncomputable def hmfClass {M N : GradedFactorization ι n w wt}
    (hM : FiniteDimensional ℚ (Weighted.of M).cohomology)
    (hN : FiniteDimensional ℚ (Weighted.of N).cohomology) (f : Weighted.of M ⟶ Weighted.of N) :
    hmfOf M hM ⟶ hmfOf N hN :=
  ObjectProperty.homMk ((Quotient.functor (Weighted.homotopyRel ι n w wt)).map f)

/-- The factorization with the empty basis is a zero object of `hmf_w`. -/
theorem isZero_hmfOf_zeroObj :
    IsZero (hmfOf (Weighted.zeroObj ι n w wt).fac
      Weighted.finiteDimensional_cohomology_zeroObj) := by
  rw [IsZero.iff_id_eq_zero]
  apply ObjectProperty.hom_ext
  exact (IsZero.iff_id_eq_zero _).mp Weighted.isZero_functor_obj_zeroObj

instance hasZeroObject_hmf : HasZeroObject (hmf ι n w wt) :=
  ⟨⟨_, isZero_hmfOf_zeroObj⟩⟩

end MatrixFactorization
