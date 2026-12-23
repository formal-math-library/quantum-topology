import Canon.Lemmas.Homology.BoundedFunctor
import Canon.Lemmas.MatrixFactorization.HmfExamples
import Canon.Lemmas.MatrixFactorization.HmfShift
import Canon.Lemmas.MatrixFactorization.ShiftCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# The homology of bounded complexes of graded factorizations

For variables of degree `2`, the cohomology of graded factorizations in a given parity and degree
is a functor on the homotopy category `hmf`. Applied term by term to a bounded complex over
`hmf`, it gives a complex of rational vector spaces, whose homology is graded by the homological
degree, the parity and the degree. The shift `⟨1⟩` of the terms exchanges the two parities of
this homology, the grading shift `{k}` of the terms raises its degree by `k`, and the
translation `[k]` of complexes lowers its homological degree by `k`. A factorization placed in
homological degree `0` has its cohomology for homology.

## Main definitions

* `MatrixFactorization.Weighted.toHmfAll`: the homotopy category of `Weighted`, for variables of
  degree `2`, maps to the homotopy category `hmfAll`.
* `MatrixFactorization.hmfCohomology`: the cohomology functors on `hmf`.
* `MatrixFactorization.hmfHomology`: the homology functors on the bounded complexes over `hmf`.
* `MatrixFactorization.hmfSingle`: a factorization placed in homological degree `0`.
* `MatrixFactorization.evenLine`: the factorization of the potential `0` in no variables with one
  even basis element of degree `0`, placed in homological degree `0`.
-/

open CategoryTheory Limits

namespace MatrixFactorization

variable (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ)

/-- For variables of degree `2`, the functor from the homotopy category of `Weighted` to the
homotopy category `hmfAll` of all graded factorizations: an object goes to its graded
factorization and the class of a homomorphism to its class. -/
noncomputable def Weighted.toHmfAll :
    Weighted.HomotopyCategory ι n w (fun _ => 2) ⥤ hmfAll ι n w :=
  CategoryTheory.Quotient.lift (Weighted.homotopyRel ι n w (fun _ => 2))
    ({ obj := fun M => M.fac
       map := fun f => f
       map_id := fun _ => rfl
       map_comp := fun _ _ => rfl } ⋙ MatrixFactorization.toHmfAll ι n w)
    (fun _ _ _ _ h => (toHmfAll_map_eq_iff _ _).mpr h)

/-- The cohomology in parity `ε` and degree `j`, as a functor on `hmf_w`. -/
noncomputable def hmfCohomology (ε : ZMod 2) (j : ℤ) : hmf ι n w (fun _ => 2) ⥤ ModuleCat ℚ :=
  ObjectProperty.ι _ ⋙ Weighted.toHmfAll ι n w ⋙ cohomologyFunctor ε j

instance hmfCohomology_additive (ε : ZMod 2) (j : ℤ) : (hmfCohomology ι n w ε j).Additive where
  map_add {X Y f g} := by
    obtain ⟨f, rfl⟩ := ObjectProperty.homMk_surjective f
    obtain ⟨g, rfl⟩ := ObjectProperty.homMk_surjective g
    obtain ⟨f, rfl⟩ :=
      (Quotient.functor (Weighted.homotopyRel ι n w (fun _ => 2))).map_surjective f
    obtain ⟨g, rfl⟩ :=
      (Quotient.functor (Weighted.homotopyRel ι n w (fun _ => 2))).map_surjective g
    exact congrArg ModuleCat.ofHom
      (GradedFactorization.cohomologyMap_add (M := X.obj.as.fac) (N := Y.obj.as.fac) f g ε j)

/-- The cohomology of `M⟨1⟩` in parity `ε` is that of `M` in parity `ε + 1`, naturally in `M`. -/
noncomputable def hmfShiftCompCohomologyIso (ε : ZMod 2) (j : ℤ) :
    hmfShift ι n w (fun _ => 2) ⋙ hmfCohomology ι n w ε j ≅ hmfCohomology ι n w (ε + 1) j :=
  NatIso.ofComponents (fun X => (X.obj.as.fac.cohomologyShiftEquiv ε j).toModuleIso) (by
    intro X Y f
    obtain ⟨f, rfl⟩ := ObjectProperty.homMk_surjective f
    obtain ⟨f, rfl⟩ :=
      (Quotient.functor (Weighted.homotopyRel ι n w (fun _ => 2))).map_surjective f
    ext x
    obtain ⟨x, rfl⟩ := GradedFactorization.cohomologyClass_surjective _ ε j x
    rfl)

/-- The cohomology of `M{k}` in degree `j` is that of `M` in degree `j - k`, naturally in `M`. -/
noncomputable def hmfGradingShiftCompCohomologyIso (k : ℤ) (ε : ZMod 2) (j : ℤ) :
    hmfGradingShift ι n w (fun _ => 2) k ⋙ hmfCohomology ι n w ε j ≅
      hmfCohomology ι n w ε (j - k) :=
  NatIso.ofComponents (fun X => (X.obj.as.fac.cohomologyGradingShiftEquiv k ε j).toModuleIso) (by
    intro X Y f
    obtain ⟨f, rfl⟩ := ObjectProperty.homMk_surjective f
    obtain ⟨f, rfl⟩ :=
      (Quotient.functor (Weighted.homotopyRel ι n w (fun _ => 2))).map_surjective f
    ext x
    obtain ⟨x, rfl⟩ := GradedFactorization.cohomologyClass_surjective _ ε j x
    rfl)

/-- The homology of a bounded complex over `hmf_w` in homological degree `i`, parity `ε` and
degree `j`: the cohomology of factorizations in parity `ε` and degree `j`, applied term by term,
gives a complex of rational vector spaces, whose homology in degree `i` this is. -/
noncomputable def hmfHomology (i : ℤ) (ε : ZMod 2) (j : ℤ) :
    BoundedHomotopyCategory (hmf ι n w (fun _ => 2)) ⥤ ModuleCat ℚ :=
  ObjectProperty.ι _ ⋙ (hmfCohomology ι n w ε j).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    HomotopyCategory.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℤ) i

instance hmfHomology_additive (i : ℤ) (ε : ZMod 2) (j : ℤ) :
    (hmfHomology ι n w i ε j).Additive := by
  unfold hmfHomology
  infer_instance

/-- The shift `⟨1⟩` of the terms exchanges the two parities of the homology. -/
noncomputable def mapFunctorHmfShiftCompHomologyIso (i : ℤ) (ε : ZMod 2) (j : ℤ) :
    BoundedHomotopyCategory.mapFunctor (hmfShift ι n w (fun _ => 2)) ⋙ hmfHomology ι n w i ε j ≅
      hmfHomology ι n w i (ε + 1) j :=
  Functor.isoWhiskerLeft (ObjectProperty.ι _) (Functor.isoWhiskerRight
    (Functor.mapHomotopyCategoryCompIso (hmfShiftCompCohomologyIso ι n w ε j)
      (ComplexShape.up ℤ)) (HomotopyCategory.homologyFunctor _ _ i))

/-- The grading shift `{k}` of the terms raises the degree of the homology by `k`. -/
noncomputable def mapFunctorHmfGradingShiftCompHomologyIso (k : ℤ) (i : ℤ) (ε : ZMod 2)
    (j : ℤ) :
    BoundedHomotopyCategory.mapFunctor (hmfGradingShift ι n w (fun _ => 2) k) ⋙
        hmfHomology ι n w i ε j ≅
      hmfHomology ι n w i ε (j - k) :=
  Functor.isoWhiskerLeft (ObjectProperty.ι _) (Functor.isoWhiskerRight
    (Functor.mapHomotopyCategoryCompIso (hmfGradingShiftCompCohomologyIso ι n w k ε j)
      (ComplexShape.up ℤ)) (HomotopyCategory.homologyFunctor _ _ i))

/-- The translation `[k]` of complexes lowers the homological degree of the homology by `k`. -/
noncomputable def translationCompHomologyIso (k : ℤ) (i : ℤ) (ε : ZMod 2) (j : ℤ) :
    BoundedHomotopyCategory.translation (hmf ι n w (fun _ => 2)) k ⋙ hmfHomology ι n w i ε j ≅
      hmfHomology ι n w (i + k) ε j :=
  have e₁ :
      CategoryTheory.shiftFunctor (HomotopyCategory (hmf ι n w (fun _ => 2)) (ComplexShape.up ℤ))
          k ⋙ (hmfCohomology ι n w ε j).mapHomotopyCategory (ComplexShape.up ℤ) ≅
        (hmfCohomology ι n w ε j).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          CategoryTheory.shiftFunctor (HomotopyCategory (ModuleCat ℚ) (ComplexShape.up ℤ)) k :=
    ((hmfCohomology ι n w ε j).mapHomotopyCategory (ComplexShape.up ℤ)).commShiftIso k
  have e₂ :
      CategoryTheory.shiftFunctor (HomotopyCategory (ModuleCat ℚ) (ComplexShape.up ℤ)) k ⋙
          HomotopyCategory.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℤ) i ≅
        HomotopyCategory.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℤ) (i + k) :=
    (HomotopyCategory.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℤ) 0).shiftIso k i (i + k)
      (add_comm k i)
  Functor.isoWhiskerLeft (ObjectProperty.ι _)
    (Functor.isoWhiskerRight e₁ (HomotopyCategory.homologyFunctor _ _ i) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e₂)

variable {ι n w}

/-- The rank of the homology of the shift `⟨1⟩` of a complex in parity `ε` is that of the
complex in parity `ε + 1`. -/
theorem finrank_hmfHomology_mapFunctor_hmfShift
    (K : BoundedHomotopyCategory (hmf ι n w (fun _ => 2))) (i : ℤ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((hmfHomology ι n w i ε j).obj
        ((BoundedHomotopyCategory.mapFunctor (hmfShift ι n w (fun _ => 2))).obj K))
      = Module.finrank ℚ ((hmfHomology ι n w i (ε + 1) j).obj K) :=
  ((mapFunctorHmfShiftCompHomologyIso ι n w i ε j).app K).toLinearEquiv.finrank_eq

/-- The rank of the homology of the grading shift `{k}` of a complex in degree `j` is that of
the complex in degree `j - k`. -/
theorem finrank_hmfHomology_mapFunctor_hmfGradingShift (k : ℤ)
    (K : BoundedHomotopyCategory (hmf ι n w (fun _ => 2))) (i : ℤ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((hmfHomology ι n w i ε j).obj
        ((BoundedHomotopyCategory.mapFunctor (hmfGradingShift ι n w (fun _ => 2) k)).obj K))
      = Module.finrank ℚ ((hmfHomology ι n w i ε (j - k)).obj K) :=
  ((mapFunctorHmfGradingShiftCompHomologyIso ι n w k i ε j).app K).toLinearEquiv.finrank_eq

/-- The rank of the homology of the translation `[k]` of a complex in homological degree `i` is
that of the complex in homological degree `i + k`. -/
theorem finrank_hmfHomology_translation (k : ℤ)
    (K : BoundedHomotopyCategory (hmf ι n w (fun _ => 2))) (i : ℤ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((hmfHomology ι n w i ε j).obj
        ((BoundedHomotopyCategory.translation (hmf ι n w (fun _ => 2)) k).obj K))
      = Module.finrank ℚ ((hmfHomology ι n w (i + k) ε j).obj K) :=
  ((translationCompHomologyIso ι n w k i ε j).app K).toLinearEquiv.finrank_eq

/-- The bounded complex over `hmf_w` with the factorization `M` in homological degree `0` and
zero elsewhere. -/
noncomputable def hmfSingle {wt : ι → ℤ} (M : GradedFactorization ι n w wt)
    (h : FiniteDimensional ℚ (Weighted.of M).cohomology) :
    BoundedHomotopyCategory (hmf ι n w wt) :=
  ⟨(HomotopyCategory.quotient _ _).obj
      ((HomologicalComplex.single (hmf ι n w wt) (ComplexShape.up ℤ) 0).obj (hmfOf M h)),
    HomologicalComplex.isBounded_single_obj _ 0⟩

/-- The homology in homological degree `0` of a factorization placed in homological degree `0`
is the cohomology of the factorization. -/
theorem nonempty_hmfHomology_hmfSingle_linearEquiv (M : GradedFactorization ι n w)
    (h : FiniteDimensional ℚ (Weighted.of M).cohomology) (ε : ZMod 2) (j : ℤ) :
    Nonempty ((hmfHomology ι n w 0 ε j).obj (hmfSingle M h) ≃ₗ[ℚ] M.cohomology ε j) := by
  obtain ⟨e⟩ := nonempty_homology_zero_map_single (hmfCohomology ι n w ε j) (hmfOf M h)
  exact ⟨((HomotopyCategory.homologyFunctorFactors (ModuleCat ℚ) (ComplexShape.up ℤ) 0).app
    (((hmfCohomology ι n w ε j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((HomologicalComplex.single (hmf ι n w (fun _ => 2)) (ComplexShape.up ℤ) 0).obj
        (hmfOf M h)))).toLinearEquiv.trans e⟩

/-- A factorization placed in homological degree `0` has no homology in the other homological
degrees. -/
theorem subsingleton_hmfHomology_hmfSingle (M : GradedFactorization ι n w)
    (h : FiniteDimensional ℚ (Weighted.of M).cohomology) (i : ℤ) (hi : i ≠ 0) (ε : ZMod 2)
    (j : ℤ) : Subsingleton ((hmfHomology ι n w i ε j).obj (hmfSingle M h)) := by
  have h1 := subsingleton_homology_map_single (hmfCohomology ι n w ε j) (hmfOf M h) i hi
  exact @Equiv.subsingleton _ _
    ((HomotopyCategory.homologyFunctorFactors (ModuleCat ℚ) (ComplexShape.up ℤ) i).app
      (((hmfCohomology ι n w ε j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single (hmf ι n w (fun _ => 2)) (ComplexShape.up ℤ) 0).obj
          (hmfOf M h)))).toLinearEquiv.toEquiv h1

/-- The rank of the homology of a factorization placed in homological degree `0`. -/
theorem finrank_hmfHomology_hmfSingle (M : GradedFactorization ι n w)
    (h : FiniteDimensional ℚ (Weighted.of M).cohomology) (i : ℤ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((hmfHomology ι n w i ε j).obj (hmfSingle M h))
      = if i = 0 then Module.finrank ℚ (M.cohomology ε j) else 0 := by
  by_cases hi : i = 0
  · subst hi
    obtain ⟨e⟩ := nonempty_hmfHomology_hmfSingle_linearEquiv M h ε j
    rw [if_pos rfl]
    exact e.finrank_eq
  · have := subsingleton_hmfHomology_hmfSingle M h i hi ε j
    rw [if_neg hi]
    exact Module.finrank_zero_of_subsingleton

/-- A graded factorization of the zero potential with zero differential and a finite basis,
placed in homological degree `0`: the rank of its homology in homological degree `0`, parity `ε`
and degree `j` is the number of basis elements of parity `ε` and degree `j`, and the homology
vanishes in the other homological degrees. -/
theorem finrank_hmfHomology_hmfSingle_zeroDifferential (ι : Type) (n : ℕ) (G : Type) [Finite G]
    (p : G → ZMod 2) (d : G → ℤ) (i : ℤ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((hmfHomology ι n 0 i ε j).obj
        (hmfSingle (GradedFactorization.zeroDifferential ι n G p d)
          (Weighted.finiteDimensional_cohomology_zeroDifferential ι n G p d)))
      = if i = 0 then Nat.card {g // p g = ε ∧ d g = j} else 0 := by
  rw [finrank_hmfHomology_hmfSingle]
  have hfin : Finite (GradedFactorization.zeroDifferential ι n G p d).Gen :=
    inferInstanceAs (Finite G)
  have hd : (GradedFactorization.zeroDifferential ι n G p d).dBar = 0 :=
    Weighted.dBar_zeroDifferential ι n G p d
  rw [GradedFactorization.finrank_cohomology_of_dBar_eq_zero
    (GradedFactorization.zeroDifferential ι n G p d) hd]
  rfl

/-- The even line: the graded factorization of the potential `0` in the empty set of variables
with one basis element, even and of degree `0`, and zero differential, placed in homological
degree `0`. -/
noncomputable def evenLine : BoundedHomotopyCategory (hmf Empty 0 0 (fun _ => 2)) :=
  hmfSingle (GradedFactorization.zeroDifferential Empty 0 Unit (fun _ => 0) (fun _ => 0))
    (Weighted.finiteDimensional_cohomology_zeroDifferential Empty 0 Unit _ _)

/-- The homology of the even line has rank one in homological degree `0`, parity `0` and degree
`0`, and vanishes elsewhere. -/
theorem finrank_hmfHomology_evenLine (i : ℤ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((hmfHomology Empty 0 0 i ε j).obj evenLine)
      = if i = 0 ∧ ε = 0 ∧ j = 0 then 1 else 0 := by
  rw [evenLine, finrank_hmfHomology_hmfSingle_zeroDifferential]
  by_cases hi : i = 0
  · by_cases h : ε = 0 ∧ j = 0
    · have : Unique {g : Unit // (0 : ZMod 2) = ε ∧ (0 : ℤ) = j} :=
        ⟨⟨⟨(), h.1.symm, h.2.symm⟩⟩, fun _ => Subsingleton.elim _ _⟩
      rw [if_pos hi, if_pos ⟨hi, h⟩, Nat.card_unique]
    · have : IsEmpty {g : Unit // (0 : ZMod 2) = ε ∧ (0 : ℤ) = j} :=
        ⟨fun g => h ⟨g.2.1.symm, g.2.2.symm⟩⟩
      rw [if_pos hi, if_neg (fun h' => h h'.2), Nat.card_of_isEmpty]
  · rw [if_neg hi, if_neg (fun h' => hi h'.1)]

end MatrixFactorization
