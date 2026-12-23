import Canon.MatrixFactorization.ComplexCategory
import Canon.Lemmas.MatrixFactorization.HmfHomology
import Canon.MatrixFactorization.Hmf.Sanity
import Canon.Algebra.Homology.BoundedHomotopyCategory.Sanity
import Canon.MatrixFactorization.Basic.Sanity
import Canon.MatrixFactorization.Operations.Sanity
import Canon.MatrixFactorization.Tensor.Sanity

/-!
# Tests for the category `K_w` and its three shift functors

The objects of `K_w` are the bounded complexes of graded factorizations of `w` with
finite-dimensional cohomology, and between two factorizations placed in one homological degree
the morphisms are the homomorphisms modulo homotopy. The functor `⟨1⟩` shifts every term, `{1}`
raises the degrees of every term by one, and `[1]` moves the term of homological degree `i + 1`
to degree `i`. For variables of degree `2`, the setting of the source, the terms of the shifted
complexes are the shifts of `GradedFactorization.shift` and `GradedFactorization.gradingShift`,
and on the homology of a complex, graded by the homological degree, the parity and the degree,
the three functors shift one grading each.

For the potential `0` in no variables, a graded vector space placed in homological degree `0`
has itself for homology; the images of the even line under `⟨1⟩`, `{1}` and `[1]` have their
homology in parity `1`, in degree `1` and in homological degree `-1`, and none of them is
isomorphic to the even line. The factorization `{x, y}` of `x y` over `ℚ[x, y]`, placed in
homological degree `0`, has homology of rank one in homological degree `0`, each parity and
degree `0`.
-/

namespace MatrixFactorization

namespace complexCategory

open CategoryTheory Limits

section Objects

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}

/-- Property. Every term of a complex of `K_w` is a graded factorization of `w` with
finite-dimensional cohomology. -/
theorem finiteDimensional_cohomology_term (K : (complexCategory ι n w wt).1) (i : ℤ) :
    FiniteDimensional ℚ (Weighted.of (term K i)).cohomology :=
  (K.obj.as.X i).property

/-- Link. For variables of degree `2`, the cohomology `Hᵋʲ` of `GradedFactorization.cohomology`
of every term of a complex of `K_w` is finite-dimensional, in each parity and degree. -/
theorem finiteDimensional_cohomology_term_parity (K : (complexCategory ι n w (fun _ => 2)).1)
    (i : ℤ) (ε : ZMod 2) (j : ℤ) : FiniteDimensional ℚ ((term K i).cohomology ε j) :=
  HmfSanity.finiteDimensional_cohomology (K.obj.as.X i) ε j

/-- Property. The complexes of `K_w` are bounded: outside a finite range of homological degrees
the terms have no cohomology. -/
theorem exists_forall_subsingleton_cohomology_term (K : (complexCategory ι n w wt).1) :
    ∃ a b : ℤ, ∀ i : ℤ, i < a ∨ b < i → Subsingleton (Weighted.of (term K i)).cohomology := by
  obtain ⟨a, b, h⟩ := BoundedHomotopyCategory.exists_forall_isZero K
  exact ⟨a, b, fun i hi => HmfSanity.subsingleton_cohomology_of_isZero _ (h i hi)⟩

/-- Property. Every graded factorization with finite-dimensional cohomology, placed in any one
homological degree, is a complex of `K_w`. -/
theorem exists_term_eq (M : GradedFactorization ι n w wt)
    (h : FiniteDimensional ℚ (Weighted.of M).cohomology) (a : ℤ) :
    ∃ K : (complexCategory ι n w wt).1, term K a = M ∧
      ∀ i : ℤ, i ≠ a → Subsingleton (Weighted.of (term K i)).cohomology := by
  refine ⟨BoundedHomotopyCategory.ofComplex _
    (BoundedHomotopyCategory.isBounded_single (hmfOf M h) a), ?_, fun i hi => ?_⟩
  · exact congrArg (fun X : hmf ι n w wt => X.obj.as.fac)
      (HomologicalComplex.single_obj_X_self (ComplexShape.up ℤ) a (hmfOf M h))
  · exact HmfSanity.subsingleton_cohomology_of_isZero _
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) a (hmfOf M h) i hi)

/-- Non-example. The factorization of the zero potential with zero differential and a basis
indexed by the natural numbers does not have finite-dimensional cohomology: it is not a term of
any complex of `K_w`. -/
theorem not_exists_term_eq_zeroDifferential :
    ¬ ∃ (K : (complexCategory Unit 0 0 (fun _ => 2)).1) (i : ℤ),
      term K i = GradedFactorization.zeroDifferential Unit 0 ℕ (fun _ => 0) (fun _ => 0) := by
  rintro ⟨K, i, e⟩
  have h := finiteDimensional_cohomology_term K i
  rw [e] at h
  exact Weighted.not_finiteDimensional_cohomology_zeroDifferential Unit 0 ℕ _ _ h

/-- Non-example. Outside the source's domain: when `w` is not homogeneous of degree `2 n + 2`,
every term of every complex of `K_w` is the zero module. -/
theorem isEmpty_gen_term_of_not_hasDegree (hw : ¬ HasDegree w (2 * (n + 1)) wt)
    (K : (complexCategory ι n w wt).1) (i : ℤ) : IsEmpty (term K i).Gen :=
  ⟨fun g => hw (HmfSanity.hasDegree_potential (K.obj.as.X i) g)⟩

end Objects

section Single

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}

/-- The morphism of `K_w` between two factorizations placed in homological degree `0` that a
homomorphism of factorizations gives. -/
noncomputable def singleMap {M N : GradedFactorization ι n w wt}
    (hM : FiniteDimensional ℚ (Weighted.of M).cohomology)
    (hN : FiniteDimensional ℚ (Weighted.of N).cohomology) (f : Weighted.of M ⟶ Weighted.of N) :
    (hmfSingle M hM : (complexCategory ι n w wt).1) ⟶ hmfSingle N hN :=
  BoundedHomotopyCategory.classOf _ _
    ((HomologicalComplex.single (hmf ι n w wt) (ComplexShape.up ℤ) 0).map (hmfClass hM hN f))

/-- Value. The complex of `K_w` with the factorization `M` in homological degree `0` and zero
elsewhere has `M` for its term of homological degree `0`. -/
theorem term_hmfSingle (M : GradedFactorization ι n w wt)
    (h : FiniteDimensional ℚ (Weighted.of M).cohomology) :
    term (hmfSingle M h : (complexCategory ι n w wt).1) 0 = M :=
  congrArg (fun X : hmf ι n w wt => X.obj.as.fac)
    (HomologicalComplex.single_obj_X_self (ComplexShape.up ℤ) 0 (hmfOf M h))

/-- Property. Every morphism of `K_w` between two factorizations placed in homological degree
`0` comes from a homomorphism of factorizations. -/
theorem singleMap_surjective {M N : GradedFactorization ι n w wt}
    (hM : FiniteDimensional ℚ (Weighted.of M).cohomology)
    (hN : FiniteDimensional ℚ (Weighted.of N).cohomology) :
    Function.Surjective (singleMap hM hN) := by
  intro φ
  obtain ⟨g, rfl⟩ :=
    (BoundedHomotopyCategory.classOf_single_map_bijective (hmfOf M hM) (hmfOf N hN) 0).2 φ
  obtain ⟨f, rfl⟩ := HmfSanity.homMk_functor_map_surjective (hmfOf M hM) (hmfOf N hN) g
  exact ⟨f, rfl⟩

/-- Property. Two homomorphisms of factorizations give the same morphism of `K_w` exactly when
they are homotopic, by a homotopy of degree `-(n + 1)`. -/
theorem singleMap_eq_iff {M N : GradedFactorization ι n w wt}
    (hM : FiniteDimensional ℚ (Weighted.of M).cohomology)
    (hN : FiniteDimensional ℚ (Weighted.of N).cohomology) (f g : Weighted.of M ⟶ Weighted.of N) :
    singleMap hM hN f = singleMap hM hN g ↔ Weighted.Homotopic f g := by
  refine Iff.trans ?_ (HmfSanity.homMk_functor_map_eq_iff (hmfOf M hM) (hmfOf N hN) f g)
  constructor
  · intro h
    exact (BoundedHomotopyCategory.classOf_single_map_bijective (hmfOf M hM) (hmfOf N hN) 0).1 h
  · intro h
    have h1 : hmfClass hM hN f = hmfClass hM hN g := h
    unfold singleMap
    rw [h1]

/-- The complex of `K_w` with the factorization `M` in the homological degrees `0` and `1`, the
identity of `M` for differential between them, and zero elsewhere. -/
noncomputable def idComplex (M : GradedFactorization ι n w wt)
    (h : FiniteDimensional ℚ (Weighted.of M).cohomology) : (complexCategory ι n w wt).1 :=
  BoundedHomotopyCategory.ofComplex _ (BoundedHomotopyCategory.isBounded_idComplex (hmfOf M h))

/-- Property. Chain maps are taken up to chain homotopy: for a factorization `M` with non-zero
cohomology, the complex with `M` in the homological degrees `0` and `1` and the identity of `M`
for differential is a zero object of `K_w`, without being a zero complex. -/
theorem isZero_idComplex (M : GradedFactorization ι n w wt)
    (h : FiniteDimensional ℚ (Weighted.of M).cohomology)
    (hM : Nontrivial (Weighted.of M).cohomology) :
    IsZero (idComplex M h) ∧ ¬ IsZero (BoundedHomotopyCategory.idComplex (hmfOf M h)) := by
  refine ⟨BoundedHomotopyCategory.isZero_ofComplex_idComplex _,
    BoundedHomotopyCategory.not_isZero_idComplex _ fun hZ => ?_⟩
  have h1 : Subsingleton (Weighted.of M).cohomology :=
    HmfSanity.subsingleton_cohomology_of_isZero (hmfOf M h) hZ
  exact not_subsingleton _ h1

/-- Link. For variables of degree `2`, two homomorphisms of factorizations give the same morphism
of `K_w` exactly when they are homotopic in the sense of `GradedFactorization.Homotopic`. -/
theorem singleMap_eq_iff_homotopic {M N : GradedFactorization ι n w}
    (hM : FiniteDimensional ℚ (Weighted.of M).cohomology)
    (hN : FiniteDimensional ℚ (Weighted.of N).cohomology) (f g : M ⟶ N) :
    singleMap hM hN f = singleMap hM hN g ↔ GradedFactorization.Homotopic f g :=
  singleMap_eq_iff hM hN f g

end Single

section Shifts

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}

/-- Value. The functor `⟨1⟩` shifts every term: the basis and the degrees of the basis elements
stay, the parities change and the differential changes sign. -/
theorem term_parityShift (K : (complexCategory ι n w wt).1) (i : ℤ) :
    (term ((complexCategory.parityShift ι n w wt).obj K) i).basis = (term K i).basis ∧
      (∀ g, (term ((complexCategory.parityShift ι n w wt).obj K) i).parity g
        = (term K i).parity g + 1) ∧
      (∀ g, (term ((complexCategory.parityShift ι n w wt).obj K) i).deg g = (term K i).deg g) ∧
      (term ((complexCategory.parityShift ι n w wt).obj K) i).d = -(term K i).d :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-- Link. For variables of degree `2`, the terms of `K⟨1⟩` are the shifts of the terms of `K`
in the sense of `GradedFactorization.shift`. -/
theorem term_parityShift_eq_shift (K : (complexCategory ι n w (fun _ => 2)).1) (i : ℤ) :
    term ((complexCategory.parityShift ι n w (fun _ => 2)).obj K) i = (term K i).shift :=
  rfl

/-- Property. Applying `⟨1⟩` twice gives the terms back. -/
theorem term_parityShift_parityShift (K : (complexCategory ι n w wt).1) (i : ℤ) :
    term ((complexCategory.parityShift ι n w wt).obj
      ((complexCategory.parityShift ι n w wt).obj K)) i = term K i :=
  Weighted.shiftObj_shiftObj (K.obj.as.X i).obj.as

/-- Value. The functor `{1}` raises the degrees of the basis elements of every term by one: the
basis, the parities and the differential stay. -/
theorem term_gradingShift (K : (complexCategory ι n w wt).1) (i : ℤ) :
    (term ((complexCategory.gradingShift ι n w wt).obj K) i).basis = (term K i).basis ∧
      (∀ g, (term ((complexCategory.gradingShift ι n w wt).obj K) i).parity g
        = (term K i).parity g) ∧
      (∀ g, (term ((complexCategory.gradingShift ι n w wt).obj K) i).deg g
        = (term K i).deg g + 1) ∧
      (term ((complexCategory.gradingShift ι n w wt).obj K) i).d = (term K i).d :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-- Link. For variables of degree `2`, the terms of `K{1}` are the grading shifts by `1` of the
terms of `K` in the sense of `GradedFactorization.gradingShift`. -/
theorem term_gradingShift_eq_gradingShift (K : (complexCategory ι n w (fun _ => 2)).1) (i : ℤ) :
    term ((complexCategory.gradingShift ι n w (fun _ => 2)).obj K) i
      = (term K i).gradingShift 1 :=
  rfl

/-- Value. The term of `K[1]` of homological degree `i` is the term of `K` of homological degree
`i + 1`. -/
theorem term_translation (K : (complexCategory ι n w wt).1) (i : ℤ) :
    term ((complexCategory.translation ι n w wt).obj K) i = term K (i + 1) :=
  congrArg (fun X : hmf ι n w wt => X.obj.as.fac)
    (BoundedHomotopyCategory.translation_obj_X 1 K i)

/-- Value. The complex `K[1]` is Mathlib's shift by `1` of the cochain complex `K`, whose
differentials are the negatives of those of `K`. -/
theorem translation_ofComplex (M : CochainComplex (hmf ι n w wt) ℤ) (hM : M.IsBounded) :
    ∃ h, (complexCategory.translation ι n w wt).obj (BoundedHomotopyCategory.ofComplex M hM)
      = BoundedHomotopyCategory.ofComplex (M⟦(1 : ℤ)⟧) h ∧
      ∀ i : ℤ, (M⟦(1 : ℤ)⟧).d i (i + 1) = -M.d (i + 1) (i + 1 + 1) := by
  have e := HomotopyCategory.shift_quotient_obj (C := hmf ι n w wt) M (1 : ℤ)
  have h := BoundedHomotopyCategory.isBounded_shift
    ((HomotopyCategory.quotient (hmf ι n w wt) (ComplexShape.up ℤ)).obj M) hM 1
  rw [e] at h
  refine ⟨h, ObjectProperty.FullSubcategory.ext e, fun i => ?_⟩
  rw [CochainComplex.shiftFunctor_obj_d']
  simp

/-- Property. The complexes `K⟨1⟩{1}` and `K{1}⟨1⟩` have the same terms. -/
theorem term_gradingShift_parityShift (K : (complexCategory ι n w wt).1) (i : ℤ) :
    term ((complexCategory.gradingShift ι n w wt).obj
        ((complexCategory.parityShift ι n w wt).obj K)) i
      = term ((complexCategory.parityShift ι n w wt).obj
        ((complexCategory.gradingShift ι n w wt).obj K)) i :=
  rfl

/-- Property. The complexes `K⟨1⟩[1]` and `K[1]⟨1⟩` have the same terms. -/
theorem term_translation_parityShift (K : (complexCategory ι n w wt).1) (i : ℤ) :
    term ((complexCategory.translation ι n w wt).obj
        ((complexCategory.parityShift ι n w wt).obj K)) i
      = term ((complexCategory.parityShift ι n w wt).obj
        ((complexCategory.translation ι n w wt).obj K)) i := by
  rw [term_translation]
  exact congrArg (fun M : GradedFactorization ι n w wt => (Weighted.shiftObj (Weighted.of M)).fac)
    (term_translation K i).symm

/-- Property. The functors `⟨1⟩` and `{1}` commute. -/
theorem nonempty_parityShift_comp_gradingShift_iso (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ)
    (wt : ι → ℤ) :
    Nonempty (complexCategory.parityShift ι n w wt ⋙ complexCategory.gradingShift ι n w wt ≅
      complexCategory.gradingShift ι n w wt ⋙ complexCategory.parityShift ι n w wt) :=
  ⟨BoundedHomotopyCategory.mapFunctorCompIso (Iso.refl _) ≪≫
    (BoundedHomotopyCategory.mapFunctorCompIso
      (hmfShiftCompGradingShiftIso ι n w wt 1).symm).symm⟩

/-- Property. The functors `⟨1⟩` and `[1]` commute. -/
theorem nonempty_parityShift_comp_translation_iso (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ)
    (wt : ι → ℤ) :
    Nonempty (complexCategory.parityShift ι n w wt ⋙ complexCategory.translation ι n w wt ≅
      complexCategory.translation ι n w wt ⋙ complexCategory.parityShift ι n w wt) :=
  ⟨(BoundedHomotopyCategory.translationCompMapFunctorIso (hmfShift ι n w wt) 1).symm⟩

/-- Property. The functors `{1}` and `[1]` commute. -/
theorem nonempty_gradingShift_comp_translation_iso (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ)
    (wt : ι → ℤ) :
    Nonempty (complexCategory.gradingShift ι n w wt ⋙ complexCategory.translation ι n w wt ≅
      complexCategory.translation ι n w wt ⋙ complexCategory.gradingShift ι n w wt) :=
  ⟨(BoundedHomotopyCategory.translationCompMapFunctorIso (hmfGradingShift ι n w wt 1) 1).symm⟩

end Shifts

section Homology

variable (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ)

/-- Property. For variables of degree `2`, the functor `⟨1⟩` exchanges the two parities of the
homology of a complex, which is graded by the homological degree `i`, the parity `ε` and the
degree `j`. -/
theorem nonempty_parityShift_comp_homology_iso (i : ℤ) (ε : ZMod 2) (j : ℤ) :
    Nonempty (complexCategory.parityShift ι n w (fun _ => 2) ⋙ hmfHomology ι n w i ε j ≅
      hmfHomology ι n w i (ε + 1) j) :=
  ⟨mapFunctorHmfShiftCompHomologyIso ι n w i ε j⟩

/-- Property. For variables of degree `2`, the functor `{1}` raises the degree of the homology
by one. -/
theorem nonempty_gradingShift_comp_homology_iso (i : ℤ) (ε : ZMod 2) (j : ℤ) :
    Nonempty (complexCategory.gradingShift ι n w (fun _ => 2) ⋙ hmfHomology ι n w i ε j ≅
      hmfHomology ι n w i ε (j - 1)) :=
  ⟨mapFunctorHmfGradingShiftCompHomologyIso ι n w 1 i ε j⟩

/-- Property. For variables of degree `2`, the functor `[1]` lowers the homological degree of
the homology by one. -/
theorem nonempty_translation_comp_homology_iso (i : ℤ) (ε : ZMod 2) (j : ℤ) :
    Nonempty (complexCategory.translation ι n w (fun _ => 2) ⋙ hmfHomology ι n w i ε j ≅
      hmfHomology ι n w (i + 1) ε j) :=
  ⟨translationCompHomologyIso ι n w 1 i ε j⟩

end Homology

section EvenLine

/-- Example. For the potential `0` in the empty set of variables, a graded factorization with
zero differential is a rational vector space graded by the parity and the degree, with the basis
elements for a homogeneous basis. Placed in homological degree `0`, it is a complex of `K_w`. -/
noncomputable def gradedSpace (n : ℕ) (G : Type) [Finite G] (p : G → ZMod 2) (d : G → ℤ) :
    (complexCategory Empty n 0 (fun _ => 2)).1 :=
  hmfSingle (GradedFactorization.zeroDifferential Empty n G p d)
    (Weighted.finiteDimensional_cohomology_zeroDifferential Empty n G p d)

/-- Value. The homology of a graded vector space placed in homological degree `0` is that graded
vector space: its rank in homological degree `0`, parity `ε` and degree `j` is the number of
basis elements of parity `ε` and degree `j`, and it vanishes in the other homological degrees. -/
theorem finrank_homology_gradedSpace (n : ℕ) (G : Type) [Finite G] (p : G → ZMod 2) (d : G → ℤ)
    (i : ℤ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((hmfHomology Empty n 0 i ε j).obj (gradedSpace n G p d))
      = if i = 0 then Nat.card {g // p g = ε ∧ d g = j} else 0 :=
  finrank_hmfHomology_hmfSingle_zeroDifferential Empty n G p d i ε j

/-- Value. The image of the even line under `⟨1⟩` is the odd line: its homology has rank one in
homological degree `0`, parity `1` and degree `0`, and vanishes elsewhere. -/
theorem finrank_homology_parityShift_evenLine (i : ℤ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((hmfHomology Empty 0 0 i ε j).obj
        ((complexCategory.parityShift Empty 0 0 (fun _ => 2)).obj evenLine))
      = if i = 0 ∧ ε = 1 ∧ j = 0 then 1 else 0 := by
  have e : ((hmfHomology Empty 0 0 i ε j).obj
        ((complexCategory.parityShift Empty 0 0 (fun _ => 2)).obj evenLine))
      = (hmfHomology Empty 0 0 i ε j).obj
        ((BoundedHomotopyCategory.mapFunctor (hmfShift Empty 0 0 (fun _ => 2))).obj evenLine) :=
    rfl
  rw [e, finrank_hmfHomology_mapFunctor_hmfShift, finrank_hmfHomology_evenLine]
  have key : ∀ ε : ZMod 2, (ε + 1 = 0) = (ε = 1) := by decide
  simp only [key]

/-- Value. The homology of the image of the even line under `{1}` has rank one in homological
degree `0`, parity `0` and degree `1`, and vanishes elsewhere. -/
theorem finrank_homology_gradingShift_evenLine (i : ℤ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((hmfHomology Empty 0 0 i ε j).obj
        ((complexCategory.gradingShift Empty 0 0 (fun _ => 2)).obj evenLine))
      = if i = 0 ∧ ε = 0 ∧ j = 1 then 1 else 0 := by
  have e : ((hmfHomology Empty 0 0 i ε j).obj
        ((complexCategory.gradingShift Empty 0 0 (fun _ => 2)).obj evenLine))
      = (hmfHomology Empty 0 0 i ε j).obj
        ((BoundedHomotopyCategory.mapFunctor (hmfGradingShift Empty 0 0 (fun _ => 2) 1)).obj
          evenLine) := rfl
  rw [e, finrank_hmfHomology_mapFunctor_hmfGradingShift, finrank_hmfHomology_evenLine]
  have key : (j - 1 = 0) = (j = 1) := propext ⟨fun h => by omega, fun h => by omega⟩
  simp only [key]

/-- Value. The homology of the image of the even line under `[1]` has rank one in homological
degree `-1`, parity `0` and degree `0`, and vanishes elsewhere. -/
theorem finrank_homology_translation_evenLine (i : ℤ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((hmfHomology Empty 0 0 i ε j).obj
        ((complexCategory.translation Empty 0 0 (fun _ => 2)).obj evenLine))
      = if i = -1 ∧ ε = 0 ∧ j = 0 then 1 else 0 := by
  have e : ((hmfHomology Empty 0 0 i ε j).obj
        ((complexCategory.translation Empty 0 0 (fun _ => 2)).obj evenLine))
      = (hmfHomology Empty 0 0 i ε j).obj
        ((BoundedHomotopyCategory.translation (hmf Empty 0 0 (fun _ => 2)) 1).obj evenLine) := rfl
  rw [e, finrank_hmfHomology_translation, finrank_hmfHomology_evenLine]
  have key : (i + 1 = 0) = (i = -1) := propext ⟨fun h => by omega, fun h => by omega⟩
  simp only [key]

/-- Example. The even line is not a zero object of `K_w`. -/
theorem not_isZero_evenLine :
    ¬ @IsZero (complexCategory Empty 0 0 (fun _ => 2)).1 _ evenLine := by
  intro h
  have h1 := (hmfHomology Empty 0 0 0 0 0).map_isZero h
  have := ModuleCat.subsingleton_of_isZero h1
  have h2 := finrank_hmfHomology_evenLine 0 0 0
  rw [Module.finrank_zero_of_subsingleton, if_pos ⟨rfl, rfl, rfl⟩] at h2
  exact zero_ne_one h2

/-- Non-example. The functor `⟨1⟩` is not the identity up to isomorphism: the even line is not
isomorphic to its image, the odd line. -/
theorem not_nonempty_parityShift_evenLine_iso :
    ¬ Nonempty
      ((complexCategory.parityShift Empty 0 0 (fun _ => 2)).obj evenLine ≅ evenLine) := by
  rintro ⟨φ⟩
  have h1 := ((hmfHomology Empty 0 0 0 0 0).mapIso φ).toLinearEquiv.finrank_eq
  rw [finrank_homology_parityShift_evenLine, finrank_hmfHomology_evenLine,
    if_neg (by decide), if_pos ⟨rfl, rfl, rfl⟩] at h1
  exact zero_ne_one h1

/-- Non-example. The functor `{1}` is not the identity up to isomorphism: the even line is not
isomorphic to its image. -/
theorem not_nonempty_gradingShift_evenLine_iso :
    ¬ Nonempty
      ((complexCategory.gradingShift Empty 0 0 (fun _ => 2)).obj evenLine ≅ evenLine) := by
  rintro ⟨φ⟩
  have h1 := ((hmfHomology Empty 0 0 0 0 0).mapIso φ).toLinearEquiv.finrank_eq
  rw [finrank_homology_gradingShift_evenLine, finrank_hmfHomology_evenLine,
    if_neg (by norm_num), if_pos ⟨rfl, rfl, rfl⟩] at h1
  exact zero_ne_one h1

/-- Non-example. The functor `[1]` is not the identity up to isomorphism: the even line is not
isomorphic to its image. -/
theorem not_nonempty_translation_evenLine_iso :
    ¬ Nonempty
      ((complexCategory.translation Empty 0 0 (fun _ => 2)).obj evenLine ≅ evenLine) := by
  rintro ⟨φ⟩
  have h1 := ((hmfHomology Empty 0 0 0 0 0).mapIso φ).toLinearEquiv.finrank_eq
  rw [finrank_homology_translation_evenLine, finrank_hmfHomology_evenLine,
    if_neg (by norm_num), if_pos ⟨rfl, rfl, rfl⟩] at h1
  exact zero_ne_one h1

end EvenLine

section Koszul

open MvPolynomial

/-- The degree of `y`, in the form that the factorization `{x, y}` asks for. -/
theorem hasDegree_X_one :
    HasDegree (X 1 : MvPolynomial (Fin 2) ℚ) (2 * ((1 : ℕ) + 1) - 2) := by
  have h := hasDegree_X (ι := Fin 2) 1
  have e : (2 * (((1 : ℕ) : ℤ) + 1) - 2) = 2 := by norm_num
  rw [e]
  exact h

/-- Example. The graded factorization `{x, y}` of the potential `x y` over `ℚ[x, y]`, for
`n = 1` and both variables of degree `2`: the factorization `R → R → R` with the maps `x` and
`y`. -/
noncomputable def koszulXY : GradedFactorization (Fin 2) 1 (X 0 * X 1) :=
  koszul 1 (X 0) (X 1) 2 (hasDegree_X 0) hasDegree_X_one

/-- Example. The factorization `{x, y}` has finite-dimensional cohomology. -/
theorem finiteDimensional_cohomology_koszulXY :
    FiniteDimensional ℚ (Weighted.of koszulXY).cohomology :=
  @finiteDimensional_quot_of_finite _ (inferInstanceAs (Finite (Fin 2))) _

/-- Value. The cohomology of `{x, y}` has rank one in each parity, in degree `0`. -/
theorem finrank_cohomology_koszulXY (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ (koszulXY.cohomology ε j) = if j = 0 then 1 else 0 := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hall : ∀ g : Fin 2, g = 0 ∨ g = 1 := by decide
  have h := GradedFactorization.finrank_cohomology_of_two koszulXY (0 : Fin 2) (1 : Fin 2) hne
    hall (X 0) (X 1) (koszul_d_basis_zero 1 _ _ _ _ _) (koszul_d_basis_one 1 _ _ _ _ _)
    (constantCoeff_X (R := ℚ) (0 : Fin 2)) (constantCoeff_X (R := ℚ) (1 : Fin 2)) ε j
  rw [h]
  have hp0 : koszulXY.parity (0 : Fin 2) = 0 := rfl
  have hp1 : koszulXY.parity (1 : Fin 2) = 1 := rfl
  have hd0 : koszulXY.deg (0 : Fin 2) = 0 := rfl
  have hd1 : koszulXY.deg (1 : Fin 2) = 0 := by
    show ((1 : ℕ) : ℤ) + 1 - 2 = 0
    norm_num
  rw [hp0, hp1, hd0, hd1]
  have e3 : ((0 : ℤ) = j) = (j = 0) := propext eq_comm
  simp only [e3]
  by_cases hj : j = 0
  · have key : ∀ ε : ZMod 2, (if (0 : ZMod 2) = ε ∧ True then 1 else 0)
        + (if (1 : ZMod 2) = ε ∧ True then 1 else 0) = 1 := by decide
    simpa [hj] using key ε
  · simp [hj]

/-- Example. The complex of `K_w`, for `w = x y`, with `{x, y}` in homological degree `0`. -/
noncomputable def koszulComplex : (complexCategory (Fin 2) 1 (X 0 * X 1) (fun _ => 2)).1 :=
  hmfSingle koszulXY finiteDimensional_cohomology_koszulXY

/-- Value. The homology of the complex `{x, y}` has rank one in homological degree `0`, each
parity and degree `0`, and vanishes elsewhere. -/
theorem finrank_homology_koszulComplex (i : ℤ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((hmfHomology (Fin 2) 1 (X 0 * X 1) i ε j).obj koszulComplex)
      = if i = 0 ∧ j = 0 then 1 else 0 := by
  rw [koszulComplex, finrank_hmfHomology_hmfSingle, finrank_cohomology_koszulXY]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]

/-- Value. The homology of `{x, y}⟨1⟩` has rank one in the same tridegrees as that of
`{x, y}`. -/
theorem finrank_homology_parityShift_koszulComplex (i : ℤ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((hmfHomology (Fin 2) 1 (X 0 * X 1) i ε j).obj
        ((complexCategory.parityShift (Fin 2) 1 (X 0 * X 1) (fun _ => 2)).obj koszulComplex))
      = if i = 0 ∧ j = 0 then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_parityShift_comp_homology_iso (Fin 2) 1 (X 0 * X 1) i ε j
  refine (e.app koszulComplex).toLinearEquiv.finrank_eq.trans ?_
  rw [finrank_homology_koszulComplex]

/-- Value. The homology of `{x, y}{1}` has rank one in homological degree `0`, each parity and
degree `1`, and vanishes elsewhere. -/
theorem finrank_homology_gradingShift_koszulComplex (i : ℤ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((hmfHomology (Fin 2) 1 (X 0 * X 1) i ε j).obj
        ((complexCategory.gradingShift (Fin 2) 1 (X 0 * X 1) (fun _ => 2)).obj koszulComplex))
      = if i = 0 ∧ j = 1 then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_gradingShift_comp_homology_iso (Fin 2) 1 (X 0 * X 1) i ε j
  refine (e.app koszulComplex).toLinearEquiv.finrank_eq.trans ?_
  rw [finrank_homology_koszulComplex]
  have key : (j - 1 = 0) = (j = 1) := propext ⟨fun h => by omega, fun h => by omega⟩
  simp only [key]

/-- Value. The homology of `{x, y}[1]` has rank one in homological degree `-1`, each parity and
degree `0`, and vanishes elsewhere. -/
theorem finrank_homology_translation_koszulComplex (i : ℤ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((hmfHomology (Fin 2) 1 (X 0 * X 1) i ε j).obj
        ((complexCategory.translation (Fin 2) 1 (X 0 * X 1) (fun _ => 2)).obj koszulComplex))
      = if i = -1 ∧ j = 0 then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_translation_comp_homology_iso (Fin 2) 1 (X 0 * X 1) i ε j
  refine (e.app koszulComplex).toLinearEquiv.finrank_eq.trans ?_
  rw [finrank_homology_koszulComplex]
  have key : (i + 1 = 0) = (i = -1) := propext ⟨fun h => by omega, fun h => by omega⟩
  simp only [key]

/-- Example. The complex `{x, y}` is not a zero object of `K_w`. -/
theorem not_isZero_koszulComplex : ¬ IsZero koszulComplex := by
  intro h
  have h1 := (hmfHomology (Fin 2) 1 (X 0 * X 1) 0 0 0).map_isZero h
  have := ModuleCat.subsingleton_of_isZero h1
  have h2 := finrank_homology_koszulComplex 0 0 0
  rw [Module.finrank_zero_of_subsingleton, if_pos ⟨rfl, rfl⟩] at h2
  exact zero_ne_one h2

end Koszul

end complexCategory

end MatrixFactorization
