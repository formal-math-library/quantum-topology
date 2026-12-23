import Canon.Lemmas.StatementNotions.WebsterWilliamson.CircleBundleRing

/-!
# Spaces with polynomial cohomology

Let `ℓ` be a finite family of lines in Hilbert space that depend on a point of a Hausdorff space
`X`.  If the space of tuples of unit vectors in these lines is contractible, the cohomology ring of
`X` is the polynomial ring in the classes of the lines.

## Main results

* `exists_hasEulerClass_line`: the class of degree two of the space of lines.
* `commute_lineElement`: the classes of lines commute.
* `exists_algEquiv_cohomologyRing`: the cohomology ring is a polynomial ring.
-/

universe w

open CategoryTheory Limits TopCat.Sheaf TopCat.Sheaf.Microlocal _root_.WebsterWilliamson DirectSum

noncomputable section

namespace StatementNotions.WebsterWilliamson

attribute [local instance] sheafLinear endGRing endGAlgebra

section Spaces

variable {X : Type*} [TopologicalSpace X]

/-- Products of contractible spaces are contractible. -/
instance {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ContractibleSpace (X i)] :
    ContractibleSpace (∀ i, X i) := by
  choose x h using fun i ↦ id_nullhomotopic (X i)
  exact (contractible_iff_id_nullhomotopic _).2 ⟨x, ContinuousMap.Homotopic.piMap h⟩

/-- The unit vectors in the lines of a tuple of lines are arbitrary unit vectors. -/
instance {ι : Type*} : ContractibleSpace (UnitVectors fun i : ι ↦
    (ContinuousMap.eval i : C(ι → Line, Line))) :=
  Homeomorph.contractibleSpace (Y := ι → UnitVector)
    { toFun := fun z ↦ z.1.2
      invFun := fun u ↦ ⟨(fun i ↦ (u i).line, u), fun _ ↦ rfl⟩
      left_inv := fun z ↦ Subtype.ext (Prod.ext (funext z.2) rfl)
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- Without lines the tuples of unit vectors are the points of the space. -/
theorem contractibleSpace_of_unitVectors (ℓ : Fin 0 → C(X, Line))
    [ContractibleSpace (UnitVectors ℓ)] : ContractibleSpace X :=
  Homeomorph.contractibleSpace (Y := UnitVectors ℓ)
    { toFun := fun x ↦ ⟨(x, Fin.elim0), fun i ↦ i.elim0⟩
      invFun := fun z ↦ z.1.1
      continuous_toFun := by fun_prop
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _)) }

/-- The order of the lines does not matter. -/
def unitVectorsCongr {ι κ : Type*} (σ : κ ≃ ι) (ℓ : ι → C(X, Line)) :
    UnitVectors (fun i ↦ ℓ (σ i)) ≃ₜ UnitVectors ℓ where
  toFun z := ⟨(z.1.1, fun i ↦ z.1.2 (σ.symm i)), fun i ↦ by simpa using z.2 (σ.symm i)⟩
  invFun z := ⟨(z.1.1, fun i ↦ z.1.2 (σ i)), fun i ↦ z.2 (σ i)⟩
  left_inv z := Subtype.ext (Prod.ext rfl (funext fun i ↦ by simp))
  right_inv z := Subtype.ext (Prod.ext rfl (funext fun i ↦ by simp))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The tuples of unit vectors in some lines, over the circle bundle of the first line. -/
def unitVectorsSucc {N : ℕ} (ℓ : Fin (N + 1) → C(X, Line)) :
    UnitVectors ℓ ≃ₜ
      UnitVectors fun i : Fin N ↦ (ℓ i.succ).comp (CircleBundle.base (l := ℓ 0)) where
  toFun z := ⟨(⟨(z.1.1, z.1.2 0), z.2 0⟩, fun i ↦ z.1.2 i.succ), fun i ↦ z.2 i.succ⟩
  invFun z := ⟨(z.1.1.1.1, Fin.cons z.1.1.1.2 z.1.2), Fin.cases z.1.1.2 z.2⟩
  left_inv z := Subtype.ext (Prod.ext rfl (Fin.cons_self_tail z.1.2))
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_) _
    · fun_prop
    · fun_prop
  continuous_invFun := by
    have h₁ := CircleBundle.base (l := ℓ 0).continuous
    have h₂ := CircleBundle.vector (l := ℓ 0).continuous
    refine Continuous.subtype_mk (Continuous.prodMk (h₁.comp (by fun_prop)) ?_) _
    exact Continuous.finCons (h₂.comp (by fun_prop)) (by fun_prop)

end Spaces

variable {k : Type} [CommRing k] {X Y : TopCat.{0}}
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]

variable (k) in
/-- The unit vectors over the space of lines have an Euler class. -/
theorem exists_hasEulerClass_line :
    ∃ x, HasEulerClass (k := k) (TopCat.ofHom UnitVector.line) x :=
  exists_isEulerClass (isUnitCone_circleBundle isFreeQuotient_line (pointPlus k))

/-- The class of a family of lines, as an element of the cohomology ring. -/
def lineElement (x : CohomologyClass k (TopCat.of Line) 2) (ℓ : C(X, Line)) : CohomologyRing k X :=
  DirectSum.of (CohomologyClass k X) 2 (pullClass (TopCat.ofHom ℓ) x)

variable {x : CohomologyClass k (TopCat.of Line) 2}

/-- The inverse image of the class of a family of lines. -/
theorem cohomologyMap_lineElement {ℓ : C(X, Line)} {f : C(Y, X)} {m : C(Y, Line)}
    (h : ∀ y, ℓ (f y) = m y) :
    cohomologyMap k (TopCat.ofHom f) (lineElement x ℓ) = lineElement x m := by
  obtain rfl : ℓ.comp f = m := ContinuousMap.ext h
  exact (cohomologyMap_of _ _).trans
    (congrArg _ (pullClass_comp (TopCat.ofHom f) (TopCat.ofHom ℓ) x).symm)

/-- Classes of lines that commute do so after inverse images. -/
theorem commute_lineElement_comp {ℓ m : C(X, Line)}
    (h : Commute (lineElement x ℓ) (lineElement x m)) (f : C(Y, X)) :
    Commute (lineElement x (ℓ.comp f)) (lineElement x (m.comp f)) := by
  have h₁ := h.map (cohomologyMap k (TopCat.ofHom f))
  rwa [cohomologyMap_lineElement (m := ℓ.comp f) fun _ ↦ rfl,
    cohomologyMap_lineElement (m := m.comp f) fun _ ↦ rfl] at h₁

/-- The class of a constant line vanishes. -/
theorem lineElement_const (y : Line) : lineElement x (.const X y) = 0 := by
  rw [lineElement, pullClass_const y (fun _ ↦ rfl) two_ne_zero, map_zero]

variable (hx : HasEulerClass (TopCat.ofHom UnitVector.line) x)
include hx

/-- The classes of degree zero are the scalars, and those of degree two are the combinations of the
classes of the lines. -/
theorem cohomologyClass_of_contractibleSpace [T2Space X] {N : ℕ} (ℓ : Fin N → C(X, Line))
    [ContractibleSpace (UnitVectors ℓ)] :
    (∀ b : CohomologyClass k X 0, ∃ r : k, r • oneClass k X = b) ∧
      Submodule.span k (Set.range fun i ↦ pullClass (TopCat.ofHom (ℓ i)) x) = ⊤ := by
  induction N generalizing X with
  | zero =>
    have := contractibleSpace_of_unitVectors ℓ
    have h := isIso_unit_toPoint (k := k) (X := X)
    refine ⟨(bijective_smul_oneClass h).2, Submodule.eq_top_iff'.2 fun a ↦ ?_⟩
    rw [cohomologyClass_eq_zero_of_ne h two_ne_zero a]
    exact zero_mem _
  | succ N ih =>
    have h := hasEulerClass_circleProj (ℓ 0) hx
    have := (unitVectorsSucc ℓ).symm.contractibleSpace
    obtain ⟨h₁, h₂⟩ := ih (X := TopCat.of (CircleBundle (ℓ 0)))
      fun i ↦ (ℓ i.succ).comp CircleBundle.base
    have h₃ := h.exists_smul_oneClass h₁
    have h₄ (i : Fin N) : pullClass (TopCat.ofHom ((ℓ i.succ).comp CircleBundle.base)) x =
        pullClass (circleProj (ℓ 0)) (pullClass (TopCat.ofHom (ℓ i.succ)) x) :=
      pullClass_comp _ _ x
    simp only [h₄] at h₂
    exact ⟨h₃, h.span_eq_top (x := fun i ↦ pullClass (TopCat.ofHom (ℓ i)) x) h₃ h₂⟩

/-- The cohomology ring is polynomial in the classes of the lines, if these commute. -/
theorem exists_algEquiv_of_commute [T2Space X] {N : ℕ} (ℓ : Fin N → C(X, Line))
    [ContractibleSpace (UnitVectors ℓ)]
    (hℓ : ∀ i j, Commute (lineElement x (ℓ i)) (lineElement x (ℓ j))) :
    (∀ n, Odd n → ∀ a : CohomologyClass k X n, a = 0) ∧
      ∃ e : MvPolynomial (Fin N) k ≃ₐ[k] CohomologyRing k X,
        ∀ i, e (.X i) = lineElement x (ℓ i) := by
  induction N generalizing X with
  | zero =>
    have := contractibleSpace_of_unitVectors ℓ
    have h := isIso_unit_toPoint (k := k) (X := X)
    exact ⟨fun n hn ↦ cohomologyClass_eq_zero_of_ne h (by rintro rfl; exact absurd hn (by decide)),
      (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).trans (AlgEquiv.ofBijective (Algebra.ofId k _)
        (bijective_algebraMap_cohomologyRing h)), fun i ↦ i.elim0⟩
  | succ N ih =>
    have := (unitVectorsSucc ℓ).symm.contractibleSpace
    let P := TopCat.of (CircleBundle (ℓ 0))
    have h₁ := ih (X := P) (fun i ↦ (ℓ i.succ).comp CircleBundle.base)
      fun i j ↦ commute_lineElement_comp (Y := P) (hℓ i.succ j.succ) CircleBundle.base
    obtain ⟨hP, e, he⟩ := h₁
    have h := hasEulerClass_circleProj (ℓ 0) hx
    have h₂ := exists_algHom_of_commute (k := k) hℓ
    obtain ⟨φ, hφ⟩ := h₂
    have he' (i : Fin N) : e (.X i) = cohomologyMap k (circleProj (ℓ 0)) (φ (.X i.succ)) :=
      (he i).trans ((cohomologyMap_lineElement (Y := P) fun _ ↦ rfl).symm.trans
        (congrArg _ (hφ _).symm))
    have hφ' := h.bijective hP (x := fun i ↦ pullClass (TopCat.ofHom (ℓ i)) x) rfl hφ he'
    exact ⟨h.eq_zero_of_odd hP, AlgEquiv.ofBijective φ hφ', hφ⟩

/-- The cohomology ring of the space of lines. -/
theorem exists_algEquiv_line : ∃ e : MvPolynomial (Fin 1) k ≃ₐ[k]
    CohomologyRing k (TopCat.of (Fin 1 → Line)),
      ∀ i, e (.X i) = lineElement x (X := TopCat.of (Fin 1 → Line)) (.eval i) :=
  have h (i j : Fin 1) : Commute (lineElement x (X := TopCat.of (Fin 1 → Line)) (.eval i))
      (lineElement x (X := TopCat.of (Fin 1 → Line)) (.eval j)) :=
    commute_of_subsingleton
      (fun i : Fin 1 ↦ lineElement x (X := TopCat.of (Fin 1 → Line)) (.eval i)) i j
  (exists_algEquiv_of_commute hx (X := TopCat.of (Fin 1 → Line)) (fun i : Fin 1 ↦ .eval i) h).2

omit hx in
/-- Two families of lines have commuting classes, if their classes commute up to scalars, and if the
families become equal after one inverse image, and one of them constant after another. -/
theorem commute_lineElement_of_comp {ℓ m : C(X, Line)} {n : C(Y, Line)} {s t : k} {y : Line}
    (h : lineElement x ℓ * lineElement x m =
      lineElement x m * (s • lineElement x ℓ + t • lineElement x m))
    (e : MvPolynomial (Fin 1) k ≃ₐ[k] CohomologyRing k Y) (he : e (.X 0) = lineElement x n)
    (f g : C(Y, X)) (hf : ∀ z, ℓ (f z) = y) (hf' : ∀ z, m (f z) = n z)
    (hg : ∀ z, ℓ (g z) = n z) (hg' : ∀ z, m (g z) = n z) :
    Commute (lineElement x ℓ) (lineElement x m) :=
  commute_of_algHom h e (f := cohomologyMap k (TopCat.ofHom f))
    (g := cohomologyMap k (TopCat.ofHom g))
    ((cohomologyMap_lineElement (m := .const Y y) hf).trans (lineElement_const y))
    ((cohomologyMap_lineElement hf').trans he.symm)
    ((cohomologyMap_lineElement hg).trans he.symm)
    ((cohomologyMap_lineElement hg').trans he.symm)

/-- The classes of a pair of lines commute up to scalars. -/
theorem exists_lineElement_mul_eq [T2Space X] (ℓ : Fin 2 → C(X, Line))
    [ContractibleSpace (UnitVectors ℓ)] : ∃ s t : k,
      lineElement x (ℓ 0) * lineElement x (ℓ 1) =
        lineElement x (ℓ 1) * (s • lineElement x (ℓ 0) + t • lineElement x (ℓ 1)) :=
  (hasEulerClass_circleProj (ℓ 1) hx).exists_mul_eq
    (x := fun i ↦ pullClass (TopCat.ofHom (ℓ i)) x) (cohomologyClass_of_contractibleSpace hx ℓ).2

/-- The classes of a pair of lines commute, because they do so after restriction to the diagonal and
to an axis. -/
theorem commute_lineElement_eval :
    Commute (lineElement x (X := TopCat.of (Fin 2 → Line)) (.eval 0))
      (lineElement x (X := TopCat.of (Fin 2 → Line)) (.eval 1)) := by
  have h₀ := exists_algEquiv_line hx
  have h₁ := exists_lineElement_mul_eq hx (X := TopCat.of (Fin 2 → Line)) fun i : Fin 2 ↦ .eval i
  obtain ⟨e, he⟩ := h₀
  obtain ⟨s, t, h⟩ := h₁
  exact commute_lineElement_of_comp (Y := TopCat.of (Fin 1 → Line)) (n := .eval 0)
    (y := UnitVector.line (Classical.arbitrary _)) h e (he 0) (.pi ![.const _ _, .eval 0])
    (.pi ![.eval 0, .eval 0]) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl

/-- **The classes of lines commute.** -/
theorem commute_lineElement (ℓ m : C(X, Line)) : Commute (lineElement x ℓ) (lineElement x m) :=
  commute_lineElement_comp (commute_lineElement_eval hx) (.pi ![ℓ, m])

/-- The classes of lines commute. -/
theorem pullClass_comp_pullClass (f g : X ⟶ TopCat.of Line) :
    (pullClass f x).comp (pullClass g x) (show 2 + 2 = (4 : ℤ) from rfl) =
      (pullClass g x).comp (pullClass f x) rfl := by
  apply DirectSum.of_injective (β := CohomologyClass k X) 4
  exact (directSum_of_comp _ _ _).trans
    ((commute_lineElement hx g.hom f.hom).eq.trans (directSum_of_comp _ _ _).symm)

/-- **Polynomial cohomology.** The cohomology ring is the polynomial ring in the classes of the
lines, if the space of tuples of unit vectors in them is contractible. -/
theorem exists_algEquiv_cohomologyRing [T2Space X] {ι : Type*} [Finite ι] (ℓ : ι → C(X, Line))
    [ContractibleSpace (UnitVectors ℓ)] : ∃ e : MvPolynomial ι k ≃ₐ[k] CohomologyRing k X,
      ∀ i, e (.X i) = DirectSum.of _ 2 (pullClass (TopCat.ofHom (ℓ i)) x) := by
  obtain ⟨N, ⟨σ⟩⟩ := Finite.exists_equiv_fin ι
  have := (unitVectorsCongr σ.symm ℓ).contractibleSpace
  have h := exists_algEquiv_of_commute hx (fun i ↦ ℓ (σ.symm i)) fun i j ↦
    commute_lineElement hx _ _
  obtain ⟨-, e, he⟩ := h
  exact ⟨(MvPolynomial.renameEquiv k σ).trans e, fun i ↦ by simp [he, lineElement]⟩

end StatementNotions.WebsterWilliamson
