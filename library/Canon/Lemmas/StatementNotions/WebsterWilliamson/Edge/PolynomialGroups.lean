import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Maps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.LinearForm
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Groups of maps as modules of polynomials

A torus acts on an affine space by characters. The functions on the linear subspaces where some
coordinates vanish, and coefficients on such subspaces, have groups of maps. If the groups with
coefficients on the whole space are modules of polynomials, and restriction multiplies with
characters, then so are all groups.

## Main results

* `StatementNotions.WebsterWilliamson.Edge.exists_maps_equiv`: the groups are modules of polynomials.
-/

universe w v u

open CategoryTheory DerivedCategory MvPolynomial TensorProduct

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {κ : Type}

theorem map_linearForm [Fintype κ] {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K)
    (χ : κ → ℤ) : map φ (linearForm R χ) = linearForm K χ := by
  simp [linearForm]

/-- The monomials of a degree are a basis. -/
theorem exists_evenPolynomials_basis (κ R : Type) [CommRing R] (n : ℤ) :
    ∃ b : Module.Basis {d : κ →₀ ℕ | Finsupp.weight (fun _ ↦ (2 : ℤ)) d = n} R
      (evenPolynomials κ R n), ∀ d, (b d).1 = monomial d.1 1 := by
  have h := weightedHomogeneousSubmodule_eq_finsupp_supported R (fun _ : κ ↦ (2 : ℤ)) n
  refine ⟨(basisRestrictSupport R _).map (LinearEquiv.ofEq _ _ h.symm), fun d ↦ ?_⟩
  exact congrArg AddMonoidAlgebra.ofCoeff (Finsupp.supportedEquivFinsupp_symm_single (R := R) _ d 1)

/-- Extension of scalars of the polynomials of a degree. -/
theorem exists_baseChange_equiv {R : Type} [CommRing R] (K : Type) [CommRing K] [Algebra R K]
    (n : ℤ) : ∃ e : K ⊗[R] evenPolynomials κ R n ≃ₗ[K] evenPolynomials κ K n,
      ∀ c p, (e (c ⊗ₜ p)).1 = c • map (algebraMap R K) p.1 := by
  obtain ⟨b, hb⟩ := exists_evenPolynomials_basis κ R n
  obtain ⟨b', hb'⟩ := exists_evenPolynomials_basis κ K n
  let e := (b.baseChange K).equiv b' (Equiv.refl _)
  refine ⟨e, fun c p ↦ ?_⟩
  have h : (evenPolynomials κ K n).subtype.restrictScalars R ∘ₗ e.toLinearMap.restrictScalars R ∘ₗ
      TensorProduct.mk R K _ 1 = (mapAlgHom (Algebra.ofId R K)).toLinearMap ∘ₗ
        (evenPolynomials κ R n).subtype := b.ext fun d ↦ by
    have h₁ : e (1 ⊗ₜ b d) = b' d := by
      rw [← Module.Basis.baseChange_apply, Module.Basis.equiv_apply]
      rfl
    refine (congrArg Subtype.val h₁).trans ((hb' d).trans ?_)
    refine Eq.trans ?_ (congrArg (map (algebraMap R K)) (hb d)).symm
    rw [map_monomial, map_one (algebraMap R K)]
  rw [← mul_one c, ← smul_eq_mul, ← smul_tmul', map_smul, smul_eq_mul, mul_one]
  exact congrArg (c • ·) (LinearMap.congr_fun h p)

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A] {R : Type}
  [CommRing R] [Linear R A]

section Hom

variable (R) in
/-- Composition with a map on either side. -/
def homMap {X X' : A} {E E' : DerivedCategory A} (f : X' ⟶ X) (g : E ⟶ E') (a : ℤ) :
    ShiftedHom ((singleFunctor A 0).obj X) E a →ₗ[R]
      ShiftedHom ((singleFunctor A 0).obj X') E' a where
  toFun x := (singleFunctor A 0).map f ≫ x ≫ g⟦a⟧'
  map_add' := by simp
  map_smul' := by simp

theorem homMap_homMap {X X' X'' : A} {E E' E'' : DerivedCategory A} (f : X' ⟶ X) (g : E ⟶ E')
    (f' : X'' ⟶ X') (g' : E' ⟶ E'') (a : ℤ) (x : ShiftedHom ((singleFunctor A 0).obj X) E a) :
    homMap R f' g' a (homMap R f g a x) = homMap R (f' ≫ f) (g ≫ g') a x := by
  simp [homMap]

end Hom

variable {ι N : Type} {P : Finset ι ⥤ A} {L : Finset N ⥤ DerivedCategory A} {a : ℤ}

theorem homMap_map_id (J : Finset ι) (I : Finset N)
    (x : ShiftedHom ((singleFunctor A 0).obj (P.obj J)) (L.obj I) a) :
    homMap R (P.map (𝟙 J)) (𝟙 (L.obj I)) a x = x := by
  simp [homMap]

variable [DecidableEq ι] [DecidableEq N] {f : N ↪ ι}

section Restriction

variable {I : Finset N} (h₃ : ∀ (J : Finset ι), ∀ i ∈ I, Function.Bijective
  (homMap R (P.map (homOfLE (J.subset_insert (f i)))) (𝟙 (L.obj I)) a))

include h₃

theorem bijective_homMap_of_eq_union {J : Finset ι} {T : Finset N} (hT : T ⊆ I) {J' : Finset ι}
    (hJ : J' = J ∪ T.map f) (h : J ≤ J') :
    Function.Bijective (homMap R (P.map (homOfLE h)) (𝟙 (L.obj I)) a) := by
  induction T using Finset.induction_on generalizing J' with
  | empty =>
    obtain rfl : J = J' := by simpa using hJ.symm
    have : ⇑(homMap R (P.map (homOfLE h)) (𝟙 (L.obj I)) a) = id := funext (homMap_map_id J I)
    exact this ▸ Function.bijective_id
  | insert i T hi ih =>
    rw [Finset.map_insert, Finset.union_insert] at hJ
    subst hJ
    have h₁ := ih ((Finset.subset_insert i T).trans hT) rfl Finset.subset_union_left
    have h₂ := h₁.comp (h₃ (J ∪ T.map f) i (hT (Finset.mem_insert_self i T)))
    convert h₂ using 1
    funext x
    have h₄ : P.map (homOfLE h) = P.map (homOfLE Finset.subset_union_left) ≫
        P.map (homOfLE ((J ∪ T.map f).subset_insert (f i))) := P.map_comp (homOfLE _) (homOfLE _)
    rw [Function.comp_apply, homMap_homMap, Category.comp_id, h₄]

/-- The coordinates of the coefficients can be removed from the functions. -/
theorem bijective_homMap_sdiff (J : Finset ι) :
    Function.Bijective (homMap R (P.map (homOfLE (Finset.sdiff_subset (s := J) (t := I.map f))))
      (𝟙 (L.obj I)) a) := by
  refine bijective_homMap_of_eq_union h₃ (T := I.filter fun i ↦ f i ∈ J) (Finset.filter_subset _ _)
    ?_ _
  ext j
  simp
  grind

end Restriction

section Equiv

variable [Fintype κ] {χ : ι → κ → ℤ}
  {e : ∀ J : Finset ι, ShiftedHom ((singleFunctor A 0).obj (P.obj J)) (L.obj ∅) a ≃ₗ[R]
    evenPolynomials κ R (a - 2 * J.card)}
  (he : ∀ {J J' : Finset ι} (h : J ≤ J') x, (e J (homMap R (P.map (homOfLE h)) (𝟙 _) a x)).1 =
    (∏ j ∈ J' \ J, linearForm R (χ j)) * (e J' x).1)
  (h₂ : ∀ (J : Finset ι) (I : Finset N), Disjoint J (I.map f) → Function.Bijective
    (homMap R (𝟙 (P.obj J)) (L.map (homOfLE I.empty_subset)) a))
  (h₃ : ∀ (J : Finset ι) (I : Finset N), ∀ i ∈ I, Function.Bijective
    (homMap R (P.map (homOfLE (J.subset_insert (f i)))) (𝟙 (L.obj I)) a))

include he h₂ h₃ in
/-- The groups over the ground ring are modules of polynomials. -/
theorem exists_equiv :
    ∃ e : ∀ (J : Finset ι) (I : Finset N),
        ShiftedHom ((singleFunctor A 0).obj (P.obj J)) (L.obj I) a ≃ₗ[R]
          evenPolynomials κ R (a - 2 * (J \ I.map f).card),
      (∀ {J J' : Finset ι} (h : J ≤ J') (I : Finset N) x,
        (e J I (homMap R (P.map (homOfLE h)) (𝟙 _) a x)).1 =
          (∏ j ∈ (J' \ J) \ I.map f, linearForm R (χ j)) * (e J' I x).1) ∧
      ∀ (J : Finset ι) {I I' : Finset N} (h : I ≤ I') x,
        (e J I' (homMap R (𝟙 _) (L.map (homOfLE h)) a x)).1 =
          (∏ i ∈ I' \ I with f i ∈ J, linearForm R (χ (f i))) * (e J I x).1 := by
  let e₁ (J : Finset ι) (I : Finset N) :=
    LinearEquiv.ofBijective _ (bijective_homMap_sdiff (h₃ · I) J)
  let e₂ (J : Finset ι) (I : Finset N) :=
    LinearEquiv.ofBijective _ (h₂ (J \ I.map f) I Finset.sdiff_disjoint)
  have h₄ {J J' : Finset ι} (h : J ≤ J') {I I' : Finset N} (h' : I ≤ I')
      (x : ShiftedHom ((singleFunctor A 0).obj (P.obj J')) (L.obj I) a) :
      (e₂ J I').symm (e₁ J I' (homMap R (P.map (homOfLE h)) (L.map (homOfLE h')) a x)) =
        homMap R (P.map (homOfLE (Finset.sdiff_subset_sdiff h (Finset.map_subset_map.2 h'))))
          (𝟙 _) a ((e₂ J' I).symm (e₁ J' I x)) := by
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    have h₅ := congrArg (homMap R
      (P.map (homOfLE (Finset.sdiff_subset_sdiff h (Finset.map_subset_map.2 h'))))
      (L.map (homOfLE h')) a) ((e₂ J' I).apply_symm_apply (e₁ J' I x))
    refine (homMap_homMap _ _ _ _ _ _).trans (Eq.trans ?_ (h₅.symm.trans ?_))
    · refine Eq.trans ?_ (homMap_homMap _ _ _ _ _ _).symm
      rw [← P.map_comp, ← P.map_comp, Category.comp_id, Category.id_comp]
      rfl
    · refine (homMap_homMap _ _ _ _ _ _).trans (Eq.trans ?_ (homMap_homMap _ _ _ _ _ _).symm)
      rw [← L.map_comp, Category.comp_id, Category.id_comp, Category.id_comp]
      rfl
  refine ⟨fun J I ↦ (e₁ J I).trans ((e₂ J I).symm.trans (e (J \ I.map f))), fun {J J'} h I x ↦ ?_,
    fun J {I I'} h x ↦ ?_⟩
  · have h₅ := h₄ h le_rfl x
    have h₆ : (J' \ J) \ I.map f = (J' \ I.map f) \ (J \ I.map f) := by
      ext
      simp
      tauto
    rw [h₆]
    refine Eq.trans (congrArg (fun y ↦ (e (J \ I.map f) y).1) (Eq.trans ?_ h₅)) (he _ _)
    rw [← L.map_id]
    rfl
  · have h₅ := h₄ le_rfl h x
    have h₆ : ((I' \ I).filter fun i ↦ f i ∈ J).map f = (J \ I.map f) \ (J \ I'.map f) := by
      ext
      simp
      grind
    rw [← Finset.prod_map _ f fun j ↦ linearForm R (χ j), h₆]
    refine Eq.trans (congrArg (fun y ↦ (e (J \ I'.map f) y).1) (Eq.trans ?_ h₅)) (he _ _)
    rw [← P.map_id]
    rfl

end Equiv

/-- If the groups of maps from the functions on the linear subspaces are modules of polynomials, and
restriction multiplies with the characters of the coordinates, then the same is true for
coefficients on linear subspaces. -/
theorem exists_maps_equiv [Fintype κ] {χ : ι → κ → ℤ} (P : Finset ι ⥤ A) (K : Type) [Field K]
    [Algebra R K] (L : Finset N ⥤ DerivedCategory A)
    (h₁ : ∀ a : ℤ, ∃ e : ∀ J : Finset ι, ShiftedHom ((singleFunctor A 0).obj (P.obj J)) (L.obj ∅) a
        ≃ₗ[R] evenPolynomials κ R (a - 2 * J.card),
      ∀ {J J' : Finset ι} (h : J ≤ J') x,
        (e J ((singleFunctor A 0).map (P.map (homOfLE h)) ≫ x)).1 =
          (∏ j ∈ J' \ J, linearForm R (χ j)) * (e J' x).1)
    (h₂ : ∀ (J : Finset ι) (I : Finset N) (a : ℤ), Disjoint J (I.map f) →
      Function.Bijective fun x : ShiftedHom ((singleFunctor A 0).obj (P.obj J)) (L.obj ∅) a ↦
        (x ≫ (L.map (homOfLE I.empty_subset))⟦a⟧' :
          ShiftedHom ((singleFunctor A 0).obj (P.obj J)) (L.obj I) a))
    (h₃ : ∀ (J : Finset ι) (I : Finset N) (a : ℤ), ∀ i ∈ I, Function.Bijective
      fun x : ShiftedHom ((singleFunctor A 0).obj (P.obj (insert (f i) J))) (L.obj I) a ↦
        ((singleFunctor A 0).map (P.map (homOfLE (J.subset_insert (f i)))) ≫ x :
          ShiftedHom ((singleFunctor A 0).obj (P.obj J)) (L.obj I) a)) :
    ∃ e : ∀ (J : Finset ι) (I : Finset N) (a : ℤ),
        Maps R K (P.obj J) (L.obj I) a ≃ₗ[K] evenPolynomials κ K (a - 2 * (J \ I.map f).card),
      (∀ {J J' : Finset ι} (h : J ≤ J') (I : Finset N) a x,
        (e J I a (Maps.map (P.map (homOfLE h)) (𝟙 _) a x)).1 =
          (∏ j ∈ (J' \ J) \ I.map f, linearForm K (χ j)) * (e J' I a x).1) ∧
      ∀ (J : Finset ι) {I I' : Finset N} (h : I ≤ I') a x,
        (e J I' a (Maps.map (𝟙 _) (L.map (homOfLE h)) a x)).1 =
          (∏ i ∈ I' \ I with f i ∈ J, linearForm K (χ (f i))) * (e J I a x).1 := by
  choose e' he' using h₁
  have he'' a {J J' : Finset ι} (h : J ≤ J') x :
      (e' a J (homMap R (P.map (homOfLE h)) (𝟙 _) a x)).1 =
        (∏ j ∈ J' \ J, linearForm R (χ j)) * (e' a J' x).1 := by
    rw [← he' a h]
    simp [homMap]
  have h₂' a (J : Finset ι) (I : Finset N) (h : Disjoint J (I.map f)) : Function.Bijective
      (homMap R (𝟙 (P.obj J)) (L.map (homOfLE I.empty_subset)) a) := by
    convert h₂ J I a h using 1
    ext x
    simp [homMap]
  have h₃' a (J : Finset ι) (I : Finset N) i (h : i ∈ I) : Function.Bijective
      (homMap R (P.map (homOfLE (J.subset_insert (f i)))) (𝟙 (L.obj I)) a) := by
    convert h₃ J I a i h using 1
    ext x
    simp [homMap]
  choose e he he₂ using fun a ↦ exists_equiv (he'' a) (h₂' a) (h₃' a)
  choose c hc using exists_baseChange_equiv (κ := κ) (R := R) K
  refine ⟨fun J I a ↦ (LinearEquiv.baseChange R K _ _ (e a J I)).trans (c _),
    fun {J J'} h I a x ↦ ?_, fun J {I I'} h a x ↦ ?_⟩
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Submodule.coe_add, mul_add, hx, hy]
    | tmul k x =>
      have h₄ := congrArg (map (algebraMap R K)) (he a h I x)
      simp only [map_mul, map_prod, map_linearForm] at h₄
      refine (hc _ _ _).trans (Eq.trans ?_ (congrArg _ (hc _ _ _)).symm)
      rw [mul_smul_comm]
      exact congrArg (k • ·) h₄
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Submodule.coe_add, mul_add, hx, hy]
    | tmul k x =>
      have h₄ := congrArg (map (algebraMap R K)) (he₂ a J h x)
      simp only [map_mul, map_prod, map_linearForm] at h₄
      refine (hc _ _ _).trans (Eq.trans ?_ (congrArg _ (hc _ _ _)).symm)
      rw [mul_smul_comm]
      exact congrArg (k • ·) h₄

end StatementNotions.WebsterWilliamson.Edge
