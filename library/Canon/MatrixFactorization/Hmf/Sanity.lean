import Canon.MatrixFactorization.Hmf
import Canon.Lemmas.MatrixFactorization.HmfShift
import Canon.Lemmas.MatrixFactorization.KoszulSum
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Tests for the category `hmf_w`

The morphisms of `hmf_w` are the homomorphisms modulo homotopy, and an object is zero exactly
when its identity is null-homotopic; then its cohomology vanishes. A graded factorization that
is homotopy equivalent to an object is an object. Over `ℚ[x]` with `x` of degree `1` each grading
shift `K(x; x³){k}` of the factorization `K(x; x³)` of `x⁴` is an object with cohomology of
dimension `2` and a nonzero identity, the sum of infinitely many copies of it is not an object,
and with `x` of degree `2` there is no nonzero object. The morphisms have degree `0` only:
multiplication by `x` is not a homomorphism of `K(x; x³){k}`, and there is no nonzero morphism
from `K(x; x³){j}` to `K(x; x³){k}` for `j ≠ k`. The sum of any number of copies of `K(1; b)` is
a zero object, and its projection onto `M⁰` is not a homomorphism. For variables of degree `2`
the category is a full subcategory of `hmfAll`.
-/

namespace MatrixFactorization

namespace HmfSanity

open CategoryTheory GradedFactorization

/-- Property. Every morphism of `hmf` is the class of a homomorphism of degree `0` of the
underlying graded factorizations. -/
theorem homMk_functor_map_surjective {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}
    (X Y : hmf ι n w wt) :
    Function.Surjective (fun f : X.obj.as ⟶ Y.obj.as =>
      (ObjectProperty.homMk ((Quotient.functor (Weighted.homotopyRel ι n w wt)).map f) :
        X ⟶ Y)) := by
  intro φ
  obtain ⟨f, hf⟩ := (Quotient.functor (Weighted.homotopyRel ι n w wt)).map_surjective φ.hom
  exact ⟨f, ObjectProperty.hom_ext _ hf⟩

/-- Property. Two homomorphisms of graded factorizations define the same morphism of `hmf`
exactly when they are homotopic. -/
theorem homMk_functor_map_eq_iff {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}
    (X Y : hmf ι n w wt) (f g : X.obj.as ⟶ Y.obj.as) :
    (ObjectProperty.homMk ((Quotient.functor (Weighted.homotopyRel ι n w wt)).map f) : X ⟶ Y)
        = ObjectProperty.homMk ((Quotient.functor (Weighted.homotopyRel ι n w wt)).map g)
      ↔ Weighted.Homotopic f g := by
  refine Iff.trans ?_ (Quotient.functor_map_eq_iff (Weighted.homotopyRel ι n w wt) f g)
  exact ⟨fun h => congrArg (fun φ : X ⟶ Y => φ.hom) h, fun h => ObjectProperty.hom_ext _ h⟩

/-- Property. An object of `hmf` is a zero object exactly when the identity of the underlying
graded factorization is null-homotopic. -/
theorem isZero_iff_homotopic {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}
    (X : hmf ι n w wt) :
    Limits.IsZero X ↔ Weighted.Homotopic (𝟙 X.obj.as) 0 := by
  rw [← homMk_functor_map_eq_iff X X]
  constructor
  · intro h
    exact h.eq_of_src _ _
  · intro h
    rw [Limits.IsZero.iff_id_eq_zero]
    have h1 : (𝟙 X : X ⟶ X)
        = ObjectProperty.homMk ((Quotient.functor (Weighted.homotopyRel ι n w wt)).map
          (𝟙 X.obj.as)) := rfl
    have hadd := Quotient.functor_additive (Weighted.homotopyRel ι n w wt)
      (fun _ _ _ _ _ _ h h' => Weighted.Homotopic.add h h')
    rw [h1, h]
    refine ObjectProperty.hom_ext _ ?_
    show (Quotient.functor (Weighted.homotopyRel ι n w wt)).map (0 : X.obj.as ⟶ X.obj.as) = 0
    exact Functor.map_zero _ _ _

/-- Property. A graded factorization whose identity is null-homotopic has zero cohomology. -/
theorem subsingleton_cohomology_of_homotopic {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}
    {wt : ι → ℤ} (M : Weighted ι n w wt) (h : Weighted.Homotopic (𝟙 M) 0) :
    Subsingleton M.cohomology := by
  obtain ⟨h, -, e⟩ := h
  have e0 : (𝟙 M : M ⟶ M).1 - (0 : M ⟶ M).1 = LinearMap.id := sub_zero _
  have e' := congrArg (reduce M.fac.basis M.fac.basis) e
  rw [e0, reduce_id, reduce_add, reduce_comp M.fac.basis M.fac.basis M.fac.basis,
    reduce_comp M.fac.basis M.fac.basis M.fac.basis] at e'
  suffices hz : ∀ z : M.cohomology, z = 0 from ⟨fun x y => by rw [hz x, hz y]⟩
  intro z
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ z
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  show (c : M.fac.Gen →₀ ℚ) ∈ LinearMap.range M.dBar
  have hc : reduce M.fac.basis M.fac.basis M.fac.d (c : M.fac.Gen →₀ ℚ) = 0 :=
    LinearMap.mem_ker.mp c.2
  have e'' := LinearMap.congr_fun e' (c : M.fac.Gen →₀ ℚ)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hc, map_zero,
    zero_add] at e''
  exact ⟨reduce M.fac.basis M.fac.basis h c, e''.symm⟩

/-- Property. The cohomology of a zero object of `hmf` vanishes. -/
theorem subsingleton_cohomology_of_isZero {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}
    {wt : ι → ℤ} (X : hmf ι n w wt) (h : Limits.IsZero X) : Subsingleton X.obj.as.cohomology :=
  subsingleton_cohomology_of_homotopic X.obj.as ((isZero_iff_homotopic X).mp h)

/-- The map that a homomorphism induces modulo the variables commutes with the induced
differentials. -/
theorem reduce_comp_dBar {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}
    {M N : Weighted ι n w wt} (f : M ⟶ N) :
    reduce M.fac.basis N.fac.basis f.1 ∘ₗ M.dBar
      = N.dBar ∘ₗ reduce M.fac.basis N.fac.basis f.1 := by
  rw [Weighted.dBar, Weighted.dBar, ← reduce_comp, ← reduce_comp, f.2.2]

/-- Property. A graded factorization `M` with homomorphisms `f : M → N` and `g : N → M` such
that `g f` is homotopic to the identity has finite-dimensional cohomology when `N` has: the map
that `f` induces on cohomology is injective. -/
theorem finiteDimensional_cohomology_of_homotopic {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}
    {wt : ι → ℤ} {M N : Weighted ι n w wt} (f : M ⟶ N) (g : N ⟶ M)
    (h : Weighted.Homotopic (f ≫ g) (𝟙 M)) (hN : FiniteDimensional ℚ N.cohomology) :
    FiniteDimensional ℚ M.cohomology := by
  obtain ⟨h, -, e⟩ := h
  have hF := reduce_comp_dBar f
  have hG := reduce_comp_dBar g
  have e' : reduce N.fac.basis M.fac.basis g.1 ∘ₗ reduce M.fac.basis N.fac.basis f.1
      - LinearMap.id = reduce M.fac.basis M.fac.basis h ∘ₗ M.dBar
        + M.dBar ∘ₗ reduce M.fac.basis M.fac.basis h := by
    have e1 := congrArg (reduce M.fac.basis M.fac.basis) e
    rw [reduce_sub, reduce_add, reduce_comp M.fac.basis M.fac.basis M.fac.basis,
      reduce_comp M.fac.basis M.fac.basis M.fac.basis] at e1
    have e2 : reduce M.fac.basis M.fac.basis (f ≫ g).1
        = reduce N.fac.basis M.fac.basis g.1 ∘ₗ reduce M.fac.basis N.fac.basis f.1 :=
      reduce_comp M.fac.basis N.fac.basis M.fac.basis f.1 g.1
    have e3 : reduce M.fac.basis M.fac.basis (𝟙 M : M ⟶ M).1 = LinearMap.id :=
      reduce_id M.fac.basis
    rw [e2, e3] at e1
    exact e1
  have hmem : ∀ x ∈ LinearMap.ker M.dBar,
      reduce M.fac.basis N.fac.basis f.1 x ∈ LinearMap.ker N.dBar := by
    intro x hx
    have e4 := LinearMap.congr_fun hF x
    simp only [LinearMap.comp_apply] at e4
    exact LinearMap.mem_ker.mpr (by rw [← e4, LinearMap.mem_ker.mp hx, map_zero])
  have hle : (LinearMap.range M.dBar).submoduleOf (LinearMap.ker M.dBar)
      ≤ ((LinearMap.range N.dBar).submoduleOf (LinearMap.ker N.dBar)).comap
        ((reduce M.fac.basis N.fac.basis f.1).restrict hmem) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨reduce M.fac.basis N.fac.basis f.1 y, ?_⟩
    have e4 := LinearMap.congr_fun hF y
    simp only [LinearMap.comp_apply] at e4
    simp only [Submodule.coe_subtype] at hy
    simp only [Submodule.coe_subtype, LinearMap.coe_restrict_apply]
    rw [← e4, hy]
  refine FiniteDimensional.of_injective (Submodule.mapQ _ _ _ hle) ?_
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  show (c : M.fac.Gen →₀ ℚ) ∈ LinearMap.range M.dBar
  have hy' : N.dBar y = reduce M.fac.basis N.fac.basis f.1 (c : M.fac.Gen →₀ ℚ) := hy
  have hc : M.dBar (c : M.fac.Gen →₀ ℚ) = 0 := LinearMap.mem_ker.mp c.2
  have e5 := LinearMap.congr_fun e' (c : M.fac.Gen →₀ ℚ)
  have e6 := LinearMap.congr_fun hG y
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.id_apply, hc, map_zero, zero_add] at e5 e6
  refine ⟨reduce N.fac.basis M.fac.basis g.1 y - reduce M.fac.basis M.fac.basis h c, ?_⟩
  rw [map_sub, ← e6, hy', ← e5]
  abel

/-- Property. A graded factorization that is homotopy equivalent to an object of `hmf` has
finite-dimensional cohomology: it is an object of `hmf`. -/
theorem exists_obj_eq_of_iso {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}
    (X : hmf ι n w wt) (M : Weighted ι n w wt)
    (e : (Quotient.functor (Weighted.homotopyRel ι n w wt)).obj M ≅ X.obj) :
    ∃ Y : hmf ι n w wt, Y.obj.as = M := by
  obtain ⟨f, hf⟩ := (Quotient.functor (Weighted.homotopyRel ι n w wt)).map_surjective
    (X := M) (Y := X.obj.as) e.hom
  obtain ⟨g, hg⟩ := (Quotient.functor (Weighted.homotopyRel ι n w wt)).map_surjective
    (X := X.obj.as) (Y := M) e.inv
  have h : Weighted.Homotopic (f ≫ g) (𝟙 M) := by
    refine (Quotient.functor_map_eq_iff (Weighted.homotopyRel ι n w wt) _ _).mp ?_
    rw [Functor.map_comp, hf, hg, CategoryTheory.Functor.map_id]
    exact e.hom_inv_id
  exact ⟨⟨⟨M⟩, finiteDimensional_cohomology_of_homotopic f g h X.property⟩, rfl⟩

/-- Property. When an object of `hmf` is not the zero module, the potential is homogeneous of
degree `2 (n + 1)` for the degrees of the variables. -/
theorem hasDegree_potential {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}
    (X : hmf ι n w wt) (g : X.obj.as.fac.Gen) : HasDegree w (2 * (n + 1)) wt := by
  have h := (X.obj.as.fac.d_graded.comp X.obj.as.fac.d_graded) g g
  have e : X.obj.as.fac.basis.repr
      ((X.obj.as.fac.d ∘ₗ X.obj.as.fac.d) (X.obj.as.fac.basis g)) g = w := by
    rw [LinearMap.comp_apply, X.obj.as.fac.d_sq, map_smul, Module.Basis.repr_self]
    simp
  rw [e] at h
  convert h.2 using 1
  ring

/-- Property. The differential that an object of `hmf` induces modulo the variables squares to
zero, so that the coboundaries are cocycles. -/
theorem dBar_comp_dBar {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}
    (X : hmf ι n w wt) : X.obj.as.dBar ∘ₗ X.obj.as.dBar = 0 := by
  classical
  rw [Weighted.dBar, ← reduce_comp]
  refine Finsupp.lhom_ext fun g r => ?_
  have hc : MvPolynomial.constantCoeff w = 0 :=
    constantCoeff_eq_zero_of_hasDegree_ne (hasDegree_potential X g) (by positivity)
  ext h
  have e : X.obj.as.fac.d (X.obj.as.fac.d (X.obj.as.fac.basis g)) = w • X.obj.as.fac.basis g :=
    X.obj.as.fac.d_sq _
  simp [reduce, e, hc]

/-- Non-example. With the variable `x` of degree `2` the potential `x⁴` has degree `8` and not
`2 (1 + 1)`: for `n = 1` every object of `hmf` is then the zero module, while with `x` of degree
`1` the factorization `K(x; x³)` is an object. -/
theorem isEmpty_gen_of_degree_two
    (X : hmf Unit 1 (MvPolynomial.X () * MvPolynomial.X () ^ 3) (fun _ => 2)) :
    IsEmpty X.obj.as.fac.Gen := by
  refine ⟨fun g => ?_⟩
  have h := hasDegree_potential X g
  have h' : HasDegree (MvPolynomial.X () * MvPolynomial.X () ^ 3 : MvPolynomial Unit ℚ)
      (2 + 3 • 2) (fun _ => 2) :=
    (MvPolynomial.isWeightedHomogeneous_X ℚ (fun _ : Unit => (2 : ℤ)) ()).mul
      ((MvPolynomial.isWeightedHomogeneous_X ℚ (fun _ : Unit => (2 : ℤ)) ()).pow 3)
  have hne : (MvPolynomial.X () * MvPolynomial.X () ^ 3 : MvPolynomial Unit ℚ) ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero ()) (pow_ne_zero 3 (MvPolynomial.X_ne_zero ()))
  have h0 := MvPolynomial.IsWeightedHomogeneous.inj_right hne h h'
  norm_num at h0

/-- The differential of a sum of copies of `K(x; x³)` vanishes modulo the variable. -/
theorem dBar_koszulQuartic (J : Type) : (Weighted.of (koszulQuartic J)).dBar = 0 :=
  reduce_koszulSumD_eq_zero (by simp) (by simp)

/-- The sum over `J` of copies of the graded factorization `K(x; x³){k}` of `x⁴` over `ℚ[x]`, for
`n = 1` and the variable `x` of degree `1`: the free module on generators `e₀ⱼ`, of parity `0` and
degree `k`, and `e₁ⱼ`, of parity `1` and degree `1 + k`, with `d e₀ⱼ = x e₁ⱼ` and
`d e₁ⱼ = x³ e₀ⱼ`. For `J` a point and `k = 0` it is the Koszul factorization `K(x; x³)`. -/
noncomputable def quartic (J : Type) (k : ℤ) :
    Weighted Unit 1 (MvPolynomial.X () * MvPolynomial.X () ^ 3) (fun _ => 1) :=
  Weighted.of
    { carrier := (J × Fin 2) →₀ MvPolynomial Unit ℚ
      Gen := J × Fin 2
      basis := Finsupp.basisSingleOne
      parity := fun g => ![0, 1] g.2
      deg := fun g => ![0, 1] g.2 + k
      d := Finsupp.linearCombination (MvPolynomial Unit ℚ) fun g : J × Fin 2 =>
        Finsupp.single (g.1, g.2.rev) (![MvPolynomial.X (), MvPolynomial.X () ^ 3] g.2)
      d_graded := (Weighted.gradingShiftObj (Weighted.of (koszulQuartic J)) k).fac.d_graded
      d_sq := (koszulQuartic J).d_sq }

/-- Link. The factorization `quartic J k` is the grading shift by `k` of the sum over `J` of
copies of the Koszul factorization `K(x; x³)`. -/
theorem quartic_eq_gradingShiftObj (J : Type) (k : ℤ) :
    quartic J k = Weighted.gradingShiftObj (Weighted.of (koszulQuartic J)) k :=
  rfl

/-- Example. Over `ℚ[x]` with `x` of degree `1`, and for `n = 1`, each grading shift
`K(x; x³){k}` of the graded factorization `K(x; x³)` of `x⁴` is an object of `hmf`. -/
theorem exists_obj_eq_quartic (k : ℤ) :
    ∃ X : hmf Unit 1 (MvPolynomial.X () * MvPolynomial.X () ^ 3) (fun _ => 1),
      X.obj.as = quartic Unit k :=
  ⟨⟨⟨quartic Unit k⟩, finiteDimensional_quot_of_finite (G := Unit × Fin 2) _⟩, rfl⟩

/-- Value. The cohomology of `K(x; x³){k}` has dimension `2`. -/
theorem finrank_cohomology_quartic (k : ℤ)
    (X : hmf Unit 1 (MvPolynomial.X () * MvPolynomial.X () ^ 3) (fun _ => 1))
    (hX : X.obj.as = quartic Unit k) : Module.finrank ℚ X.obj.as.cohomology = 2 := by
  rw [hX]
  exact (finrank_quot_of_eq_zero (G := Unit × Fin 2) _ (dBar_koszulQuartic Unit)).trans
    (by simp)

/-- Example. The identity of `K(x; x³){k}` is not null-homotopic: it is a nonzero morphism of
`hmf`. -/
theorem id_ne_zero_of_obj_eq_quartic (k : ℤ)
    (X : hmf Unit 1 (MvPolynomial.X () * MvPolynomial.X () ^ 3) (fun _ => 1))
    (hX : X.obj.as = quartic Unit k) : 𝟙 X ≠ 0 := by
  intro h
  have hs := subsingleton_cohomology_of_isZero X ((Limits.IsZero.iff_id_eq_zero X).mpr h)
  have hr := finrank_cohomology_quartic k X hX
  rw [Module.finrank_zero_of_subsingleton] at hr
  exact absurd hr (by norm_num)

/-- Non-example. The sum of infinitely many copies of `K(x; x³){k}` is a graded factorization
whose cohomology is not finite-dimensional: it is not an object of `hmf`. -/
theorem obj_ne_quartic_nat (k : ℤ)
    (X : hmf Unit 1 (MvPolynomial.X () * MvPolynomial.X () ^ 3) (fun _ => 1)) :
    X.obj.as ≠ quartic ℕ k := by
  intro hX
  have h : FiniteDimensional ℚ X.obj.as.cohomology := X.property
  rw [hX] at h
  exact not_finiteDimensional_quot_of_infinite (G := ℕ × Fin 2) _ (dBar_koszulQuartic ℕ) h

/-- A homomorphism from `K(x; x³){j}` to `K(x; x³){k}` is multiplication by a polynomial that is
homogeneous of degree `j - k`. -/
theorem exists_hom_eq_smul_id (j k : ℤ) (f : quartic Unit j ⟶ quartic Unit k) :
    ∃ a : MvPolynomial Unit ℚ, HasDegree a (j - k) (fun _ => 1) ∧
      f.1 = a • (LinearMap.id : (koszulQuartic Unit).carrier →ₗ[MvPolynomial Unit ℚ] _) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : ((Unit × Fin 2) →₀ MvPolynomial Unit ℚ) →ₗ[MvPolynomial Unit ℚ]
      ((Unit × Fin 2) →₀ MvPolynomial Unit ℚ), F = f.1 := ⟨_, rfl⟩
  have hpar : ∀ i i' : Fin 2, i ≠ i' → F (Finsupp.single ((), i) 1) ((), i') = 0 := by
    intro i i' hii
    have h := (f.2.1 ((), i) ((), i')).1
    rw [hF]
    refine h ?_
    show ![(0 : ZMod 2), 1] i' ≠ ![(0 : ZMod 2), 1] i + 0
    fin_cases i <;> fin_cases i' <;> first | exact absurd rfl hii | decide
  have hdeg : ∀ i : Fin 2,
      HasDegree (F (Finsupp.single ((), i) 1) ((), i)) (j - k) (fun _ => 1) := by
    intro i
    have h := (f.2.1 ((), i) ((), i)).2
    rw [hF]
    have e : (quartic Unit j).fac.deg ((), i) + 0 - (quartic Unit k).fac.deg ((), i)
        = j - k := by
      show ![(0 : ℤ), 1] i + j + 0 - (![(0 : ℤ), 1] i + k) = j - k
      ring
    rw [e] at h
    exact h
  have hc : F ∘ₗ koszulSumD Unit (MvPolynomial.X ()) (MvPolynomial.X () ^ 3)
      = koszulSumD Unit (MvPolynomial.X ()) (MvPolynomial.X () ^ 3) ∘ₗ F := by
    rw [hF]
    exact f.2.2
  have hs : ∀ i : Fin 2, F (Finsupp.single ((), i) 1)
      = Finsupp.single ((), i) (F (Finsupp.single ((), i) 1) ((), i)) := by
    intro i
    ext ⟨⟨⟩, i'⟩
    by_cases hii : i = i'
    · subst hii
      simp
    · rw [hpar i i' hii, Finsupp.single_apply, if_neg (by simpa using hii)]
  have hab : F (Finsupp.single ((), 1) 1) ((), 1) = F (Finsupp.single ((), 0) 1) ((), 0) := by
    have h := congrArg (fun φ => φ (Finsupp.single ((), 0) 1) ((), 1)) hc
    simp only [LinearMap.comp_apply, koszulSumD_single, koszulSumD_apply] at h
    have e : (Finsupp.single (((), (0 : Fin 2)).1, ((), (0 : Fin 2)).2.rev)
        ((1 : MvPolynomial Unit ℚ)
          * ![MvPolynomial.X (), MvPolynomial.X () ^ 3] ((), (0 : Fin 2)).2)
          : (Unit × Fin 2) →₀ MvPolynomial Unit ℚ)
        = (MvPolynomial.X () : MvPolynomial Unit ℚ) • Finsupp.single ((), 1) 1 := by
      simp [Fin.rev]
    rw [e, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
    have h2 : (MvPolynomial.X () : MvPolynomial Unit ℚ) * F (Finsupp.single ((), 1) 1) ((), 1)
        = MvPolynomial.X () * F (Finsupp.single ((), 0) 1) ((), 0) := by
      rw [h]
      simp [Fin.rev, mul_comm]
    exact mul_left_cancel₀ (MvPolynomial.X_ne_zero ()) h2
  refine ⟨F (Finsupp.single ((), 0) 1) ((), 0), hdeg 0, ?_⟩
  rw [← hF]
  change F = F (Finsupp.single ((), 0) 1) ((), 0) • (LinearMap.id :
    ((Unit × Fin 2) →₀ MvPolynomial Unit ℚ) →ₗ[MvPolynomial Unit ℚ] _)
  refine Finsupp.lhom_ext fun g c => ?_
  obtain ⟨⟨⟩, i⟩ := g
  have e : (Finsupp.single ((), i) c : (Unit × Fin 2) →₀ MvPolynomial Unit ℚ)
      = c • Finsupp.single ((), i) 1 := by simp
  rw [e, map_smul, map_smul, hs i]
  congr 1
  rw [LinearMap.smul_apply, LinearMap.id_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
  fin_cases i
  · rfl
  · exact congrArg _ hab

/-- Non-example. Multiplication by `x`, which has degree `1`, is not a homomorphism from the
object `K(x; x³){k}` of `hmf` to itself: a homomorphism has degree `0`. -/
theorem hom_ne_X_smul_id (k : ℤ)
    (X : hmf Unit 1 (MvPolynomial.X () * MvPolynomial.X () ^ 3) (fun _ => 1))
    (hX : X.obj.as = quartic Unit k) (f : X.obj.as ⟶ X.obj.as) :
    f.1 ≠ (MvPolynomial.X () : MvPolynomial Unit ℚ) •
      (LinearMap.id : X.obj.as.fac.carrier →ₗ[MvPolynomial Unit ℚ] _) := by
  obtain ⟨⟨M⟩, hM⟩ := X
  dsimp only at hX
  subst hX
  intro hf
  obtain ⟨a, ha, e⟩ := exists_hom_eq_smul_id k k f
  rw [sub_self] at ha
  have h1 : a • (LinearMap.id : ((Unit × Fin 2) →₀ MvPolynomial Unit ℚ)
      →ₗ[MvPolynomial Unit ℚ] _) = (MvPolynomial.X () : MvPolynomial Unit ℚ) • LinearMap.id :=
    e.symm.trans hf
  have h2 := congrArg (fun φ => φ (Finsupp.single ((), 0) 1) ((), 0)) h1
  simp only [LinearMap.smul_apply, LinearMap.id_apply, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at h2
  rw [h2] at ha
  have h0 := MvPolynomial.IsWeightedHomogeneous.inj_right (MvPolynomial.X_ne_zero ()) ha
    hasDegree_X_of_degree_one
  simp at h0

/-- Non-example. For `j < k` the only homomorphism from `K(x; x³){j}` to `K(x; x³){k}` is zero:
a nonzero polynomial in `x` has no negative degree. -/
theorem hom_eq_zero_of_lt (j k : ℤ) (hjk : j < k) (f : quartic Unit j ⟶ quartic Unit k) :
    f = 0 := by
  obtain ⟨a, ha, e⟩ := exists_hom_eq_smul_id j k f
  have h0 : a = 0 := eq_zero_of_hasDegree_neg_of_degree_one ha (by omega)
  refine Subtype.ext ?_
  rw [e, h0, zero_smul]
  rfl

/-- For `k < j` every homomorphism from `K(x; x³){j}` to `K(x; x³){k}` is null-homotopic: it is
multiplication by a multiple `x q` of `x`, and `e₁ ↦ q e₀`, `e₀ ↦ 0` is a homotopy of degree
`-(n + 1)` from it to zero. -/
theorem homotopic_zero_of_lt (j k : ℤ) (hjk : k < j) (f : quartic Unit j ⟶ quartic Unit k) :
    Weighted.Homotopic f 0 := by
  classical
  obtain ⟨a, ha, e⟩ := exists_hom_eq_smul_id j k f
  obtain ⟨m, hm⟩ : ∃ m : ℕ, j - k = (m : ℤ) + 1 := ⟨(j - k - 1).toNat, by omega⟩
  rw [hm] at ha
  obtain ⟨q, hq, rfl⟩ := exists_eq_X_mul_of_hasDegree_of_degree_one ha
  refine ⟨q • koszulSumContraction Unit (ι := Unit), ?_, ?_⟩
  · rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, i'⟩
    have key : (Finsupp.basisSingleOne (R := MvPolynomial Unit ℚ)).repr
        ((q • koszulSumContraction Unit (ι := Unit))
          ((Finsupp.basisSingleOne (R := MvPolynomial Unit ℚ)) ((), i))) ((), i')
          = if i.rev = i' then q * ![(0 : MvPolynomial Unit ℚ), 1] i else 0 := by
      rw [Finsupp.coe_basisSingleOne, LinearMap.smul_apply, koszulSumContraction_single, one_mul]
      simp [Finsupp.single_apply]
    show (_ → (Finsupp.basisSingleOne (R := MvPolynomial Unit ℚ)).repr
        ((q • koszulSumContraction Unit (ι := Unit))
          ((Finsupp.basisSingleOne (R := MvPolynomial Unit ℚ)) ((), i))) ((), i') = 0) ∧
      HasDegree ((Finsupp.basisSingleOne (R := MvPolynomial Unit ℚ)).repr
        ((q • koszulSumContraction Unit (ι := Unit))
          ((Finsupp.basisSingleOne (R := MvPolynomial Unit ℚ)) ((), i))) ((), i'))
        (![(0 : ℤ), 1] i + j + -(((1 : ℕ) : ℤ) + 1) - (![(0 : ℤ), 1] i' + k)) (fun _ => 1)
    rw [key]
    fin_cases i <;> fin_cases i'
    · exact ⟨fun _ => by simp [Fin.rev], by simpa [Fin.rev] using HasDegree.zero _⟩
    · exact ⟨fun _ => by simp [Fin.rev], by simpa [Fin.rev] using HasDegree.zero _⟩
    · refine ⟨fun hne => absurd (show (0 : ZMod 2) = 1 + 1 by decide) hne, ?_⟩
      have e' : ![(0 : ℤ), 1] (1 : Fin 2) + j + -(((1 : ℕ) : ℤ) + 1)
          - (![(0 : ℤ), 1] (0 : Fin 2) + k) = m := by
        simp
        omega
      rw [if_pos (by decide)]
      show HasDegree (q * 1) (![(0 : ℤ), 1] (1 : Fin 2) + j + -(((1 : ℕ) : ℤ) + 1)
          - (![(0 : ℤ), 1] (0 : Fin 2) + k)) (fun _ => 1)
      rw [e', mul_one]
      exact hq
    · exact ⟨fun _ => by simp [Fin.rev], by simpa [Fin.rev] using HasDegree.zero _⟩
  · have h0 : ((0 : quartic Unit j ⟶ quartic Unit k)).1 = 0 := rfl
    rw [h0, sub_zero, e]
    change (MvPolynomial.X () * q) • (LinearMap.id :
        ((Unit × Fin 2) →₀ MvPolynomial Unit ℚ) →ₗ[MvPolynomial Unit ℚ] _)
      = (q • koszulSumContraction Unit (ι := Unit))
        ∘ₗ koszulSumD Unit (MvPolynomial.X ()) (MvPolynomial.X () ^ 3)
      + koszulSumD Unit (MvPolynomial.X ()) (MvPolynomial.X () ^ 3)
        ∘ₗ (q • koszulSumContraction Unit (ι := Unit))
    rw [LinearMap.smul_comp, LinearMap.comp_smul, ← smul_add,
      koszulSumContraction_comp_koszulSumD_add, smul_smul, mul_comm q]
    rfl

/-- Property. A morphism of `hmf` between two objects is zero when every homomorphism between
the underlying graded factorizations is null-homotopic. -/
theorem eq_zero_of_forall_homotopic {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}
    (X Y : hmf ι n w wt) (h : ∀ f : X.obj.as ⟶ Y.obj.as, Weighted.Homotopic f 0) (φ : X ⟶ Y) :
    φ = 0 := by
  obtain ⟨f, rfl⟩ := homMk_functor_map_surjective X Y φ
  have hadd := Quotient.functor_additive (Weighted.homotopyRel ι n w wt)
    (fun _ _ _ _ _ _ h h' => Weighted.Homotopic.add h h')
  show (ObjectProperty.homMk ((Quotient.functor (Weighted.homotopyRel ι n w wt)).map f) : X ⟶ Y)
    = 0
  rw [(homMk_functor_map_eq_iff X Y f 0).mpr (h f)]
  refine ObjectProperty.hom_ext _ ?_
  show (Quotient.functor (Weighted.homotopyRel ι n w wt)).map (0 : X.obj.as ⟶ Y.obj.as) = 0
  exact Functor.map_zero _ _ _

/-- Value. In `hmf` there is no nonzero morphism between two different grading shifts
`K(x; x³){j}` and `K(x; x³){k}`, `j ≠ k`, of `K(x; x³)`, while the identity of each is not zero:
the morphisms are the homomorphisms of degree `0` only, not those of every degree. For `j < k`
there is no nonzero homomorphism at all, and for `k < j` a homomorphism is multiplication by a
multiple `x q` of `x`, which the homotopy `e₁ ↦ q e₀` contracts. -/
theorem hom_eq_zero_of_obj_eq_quartic (j k : ℤ) (hjk : j ≠ k)
    (X Y : hmf Unit 1 (MvPolynomial.X () * MvPolynomial.X () ^ 3) (fun _ => 1))
    (hX : X.obj.as = quartic Unit j) (hY : Y.obj.as = quartic Unit k) (φ : X ⟶ Y) : φ = 0 := by
  obtain ⟨⟨M⟩, hM⟩ := X
  obtain ⟨⟨N⟩, hN⟩ := Y
  dsimp only at hX hY
  subst hX hY
  refine eq_zero_of_forall_homotopic _ _ (fun f => ?_) φ
  rcases lt_or_gt_of_ne hjk with h | h
  · rw [hom_eq_zero_of_lt j k h f]
    exact ⟨0, IsGradedMap.zero _ _, by simp⟩
  · exact homotopic_zero_of_lt j k h f

/-- The identity of a sum of copies of `K(1; b)` is null-homotopic, by the homotopy
`e₁ⱼ ↦ e₀ⱼ` of degree `-(n + 1)`. -/
theorem homotopic_id_zero_koszulSum_one (ι : Type) (J : Type) (n : ℕ) (wt : ι → ℤ)
    (b : MvPolynomial ι ℚ) (hb : HasDegree b (2 * (n + 1) - 0) wt) :
    Weighted.Homotopic (𝟙 (Weighted.of (koszulSum J n wt 1 b 0 HasDegree.one hb))) 0 :=
  ⟨koszulSumContraction J, isGradedMap_koszulSumContraction J n wt,
    (sub_zero _).trans (koszulSumContraction_comp_add J b).symm⟩

/-- Example. For `b` homogeneous of degree `2 (n + 1)`, the sum over any index set `J` of copies
of `K(1; b)` is an object of `hmf`; it has infinite rank when `J` is infinite. -/
theorem exists_obj_eq_koszulSum_one (ι : Type) (J : Type) (n : ℕ) (wt : ι → ℤ)
    (b : MvPolynomial ι ℚ) (hb : HasDegree b (2 * (n + 1) - 0) wt) :
    ∃ X : hmf ι n (1 * b) wt,
      X.obj.as = Weighted.of (koszulSum J n wt 1 b 0 HasDegree.one hb) := by
  have hs := subsingleton_cohomology_of_homotopic _
    (homotopic_id_zero_koszulSum_one ι J n wt b hb)
  exact ⟨⟨⟨Weighted.of (koszulSum J n wt 1 b 0 HasDegree.one hb)⟩, Module.Finite.of_finite⟩, rfl⟩

/-- Property. A sum of copies of `K(1; b)` is a zero object of `hmf`: the homotopy `e₁ⱼ ↦ e₀ⱼ`
from its identity to zero has degree `-(n + 1)`. -/
theorem isZero_of_obj_eq_koszulSum_one (ι : Type) (J : Type) (n : ℕ) (wt : ι → ℤ)
    (b : MvPolynomial ι ℚ) (hb : HasDegree b (2 * (n + 1) - 0) wt) (X : hmf ι n (1 * b) wt)
    (hX : X.obj.as = Weighted.of (koszulSum J n wt 1 b 0 HasDegree.one hb)) :
    Limits.IsZero X := by
  rw [isZero_iff_homotopic, hX]
  exact homotopic_id_zero_koszulSum_one ι J n wt b hb

/-- Value. The cohomology of a sum of copies of `K(1; b)` is zero. -/
theorem subsingleton_cohomology_of_obj_eq_koszulSum_one (ι : Type) (J : Type) (n : ℕ)
    (wt : ι → ℤ) (b : MvPolynomial ι ℚ) (hb : HasDegree b (2 * (n + 1) - 0) wt)
    (X : hmf ι n (1 * b) wt)
    (hX : X.obj.as = Weighted.of (koszulSum J n wt 1 b 0 HasDegree.one hb)) :
    Subsingleton X.obj.as.cohomology :=
  subsingleton_cohomology_of_isZero X (isZero_of_obj_eq_koszulSum_one ι J n wt b hb X hX)

/-- Non-example. The projection of `K(1; b)` onto `M⁰`, the map `e₀ ↦ e₀`, `e₁ ↦ 0`, has degree
`0` but does not commute with the differential: it is not a homomorphism. -/
theorem hom_ne_proj {ι : Type} (n : ℕ) (wt : ι → ℤ) (b : MvPolynomial ι ℚ)
    (hb : HasDegree b (2 * (n + 1) - 0) wt)
    (f : Weighted.of (koszulSum Unit n wt 1 b 0 HasDegree.one hb)
      ⟶ Weighted.of (koszulSum Unit n wt 1 b 0 HasDegree.one hb)) :
    f.1 ≠ koszulSumContraction Unit ∘ₗ koszulSumD Unit 1 b := by
  intro hf
  have h := f.2.2
  rw [hf] at h
  change (koszulSumContraction Unit ∘ₗ koszulSumD Unit 1 b) ∘ₗ koszulSumD Unit 1 b
    = koszulSumD Unit 1 b ∘ₗ (koszulSumContraction Unit ∘ₗ koszulSumD Unit 1 b) at h
  have h' := congrArg (fun φ => φ (Finsupp.single ((), 0) 1) ((), 1)) h
  simp [koszulSumD_single, koszulSumContraction_single, Fin.rev] at h'

/-- Link. For variables of degree `2` the homomorphisms are those of
`GradedFactorization.homs`. -/
theorem homs_eq_homs {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}
    (M N : Weighted ι n w (fun _ => 2)) :
    Weighted.homs M N
      = GradedFactorization.homs M.fac N.fac :=
  rfl

/-- Link. For variables of degree `2` two homomorphisms are homotopic exactly when they are so
in the sense of `GradedFactorization.Homotopic`. -/
theorem homotopic_iff_homotopic {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}
    (M N : Weighted ι n w (fun _ => 2)) (f g : M ⟶ N) :
    Weighted.Homotopic f g ↔ GradedFactorization.Homotopic (M := M.fac)
      (N := N.fac) f g :=
  Iff.rfl

/-- Link. For variables of degree `2` the differential induced modulo the variables is that of
`GradedFactorization.dBar`. -/
theorem dBar_eq_dBar {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}
    (M : Weighted ι n w (fun _ => 2)) : M.dBar = M.fac.dBar :=
  rfl

/-- For variables of degree `2`, the functor from `hmf` to the homotopy category `hmfAll` of all
graded factorizations: an object goes to its graded factorization and the class of a
homomorphism to its class. -/
noncomputable def forgetToHmfAll (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) :
    hmf ι n w (fun _ => 2) ⥤ hmfAll ι n w :=
  (Weighted.finiteCohomology ι n w (fun _ => 2)).ι ⋙
    CategoryTheory.Quotient.lift (Weighted.homotopyRel ι n w (fun _ => 2))
      ({ obj := fun M => M.fac
         map := fun f => f
         map_id := fun _ => rfl
         map_comp := fun _ _ => rfl } ⋙ toHmfAll ι n w)
      (fun _ _ _ _ h => (toHmfAll_map_eq_iff _ _).mpr h)

/-- Link. For variables of degree `2` the category `hmf` is a full subcategory of `hmfAll`: the
functor to `hmfAll` is bijective on the morphisms between two objects. -/
theorem forgetToHmfAll_map_bijective {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}
    (X Y : hmf ι n w (fun _ => 2)) :
    Function.Bijective (fun φ : X ⟶ Y => (forgetToHmfAll ι n w).map φ) := by
  constructor
  · intro φ ψ h
    obtain ⟨f, rfl⟩ := homMk_functor_map_surjective X Y φ
    obtain ⟨g, rfl⟩ := homMk_functor_map_surjective X Y ψ
    exact (homMk_functor_map_eq_iff X Y f g).mpr ((toHmfAll_map_eq_iff _ _).mp h)
  · intro φ
    obtain ⟨f, rfl⟩ := (toHmfAll ι n w).map_surjective φ
    exact ⟨ObjectProperty.homMk ((Quotient.functor _).map f), rfl⟩

/-- Link. For variables of degree `2`, the cohomology `Hᵋʲ` of `GradedFactorization.cohomology`
embeds in the cohomology used here: the class of a cocycle of parity `ε` and degree `j` goes to
its class. -/
theorem exists_injective_cohomology {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}
    (M : Weighted ι n w (fun _ => 2)) (ε : ZMod 2) (j : ℤ) :
    ∃ φ : M.fac.cohomology ε j →ₗ[ℚ] M.cohomology, Function.Injective φ ∧
      ∀ x, φ (M.fac.cohomologyClass ε j x)
        = Submodule.Quotient.mk ⟨x.1, x.2.1⟩ := by
  refine ⟨Submodule.mapQ _ _ (Submodule.inclusion inf_le_left) (fun x hx => hx), ?_,
    fun x => rfl⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
  have ha' : (⟨x.1, x.2.1⟩ : ↥(LinearMap.ker M.dBar))
      ∈ (LinearMap.range M.dBar).submoduleOf (LinearMap.ker M.dBar) :=
    (Submodule.Quotient.mk_eq_zero _).mp ha
  exact (Submodule.Quotient.mk_eq_zero _).mpr ha'

/-- Link. For variables of degree `2`, each cohomology `Hᵋʲ` of an object of `hmf` is
finite-dimensional. -/
theorem finiteDimensional_cohomology {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}
    (X : hmf ι n w (fun _ => 2)) (ε : ZMod 2) (j : ℤ) :
    FiniteDimensional ℚ (X.obj.as.fac.cohomology ε j) := by
  obtain ⟨φ, hφ, -⟩ := exists_injective_cohomology X.obj.as ε j
  have h : FiniteDimensional ℚ X.obj.as.cohomology := X.property
  exact FiniteDimensional.of_injective φ hφ

end HmfSanity

end MatrixFactorization
