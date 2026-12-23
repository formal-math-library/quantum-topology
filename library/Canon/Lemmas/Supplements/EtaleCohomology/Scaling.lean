import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.Germs
import Canon.Lemmas.StatementNotions.EtaleCohomology.Purity.Neighbourhood
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Étale algebras and scalings of affine space

Let `P` be a polynomial ring over an algebraically closed field. The multiplication of the
coordinates by a new variable `X` is a homomorphism from `P` to `P[X]`. Let `E` be the extension of
an étale algebra `B` over `P` along it. An étale neighbourhood of a point of `E` with `X = 0` has
points with `X = t ≠ 0`, and these give maps from it to strictly local rings over `B`.

## Main definitions

* `EtaleCohomology.scale`: the multiplication of the coordinates by a new variable.
* `EtaleCohomology.unscale t`: the specialisation at `t` that divides the coordinates by `t`.

## Main results

* `EtaleCohomology.exists_ne_zero_of_etale`: étale algebras over a line have points outside the
  origin.
* `EtaleCohomology.exists_etale_scale`: the maps from the neighbourhoods to strictly local rings.
-/

universe u v

open Polynomial StatementNotions StatementNotions.EtaleCohomology
open scoped TensorProduct

namespace Supplements.EtaleCohomology

section Scale

variable {ι : Type} {k : Type u} [Field k]

variable (ι k) in
/-- The multiplication of the coordinates of affine space by a new variable. -/
noncomputable def scale : MvPolynomial ι k →ₐ[k] (MvPolynomial ι k)[X] :=
  MvPolynomial.aeval fun i ↦ X * C (MvPolynomial.X i)

/-- The specialisation of a new variable to `t` and of the coordinates to their quotients by `t`. -/
noncomputable def unscale (t : k) : (MvPolynomial ι k)[X] →ₐ[k] MvPolynomial ι k :=
  eval₂AlgHom (MvPolynomial.aeval fun i ↦ t⁻¹ • MvPolynomial.X i) (algebraMap k _ t)
    fun _ ↦ .all _ _

/-- The specialisation sends the new variable to its value. -/
@[simp]
theorem unscale_X (t : k) : unscale t (X : (MvPolynomial ι k)[X]) = algebraMap k _ t := by
  simp [unscale]

/-- The specialisation divides the coordinates by the value of the new variable. -/
@[simp]
theorem unscale_C_X (t : k) (i : ι) :
    unscale t (C (MvPolynomial.X i)) = t⁻¹ • MvPolynomial.X i := by
  simp [unscale]

/-- The specialisation at a value different from zero undoes the scaling. -/
theorem unscale_scale {t : k} (ht : t ≠ 0) (p : MvPolynomial ι k) :
    unscale t (scale ι k p) = p := by
  have h : (unscale t).comp (scale ι k) = .id k _ := MvPolynomial.algHom_ext fun i ↦ by
    rw [AlgHom.comp_apply, scale, MvPolynomial.aeval_X, map_mul, unscale_X, unscale_C_X,
      ← Algebra.smul_def, smul_inv_smul₀ ht, AlgHom.id_apply]
  exact congr($h p)

/-- Homogeneous polynomials are multiplied by a power of the new variable. -/
theorem scale_of_isHomogeneous {g : MvPolynomial ι k} {d : ℕ} (hg : g.IsHomogeneous d) :
    scale ι k g = X ^ d * C g := by
  rw [scale, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  conv_rhs => rw [g.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have h : ∑ i ∈ m.support, m i = d :=
    congr($(Finsupp.degree_eq_weight_one (R := ℕ)) m).trans (hg (MvPolynomial.mem_support_iff.1 hm))
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h]
  rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod, mul_left_comm]
  simp

end Scale

/-- An étale algebra over the line over an algebraically closed field has points outside the
origin. -/
theorem exists_ne_zero_of_etale (k : Type u) {E : Type u} [Field k] [IsAlgClosed k] [CommRing E]
    [Nontrivial E] [Algebra k[X] E] [Algebra.Etale k[X] E] :
    ∃ t ≠ 0, ∃ γ : E →+* k, γ.comp (algebraMap k[X] E) = evalRingHom t := by
  let x := algebraMap k[X] E X
  let S := Localization.Away x
  have hx (n : ℕ) : x ^ n ≠ 0 := fun h ↦ by
    have h' := IsSMulRegular.of_flat (S := E) (x := (X : k[X]) ^ n)
      (.of_ne_zero (pow_ne_zero n X_ne_zero))
    rw [map_pow, h] at h'
    exact one_ne_zero (h' (a₁ := (1 : E)) (a₂ := 0) (by simp))
  have : Nontrivial S := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton, IsLocalization.subsingleton_iff (M := .powers x)] at h
    obtain ⟨n, hn⟩ := h
    exact hx n hn
  let : Algebra k S := ((algebraMap k[X] S).comp C).toAlgebra
  have : IsScalarTower k k[X] S := .of_algebraMap_eq' rfl
  have : Algebra.FiniteType k[X] S := .trans (S := E) inferInstance inferInstance
  have : Algebra.FiniteType k S := .trans (S := k[X]) inferInstance inferInstance
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let : Field (S ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (S ⧸ m)
  let e := AlgEquiv.ofBijective (Algebra.ofId k (S ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let γ : S →ₐ[k] k := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)
  have hγ : IsUnit (γ (algebraMap E S x)) := (IsLocalization.Away.algebraMap_isUnit x).map γ
  refine ⟨_, hγ.ne_zero, γ.toRingHom.comp (algebraMap E S), ?_⟩
  ext a
  · exact (congr_arg γ (IsScalarTower.algebraMap_apply k[X] E S (C a)).symm).trans
      ((γ.commutes a).trans eval_C.symm)
  · simp [x]

/-- The kernel of a section of an étale algebra is generated by an idempotent. -/
theorem exists_isIdempotentElem_ker_eq {C D : Type*} [CommRing C] [CommRing D] [Algebra C D]
    [Algebra.Etale C D] (s : D →ₐ[C] C) :
    ∃ e : D, IsIdempotentElem e ∧ RingHom.ker s = Ideal.span {e} := by
  let := s.toRingHom.toAlgebra
  have : IsScalarTower C D C := .of_algebraMap_eq fun c ↦ (s.commutes c).symm
  have hs : Function.Surjective s := fun c ↦ ⟨algebraMap C D c, s.commutes c⟩
  exact (Ideal.isIdempotentElem_iff_of_fg _
    (Algebra.FinitePresentation.ker_fG_of_surjective s hs)).1
      ((Algebra.FormallyEtale.iff_of_surjective (R := D) (S := C) hs).1
        (.of_restrictScalars (R := C)))

/-- An étale neighbourhood of a point with the same residue field contains one in which this is the
only point over its image. -/
theorem exists_forall_sub_mem {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.Etale R A] (I : Ideal R) (ρ : A →ₐ[R] R ⧸ I) :
    ∃ a : A, ρ a = 1 ∧ ∀ d : Localization.Away a, ∃ r : R,
      d - algebraMap R _ r ∈ I.map (algebraMap R (Localization.Away a)) := by
  let D := A ⧸ I.map (algebraMap R A)
  have : Algebra.Etale (R ⧸ I) D :=
    .of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I).symm
  let π : A →ₐ[R] D := Ideal.Quotient.mkₐ R _
  have hI : I.map (algebraMap R A) ≤ RingHom.ker ρ := Ideal.map_le_iff_le_comap.2 fun r hr ↦
    (ρ.commutes r).trans (Ideal.Quotient.eq_zero_iff_mem.2 hr)
  let s : D →ₐ[R ⧸ I] R ⧸ I := AlgHom.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    (Ideal.Quotient.liftₐ _ ρ hI)
  obtain ⟨e, he, hse⟩ := exists_isIdempotentElem_ker_eq s
  have hsπ (x : A) : s (π x) = ρ x := rfl
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hker (x : A) (hx : π x = 0) : x ∈ I.map (algebraMap R A) :=
    Ideal.Quotient.eq_zero_iff_mem.1 hx
  obtain ⟨a, ha⟩ := hπ (1 - e)
  have hs : s e = 0 := (hse ▸ Ideal.mem_span_singleton_self e : e ∈ RingHom.ker s)
  have ha' : ρ a = 1 := by rw [← hsπ, ha, map_sub, map_one, hs, sub_zero]
  have key (x : A) (hx : ρ x = 0) : algebraMap A (Localization.Away a) x ∈
      I.map (algebraMap R (Localization.Away a)) := by
    have h₁ : π (x * a) = 0 := by
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1
        (hse ▸ (hsπ x).trans hx : π x ∈ Ideal.span {e})
      rw [map_mul, ha, hy, mul_right_comm, mul_sub, mul_one, he.eq, sub_self, zero_mul]
    have h₂ := Ideal.mem_map_of_mem (algebraMap A (Localization.Away a)) (hker _ h₁)
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, map_mul] at h₂
    exact (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.Away.algebraMap_isUnit a)).1 h₂
  refine ⟨a, ha', fun d ↦ ?_⟩
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj a d
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (ρ x)
  refine ⟨r, (Ideal.mul_unit_mem_iff_mem _ ((IsLocalization.Away.algebraMap_isUnit a).pow n)).1 ?_⟩
  rw [sub_mul, hx, IsScalarTower.algebraMap_apply R A, ← map_pow, ← map_mul, ← map_sub]
  refine key _ ?_
  rw [map_sub, map_mul, map_pow, ha', one_pow, mul_one, ρ.commutes, ← hr]
  exact sub_self _

/-- If `B` is a quotient of the base ring modulo an ideal `I`, and `f` divides the image of `I` in
`A`, then the extension of scalars of `B` to `A` is a quotient of `A` modulo `f`. -/
theorem exists_dvd_sub_algebraMap {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {I : Ideal R}
    (hB : ∀ b : B, ∃ r : R, b - algebraMap R B r ∈ I.map (algebraMap R B)) {f : A}
    (hf : ∀ r ∈ I, f ∣ algebraMap R A r) (t : A ⊗[R] B) :
    ∃ a : A, algebraMap A (A ⊗[R] B) f ∣ t - algebraMap A (A ⊗[R] B) a := by
  induction t with
  | zero => exact ⟨0, by simp⟩
  | add t t' h h' =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨a', ha'⟩ := h'
    refine ⟨a + a', ?_⟩
    rw [map_add, add_sub_add_comm]
    exact dvd_add ha ha'
  | tmul a b =>
    let i : B →ₐ[R] A ⊗[R] B := Algebra.TensorProduct.includeRight
    obtain ⟨r, hr⟩ := hB b
    have key : I.map (algebraMap R B) ≤ (Ideal.span {algebraMap A (A ⊗[R] B) f}).comap i :=
      Ideal.map_le_iff_le_comap.2 fun r hr ↦ by
        refine Ideal.mem_span_singleton.2 ?_
        change _ ∣ i (algebraMap R B r)
        rw [i.commutes, IsScalarTower.algebraMap_apply R A (A ⊗[R] B)]
        exact map_dvd _ (hf r hr)
    refine ⟨a * algebraMap R A r, ?_⟩
    convert (Ideal.mem_span_singleton.1 (key hr)).mul_left (a ⊗ₜ 1) using 1
    rw [map_sub, i.commutes, mul_sub, map_mul, IsScalarTower.algebraMap_apply R A (A ⊗[R] B)]
    refine congr_arg (· - _) ?_
    change _ = (a ⊗ₜ 1) * (1 ⊗ₜ b)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The extension of scalars of an étale algebra `B` along a homomorphism `a` to `R`. -/
theorem exists_etale_extension {P B R : Type u} [CommRing P] [CommRing B] [CommRing R] [Algebra P B]
    [Algebra.Etale P B] {I : Ideal P}
    (hB : ∀ b : B, ∃ p : P, b - algebraMap P B p ∈ I.map (algebraMap P B)) (a : P →+* R) {f : R}
    (ha : ∀ p ∈ I, f ∣ a p) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E) (j : B →+* E), Algebra.Etale R E ∧
      j.comp (algebraMap P B) = (algebraMap R E).comp a ∧
      (∀ e : E, ∃ r : R, algebraMap R E f ∣ e - algebraMap R E r) ∧
      ∀ {S : Type u} [CommRing S],
        (∀ (g : R →+* S) (h : B →+* S), h.comp (algebraMap P B) = g.comp a →
          ∃ φ : E →+* S, φ.comp (algebraMap R E) = g ∧ φ.comp j = h) ∧
        ∀ φ ψ : E →+* S, φ.comp (algebraMap R E) = ψ.comp (algebraMap R E) →
          φ.comp j = ψ.comp j → φ = ψ := by
  let := a.toAlgebra
  let i : B →ₐ[P] R ⊗[P] B := Algebra.TensorProduct.includeRight
  refine ⟨R ⊗[P] B, inferInstance, inferInstance, i.toRingHom, inferInstance,
    RingHom.ext fun p ↦ (i.commutes p).trans (IsScalarTower.algebraMap_apply P R _ p),
    exists_dvd_sub_algebraMap hB ha,
    fun {S} _ ↦ ⟨fun g h hgh ↦ ?_, fun _ _ ↦ Algebra.TensorProduct.ringHom_ext⟩⟩
  obtain ⟨φ, hφ, hφ'⟩ := exists_ringHom_tensorProduct g h hgh.symm
  exact ⟨φ, RingHom.ext hφ, RingHom.ext hφ'⟩

section Neighbourhood

variable {ι : Type} {k : Type u} [Field k]

/-- At the value zero of the new variable the scaling is the value at the origin. -/
theorem evalRingHom_zero_comp_scale : (evalRingHom 0).comp (scale ι k).toRingHom =
    MvPolynomial.C.comp MvPolynomial.constantCoeff := by
  refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_
  · simp
  · simp [scale]

/-- The scaling fixes the origin. -/
theorem mapRingHom_constantCoeff_comp_scale :
    (mapRingHom MvPolynomial.constantCoeff).comp (scale ι k).toRingHom =
      C.comp MvPolynomial.constantCoeff := by
  refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_
  · simp [MvPolynomial.algebraMap_eq]
  · simp [scale]

/-- The specialisation sends the origin to the point with coordinates zero and value `t`. -/
theorem constantCoeff_comp_unscale (t : k) :
    MvPolynomial.constantCoeff.comp (unscale t).toRingHom =
      (evalRingHom t).comp (mapRingHom (MvPolynomial.constantCoeff (σ := ι))) := by
  refine Polynomial.ringHom_ext' (MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_) ?_
  · simp [unscale]
  · simp
  · simp

variable [IsAlgClosed k] {O B : Type u} [CommRing O] [IsLocalRing O] [HasEtaleSections O]
  [Algebra (MvPolynomial ι k) O] {ε : O →+* k} [IsLocalHom ε]
  (hε : ε.comp (algebraMap (MvPolynomial ι k) O) = MvPolynomial.constantCoeff) [CommRing B]
  [Algebra (MvPolynomial ι k) B] [Algebra.Etale (MvPolynomial ι k) B]
  (hB : ∀ b : B, ∃ p : MvPolynomial ι k, b - algebraMap _ B p ∈
    (RingHom.ker (MvPolynomial.constantCoeff (σ := ι) (R := k))).map (algebraMap _ B))
  (β : B →ₐ[MvPolynomial ι k] O)

include hε hB in
/-- The extension `E` of an étale neighbourhood `B` of the origin along the scaling of affine space.
It has a section at `X = 0`. Every étale neighbourhood of this section has a map to the strictly
local ring `O` over `B` for which `X` has a constant value `t ≠ 0`. -/
theorem exists_etale_scale :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra (MvPolynomial ι k)[X] E) (j : B →+* E)
      (φ : E →+* MvPolynomial ι k), Algebra.Etale (MvPolynomial ι k)[X] E ∧
      j.comp (algebraMap _ B) = (algebraMap _ E).comp (scale ι k).toRingHom ∧
      φ.comp (algebraMap _ E) = evalRingHom 0 ∧
      (∀ e : E, ∃ r : (MvPolynomial ι k)[X],
        algebraMap (MvPolynomial ι k)[X] E X ∣ e - algebraMap _ E r) ∧
      ∀ (W : Type u) [CommRing W] [Algebra E W] [Algebra.Etale E W] (ψ : W →+* O),
        ψ.comp (algebraMap E W) = (algebraMap _ O).comp φ →
        ∃ t : k, t ≠ 0 ∧ ∃ g : W →+* O,
          (g.comp (algebraMap E W)).comp (algebraMap (MvPolynomial ι k)[X] E) =
            (algebraMap _ O).comp (unscale t).toRingHom ∧ (g.comp (algebraMap E W)).comp j = β := by
  let P := MvPolynomial ι k
  obtain ⟨E, _, _, j, _, hj, hE, hE'⟩ := exists_etale_extension hB (scale ι k).toRingHom (f := X)
    fun p hp ↦ by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      refine congr($evalRingHom_zero_comp_scale p).trans ?_
      rw [RingHom.comp_apply, hp, map_zero]
  have hεp (p : P) : ε (algebraMap P O p) = MvPolynomial.constantCoeff p := congr($hε p)
  have hεβ (p : P) : ε (β (algebraMap P B p)) = MvPolynomial.constantCoeff p := by
    rw [β.commutes, hεp]
  obtain ⟨φ, hφ, hφj⟩ := hE'.1 (evalRingHom (0 : P)) (MvPolynomial.C.comp (ε.comp β))
    (by
      rw [evalRingHom_zero_comp_scale]
      exact RingHom.ext fun p ↦ congr_arg MvPolynomial.C (hεβ p))
  refine ⟨E, inferInstance, inferInstance, j, φ, inferInstance, hj, hφ, hE, fun W _ _ _ ψ hψ ↦ ?_⟩
  obtain ⟨u, hu, huj⟩ := hE'.1 (mapRingHom MvPolynomial.constantCoeff) (C.comp (ε.comp β))
    (by rw [mapRingHom_constantCoeff_comp_scale]; exact RingHom.ext fun p ↦ congr_arg C (hεβ p))
  have hφj' (b : B) : φ (j b) = MvPolynomial.C (ε (β b)) := congr($hφj b)
  have huj' (b : B) : u (j b) = C (ε (β b)) := congr($huj b)
  let := u.toAlgebra
  have hu₀ : (evalRingHom 0).comp u = (ε.comp ψ).comp (algebraMap E W) := by
    rw [RingHom.comp_assoc, hψ]
    refine hE'.2 _ _ ?_ (RingHom.ext fun b ↦ ?_)
    · rw [RingHom.comp_assoc, hu, RingHom.comp_assoc, RingHom.comp_assoc, hφ, ← RingHom.comp_assoc,
        hε]
      refine Polynomial.ringHom_ext (fun p ↦ ?_) ?_ <;> simp
    · change eval 0 (u (j b)) = ε (algebraMap P O (φ (j b)))
      rw [hεp, huj', hφj', eval_C, MvPolynomial.constantCoeff_C]
  obtain ⟨l, -, -⟩ := exists_ringHom_tensorProduct (evalRingHom 0) (ε.comp ψ) hu₀
  have : Nontrivial (k[X] ⊗[E] W) := l.domain_nontrivial
  obtain ⟨t, ht, γ, hγ⟩ := exists_ne_zero_of_etale k (E := k[X] ⊗[E] W)
  obtain ⟨θ, hθ, hθj⟩ := hE'.1 ((algebraMap P O).comp (unscale t).toRingHom) β.toRingHom
    (RingHom.ext fun p ↦ (β.commutes p).trans (congr_arg _ (unscale_scale ht p).symm))
  let := θ.toAlgebra
  let i : W →ₐ[E] k[X] ⊗[E] W := Algebra.TensorProduct.includeRight
  obtain ⟨g⟩ := exists_algHom_of_point (R := E) (E := W) (T := O) (γ.comp i.toRingHom) ε (by
    have h : (γ.comp i.toRingHom).comp (algebraMap E W) = (evalRingHom t).comp u := by
      rw [← hγ]
      exact RingHom.ext fun e ↦ congr_arg γ (i.commutes e)
    rw [h]
    refine hE'.2 _ _ ?_ (RingHom.ext fun b ↦ ?_)
    · rw [RingHom.comp_assoc, hu, RingHom.comp_assoc, ← constantCoeff_comp_unscale, ← hε,
        RingHom.comp_assoc, ← hθ]
      rfl
    · refine Eq.trans ?_ (congr_arg ε congr($hθj b)).symm
      change eval t (u (j b)) = _
      rw [huj']
      exact eval_C)
  have hg : g.toRingHom.comp (algebraMap E W) = θ := RingHom.ext g.commutes
  exact ⟨t, ht, g.toRingHom, by rw [hg, hθ], by rw [hg, hθj]; rfl⟩

end Neighbourhood

end Supplements.EtaleCohomology
