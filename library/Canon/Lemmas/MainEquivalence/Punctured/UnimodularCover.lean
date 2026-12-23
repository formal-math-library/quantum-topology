import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# One affine chart for a punctured space

Let `f₁, …, fₙ` be elements of a ring `A`. The algebra `A[y₁, …, yₙ] / (∑ fᵢ yᵢ - 1)` is smooth, and
its spectrum is a bundle of affine spaces over the open set where not all `fᵢ` vanish. So it can be
used in the place of this open set, which is not affine.

## Main definitions and results

* `UnimodularCover`: the algebra.
* `UnimodularCover.lift`: maps out of it.
* `UnimodularCover.smooth`: it is smooth.
* `UnimodularCover.exists_contraction`: where one `fᵢ` is invertible, it contracts to the base.
-/

noncomputable section

open Polynomial (C X)

/-- Maps out of a localisation extend the maps that invert its denominators. -/
theorem IsLocalization.Away.exists_algHom {k R S P : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S] [CommRing P] [Algebra k P]
    (x : R) [IsLocalization.Away x S] (φ : R →ₐ[k] P) (h : IsUnit (φ x)) :
    ∃ ψ : S →ₐ[k] P, ∀ a, ψ (algebraMap R S a) = φ a :=
  ⟨IsLocalization.Away.liftAlgHom x h, IsLocalization.Away.lift_eq x h⟩

/-- The algebra `A[y₁, .., yₙ] / (∑ fᵢ yᵢ - 1)`, over which the `fᵢ` have no common zero. -/
abbrev UnimodularCover {A : Type*} [CommRing A] {n : ℕ} (f : Fin n → A) : Type _ :=
  MvPolynomial (Fin n) A ⧸
    Ideal.span {∑ i, MvPolynomial.C (f i) * MvPolynomial.X i - (1 : MvPolynomial (Fin n) A)}

namespace UnimodularCover

variable {k A D : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing D] [Algebra k D] {n : ℕ}
  {f : Fin n → A}

variable (f) in
/-- The coordinates. -/
def coordinate (i : Fin n) : UnimodularCover f :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

/-- The coordinates show that the `fᵢ` have no common zero. -/
theorem sum_mul_coordinate : ∑ i, algebraMap A (UnimodularCover f) (f i) * coordinate f i = 1 := by
  have h := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton
    (∑ i, MvPolynomial.C (f i) * MvPolynomial.X i - (1 : MvPolynomial (Fin n) A))))
  rw [map_sub, map_one, sub_eq_zero, map_sum] at h
  exact (Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm).trans h

/-- **Maps out of the cover** are maps of the ring with a solution of the equation. -/
def lift (φ : A →ₐ[k] D) (y : Fin n → D) (h : ∑ i, φ (f i) * y i = 1) :
    UnimodularCover f →ₐ[k] D :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aevalTower φ y) fun a ha => by
    refine (RingHom.mem_ker (f := (MvPolynomial.aevalTower φ y : MvPolynomial (Fin n) A →+* D))).1
      ((Ideal.span_le.2 ?_) ha)
    rintro _ rfl
    simp [RingHom.mem_ker, h]

@[simp]
theorem lift_algebraMap (φ : A →ₐ[k] D) (y : Fin n → D) (h : ∑ i, φ (f i) * y i = 1) (a : A) :
    lift φ y h (algebraMap A _ a) = φ a :=
  MvPolynomial.aevalTower_C φ y a

@[simp]
theorem lift_coordinate (φ : A →ₐ[k] D) (y : Fin n → D) (h : ∑ i, φ (f i) * y i = 1) (i : Fin n) :
    lift φ y h (coordinate f i) = y i :=
  MvPolynomial.aevalTower_X φ y i

/-- Maps out of the cover are determined by the values on the ring and the coordinates. -/
theorem ringHom_ext {φ ψ : UnimodularCover f →+* D}
    (h : ∀ a, φ (algebraMap A _ a) = ψ (algebraMap A _ a))
    (h' : ∀ i, φ (coordinate f i) = ψ (coordinate f i)) : φ = ψ :=
  Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext h h')

/-- The cover is smooth. -/
instance smooth : Algebra.Smooth A (UnimodularCover f) where
  finitePresentation := .quotient (Submodule.fg_span_singleton _)
  formallySmooth := by
    refine .of_comp_surjective fun D _ _ I hI φ => ?_
    choose y hy using fun i => Ideal.Quotient.mk_surjective (φ (coordinate f i))
    let e := ∑ i, algebraMap A D (f i) * y i - 1
    have he : e ∈ I := by
      refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
      have h := congrArg φ (sum_mul_coordinate (f := f))
      simp only [map_sum, map_mul, AlgHom.commutes, map_one, ← hy] at h
      rw [map_sub, map_one, sub_eq_zero, map_sum, ← h]
      exact Finset.sum_congr rfl fun i _ => map_mul _ _ _
    have he₂ : e * e = 0 := by
      have := Ideal.mul_mem_mul he he
      rwa [← pow_two, hI] at this
    have h : ∑ i, Algebra.ofId A D (f i) * (y i * (1 - e)) = 1 := by
      have : ∑ i, algebraMap A D (f i) * y i = 1 + e := (add_sub_cancel _ _).symm
      simp only [← mul_assoc, ← Finset.sum_mul, Algebra.ofId_apply, this]
      linear_combination -he₂
    let ψ := lift (Algebra.ofId A D) _ h
    refine ⟨ψ, AlgHom.coe_ringHom_injective (ringHom_ext (fun a => ?_) fun i => ?_)⟩
    · exact (((Ideal.Quotient.mkₐ A I).comp ψ).commutes a).trans (φ.commutes a).symm
    · change Ideal.Quotient.mk I (ψ (coordinate f i)) = φ (coordinate f i)
      rw [lift_coordinate, map_mul, map_sub, Ideal.Quotient.eq_zero_iff_mem.2 he, hy, map_one,
        sub_zero, mul_one]

section Localization

variable (k) {A' B' : Type*} [CommRing A'] [Algebra k A'] [Algebra A A'] [IsScalarTower k A A']
  [CommRing B'] [Algebra k B'] [Algebra (UnimodularCover f) B']
  [IsScalarTower k (UnimodularCover f) B']

variable (f) in
/-- **Where one of the functions is invertible**, the cover contracts to the base. -/
theorem exists_contraction (i : Fin n) [IsLocalization.Away (f i) A']
    [IsLocalization.Away (algebraMap A (UnimodularCover f) (f i)) B'] :
    ∃ (g : A' →ₐ[k] B') (s : B' →ₐ[k] A') (h : B' →ₐ[k] Polynomial B'),
      g.comp (IsScalarTower.toAlgHom k A A') =
        (IsScalarTower.toAlgHom k (UnimodularCover f) B').comp
          (IsScalarTower.toAlgHom k A (UnimodularCover f)) ∧ s.comp g = AlgHom.id k A' ∧
      h.comp g = (IsScalarTower.toAlgHom k B' (Polynomial B')).comp g ∧
      ((Polynomial.aeval (1 : B')).restrictScalars k).comp h = AlgHom.id k B' ∧
      ((Polynomial.aeval (0 : B')).restrictScalars k).comp h = g.comp s := by
  let a₀ := IsScalarTower.toAlgHom k A A'
  let b₀ := IsScalarTower.toAlgHom k (UnimodularCover f) B'
  let c₀ := IsScalarTower.toAlgHom k B' (Polynomial B')
  let u := b₀.comp (IsScalarTower.toAlgHom k A (UnimodularCover f))
  have ha : IsUnit (a₀ (f i)) := IsLocalization.Away.algebraMap_isUnit (f i)
  have hu : IsUnit (u (f i)) :=
    IsLocalization.Away.algebraMap_isUnit (algebraMap A (UnimodularCover f) (f i))
  obtain ⟨g, hg⟩ := IsLocalization.Away.exists_algHom (S := A') (f i) u hu
  -- the section
  let y : Fin n → A' := Pi.single i (IsLocalization.Away.invSelf (f i))
  have hy : ∑ j, a₀ (f j) * y j = 1 := by
    rw [Finset.sum_eq_single i (fun j _ hj => by
      rw [show y j = 0 from Pi.single_eq_of_ne hj _, mul_zero])
      fun h => absurd (Finset.mem_univ i) h, show y i = _ from Pi.single_eq_same i _]
    exact IsLocalization.Away.mul_invSelf (f i)
  obtain ⟨s, hs⟩ := IsLocalization.Away.exists_algHom (S := B')
    (algebraMap A (UnimodularCover f) (f i)) (lift a₀ y hy) (by rwa [lift_algebraMap])
  -- the contraction
  have hz : ∑ j, u (f j) * b₀ (coordinate f j) = 1 := by
    rw [← map_one b₀, ← sum_mul_coordinate, map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_mul b₀ _ _).symm
  have hz' : ∑ j, u (f j) * g (y j) = 1 := by
    rw [← map_one g, ← hy, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, ← hg]; rfl
  obtain ⟨h, hh⟩ := IsLocalization.Away.exists_algHom (S := B')
    (algebraMap A (UnimodularCover f) (f i))
    (lift (c₀.comp u) (fun j => X * c₀ (b₀ (coordinate f j)) + (1 - X) * c₀ (g (y j))) (by
      have h₁ (v : Fin n → B') (p : Polynomial B') :
          ∑ j, c₀ (u (f j)) * (p * c₀ (v j)) = p * c₀ (∑ j, u (f j) * v j) := by
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
      simp only [mul_add, Finset.sum_add_distrib]
      exact (congrArg₂ (· + ·) (h₁ _ _) (h₁ _ _)).trans (by rw [hz, hz', map_one]; ring)))
    (by rw [lift_algebraMap]; exact hu.map c₀)
  have hs₁ (a : A) : s (u a) = a₀ a := (hs _).trans (lift_algebraMap ..)
  have hh₁ (a : A) : h (u a) = c₀ (u a) := (hh _).trans (lift_algebraMap ..)
  have hh₂ (j : Fin n) : h (b₀ (coordinate f j)) = X * c₀ (b₀ (coordinate f j)) +
      (1 - X) * c₀ (g (y j)) := (hh _).trans (lift_coordinate ..)
  have hc (t v : B') : Polynomial.eval t (c₀ v) = v := Polynomial.eval_C
  have ext {φ ψ : B' →ₐ[k] B'} (h₁ : ∀ a, φ (u a) = ψ (u a))
      (h₂ : ∀ j, φ (b₀ (coordinate f j)) = ψ (b₀ (coordinate f j))) : φ = ψ :=
    AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext
      (Submonoid.powers (algebraMap A (UnimodularCover f) (f i))) (ringHom_ext h₁ h₂))
  refine ⟨g, s, h, AlgHom.ext hg, ?_, ?_, ext (fun a => ?_) fun j => ?_, ext (fun a => ?_)
    fun j => ?_⟩
  · exact IsLocalization.algHom_ext (Submonoid.powers (f i)) (AlgHom.ext fun a =>
      (congrArg s (hg a)).trans (hs₁ a))
  · exact IsLocalization.algHom_ext (Submonoid.powers (f i)) (AlgHom.ext fun a =>
      (congrArg h (hg a)).trans ((hh₁ a).trans (congrArg c₀ (hg a)).symm))
  · exact (congrArg (Polynomial.eval 1) (hh₁ a)).trans (hc _ _)
  · refine (congrArg (Polynomial.eval 1) (hh₂ j)).trans ?_
    simp [hc]
  · exact (congrArg (Polynomial.eval 0) (hh₁ a)).trans ((hc _ _).trans
      ((congrArg g (hs₁ a)).trans (hg a)).symm)
  · refine (congrArg (Polynomial.eval 0) (hh₂ j)).trans ?_
    have : s (b₀ (coordinate f j)) = y j := (hs _).trans (lift_coordinate ..)
    simp [hc, this]

end Localization

end UnimodularCover

end
