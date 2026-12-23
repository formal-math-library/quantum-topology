import Canon.Other.Proofs.Lemmas.Braid.Labelled.Closure
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ClosureAlexander
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.ConstantTerm
import Canon.Other.Proofs.Lemmas.KnotPolynomial.PotentialNumerator
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.LinkTypes

/-!
# The Alexander–Conway function of a closed braid

The form that coloured Burau matrices keep makes their minor symmetric, so the numerator of a
labelled closed braid over the last variable less its inverse is the symmetrised Alexander
polynomial at the squares of the variables, divided as the Alexander–Conway function asks.

## Main results

* `Canon.exists_alexanderConwayValue_eq_potentialNumerator`
* `Canon.BraidWord.potentialNumerator_const_of_isLabelledClosure`
-/

noncomputable section

open Complex AddMonoidAlgebra

namespace Canon

variable {k : ℕ}

/-- The exponentials of the linear forms in the rational exponents, as a homomorphism. -/
def squaresMonomial (w : Fin k → ℂ) : Multiplicative (Fin k → ℚ) →* ℂ where
  toFun v := exp (2 * ∑ j, (v.toAdd j : ℂ) * w j)
  map_one' := by simp
  map_mul' v v' := by
    rw [← exp_add, ← mul_add, ← Finset.sum_add_distrib]
    congr 2
    exact Finset.sum_congr rfl fun j _ => by simp [add_mul]

/-- A polynomial at the squares of the variables `exp (w j)`. -/
def squaresHom (w : Fin k → ℂ) : AddMonoidAlgebra ℤ (Fin k → ℚ) →+* ℂ :=
  (AddMonoidAlgebra.lift ℤ ℂ (Fin k → ℚ) (squaresMonomial w)).toRingHom

/-- The value is the sum over the terms. -/
theorem squaresHom_apply (w : Fin k → ℂ) (p : AddMonoidAlgebra ℤ (Fin k → ℚ)) :
    squaresHom w p = p.coeff.sum fun v c => (c : ℂ) * exp (2 * ∑ j, (v j : ℂ) * w j) := by
  simp [squaresHom, AddMonoidAlgebra.lift_apply, squaresMonomial]

@[simp] theorem squaresHom_single (w : Fin k → ℂ) (v : Fin k → ℚ) :
    squaresHom w (single v 1) = exp (2 * ∑ j, (v j : ℂ) * w j) := by
  simp [squaresHom, squaresMonomial]

/-- Integral exponents made rational, as a homomorphism. -/
def castExponents : AddMonoidAlgebra ℤ (Fin k → ℤ) →+* AddMonoidAlgebra ℤ (Fin k → ℚ) :=
  mapDomainRingHom ℤ (AddMonoidHom.compLeft (Int.castAddHom ℚ) (Fin k))

/-- Inverting every variable. -/
def negExponents {G : Type*} [AddCommGroup G] : AddMonoidAlgebra ℤ G →+* AddMonoidAlgebra ℤ G :=
  mapDomainRingHom ℤ (negAddMonoidHom (α := G))

theorem negExponents_single {G : Type*} [AddCommGroup G] (v : G) (a : ℤ) :
    negExponents (single v a) = single (-v) a :=
  mapDomain_single

theorem castExponents_single (v : Fin k → ℤ) (a : ℤ) :
    castExponents (single v a) = single (fun i => (v i : ℚ)) a :=
  mapDomain_single

theorem negExponents_castExponents (r : AddMonoidAlgebra ℤ (Fin k → ℤ)) :
    negExponents (castExponents r) = castExponents (negExponents r) := by
  suffices negExponents.comp castExponents = (castExponents (k := k)).comp negExponents from
    DFunLike.congr_fun this r
  refine AddMonoidAlgebra.ringHom_ext (fun a => ?_) fun v => ?_ <;>
    simp [negExponents_single, castExponents_single] <;> congr 1

/-- Every coefficient sum is the value where all variables are one. -/
theorem squaresHom_zero (p : AddMonoidAlgebra ℤ (Fin k → ℚ)) :
    squaresHom (fun _ => 0) p = ((p.coeff.sum fun _ c => c : ℤ) : ℂ) := by
  simp [squaresHom_apply, Finsupp.sum]

/-- A Laurent polynomial that inverting the variables multiplies by a sign and a monomial gives,
shifted by half the exponent, a polynomial that inverting the variables keeps up to sign. -/
theorem negExponents_halfShift {D : AddMonoidAlgebra ℤ (Fin k → ℤ)} {e : ℤ} {κ : Fin k → ℤ}
    (h : negExponents D = e • (single κ 1 * D)) :
    negExponents (single (fun i => (κ i : ℚ) / 2) 1 * castExponents D) =
      e • (single (fun i => (κ i : ℚ) / 2) 1 * castExponents D) := by
  rw [map_mul, negExponents_single, negExponents_castExponents, h, map_zsmul, map_mul,
    castExponents_single, mul_smul_comm, ← mul_assoc, single_mul_single, one_mul]
  congr 3
  funext i
  simp
  ring

/-- An order stays one under a change of sign. -/
theorem IsMultivariableAlexanderPolynomial.units_smul {π : Type} [Group π]
    {φ : π →* Multiplicative (Fin k → ℤ)} {Δ : AddMonoidAlgebra ℤ (Fin k → ℤ)}
    (h : IsMultivariableAlexanderPolynomial φ Δ) (s : ℤˣ) :
    IsMultivariableAlexanderPolynomial φ ((s : ℤ) • Δ) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using h
  · simpa [IsMultivariableAlexanderPolynomial, IsModuleOrder, Ideal.span_singleton_neg] using h

/-- If a shift of an Alexander polynomial is symmetric, so is its mirror with either sign. -/
theorem isSymmetrisedAlexanderPolynomial_mirror {π : Type} [Group π]
    {φ : π →* Multiplicative (Fin k → ℤ)} {D : AddMonoidAlgebra ℤ (Fin k → ℤ)}
    (hD : IsMultivariableAlexanderPolynomial φ D) {e : ℤˣ} {κ : Fin k → ℤ}
    (h : negExponents D = (e : ℤ) • (single κ 1 * D)) (s : ℤˣ) :
    IsSymmetrisedAlexanderPolynomial φ
      ((s : ℤ) • negExponents (single (fun i => (κ i : ℚ) / 2) 1 * castExponents D)) := by
  have hh := negExponents_halfShift h
  constructor
  · refine ⟨((s * e : ℤˣ) : ℤ) • D, κ, hD.units_smul _, ?_⟩
    rw [hh, smul_smul, ← Units.val_mul, show rationalExponents (((s * e : ℤˣ) : ℤ) • D) =
      castExponents (((s * e : ℤˣ) : ℤ) • D) from rfl, map_zsmul, mul_smul_comm]
  · rw [show ∀ r : AddMonoidAlgebra ℤ (Fin k → ℚ),
      AddMonoidAlgebra.mapDomain Neg.neg r = negExponents r from fun r => rfl, map_zsmul, hh,
      map_zsmul, hh]
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp

namespace BraidWord

open BraidGroup

variable {m : ℕ} {w : BraidWord (m + 1)}

/-- The exponentials of the linear forms in the integral exponents, as units. -/
def expHom (u : Fin k → ℂ) : Multiplicative (Fin k → ℤ) →* ℂˣ :=
  MonoidHom.toHomUnits
    { toFun := fun v => exp (∑ j, (v.toAdd j : ℂ) * u j)
      map_one' := by simp
      map_mul' := fun v v' => by
        rw [← exp_add, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by simp [add_mul] }

@[simp] theorem expHom_apply (u : Fin k → ℂ) (v : Multiplicative (Fin k → ℤ)) :
    (expHom u v : ℂ) = exp (∑ j, (v.toAdd j : ℂ) * u j) :=
  rfl

/-- For a braid labelled by the components of its closure, inverting the variables multiplies
the minor by a sign and a monomial. -/
theorem negExponents_burauMinor {f : Fin (m + 1) → Fin k}
    (hfix : labelThrough w (positionVariable f) = positionVariable f) :
    negExponents (burauMinor w (positionVariable f)) =
      ((-1 : ℤ) ^ (m + w.length)) •
        (single ((crossingProduct w fun p => Multiplicative.ofAdd (Pi.single (f p) 1 : Fin k →
            ℤ)).toAdd -
          ∑ p : Fin m, Pi.single (f p.castSucc) 1) 1 * burauMinor w (positionVariable f)) := by
  have : IsDomain (AddMonoidAlgebra ℤ (Fin k → ℤ)) := NoZeroDivisors.to_isDomain _
  set lab := fun p => Multiplicative.ofAdd (Pi.single (f p) 1 : Fin k → ℤ)
  set T := positionVariable f with hT
  have hne : ∀ p, (T p : AddMonoidAlgebra ℤ (Fin k → ℤ)) ≠ 1 := fun p e => by
    rw [hT, positionVariable, Function.comp_apply, inverseMonomialHom_apply,
      AddMonoidAlgebra.one_def] at e
    simpa using congrFun (single_left_injective one_ne_zero e) (f p)
  have hmap : burauMinor w (fun p => (T p)⁻¹) = negExponents (burauMinor w T) := by
    rw [burauMinor, burauMinor, RingHom.map_det, RingHom.mapMatrix_apply,
      ← Matrix.submatrix_map, Matrix.map_sub _ (map_sub negExponents), Matrix.map_one _ (map_zero _)
      (map_one _), map_burauMatrix]
    congr 5
    funext p
    refine Units.ext ?_
    simp [hT, positionVariable, negExponents_single, ← map_inv]
  have hC : crossingProduct w T = inverseMonomialHom (crossingProduct w lab) :=
    (map_crossingProduct inverseMonomialHom w lab).symm
  have hprod : ∏ s ∈ Finset.univ.erase (Fin.last m), (T s : AddMonoidAlgebra ℤ (Fin k → ℤ)) =
      single (-∑ p : Fin m, Pi.single (f p.castSucc) 1) 1 := by
    rw [← Units.coe_prod, hT, show ∏ s ∈ Finset.univ.erase (Fin.last m), positionVariable f s =
      inverseMonomialHom (∏ s ∈ Finset.univ.erase (Fin.last m), lab s) from (map_prod _ _ _).symm,
      inverseMonomialHom_apply, toAdd_prod]
    congr 2
    simp only [lab, toAdd_ofAdd]
    have h := Fin.sum_univ_castSucc fun p => (Pi.single (f p) 1 : Fin k → ℤ)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (Fin.last m))] at h
    exact add_right_cancel h
  have h := burauMinor_inv hfix hne
  rw [hmap, hC, inverseMonomialHom_apply, hprod] at h
  have h' := congrArg (· * single ((crossingProduct w lab).toAdd) (1 : ℤ)) h
  simp only [mul_assoc, single_mul_single, neg_add_cancel, ← AddMonoidAlgebra.one_def,
    mul_one] at h'
  rw [h', zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, sub_eq_add_neg, add_comm _ (-_),
    ← one_mul (1 : ℤ), ← single_mul_single, one_mul]
  ring

/-- The numerator of a labelled word is a mirrored shift of a symmetric polynomial. -/
theorem squaresHom_halfShift (u : Fin k → ℂ) (κ : Fin k → ℤ)
    (D : AddMonoidAlgebra ℤ (Fin k → ℤ)) :
    squaresHom u (negExponents (single (fun i => (κ i : ℚ) / 2) 1 * castExponents D)) =
      ((expHom u (Multiplicative.ofAdd κ))⁻¹ : ℂˣ) * squaresHom u (castExponents (negExponents D))
          := by
  rw [map_mul, negExponents_single, negExponents_castExponents, map_mul, squaresHom_single,
    Units.val_inv_eq_inv_val, expHom_apply, ← exp_neg, toAdd_ofAdd, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by simp; ring

/-- The minor, mirrored, at the squares of the variables. -/
theorem squaresHom_burauMinor (u : Fin k → ℂ) (f : Fin (m + 1) → Fin k) :
    squaresHom u (castExponents (negExponents (burauMinor w (positionVariable f)))) =
      burauMinor w (fun p => Units.mk0 (exp (2 * u (f p))) (exp_ne_zero _)) := by
  set Φ := (squaresHom u).comp (castExponents.comp negExponents)
  show Φ _ = _
  rw [burauMinor, burauMinor, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map,
    Matrix.map_sub _ (map_sub Φ), Matrix.map_one _ (map_zero _) (map_one _), map_burauMatrix]
  congr 5
  funext p
  refine Units.ext ?_
  simp [Φ, positionVariable, negExponents_single, castExponents_single, Pi.single_apply,
    apply_ite (Int.cast : ℤ → ℚ), apply_ite (Rat.cast : ℚ → ℂ)]

/-- The monomial of the crossing product and of the strands but the last, at the variables. -/
theorem expHom_numerator (u : Fin k → ℂ) (f : Fin (m + 1) → Fin k) :
    ((expHom u (Multiplicative.ofAdd
        ((crossingProduct w fun p => Multiplicative.ofAdd (Pi.single (f p) 1 : Fin k → ℤ)).toAdd -
          ∑ p : Fin m, Pi.single (f p.castSucc) 1)))⁻¹ : ℂˣ) =
      exp (∑ p : Fin m, u (f p.castSucc)) *
        (((crossingProduct w (expUnits (u ∘ f)))⁻¹ : ℂˣ) : ℂ) := by
  have hc : crossingProduct w (expUnits (u ∘ f)) =
      expHom u (crossingProduct w fun p => Multiplicative.ofAdd (Pi.single (f p) 1 : Fin k → ℤ)) :=
          by
    rw [map_crossingProduct]
    congr 1
    funext p
    exact Units.ext (by simp [expUnits, Pi.single_apply])
  rw [hc, ofAdd_sub, ofAdd_toAdd, map_div, inv_div, Units.val_div_eq_div_val, div_eq_mul_inv,
    Units.val_inv_eq_inv_val]
  congr 1
  simp only [expHom_apply, toAdd_ofAdd, Finset.sum_apply, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [Pi.single_apply]

end BraidWord

open BraidWord in
/-- The numerator of a labelled closed braid is the Alexander–Conway function, up to sign, times
the last variable less its inverse. -/
theorem exists_alexanderConwayValue_eq_potentialNumerator {F : SpatialFramedLink} {n : ℕ}
    {w : BraidWord (n + 1)} {c : Fin (n + 1) → Fin F.numComponents}
    (h : BraidGroup.IsLabelledClosure (BraidGroup.ofWord w) F c) :
    ∃ p, F.toLink.IsSymmetrisedAlexanderPolynomial p ∧
      (F.numComponents = 1 → (p.coeff.sum fun _ c => c) = 1) ∧
      ∀ u : Fin F.numComponents → ℂ, exp (u (c (Fin.last n))) ≠ exp (-u (c (Fin.last n))) →
        alexanderConwayValue p u * (exp (u (c (Fin.last n))) - exp (-u (c (Fin.last n)))) =
          w.potentialNumerator (u ∘ c) := by
  classical
  obtain ⟨v, hvw, L, hL, strand, e, hP, hlab, ψ, g, H, -⟩ := h
  let V := hP.visits hL
  obtain ⟨x, φ, hφ, μ, hgen, hμ, hdeg, hext⟩ :=
    exists_closure_generators_of_isotopy V (f := e.symm ∘ c) hlab e ψ g H
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hdeg
  have hcsurj : Function.Surjective c := fun j => by
    obtain ⟨p, hp⟩ := LabelsPositions.surjective hP hlab (e.symm j)
    exact ⟨p, e.symm.injective hp⟩
  obtain ⟨hfix, -, -⟩ := closure_relations μ hgen hμ hext φ hdeg
  have hc : labelThrough v c = c := by
    have hinj : Function.Injective (inverseMonomialHom ∘ fun j =>
        Multiplicative.ofAdd (Pi.single j (1 : ℤ) : Fin F.numComponents → ℤ)) := fun i j hij => by
      have h' := congrArg Units.val hij
      simp only [Function.comp_apply, inverseMonomialHom_apply, toAdd_ofAdd] at h'
      have := congrFun (neg_injective (single_left_injective one_ne_zero h')) i
      by_contra hne
      simp [Pi.single_eq_of_ne hne] at this
    refine funext fun p => hinj ?_
    exact (congrFun (map_labelThrough (inverseMonomialHom ∘ fun j =>
      Multiplicative.ofAdd (Pi.single j (1 : ℤ) : Fin F.numComponents → ℤ)) v c) p).trans
        (congrFun hfix p)
  have hnum : ∀ u : Fin F.numComponents → ℂ,
      w.potentialNumerator (u ∘ c) = v.potentialNumerator (u ∘ c) := fun u =>
    (potentialNumerator_eq_of_ofWord_eq hvw _).symm
  have hval : ∀ u : Fin F.numComponents → ℂ, v.potentialNumerator (u ∘ c) =
      (-1) ^ (n + v.length) * ((expHom u (Multiplicative.ofAdd
        ((crossingProduct v fun p => Multiplicative.ofAdd (Pi.single (c p) 1 : Fin F.numComponents →
            ℤ)).toAdd -
          ∑ p : Fin n, Pi.single (c p.castSucc) 1)))⁻¹ : ℂˣ) *
        squaresHom u (castExponents (negExponents (burauMinor v (positionVariable c)))) := fun u =>
            by
    rw [potentialNumerator_eq v (by rw [← map_labelThrough, hc]), expHom_numerator,
      squaresHom_burauMinor]
    simp only [Function.comp_apply]
    ring
  have hsym := negExponents_burauMinor hfix
  set κ := (crossingProduct v fun p => Multiplicative.ofAdd (Pi.single (c p) 1 : Fin F.numComponents
      → ℤ)).toAdd -
    ∑ p : Fin n, (Pi.single (c p.castSucc) 1 : Fin F.numComponents → ℤ)
  set μ₀ := burauMinor v (positionVariable c) with hμ₀
  have hM : ((burauMatrix v (positionVariable c) - 1).submatrix Fin.castSucc Fin.castSucc).det =
      (-1 : ℤ) ^ n • μ₀ := by
    rw [hμ₀, burauMinor, ← neg_sub (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) _), Matrix.submatrix_neg,
      Pi.neg_apply, Pi.neg_apply, Matrix.det_neg, Fintype.card_fin, zsmul_eq_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
  by_cases hk : F.numComponents = 1
  · have : Subsingleton (Fin F.numComponents) := Fin.subsingleton_iff_le_one.2 hk.le
    have hord := isMultivariableAlexanderPolynomial_closure_knot μ hgen hμ hext φ hdeg hk
    rw [hM] at hord
    have hord' : IsMultivariableAlexanderPolynomial φ μ₀ := by
      have h := hord.units_smul ((-1 : ℤˣ) ^ n)
      rwa [smul_smul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← mul_pow,
        neg_one_mul, neg_neg, one_pow, one_smul] at h
    set p := ((((-1 : ℤˣ) ^ (n + v.length)) : ℤˣ) : ℤ) •
      negExponents (single (fun i => (κ i : ℚ) / 2) 1 * castExponents μ₀)
    have hp := isSymmetrisedAlexanderPolynomial_mirror hord' (e := (-1 : ℤˣ) ^ (n + v.length))
      (κ := κ) (by simpa using hsym) ((-1 : ℤˣ) ^ (n + v.length))
    have hpval : ∀ u, squaresHom u p = v.potentialNumerator (u ∘ c) := fun u => by
      rw [hval, map_zsmul, squaresHom_halfShift, zsmul_eq_mul]
      simp [mul_assoc]
    refine ⟨p, ⟨x, φ, hφ, hp⟩, fun _ => ?_, fun u hu => ?_⟩
    · obtain ⟨C, hC⟩ := exists_isConwayInvariant
      have hLn : L.numComponents = 1 := (Fin.equiv_iff_eq.1 ⟨e⟩).trans hk
      have hL0 : L.numComponents ≠ 0 := by omega
      let A : ℝ → ℂ := fun a => squaresHom (fun _ => (a : ℂ)) p
      let B : ℝ → ℂ := fun a => Polynomial.aeval (exp (a : ℂ) - exp (-(a : ℂ))) (C (.of L hL0))
      have hA : Continuous A := by
        simp only [A, squaresHom_apply, Finsupp.sum]
        fun_prop
      have hB : Continuous B := by
        simp only [B]
        exact (Polynomial.continuous_aeval _).comp (by fun_prop)
      have hAB : A = B := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hA hB fun a ha => by
        have hne : exp (a : ℂ) ≠ exp (-(a : ℂ)) := by
          rw [← ofReal_neg, ← ofReal_exp, ← ofReal_exp]
          exact fun h => ha (by have := Real.exp_injective (ofReal_injective h); simp; linarith)
        show squaresHom _ p = _
        rw [hpval]
        exact potentialNumerator_const_eq_conway hC hL0 ⟨L, Link.isIsotopic_refl L, hL, strand,
            hP⟩ hne
      have h0 := congrFun hAB 0
      simp only [A, B, ofReal_zero, neg_zero, sub_self, squaresHom_zero] at h0
      rw [← Polynomial.coeff_zero_eq_aeval_zero', hC.coeff_zero L hL0, if_pos hLn] at h0
      exact Int.cast_injective (α := ℂ) (by simpa using h0)
    · have : Unique (Fin F.numComponents) := uniqueOfSubsingleton (c (Fin.last n))
      rw [alexanderConwayValue, if_pos hk, ← squaresHom_apply, hpval, hnum, Fintype.prod_unique,
        Subsingleton.elim (default : Fin F.numComponents) (c (Fin.last n)),
        div_mul_cancel₀ _ (sub_ne_zero.2 hu)]
  · obtain ⟨a, b, hab⟩ : ∃ a b, c a ≠ c b := by
      by_contra hall
      push Not at hall
      refine hk (le_antisymm ?_ ?_)
      · have : Subsingleton (Fin F.numComponents) := ⟨fun i j => by
          obtain ⟨a, rfl⟩ := hcsurj i
          obtain ⟨b, rfl⟩ := hcsurj j
          exact hall a b⟩
        exact Fin.subsingleton_iff_le_one.1 this
      · exact (c (Fin.last n)).pos
    obtain ⟨Δ, hΔ, s, hs⟩ :=
      exists_isMultivariableAlexanderPolynomial_closure μ hgen hμ hext φ hdeg hab
    rw [hM] at hs
    set l := c (Fin.last n)
    set el : Fin F.numComponents → ℤ := Pi.single l 1
    have hTl : ((positionVariable c (Fin.last n) : (AddMonoidAlgebra ℤ _)ˣ) :
        AddMonoidAlgebra ℤ (Fin F.numComponents → ℤ)) = single (-el) 1 := by
      simp [positionVariable, el, l]
    rw [hTl] at hs
    have hμval : μ₀ = ((-1 : ℤ) ^ n * s) • ((single (-el) 1 - 1) * Δ) := by
      rw [mul_smul, ← hs, smul_smul, ← mul_pow]
      simp
    have hne : (single (-el) 1 - 1 : AddMonoidAlgebra ℤ (Fin F.numComponents → ℤ)) ≠ 0 := fun h =>
        by
      rw [sub_eq_zero, AddMonoidAlgebra.one_def] at h
      simpa [el] using congrFun (single_left_injective one_ne_zero h) l
    have : IsDomain (AddMonoidAlgebra ℤ (Fin F.numComponents → ℤ)) := NoZeroDivisors.to_isDomain _
    have hone : (single el 1 : AddMonoidAlgebra ℤ (Fin F.numComponents → ℤ)) * single (-el) 1 = 1 :=
        by
      rw [single_mul_single, add_neg_cancel, one_mul, AddMonoidAlgebra.one_def]
    have hsymΔ : negExponents Δ =
        (((-1 : ℤˣ) * (-1) ^ (n + v.length) : ℤˣ) : ℤ) • (single (κ - el) 1 * Δ) := by
      rw [hμval, map_zsmul, map_mul, map_sub, map_one, negExponents_single, neg_neg,
        mul_smul_comm, smul_comm] at hsym
      have hsym' := congrArg (fun X => ((-1 : ℤ) ^ n * s) • X) hsym
      simp only [smul_smul, ← mul_assoc] at hsym'
      rw [show ((-1 : ℤ) ^ n * s * (-1) ^ n * s) = 1 by
        rw [mul_right_comm _ (s : ℤ), ← mul_pow, mul_assoc, ← Units.val_mul, Int.units_mul_self]
        simp, one_mul, one_smul] at hsym'
      refine mul_left_cancel₀ hne ?_
      have hk' : (single (κ - el) 1 : AddMonoidAlgebra ℤ (Fin F.numComponents → ℤ)) =
          single (-el) 1 * single κ 1 := by
        rw [single_mul_single, one_mul, sub_eq_add_neg, add_comm]
      rw [hk', Units.val_mul, Units.val_neg, Units.val_one, Units.val_pow_eq_pow_val, Units.val_neg,
        Units.val_one, zsmul_eq_mul]
      rw [zsmul_eq_mul] at hsym'
      push_cast at hsym' ⊢
      linear_combination -(single (-el) 1 : AddMonoidAlgebra ℤ (Fin F.numComponents → ℤ)) * hsym' +
        negExponents Δ * hone
    set s' : ℤˣ := (-1) ^ v.length * s
    set p := (s' : ℤ) •
      negExponents (single (fun i => ((κ - el) i : ℚ) / 2) 1 * castExponents Δ)
    refine ⟨p, ⟨x, φ, hφ, isSymmetrisedAlexanderPolynomial_mirror hΔ hsymΔ s'⟩,
      fun h1 => absurd h1 hk, fun u _ => ?_⟩
    rw [alexanderConwayValue, if_neg hk, ← squaresHom_apply, div_one, hnum, hval, hμval,
      map_zsmul (squaresHom u), squaresHom_halfShift, ofAdd_sub, map_div, inv_div,
      Units.val_div_eq_div_val,
      show (expHom u (Multiplicative.ofAdd el) : ℂ) = exp (u l) by simp [el, Pi.single_apply],
      map_zsmul negExponents, map_zsmul castExponents, map_zsmul (squaresHom u),
      map_mul negExponents, map_sub negExponents, map_one negExponents, negExponents_single,
      neg_neg, map_mul castExponents, map_sub castExponents, map_one castExponents,
      castExponents_single, map_mul (squaresHom u), map_sub (squaresHom u), map_one (squaresHom u),
      squaresHom_single, show 2 * ∑ j, ((el j : ℚ) : ℂ) * u j = u l + u l by
        simp [el, Pi.single_apply, two_mul, apply_ite (Int.cast : ℤ → ℚ),
          apply_ite (Rat.cast : ℚ → ℂ)],
      exp_add, exp_neg, zsmul_eq_mul, zsmul_eq_mul, Units.val_inv_eq_inv_val]
    simp [s']
    have h1 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    field_simp
    linear_combination (-(-1 : ℂ) ^ v.length *
      squaresHom u (castExponents (negExponents Δ)) * (exp (u l) ^ 2 - 1)) * h1

/-- At one variable the numerator of a labelled closed braid is the Conway polynomial of the
link. -/
theorem BraidWord.potentialNumerator_const_of_isLabelledClosure
    {C : NonemptyLinkType → Polynomial ℤ}
    (hC : IsConwayInvariant C) {F : SpatialFramedLink} (hF : F.numComponents ≠ 0) {n : ℕ}
    {w : BraidWord (n + 1)} {c : Fin (n + 1) → Fin F.numComponents}
    (h : BraidGroup.IsLabelledClosure (BraidGroup.ofWord w) F c) {a : ℂ} (ha : exp a ≠ exp (-a)) :
    w.potentialNumerator (fun _ => a) = Polynomial.aeval (exp a - exp (-a)) (C (.of F.toLink hF)) :=
        by
  obtain ⟨v, hvw, L, hL, strand, e, hP, -, ψ, g, H, -⟩ := h
  rw [← BraidWord.potentialNumerator_eq_of_ofWord_eq hvw]
  refine BraidWord.potentialNumerator_const_eq_conway hC hF
    ⟨L, (show L.IsIsotopic F.toLink from ⟨e, ψ, g, H⟩).symm, hL, strand, hP⟩ ha

end Canon
