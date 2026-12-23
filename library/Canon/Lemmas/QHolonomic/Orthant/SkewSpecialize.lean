import Canon.Lemmas.QHolonomic.Orthant.SpecializeAt
import Canon.Lemmas.QHolonomic.Orthant.SkewNoetherian
import Canon.Lemmas.QHolonomic.Orthant.OreNoetherian
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# Specialising the coefficients of skew polynomials

Let `𝒪 = K₀[X_l : l ∈ ι]`, let `σ` multiply the variable `X_i₀` by a unit `w`, and let `G` be a
finite set of variables not containing `i₀`.  Substituting constants `a l` for the variables in
`G` in the coefficients is a ring homomorphism from the skew polynomial ring `𝒪[E; σ]` onto the
skew polynomial ring over the polynomials in the other variables
(`QHolonomic.Orthant.skewSpecialize`).  Its kernel

* is completely prime (`mem_ker_or_mem_ker_of_mul_mem_ker`), the target having no zero divisors;
* satisfies the Ore condition modulo itself (`exists_mul_sub_mul_mem_ker`), the target being
  noetherian;
* is generated as a left ideal by the central elements `X l - a l`, `l ∈ G`
  (`C_X_sub_C_mul_comm`, `span_image_eq_ker`).

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open MvPolynomial

noncomputable section

namespace QHolonomic.Orthant

variable {K₀ : Type*} [Field K₀] {ι : Type*} [DecidableEq ι]

/-- Substituting the constants `a l` for the variables `X l`, `l ∈ G`, in the coefficients of
the skew polynomials for the scaling of a variable `i₀ ∉ G`. -/
def skewSpecialize (w : K₀) {G : Finset ι} {i₀ : ι} (hi₀ : i₀ ∉ G) (a : ι → K₀) :
    SkewPoly (MvPolynomial ι K₀) (scaleVar w i₀).toRingHom →+*
      SkewPoly (MvPolynomial {l // l ∉ G} K₀) (scaleVar w ⟨i₀, hi₀⟩).toRingHom :=
  SkewPoly.map (specializeAt G a).toRingHom fun c => specializeAt_scaleVar_of_notMem a w hi₀ c

/-- The coefficients of the specialisation of a skew polynomial. -/
theorem toPoly_skewSpecialize (w : K₀) {G : Finset ι} {i₀ : ι} (hi₀ : i₀ ∉ G) (a : ι → K₀)
    (p : SkewPoly (MvPolynomial ι K₀) (scaleVar w i₀).toRingHom) :
    (skewSpecialize w hi₀ a p).toPoly = p.toPoly.map (specializeAt G a).toRingHom :=
  rfl

/-- A skew polynomial is in the kernel of the specialisation if and only if its coefficients
are. -/
theorem mem_ker_skewSpecialize_iff (w : K₀) {G : Finset ι} {i₀ : ι} (hi₀ : i₀ ∉ G)
    (a : ι → K₀) (p : SkewPoly (MvPolynomial ι K₀) (scaleVar w i₀).toRingHom) :
    p ∈ RingHom.ker (skewSpecialize w hi₀ a) ↔
      p.toPoly.map (specializeAt G a).toRingHom = 0 := by
  rw [RingHom.mem_ker]
  constructor
  · intro h
    rw [← toPoly_skewSpecialize w hi₀ a p, h]
    rfl
  · intro h
    exact SkewPoly.ext h

/-- The specialisation of skew polynomials is surjective. -/
theorem skewSpecialize_surjective (w : K₀) {G : Finset ι} {i₀ : ι} (hi₀ : i₀ ∉ G)
    (a : ι → K₀) : Function.Surjective (skewSpecialize w hi₀ a) := by
  intro q
  refine ⟨⟨q.toPoly.map (rename Subtype.val : MvPolynomial {l // l ∉ G} K₀ →ₐ[K₀]
    MvPolynomial ι K₀).toRingHom⟩, ?_⟩
  apply SkewPoly.ext
  rw [toPoly_skewSpecialize, Polynomial.map_map]
  have h : (specializeAt G a).toRingHom.comp
      (rename Subtype.val : MvPolynomial {l // l ∉ G} K₀ →ₐ[K₀] MvPolynomial ι K₀).toRingHom =
      RingHom.id _ :=
    RingHom.ext fun c => specializeAt_rename G a c
  rw [h, Polynomial.map_id]

/-- The kernel of the specialisation of skew polynomials is completely prime. -/
theorem mem_ker_or_mem_ker_of_mul_mem_ker (w : K₀ˣ) {G : Finset ι} {i₀ : ι} (hi₀ : i₀ ∉ G)
    (a : ι → K₀) (p q : SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom)
    (h : p * q ∈ RingHom.ker (skewSpecialize (w : K₀) hi₀ a)) :
    p ∈ RingHom.ker (skewSpecialize (w : K₀) hi₀ a) ∨
      q ∈ RingHom.ker (skewSpecialize (w : K₀) hi₀ a) := by
  have := SkewPoly.noZeroDivisors
    (σ := (scaleVar (w : K₀) (⟨i₀, hi₀⟩ : {l // l ∉ G})).toRingHom)
    (scaleVar_bijective w _).injective
  rw [RingHom.mem_ker, map_mul] at h
  exact mul_eq_zero.1 h

/-- The Ore condition modulo the kernel of the specialisation of skew polynomials. -/
theorem exists_mul_sub_mul_mem_ker [Finite ι] (w : K₀ˣ) {G : Finset ι} {i₀ : ι} (hi₀ : i₀ ∉ G)
    (a : ι → K₀) (p q : SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom)
    (hq : q ∉ RingHom.ker (skewSpecialize (w : K₀) hi₀ a)) :
    ∃ p' b : SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom,
      p' ∉ RingHom.ker (skewSpecialize (w : K₀) hi₀ a) ∧
        p' * p - b * q ∈ RingHom.ker (skewSpecialize (w : K₀) hi₀ a) := by
  have := SkewPoly.noZeroDivisors
    (σ := (scaleVar (w : K₀) (⟨i₀, hi₀⟩ : {l // l ∉ G})).toRingHom)
    (scaleVar_bijective w _).injective
  have := SkewPoly.isNoetherianRing
    (σ := (scaleVar (w : K₀) (⟨i₀, hi₀⟩ : {l // l ∉ G})).toRingHom)
    (scaleVar_bijective w _)
  obtain ⟨p'', b'', hp'', h⟩ := exists_mul_eq_mul_of_isNoetherianRing
    (skewSpecialize (w : K₀) hi₀ a p) (skewSpecialize (w : K₀) hi₀ a q)
    (fun h0 => hq (RingHom.mem_ker.2 h0))
  obtain ⟨p', rfl⟩ := skewSpecialize_surjective (w : K₀) hi₀ a p''
  obtain ⟨b, rfl⟩ := skewSpecialize_surjective (w : K₀) hi₀ a b''
  refine ⟨p', b, fun h0 => hp'' (RingHom.mem_ker.1 h0), ?_⟩
  rw [RingHom.mem_ker, map_sub, map_mul, map_mul, h, sub_self]

/-- The elements `X l - a l`, `l ∈ G`, are central in the skew polynomial ring. -/
theorem C_X_sub_C_mul_comm (w : K₀) {G : Finset ι} {i₀ : ι} (hi₀ : i₀ ∉ G) (a : ι → K₀) {l : ι}
    (hl : l ∈ G) (p : SkewPoly (MvPolynomial ι K₀) (scaleVar w i₀).toRingHom) :
    SkewPoly.C (scaleVar w i₀).toRingHom (X l - C (a l)) * p =
      p * SkewPoly.C (scaleVar w i₀).toRingHom (X l - C (a l)) := by
  refine SkewPoly.C_mul_comm ?_ p
  have hli : l ≠ i₀ := fun h => hi₀ (h ▸ hl)
  change scaleVar w i₀ (X l - C (a l)) = X l - C (a l)
  rw [map_sub, scaleVar_X_of_ne _ hli, scaleVar_C]

/-- The kernel of the specialisation of skew polynomials is the left ideal generated by the
`X l - a l`, `l ∈ G`. -/
theorem span_image_eq_ker (w : K₀) {G : Finset ι} {i₀ : ι} (hi₀ : i₀ ∉ G) (a : ι → K₀) :
    Ideal.span ((fun l => SkewPoly.C (scaleVar w i₀).toRingHom (X l - C (a l))) '' (G : Set ι)) =
      RingHom.ker (skewSpecialize w hi₀ a) := by
  apply le_antisymm
  · refine Ideal.span_le.2 ?_
    rintro p ⟨l, hl, rfl⟩
    rw [SetLike.mem_coe, mem_ker_skewSpecialize_iff, SkewPoly.toPoly_C, Polynomial.map_C]
    have h : (specializeAt G a).toRingHom (X l - C (a l)) = 0 := specializeAt_X_sub_C a hl
    rw [h, Polynomial.C_0]
  · intro p hp
    rw [mem_ker_skewSpecialize_iff] at hp
    -- monomials with coefficient in the kernel
    have key : ∀ c ∈ Ideal.span ((fun l => (X l - C (a l) : MvPolynomial ι K₀)) '' (G : Set ι)),
        ∀ i : ℕ, SkewPoly.C (scaleVar w i₀).toRingHom c *
          SkewPoly.X (scaleVar w i₀).toRingHom ^ i ∈
          Ideal.span ((fun l => SkewPoly.C (scaleVar w i₀).toRingHom (X l - C (a l))) ''
            (G : Set ι)) := by
      intro c hc i
      induction hc using Submodule.span_induction with
      | mem c hc =>
        obtain ⟨l, hl, rfl⟩ := hc
        rw [C_X_sub_C_mul_comm w hi₀ a hl]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, hl, rfl⟩)
      | zero =>
        rw [SkewPoly.C_zero, zero_mul]
        exact Ideal.zero_mem _
      | add c c' _ _ hc hc' =>
        rw [SkewPoly.C_add, add_mul]
        exact Ideal.add_mem _ hc hc'
      | smul r c _ hc =>
        rw [smul_eq_mul, SkewPoly.C_mul, mul_assoc]
        exact Ideal.mul_mem_left _ _ hc
    rw [SkewPoly.eq_sum_C_mul_X_pow p]
    refine sum_mem fun i _ => key _ (mem_span_of_specializeAt_eq_zero a _ ?_) i
    have h := congrArg (fun f => f.coeff i) hp
    simpa [Polynomial.coeff_map] using h

end QHolonomic.Orthant

end
