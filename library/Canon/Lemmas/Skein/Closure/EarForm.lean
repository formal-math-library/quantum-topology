/-
Linear forms on Lê's presented algebra of the ideal triangle which read the states of a corner
arc lying above a family of parallel arcs at the next corner.
-/
import Canon.Lemmas.QuantumTrace.TriangleIso
import Canon.Lemmas.QuantumGroup.OqSL2.Coalgebra

/-!
# The ear forms on the presented algebra of the triangle

The presented algebra of the ideal triangle is, as a module, the tensor square of
`O_{q²}(SL(2))`: the product of the corner subalgebra at the corner `1` and of the corner
subalgebra at the corner `2` with the sides exchanged
(`Skein.TriangleAlgebra.cornerTensor`) is onto, and it is injective because the state sum of
the model triangle is a left inverse.  So a linear form on each of the two factors gives a
linear form on the presented algebra.

With the coordinate of a generator on the first factor and the counit on the second one this is
the *ear form* `Λ s`: on the product of one corner arc `α₁(a, t)` and of corner arcs
`α₂(p, p')` it is `1` if `a = s`, `t = +` and `p = p'` for every arc at the corner `2`, and `0`
otherwise.  The ear forms cut a closed-up stated tangle back to the tangle it came from.

## Main results

* `Skein.TriangleAlgebra.cornerTensor_injective`: the product of the two corner subalgebras is
  injective on the tensor square of `O_{q²}(SL(2))`.
* `Skein.TriangleAlgebra.exists_earForm`: the ear forms.
-/

open scoped TensorProduct
open QuantumGroup

noncomputable section

namespace Skein

namespace TriangleAlgebra

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **The presented algebra of the triangle is the tensor square of `O_{q²}(SL(2))`.**  The
linear map which multiplies a word at the corner `1` and a word at the corner `2` is
injective. -/
theorem cornerTensor_injective : Function.Injective (cornerTensor R r) := by
  obtain ⟨ε, hε⟩ := Bigon.exists_counit R r
  obtain ⟨ψ, hψ⟩ := BigonTriangle.exists_algHom_triangleAlgebra R r
  obtain ⟨Ψ, hΨ⟩ := BigonTriangle.exists_linearMap_cornerTensor_of_counit R r ε hε ψ hψ
  have h1 : (TensorProduct.mk R (OqSL2 R (r ^ 4)) (OqSL2 R (r ^ 4))).compr₂
      (Ψ ∘ₗ ψ.toLinearMap ∘ₗ cornerTensor R r) = TensorProduct.mk R _ _ := by
    refine LinearMap.ext_on OqSL2.span_signWord ?_
    rintro _ ⟨n, η, μ, rfl⟩
    refine LinearMap.ext_on OqSL2.span_signWord ?_
    rintro _ ⟨m, η', μ', rfl⟩
    simp only [LinearMap.compr₂_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, cornerTensor_tmul]
    exact hΨ n m η μ η' μ'
  have h2 : Ψ ∘ₗ ψ.toLinearMap ∘ₗ cornerTensor R r = LinearMap.id :=
    TensorProduct.ext' fun b a => by
      have := congrArg (fun G => G b a) h1
      simpa using this
  intro x y hxy
  have hx := congrArg (fun G => G x) h2
  have hy := congrArg (fun G => G y) h2
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
  rw [← hx, ← hy, hxy]

/-- The index in the monomial basis of `O_q(SL(2))` of the generator with the signs `s`, `t`. -/
def signIndex (s t : ℤˣ) : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) :=
  if s = 1 then (if t = 1 then Sum.inl (0, 1, 0) else Sum.inl (0, 0, 1))
  else if t = 1 then Sum.inl (1, 0, 0) else Sum.inr (0, 0, 0)

variable {R} in
/-- The generators of `O_q(SL(2))` are vectors of its monomial basis. -/
theorem signGen_eq_monomialBasis (q : Rˣ) (s t : ℤˣ) :
    (OqSL2.signGen s t : OqSL2 R q) = OqSL2.monomialBasis R q (signIndex s t) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
  · rw [signIndex, if_pos rfl, if_pos rfl, OqSL2.monomialBasis_inl, OqSL2.signGen_one_one]
    simp
  · rw [signIndex, if_pos rfl, if_neg (by decide), OqSL2.monomialBasis_inl,
      OqSL2.signGen_one_neg_one]
    simp
  · rw [signIndex, if_neg (by decide), if_pos rfl, OqSL2.monomialBasis_inl,
      OqSL2.signGen_neg_one_one]
    simp
  · rw [signIndex, if_neg (by decide), if_neg (by decide), OqSL2.monomialBasis_inr,
      OqSL2.signGen_neg_one_neg_one]
    simp

theorem signIndex_eq_iff (s a t : ℤˣ) : signIndex a t = signIndex s 1 ↔ a = s ∧ t = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or t with rfl | rfl <;> simp [signIndex]

variable {R} in
/-- The counit of `O_q(SL(2))` on a generator. -/
theorem counit_signGen (q : Rˣ) (s t : ℤˣ) :
    OqSL2.counit (OqSL2.signGen s t : OqSL2 R q) = if s = t then 1 else 0 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
  · rw [OqSL2.signGen_one_one, OqSL2.counit_a, if_pos rfl]
  · rw [OqSL2.signGen_one_neg_one, OqSL2.counit_b, if_neg (by decide)]
  · rw [OqSL2.signGen_neg_one_one, OqSL2.counit_c, if_neg (by decide)]
  · rw [OqSL2.signGen_neg_one_neg_one, OqSL2.counit_d, if_pos rfl]

variable {R} in
/-- The counit of `O_q(SL(2))` on a product of generators. -/
theorem counit_prod_signGen (q : Rˣ) (l : List (ℤˣ × ℤˣ)) :
    OqSL2.counit (l.map fun p => (OqSL2.signGen p.2 p.1 : OqSL2 R q)).prod =
      if ∀ p ∈ l, p.1 = p.2 then 1 else 0 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, counit_signGen]
    by_cases hp : p.2 = p.1
    · by_cases hl : ∀ p ∈ l, p.1 = p.2
      · rw [if_pos hp, if_pos hl, if_pos, mul_one]
        intro p' hp'
        rcases List.mem_cons.1 hp' with rfl | h
        · exact hp.symm
        · exact hl p' h
      · rw [if_neg hl, mul_zero, if_neg]
        exact fun h => hl fun p' hp' => h p' (List.mem_cons_of_mem _ hp')
    · rw [if_neg hp, zero_mul, if_neg]
      exact fun h => hp (h p List.mem_cons_self).symm

/-- **The ear forms.**  For every sign `s` there is a linear form `Λ s` on the presented algebra
of the triangle whose value on the product of a corner arc `α₁(a, t)` and of corner arcs
`α₂(p, p')` is `1` if `a = s`, `t = +` and the two states of every arc at the corner `2` are
equal, and `0` otherwise. -/
theorem exists_earForm :
    ∃ Λ : ℤˣ → TriangleAlgebra R r →ₗ[R] R, ∀ (s a t : ℤˣ) (l : List (ℤˣ × ℤˣ)),
      Λ s (gen R r (1, a, t) * (l.map fun p => gen R r (2, p.1, p.2)).prod) =
        if a = s ∧ t = 1 ∧ ∀ p ∈ l, p.1 = p.2 then 1 else 0 := by
  let e : OqSL2 R (r ^ 4) ⊗[R] OqSL2 R (r ^ 4) ≃ₗ[R] TriangleAlgebra R r :=
    LinearEquiv.ofBijective (cornerTensor R r)
      ⟨cornerTensor_injective R r, cornerTensor_surjective R r⟩
  refine ⟨fun s => (TensorProduct.lid R R).toLinearMap ∘ₗ
    TensorProduct.map ((OqSL2.monomialBasis R (r ^ 4)).coord (signIndex s 1))
      (OqSL2.counit (R := R) (q := r ^ 4)).toLinearMap ∘ₗ e.symm.toLinearMap, fun s a t l => ?_⟩
  have hw : gen R r (1, a, t) * (l.map fun p => gen R r (2, p.1, p.2)).prod =
      e (OqSL2.signGen a t ⊗ₜ[R]
        (l.map fun p => (OqSL2.signGen p.2 p.1 : OqSL2 R (r ^ 4))).prod) := by
    change _ = cornerTensor R r _
    rw [cornerTensor_tmul, cornerAlgHom_signGen, map_list_prod, List.map_map]
    congr 2
    refine List.map_congr_left fun p _ => ?_
    exact (cornerAlgHomSwap_signGen 2 p.2 p.1).symm
  rw [hw]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    TensorProduct.map_tmul, TensorProduct.lid_tmul, AlgHom.toLinearMap_apply,
    Module.Basis.coord_apply, smul_eq_mul]
  rw [counit_prod_signGen, signGen_eq_monomialBasis, Module.Basis.repr_self,
    Finsupp.single_apply]
  by_cases h1 : a = s ∧ t = 1
  · rw [if_pos ((signIndex_eq_iff s a t).2 h1)]
    by_cases h2 : ∀ p ∈ l, p.1 = p.2
    · rw [if_pos h2, if_pos ⟨h1.1, h1.2, h2⟩, mul_one]
    · rw [if_neg h2, if_neg fun h => h2 h.2.2, mul_zero]
  · rw [if_neg fun h => h1 ((signIndex_eq_iff s a t).1 h), zero_mul,
      if_neg fun h => h1 ⟨h.1, h.2.1⟩]

end TriangleAlgebra

end Skein
