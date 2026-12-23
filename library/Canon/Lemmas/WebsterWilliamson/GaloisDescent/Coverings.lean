import Canon.Lemmas.WebsterWilliamson.GaloisDescent.AffineSchemes

/-!
# Coverings of charts by schemes over the base field

Let `P` be a chart over an algebraic extension `F` of a finite field `k`. An étale covering of a
scheme `q` over `k` has an inverse image under a map from `P` to `q`, a covering of `P`.

## Main definition

* `WebsterWilliamson.QuotientStack.Chart.pullbackSieve a T`: the inverse image of the sieve `T`
  under the map `a`.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack.Chart

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {P : Chart S F} {q r : LisseEtale S k}
  (a : (toAffine S F).obj P ⟶ (LisseEtale.toAffine S k).obj q)

/-- The inverse image of a sieve under a map from a chart to a scheme over `k`. -/
def pullbackSieve (T : Sieve q) : Sieve P where
  arrows Q f := ∃ (r : LisseEtale S k) (e : r ⟶ q)
    (b : (toAffine S F).obj Q ⟶ (LisseEtale.toAffine S k).obj r), T e ∧
      b ≫ (LisseEtale.toAffine S k).map e = (toAffine S F).map f ≫ a
  downward_closed {Q Q' f} := by
    rintro ⟨r, e, b, he, h⟩ g
    exact ⟨r, e, (toAffine S F).map g ≫ b, he, by
      rw [Category.assoc, h, Functor.map_comp, Category.assoc]⟩

variable {a}

/-- An étale morphism of schemes over `k` has base changes to charts. -/
theorem exists_isEtale_comp_eq {e : r ⟶ q} (he : LisseEtale.IsEtale e) (x : PrimeSpectrum P.ring)
    (y : PrimeSpectrum r.ring)
    (h : x.comap a.algHom.toRingHom = y.comap e.algHom.toRingHom) :
    ∃ (Q : Chart S F) (f : Q ⟶ P) (b : (toAffine S F).obj Q ⟶ (LisseEtale.toAffine S k).obj r),
      IsEtale f ∧ b ≫ (LisseEtale.toAffine S k).map e = (toAffine S F).map f ≫ a ∧
        ∃ z : PrimeSpectrum Q.ring, z.comap f.algHom.toRingHom = x ∧
          z.comap b.algHom.toRingHom = y := by
  let a' : q.ring →ₐ[k] P.ring := a.algHom
  let : Algebra q.ring P.ring := a'.toRingHom.toAlgebra
  let : Algebra q.ring r.ring := e.algHom.toRingHom.toAlgebra
  have : Algebra.Etale q.ring r.ring := he
  have h₀ : x.comap a'.toRingHom = y.comap e.algHom.toRingHom := h
  obtain ⟨T, hT, hT'⟩ := exists_primeSpectrum_tensorProduct (R := q.ring) x y h₀
  let Q := P.ofEtale (P.ring ⊗[q.ring] r.ring)
  let i : P.ring →ₐ[k] Q.ring := IsScalarTower.toAlgHom k _ _
  have h₁ (c : q.ring) : (Algebra.TensorProduct.includeRight (R := q.ring) (A := P.ring)).toRingHom
      (e.algHom c) = i (a' c) :=
    (Algebra.TensorProduct.tmul_one_eq_one_tmul c).symm
  let j : r.ring →ₐ[k] Q.ring :=
    ⟨(Algebra.TensorProduct.includeRight (R := q.ring)).toRingHom, fun c ↦ by
      rw [← e.algHom.commutes, ← i.commutes, ← a'.commutes]
      exact h₁ _⟩
  have h₂ : j.comp e.algHom = i.comp a' := AlgHom.ext h₁
  let t : S.Group P.ring := a.translation
  have ht : t • P.point = mapPoint a' q.point := a.translation_smul
  have h₃ : ((mapGroup j e.translation)⁻¹ * mapGroup i t) • Q.point = mapPoint j r.point := by
    change _ • mapPoint i P.point = _
    rw [mul_smul, ← mapPoint_smul, ht, ← mapPoint_comp, ← h₂, mapPoint_comp, ← e.translation_smul,
      mapPoint_smul, inv_smul_smul]
  refine ⟨Q, P.ofEtaleMap _, ⟨j, (mapGroup j e.translation)⁻¹ * mapGroup i t, h₃⟩,
    isEtale_ofEtaleMap _ _, AffineScheme.hom_ext h₂ ?_, T, hT, hT'⟩
  exact (mul_inv_cancel_left _ _).trans (mul_one _).symm

variable (a)

theorem pullbackSieve_mem {T : Sieve q} (hT : T ∈ lisseEtaleTopology S k q) :
    pullbackSieve a T ∈ etaleTopology S F P := fun x ↦ by
  obtain ⟨r, e, hT, he, y, hy⟩ := hT (x.comap a.algHom.toRingHom)
  obtain ⟨Q, f, b, hf, h, z, hz, -⟩ := exists_isEtale_comp_eq he x y hy.symm
  exact ⟨Q, f, ⟨r, e, b, hT, h⟩, hf, z, hz⟩

end WebsterWilliamson.QuotientStack.Chart
