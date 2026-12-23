/-
The bracket on the cotangent space of the `l`-centre of a quantum group at the identity.
-/
import Canon.Lemmas.QuantumGroup.DCK.LinearBracket
import Canon.Published3.Poisson.CotangentLieAlgebra

/-!
# The cotangent space of the `l`-centre at the identity

The `l`-centre of a quantum group at a root of unity is the algebra of functions on a product of
affine lines and a torus.  A covector at the identity is given by its coordinates.

## Main result

* `Published3.Links.CotangentLieAlgebra.exists_linearEquiv_linBracket`: the coordinates carry the
  bracket of the cotangent Lie algebra to `linBracket`.
-/

open LaurentCotangent

noncomputable section

namespace Published3.Links.CotangentLieAlgebra

/-- The coordinates of the covectors at the point `y = 0`, `c = 1`, `x = 0`, for a Poisson structure
that vanishes there. -/
theorem exists_linearEquiv {K α I β : Type*} [Field K] [DecidableEq α] [Fintype α] [DecidableEq β]
    [Fintype β] [DecidableEq I] [Fintype I]
    (P : PoissonAlgebra K (AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))))
    (h : ∀ f g, aug K α I β (P.bracket f g) = 0) :
    ∃ e : CotangentLieAlgebra P (aug K α I β) h ≃ₗ[K] (α → K) × (I → K) × (β → K),
      ∀ f, e (CotangentLieAlgebra.mk P _ h f) = lin K α I β f := by
  set ε := aug K α I β
  let 𝔪 : Submodule K (AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ))) :=
    (RingHom.ker ε).restrictScalars K
  let φ : CotangentLieAlgebra P ε h →ₗ[K] (α → K) × (I → K) × (β → K) :=
    Ideal.Cotangent.lift (lin K α I β ∘ₗ 𝔪.subtype) fun f g => by
      change lin K α I β (f * g) = 0
      rw [lin_mul, (RingHom.mem_ker).1 f.2, (RingHom.mem_ker).1 g.2, zero_smul, zero_smul, add_zero]
  -- the differential of any function
  have hd : ∀ f, f - algebraMap K _ (ε f) ∈ 𝔪 := fun f => by
    change ε _ = 0
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
  let D : AddMonoidAlgebra K ((α → ℕ) × (I →₀ ℤ) × (β → ℕ)) →ₗ[K] CotangentLieAlgebra P ε h :=
    CotangentLieAlgebra.mk P ε h ∘ₗ
      (LinearMap.id - Algebra.linearMap K _ ∘ₗ ε.toLinearMap).codRestrict 𝔪 hd
  have hD : ∀ f g, D (f * g) = ε f • D g + ε g • D f := fun f g => by
    let a : RingHom.ker ε := ⟨_, hd f⟩
    let b : RingHom.ker ε := ⟨_, hd g⟩
    have e : (⟨_, hd (f * g)⟩ : RingHom.ker ε) = a * b + (ε f • b + ε g • a) := Subtype.ext <| by
      change f * g - algebraMap K _ (ε (f * g)) = (f - algebraMap K _ (ε f)) *
        (g - algebraMap K _ (ε g)) + (ε f • (g - algebraMap K _ (ε g)) +
          ε g • (f - algebraMap K _ (ε f)))
      simp only [Algebra.smul_def, map_mul]
      ring
    have h0 : CotangentLieAlgebra.mk P ε h (a * b) = 0 :=
      (Ideal.toCotangent_eq_zero _ _).2 (pow_two (RingHom.ker ε) ▸ Ideal.mul_mem_mul a.2 b.2)
    change CotangentLieAlgebra.mk P ε h ⟨_, hd (f * g)⟩ = _
    rw [e, map_add, map_add, map_smul, map_smul, h0, zero_add]
    rfl
  have hm : ∀ f : RingHom.ker ε, D f = CotangentLieAlgebra.mk P ε h f := fun f =>
    congrArg (CotangentLieAlgebra.mk P ε h) <| Subtype.ext <| by
      change f.1 - algebraMap K _ (ε f) = f
      rw [(RingHom.mem_ker).1 f.2, map_zero, sub_zero]
  refine ⟨LinearEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).2 fun x hx => ?_, fun v => ?_⟩,
    fun f => rfl⟩
  · obtain ⟨f, rfl⟩ := Ideal.toCotangent_surjective _ x
    have h1 := apply_eq_apply_lift D hD f
    rw [hm, show lin K α I β f = 0 from hx, map_zero, map_zero] at h1
    exact h1
  · refine ⟨D (lift K α I β v), ?_⟩
    change lin K α I β (lift K α I β v - algebraMap K _ _) = v
    rw [map_sub, lin_lift, Algebra.algebraMap_eq_smul_one, map_smul, lin_one, smul_zero, sub_zero]

variable {I k : Type*} [Field k] [CharZero k] {C : QuantumGroup.CartanDatum I} {w : List I}
  [Fintype I] [DecidableEq I] {ζ : kˣ} {l : ℕ}

open QuantumGroup.Uq in
/-- **The bracket on the cotangent space of the `l`-centre at the identity** is that of the
cotangent Lie algebra, in the coordinates `lin f` of the differential of a function `f`. -/
theorem exists_linearEquiv_linBracket (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) (hw : C.IsLongestWord w) :
    ∃ e : CotangentLieAlgebra (lCenterBracket hC hl hodd hd hζ hw)
        (aug k (Fin w.length) I (Fin w.length)) (aug_lCenterBracket hC hl hodd hd hζ hw) ≃ₗ[k]
          (Fin w.length → k) × (I → k) × (Fin w.length → k),
      (∀ f, e (CotangentLieAlgebra.mk _ _ _ f) = lin k (Fin w.length) I (Fin w.length) f) ∧
        ∀ x y, e ⁅x, y⁆ = linBracket hC hl hodd hd hζ hw (e x) (e y) := by
  obtain ⟨e, he⟩ := exists_linearEquiv _ (aug_lCenterBracket hC hl hodd hd hζ hw)
  refine ⟨e, he, fun x y => ?_⟩
  obtain ⟨f, rfl⟩ := Ideal.toCotangent_surjective _ x
  obtain ⟨g, rfl⟩ := Ideal.toCotangent_surjective _ y
  exact (he _).trans ((lin_lCenterBracket hC hl hodd hd hζ hw f g).trans
    (congrArg₂ (fun a b => linBracket hC hl hodd hd hζ hw a b) (he f).symm (he g).symm))

end Published3.Links.CotangentLieAlgebra
