import Canon.Lemmas.Stratified.Standardization
import Canon.Lemmas.Stratified.TriangularTorsion

/-!
# A chain of idempotents that is not a standard stratification

In the ring `TriangularTorsion` of the matrices `[[a, b], [0, c]]` with `a` an integer and `b`,
`c` integers modulo `2`, the idempotents `e₁₁`, `e₂₂` generate a chain of ideals that reaches the
ring, but the first layer, the two-sided ideal of `e₁₁`, is not projective: no standard
stratification of this ring begins with `e₁₁`.
-/

open StandardStratification

namespace TriangularTorsion

/-- The entry `(2, 2)`, a ring homomorphism to the integers modulo `2`. -/
def cHom : TriangularTorsion →+* ZMod 2 where
  toFun x := x.c
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The first ideal of a chain of idempotents that begins with `e₁₁` is the first row. -/
theorem chainIdeal_one_eq_rowOne {n : ℕ} (e : Fin n → TriangularTorsion) (h : 0 < n)
    (he : e ⟨0, h⟩ = e₁₁) : chainIdeal e 1 = rowOne := by
  ext x
  rw [mem_rowOne]
  constructor
  · intro hx
    have hle : TwoSidedIdeal.span {a | ∃ j : Fin n, (j : ℕ) < 1 ∧ e j = a} ≤
        TwoSidedIdeal.ker cHom := by
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      obtain rfl : j = ⟨0, h⟩ := Fin.ext (Nat.lt_one_iff.1 hj)
      rw [he]
      exact (TwoSidedIdeal.mem_ker _).2 rfl
    exact (TwoSidedIdeal.mem_ker _).1 (hle (TwoSidedIdeal.mem_asIdeal.1 hx))
  · intro hx
    have hx' : x = e₁₁ * x := by ext <;> simp [e₁₁, hx]
    rw [hx', ← he]
    exact TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.subset_span ⟨⟨0, h⟩, Nat.zero_lt_one, rfl⟩))

/-- The ideal of `e₁₁` is the first row. -/
theorem mem_chainIdeal_one_iff (x : TriangularTorsion) :
    x ∈ chainIdeal ![e₁₁, e₂₂] 1 ↔ x.c = 0 := by
  rw [chainIdeal_one_eq_rowOne ![e₁₁, e₂₂] Nat.zero_lt_two rfl, mem_rowOne]

/-- The ideal of `e₁₁` and `e₂₂` is the ring. -/
theorem chainIdeal_two : chainIdeal ![e₁₁, e₂₂] 2 = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← e₁₁_add_e₂₂]
  exact add_mem
    (TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.subset_span ⟨0, Nat.zero_lt_two, rfl⟩))
    (TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.subset_span ⟨1, Nat.one_lt_two, rfl⟩))

/-- A left ideal is a projective module when its image in the quotient of the ring by the zero
ideal is a projective module over that quotient. -/
private theorem projective_of_projective_map_mk {A : Type*} [Ring A] {I : Ideal A}
    [I.IsTwoSided] (hI : I = ⊥) (J : Ideal A)
    [Module.Projective (A ⧸ I) (J.map (Ideal.Quotient.mk I))] : Module.Projective A J := by
  have hinj : Function.Injective (Ideal.Quotient.mk I) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [Ideal.Quotient.eq_zero_iff_mem, hI] at hx
    exact (Ideal.mem_bot).1 hx
  let e₁ : A ≃+* A ⧸ I :=
    RingEquiv.ofBijective (Ideal.Quotient.mk I) ⟨hinj, Ideal.Quotient.mk_surjective⟩
  have := RingHomInvPair.of_ringEquiv e₁
  have := RingHomInvPair.of_ringEquiv_symm e₁
  let f : J →ₛₗ[(e₁ : A →+* A ⧸ I)] J.map (Ideal.Quotient.mk I) :=
    { toFun := fun x => ⟨Ideal.Quotient.mk I x.1, Ideal.mem_map_of_mem _ x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (Ideal.Quotient.mk I) x.1 y.1)
      map_smul' := fun a x => Subtype.ext (map_mul (Ideal.Quotient.mk I) a x.1) }
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      exact Subtype.ext (hinj (congrArg Subtype.val hxy))
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ :=
        (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
      exact ⟨⟨x, hx⟩, rfl⟩
  exact Module.Projective.of_equiv (LinearEquiv.ofBijective f hf).symm

/-- No standard stratification of the ring begins with the idempotent `e₁₁`: its first layer
would be the first row, as a module over the quotient by the zero ideal, and the first row is
not projective. -/
theorem not_exists_stratification :
    ¬ ∃ S : StandardStratification TriangularTorsion, ∃ h : 0 < S.length,
      S.idem ⟨0, h⟩ = e₁₁ := by
  rintro ⟨S, h, he⟩
  have hproj := S.projective ⟨0, h⟩
  have h0 : chainIdeal S.idem ((⟨0, h⟩ : Fin S.length) : ℕ) = ⊥ := chainIdeal_zero _
  have h1 : chainIdeal S.idem (((⟨0, h⟩ : Fin S.length) : ℕ) + 1) = rowOne :=
    chainIdeal_one_eq_rowOne _ h he
  have hrow := projective_of_projective_map_mk h0
    (chainIdeal S.idem (((⟨0, h⟩ : Fin S.length) : ℕ) + 1))
  rw [h1] at hrow
  exact not_projective_rowOne hrow

end TriangularTorsion
