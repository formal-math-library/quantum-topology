/-
The mirror of the braiding and of the ribbon structure of `Rep_q^fd(G)`.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.RibbonLaurent
import Canon.Lemmas.TensorCat.ReverseRibbon

/-!
# The mirror of the braiding and of the ribbon structure of `Rep_q^fd(G)`

A braiding `c` of `Rep_q^fd(G)` with the values of the braiding of `q^B` on highest weight
vectors has a mirror, the reverse braiding `c'_(X,Y) = (c_(Y,X))⁻¹`.  Its values are those of the
inverse bilinear map, with the highest weight vector in the second factor:
`c' (v ⊗ w) = (q^B (x, y))⁻¹ • w ⊗ v` for a vector `v` of degree `x` and a highest weight vector
`w` of degree `y`.  The inverse of the ribbon structure of `φ` is a ribbon structure for `c'`,
with the inverse values.

## Main statements

* `QuantumGroup.FreeLusztigRep.IsRMatrixBraiding.inv_apply`: the values of the inverse of the
  braiding.
* `QuantumGroup.RibbonDatum.existsUnique_braiding_twist_inv_bicharacter_laurent`: over the ring
  of Laurent polynomials there is exactly one pair of a braiding and a ribbon structure with the
  inverse values.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

namespace RibbonDatum

variable {k : Type u} [CommRing k] {q : kˣ}

/-- The bilinear map `q^B` is symmetric. -/
theorem bicharacter_comm (D : RibbonDatum G k q) (x y : Λ) :
    D.bicharacter x y = D.bicharacter y x := by
  rw [bicharacter, bicharacter, D.form_symm]

end RibbonDatum

namespace FreeLusztigRep

variable {k : Type u} [CommRing k] {q : kˣ} {D : RibbonDatum G k q}

/-- If an isomorphism `c : A ≅ B` of `Rep_q^fd(G)` sends the vector `s` to `a • t` for a unit
`a`, its inverse sends `t` to `a⁻¹ • s`. -/
theorem inv_apply_of_hom_apply {A B : FreeLusztigRep G k q} (c : A ≅ B) (a : kˣ) {s : A.obj.V}
    {t : B.obj.V} (h : c.hom.hom.1 s = (a : k) • t) : c.inv.hom.1 t = ((a⁻¹ : kˣ) : k) • s := by
  have h2 : c.inv.hom.1 (c.hom.hom.1 s) = s :=
    congrArg (fun f : A ⟶ A => f.hom.1 s) c.hom_inv_id
  rw [h, map_smul] at h2
  rw [← h2, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- The inverse of a braiding of `Rep_q^fd(G)` with the values of the braiding of `q^B` on
highest weight vectors: `(c_(Y,X))⁻¹ (v ⊗ w) = (q^B (x, y))⁻¹ • w ⊗ v` for a vector `v` of `X`
of degree `x` and a highest weight vector `w` of `Y` of degree `y`. -/
theorem IsRMatrixBraiding.inv_apply [BraidedCategory (FreeLusztigRep G k q)]
    (h : IsRMatrixBraiding D) (X Y : FreeLusztigRep G k q) {x y : Λ} {v : X.obj.V} {w : Y.obj.V}
    (hv : v ∈ X.obj.weight x) (hw : w ∈ Y.obj.weight y)
    (hw0 : ∀ (i : I) (n : ℕ), n ≠ 0 → Y.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) w = 0) :
    (β_ Y X).inv.hom.1 (v ⊗ₜ[k] w) = (((D.bicharacter x y)⁻¹ : kˣ) : k) • w ⊗ₜ[k] v := by
  rw [D.bicharacter_comm x y]
  exact inv_apply_of_hom_apply (β_ Y X) (D.bicharacter y x) (h Y X y x w v hw hv hw0)

end FreeLusztigRep

namespace RibbonDatum

open LaurentPolynomial

variable {q : ℤ[T;T⁻¹]ˣ} (D : RibbonDatum G ℤ[T;T⁻¹] q)

/-- Over the ring `ℤ[T, T⁻¹]` of Laurent polynomials, for data whose root of `q` is the
variable `T`, there is exactly one pair of a braiding `c` of `Rep_q^fd(G)` with the values of the
inverse bilinear map, `c (v ⊗ w) = (q^B (x, y))⁻¹ • w ⊗ v` for a vector `v` of degree `x` and a
highest weight vector `w` of degree `y`, and of a ribbon structure for it that multiplies a
highest weight vector of degree `x` by `(-1) ^ φ(x) * (q^B (x, x + 2ρ))⁻¹`: the reverse of the
braiding of `q^B` and the inverse of the ribbon structure of `φ`. -/
theorem existsUnique_braiding_twist_inv_bicharacter_laurent
    (hD : (D.qRoot : ℤ[T;T⁻¹]) = T 1) :
    ∃! R : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) ×
        (𝟭 (FreeLusztigRep G ℤ[T;T⁻¹] q) ≅ 𝟭 (FreeLusztigRep G ℤ[T;T⁻¹] q)),
      letI := R.1
      (∀ (X Y : FreeLusztigRep G ℤ[T;T⁻¹] q) (x y : Λ) (v : X.obj.V) (w : Y.obj.V),
          v ∈ X.obj.weight x → w ∈ Y.obj.weight y →
          (∀ (i : I) (n : ℕ), n ≠ 0 →
            Y.obj.ρ (RestrictedUq.E G.latticeDatum ℤ[T;T⁻¹] q i n) w = 0) →
          (β_ X Y).hom.hom.1 (v ⊗ₜ[ℤ[T;T⁻¹]] w) =
            (((D.bicharacter x y)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • w ⊗ₜ[ℤ[T;T⁻¹]] v) ∧
        TensorCat.IsRibbon R.2 ∧
        ∀ (X : FreeLusztigRep G ℤ[T;T⁻¹] q) (x : Λ) (v : X.obj.V), v ∈ X.obj.weight x →
          (∀ (i : I) (n : ℕ), n ≠ 0 →
            X.obj.ρ (RestrictedUq.E G.latticeDatum ℤ[T;T⁻¹] q i n) v = 0) →
          (R.2.hom.app X).hom.1 v =
            (((-1) ^ (D.parity x).val * (D.bicharacter x (x + G.twoRho))⁻¹ : ℤ[T;T⁻¹]ˣ) :
              ℤ[T;T⁻¹]) • v := by
  obtain ⟨⟨B, θ⟩, ⟨hB, hθ⟩, huniq⟩ := D.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent hD
  have hsign : ∀ n : ℕ, ((-1 : ℤ[T;T⁻¹]ˣ) ^ n)⁻¹ = (-1) ^ n := fun n => by
    rw [← inv_pow, inv_neg_one]
  refine ⟨(@reverseBraiding _ _ _ B, θ.symm), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro X Y x y v w hv hw hw0
    exact @FreeLusztigRep.IsRMatrixBraiding.inv_apply _ _ _ _ _ _ G _ _ q D B hB X Y x y v w hv hw
      hw0
  · exact @TensorCat.IsRibbon.symm_reverseBraiding _ _ _ B _ θ hθ.1
  · intro X x v hv hv0
    have h := FreeLusztigRep.inv_apply_of_hom_apply (θ.app X) _ (hθ.2 X x v hv hv0)
    rw [mul_inv, hsign] at h
    exact h
  · rintro ⟨B', θ'⟩ ⟨hB', hθ', hv'⟩
    have h1 := huniq (@reverseBraiding _ _ _ B', θ'.symm) ⟨?_, ?_, ?_⟩
    · rw [Prod.mk.injEq] at h1 ⊢
      obtain ⟨hBB, hθθ⟩ := h1
      subst hBB hθθ
      exact ⟨rfl, rfl⟩
    · intro X Y x y v w hv hw hv0
      have h := FreeLusztigRep.inv_apply_of_hom_apply (@BraidedCategory.braiding _ _ _ B' Y X)
        (D.bicharacter y x)⁻¹ (hB' Y X y x w v hw hv hv0)
      rw [inv_inv, D.bicharacter_comm y x] at h
      exact h
    · exact @TensorCat.IsRibbon.symm_reverseBraiding _ _ _ B' _ θ' hθ'
    · intro X x v hv hv0
      have h := FreeLusztigRep.inv_apply_of_hom_apply (θ'.app X) _ (hv' X x v hv hv0)
      rw [mul_inv, hsign, inv_inv] at h
      exact h

end RibbonDatum

end QuantumGroup
