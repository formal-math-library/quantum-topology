/-
The group of a Heegaard surface of an integral homology sphere and the first homology groups of the
handlebodies.
-/
import Canon.Lemmas.Casson.HomologyMatrix

/-!
# Surjectivity onto the first homology groups of the handlebodies

Let a group `F` map to two free groups of rank `g`.  If the matrix that expresses `2 g` elements of
`F` in the first homology groups of the two free groups is invertible over the integers, then `F`
maps onto the product of these homology groups.

## Main results

* `ComparisonTheorems.Walker.surjective_abelianization_of_isUnit_det`
-/

open Casson.IsCassonOrientation Function

namespace ComparisonTheorems.Walker

variable {g : ℕ}

/-- The class of an element of a free group in the abelianisation, in terms of exponent sums. -/
theorem abelianization_eq_prod_exponentSum {G : Type*} [Group G] (x : FreeGroupBasis (Fin g) G)
    (z : G) : Abelianization.of z = ∏ k, Abelianization.of (x k) ^ exponentSum x z k := by
  let φ : G →* Abelianization G :=
    { toFun := fun z => ∏ k, Abelianization.of (x k) ^ exponentSum x z k
      map_one' := by simp [Casson.exponentSum_one]
      map_mul' := fun a b => by
        simp only [Casson.exponentSum_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib] }
  exact DFunLike.congr_fun (x.ext_hom Abelianization.of φ fun l => by
    simp [φ, Casson.exponentSum_basis, Pi.single_apply]) z

/-- If the exponent sums of the values at elements `c s` add up, with multiplicities `n s`, to those
of `y`, then the product of the powers `c s ^ n s` has a value with the class of `y`. -/
theorem abelianization_map_prod {F G : Type*} {m : ℕ} [Group F] [Group G]
    (x : FreeGroupBasis (Fin g) G) (j : F →* G) (c : Fin m → F) (n : Fin m → ℤ) {y : G}
    (h : ∀ k, ∑ s, exponentSum x (j (c s)) k * n s = exponentSum x y k) :
    Abelianization.of (j (List.ofFn fun s => c s ^ n s).prod) = Abelianization.of y := by
  have hk : ∀ k, Abelianization.of (x k) ^ exponentSum x y k =
      ∏ s, Abelianization.of (x k) ^ (exponentSum x (j (c s)) k * n s) := fun k => by
    rw [← h k]
    exact (map_prod (zpowersHom _ (Abelianization.of (x k))) (fun s => Multiplicative.ofAdd
      (exponentSum x (j (c s)) k * n s)) Finset.univ)
  rw [abelianization_eq_prod_exponentSum x y, Finset.prod_congr rfl fun k _ => hk k,
    Finset.prod_comm, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn, List.prod_ofFn]
  refine Finset.prod_congr rfl fun s _ => ?_
  simp only [comp_apply, map_zpow, abelianization_eq_prod_exponentSum x (j (c s)),
    ← Finset.prod_zpow, ← zpow_mul]

/-- If the homology matrix of two homomorphisms to free groups is invertible over the integers, they
map onto the product of the abelianisations of the free groups. -/
theorem surjective_abelianization_of_isUnit_det {F G₁ G₂ : Type*} [Group F] [Group G₁] [Group G₂]
    (c : Fin (2 * g) → F) (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    (j₁ : F →* G₁) (j₂ : F →* G₂) (h : IsUnit (homologyMatrix c x₁ x₂ j₁ j₂).det) :
    Surjective fun z => (Abelianization.of (j₁ z), Abelianization.of (j₂ z)) := by
  rintro ⟨a, b⟩
  obtain ⟨y₁, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y₂, rfl⟩ := QuotientGroup.mk_surjective b
  obtain ⟨n, hn⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h)
    fun q => if h : (q : ℕ) < g then exponentSum x₁ y₁ ⟨q, h⟩
      else exponentSum x₂ y₂ ⟨q - g, by omega⟩
  refine ⟨(List.ofFn fun s => c s ^ n s).prod, Prod.ext
    (abelianization_map_prod x₁ j₁ c n fun k => ?_) (abelianization_map_prod x₂ j₂ c n fun k => ?_)⟩
  · simpa [homologyMatrix, Matrix.mulVec, dotProduct] using congrFun hn ⟨k, by omega⟩
  · simpa [homologyMatrix, Matrix.mulVec, dotProduct] using congrFun hn ⟨g + k, by omega⟩

end ComparisonTheorems.Walker
