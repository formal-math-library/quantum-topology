import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# Compositions of cochains with maps of complexes

Maps of complexes `K' ⟶ K` and `L ⟶ L'` send the cochains from `K` to `L`, the families of maps that
need not commute with the differentials, to the compositions.

## Main definitions

* `WebsterWilliamson.cochainMap`: the map between the modules of cochains.
-/

open CategoryTheory CochainComplex.HomComplex

namespace WebsterWilliamson

variable {A : Type*} [Category* A] [Preadditive A] (R : Type*) [Ring R] [Linear R A]
  {K K' K'' L L' L'' : CochainComplex A ℤ} {n m : ℤ}

/-- The composition of cochains with maps of complexes. -/
def cochainMap (a : K' ⟶ K) (b : L ⟶ L') (n : ℤ) : Cochain K L n →ₗ[R] Cochain K' L' n where
  toFun z := (Cochain.ofHom a).comp (z.comp (Cochain.ofHom b) (add_zero n)) (zero_add n)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem cochainMap_v (a : K' ⟶ K) (b : L ⟶ L') (z : Cochain K L n) (p q : ℤ) (h : p + n = q) :
    (cochainMap R a b n z).v p q h = a.f p ≫ z.v p q h ≫ b.f q := by
  simp [cochainMap]

theorem cochainMap_δ (a : K' ⟶ K) (b : L ⟶ L') (z : Cochain K L n) :
    cochainMap R a b m (δ n m z) = δ n m (cochainMap R a b n z) := by
  simp [cochainMap]

theorem cochainMap_id (z : Cochain K L n) : cochainMap R (𝟙 K) (𝟙 L) n z = z := by
  simp [cochainMap]

theorem cochainMap_id_right (a : K' ⟶ K) (z : Cochain K L n) :
    cochainMap R a (𝟙 L) n z = (Cochain.ofHom a).comp z (zero_add n) := by
  simp [cochainMap]

theorem cochainMap_comp (a' : K'' ⟶ K') (a : K' ⟶ K) (b : L ⟶ L') (b' : L' ⟶ L'')
    (z : Cochain K L n) :
    cochainMap R (a' ≫ a) (b ≫ b') n z = cochainMap R a' b' n (cochainMap R a b n z) := by
  ext p q h : 1
  simp [cochainMap_v]

end WebsterWilliamson
