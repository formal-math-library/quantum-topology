/-
The symmetric product of a space is the orbit space of the symmetric group.
-/
import Canon.Lemmas.SymmetricProduct.Basic

/-!
# The symmetric product as an orbit space

The `n`-fold symmetric product of a space `X` is the quotient of the space of `n`-tuples by the
permutations of the entries, in whatever form this quotient is given.

## Main result

* `Topology.existsUnique_homeomorph_symmetricProduct`: exactly one homeomorphism from a quotient of
  `X ^ n` by the symmetric group to the symmetric product respects the two quotient maps.
-/

namespace Topology

/-- **The symmetric product is the orbit space of the symmetric group.**  Let `q` be a quotient map
from the space of `n`-tuples of points of `X` onto a space `Q` that identifies two tuples exactly
when they differ by a permutation of the entries.  There is exactly one homeomorphism from `Q` onto
`Sym^n(X)` that takes `q` to the quotient map of `Sym^n(X)`. -/
theorem existsUnique_homeomorph_symmetricProduct {X Q : Type*} [TopologicalSpace X]
    [TopologicalSpace Q] {n : ℕ} {q : C(Fin n → X, Q)} (hq : IsQuotientMap q)
    (h : ∀ x y, q x = q y ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i, y i = x (σ i)) :
    ∃! e : Q ≃ Sym X n, @IsHomeomorph Q (Sym X n) _ (symmetricProduct X n).1 e ∧
      ∀ x, e (q x) = (symmetricProduct X n).2 x := by
  let _ := (symmetricProduct X n).1
  have hπ : IsQuotientMap (symmetricProduct X n).2 := SymmetricProductSpace.isQuotientMap_mk
  have hk (x y) : q x = q y ↔ (symmetricProduct X n).2 x = (symmetricProduct X n).2 y := by
    rw [h]
    simp_rw [← Function.comp_apply (f := x), ← funext_iff]
    exact (SymmetricProductSpace.mk_eq_mk_iff x y).symm
  have hl := hq.lift_comp _ fun x y hxy => (hk x y).1 hxy
  have hm := hπ.lift_comp _ fun x y hxy => (hk x y).2 hxy
  let e : Q ≃ₜ Sym X n :=
    ⟨⟨hq.lift _ fun x y hxy => (hk x y).1 hxy, hπ.lift _ fun x y hxy => (hk x y).2 hxy, fun z => by
      obtain ⟨x, rfl⟩ := hq.surjective z
      exact (congrArg _ (DFunLike.congr_fun hl x)).trans (DFunLike.congr_fun hm x), fun z => by
      obtain ⟨x, rfl⟩ := hπ.surjective z
      exact (congrArg _ (DFunLike.congr_fun hm x)).trans (DFunLike.congr_fun hl x)⟩,
      map_continuous _, map_continuous _⟩
  refine ⟨e.toEquiv, ⟨e.isHomeomorph, DFunLike.congr_fun hl⟩, fun e' he => Equiv.ext fun z => ?_⟩
  obtain ⟨x, rfl⟩ := hq.surjective z
  exact (he.2 x).trans (DFunLike.congr_fun hl x).symm

end Topology
