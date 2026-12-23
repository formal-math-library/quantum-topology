/-
The kernels of a Hecke tower, and its endomorphism algebras.
-/
import Canon.Lemmas.Hecke.Rank
import Canon.Lemmas.Hecke.TensorShapes
import Canon.Lemmas.Published5.HeckeTower
import Canon.Lemmas.Young.DiagonalCount

/-!
# The endomorphism algebras of a Hecke tower

Let `H` be a Hecke tower with at most `n` rows on an object `X`.

* `Published5.KazhdanWenzl.HeckeTower.hom_eq_zero_iff_rep`: if `q` has a square root, the kernel of
  the action on `X^{⊗m}` is the kernel of the action of `H_m(q)` on the `m`-th tensor power of a
  space of dimension `n` by the R-matrix of Jimbo.
* `Published5.KazhdanWenzl.HeckeTower.endEquiv`: the algebra of endomorphisms of `X^{⊗m}` is the
  product of the matrix algebras of the Young diagrams with `m` cells and at most `n` rows.
* `Published5.KazhdanWenzl.HeckeTower.finrank_end`: its dimension is the sum of the squares of the
  numbers of standard tableaux of these diagrams.
* `Published5.KazhdanWenzl.HeckeTower.hom_injective_iff`, `rows_unique`: the Hecke algebra acts
  faithfully on `X^{⊗m}` exactly for `m ≤ n`, and so `X` determines the number `n`.
-/

namespace Published5.KazhdanWenzl.HeckeTower

open CategoryTheory MonoidalCategory BraidRep HeckeAlgebraB.Seminormal

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {q : k} {hq : IsGeneric q}
  {n : ℕ} {X : C} (H : HeckeTower hq n X)

/-- The kernel of the action of the Hecke algebra on a tensor power of `X` is the kernel of its
action on the tensor power of a space of dimension `n`, by the R-matrix of Jimbo. -/
theorem hom_eq_zero_iff_rep (s : k) (hs : s * s = q) (m : ℕ) (x : HeckeAlgebraB k (q - 1) q m) :
    H.hom m x = 0 ↔ HeckeAlgebraB.TensorRep.rep (I := Fin n) q s (fun _ => q) hs
      (fun _ => Or.inl rfl) m x = 0 := by
  obtain ⟨t, rfl⟩ := exists_unit_eq hq
  have ht := (isGeneric_iff_admissible t).1 hq
  rw [HeckeAlgebraB.ContentRep.rep_eq_zero_iff ht s hs x, H.hom_eq_zero_iff]
  constructor
  · intro h U V hU
    by_cases hUV : U.shape = V.shape
    · have h1 := h U.shape U.card_shape hU
      rw [seminormalRep_eq_conj] at h1
      have h2 := (map_eq_zero_iff _ (AlgEquiv.injective _)).1 h1
      exact (yrep_eq_zero_iff_seminormalRep ht hq ⟨U.shape, U.card_shape⟩ x).1 h2 U V rfl hUV.symm
    · exact HeckeAlgebraB.ContentRep.seminormalRep_apply_of_shape_ne ht x U V hUV
  · intro h μ hμ hn
    rw [seminormalRep_eq_conj, (yrep_eq_zero_iff_seminormalRep ht hq ⟨μ, hμ⟩ x).2
      fun U V hU _ => h U V (hU ▸ hn), map_zero]

/-- The algebra of endomorphisms of a tensor power is the product of the matrix algebras of the
Young diagrams with at most `n` rows and as many cells as there are factors. -/
noncomputable def endEquiv (m : ℕ) : End (tensorPow X m) ≃ₐ[k]
    ∀ μ : {μ : YoungDiagram // μ.card = m ∧ μ.colLen 0 ≤ n},
      Module.End k (StandardYoungTableau μ.1 →₀ k) :=
  let f := AlgHom.pi fun μ : {μ : YoungDiagram // μ.card = m ∧ μ.colLen 0 ≤ n} =>
    seminormalRep hq μ.2.1
  have hf : Function.Surjective f := fun g => by
    classical
    obtain ⟨x, hx, -⟩ := existsUnique_seminormalRep_eq hq fun μ hμ =>
      if h : μ.colLen 0 ≤ n then g ⟨μ, hμ, h⟩ else 0
    exact ⟨x, funext fun μ => (hx μ.1 μ.2.1).trans (dif_pos μ.2.2)⟩
  have hk : RingHom.ker (H.hom m) = RingHom.ker f := by
    ext x
    rw [RingHom.mem_ker, RingHom.mem_ker, H.hom_eq_zero_iff]
    exact ⟨fun h => funext fun μ => h μ.1 μ.2.1 μ.2.2, fun h μ hμ hn => congrFun h ⟨μ, hμ, hn⟩⟩
  (Ideal.quotientKerAlgEquivOfSurjective (H.surjective m)).symm.trans
    ((Ideal.quotientEquivAlgOfEq k hk).trans (Ideal.quotientKerAlgEquivOfSurjective hf))

/-- The Hecke algebra acts on the matrix algebras by its seminormal representations. -/
theorem endEquiv_hom (m : ℕ) (x : HeckeAlgebraB k (q - 1) q m)
    (μ : {μ : YoungDiagram // μ.card = m ∧ μ.colLen 0 ≤ n}) :
    H.endEquiv m (H.hom m x) μ = seminormalRep hq μ.2.1 x := by
  rw [endEquiv, AlgEquiv.trans_apply, Ideal.quotientKerAlgEquivOfSurjective_symm_apply]
  rfl

include H in
/-- The dimension of the algebra of endomorphisms of a tensor power is the sum of the squares of the
numbers of standard tableaux of the Young diagrams with at most `n` rows and as many cells as there
are factors. -/
theorem finrank_end (m : ℕ) [Fintype {μ : YoungDiagram // μ.card = m ∧ μ.colLen 0 ≤ n}] :
    Module.finrank k (tensorPow X m ⟶ tensorPow X m) =
      ∑ μ : {μ : YoungDiagram // μ.card = m ∧ μ.colLen 0 ≤ n},
        Nat.card (StandardYoungTableau μ.1) ^ 2 := by
  have hT : ∀ μ : YoungDiagram, Finite (StandardYoungTableau μ) := Tableau.finite
  have hF : ∀ μ : YoungDiagram, Fintype (StandardYoungTableau μ) := fun μ => Fintype.ofFinite _
  refine (H.endEquiv m).toLinearEquiv.finrank_eq.trans ?_
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Module.finrank_linearMap, Module.finrank_finsupp_self, Nat.card_eq_fintype_card, sq]

/-- The Hecke algebra acts faithfully on the tensor powers with at most `n` factors, and only on
these. -/
theorem hom_injective_iff (m : ℕ) : Function.Injective (H.hom m) ↔ m ≤ n := by
  constructor
  · intro h
    by_contra hm
    have h1 : m - 1 < (YoungDiagram.Std.column m).shape.colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.Std.mem_shape_column.2 ⟨rfl, by omega⟩)
    refine pathIdempotent_ne_zero hq (YoungDiagram.Std.column m) (h ?_)
    rw [map_zero, hom_pathIdempotent_eq_zero_iff]
    omega
  · intro hm
    refine (injective_iff_map_eq_zero _).2 fun x hx => eq_of_seminormalRep_eq hq fun μ hμ => ?_
    rw [map_zero]
    exact (H.hom_eq_zero_iff m x).1 hx μ hμ ((colLen_le_card μ).trans (hμ.trans_le hm))

include H in
/-- The algebra of endomorphisms of a tensor power has the dimension of the Hecke algebra exactly
when there are at most `n` factors. -/
theorem finrank_end_eq_factorial_iff (m : ℕ) :
    Module.finrank k (tensorPow X m ⟶ tensorPow X m) = m.factorial ↔ m ≤ n := by
  have := HeckeAlgebraB.finite k (q - 1) q m
  have : Module.Finite k (tensorPow X m ⟶ tensorPow X m) :=
    Module.Finite.of_surjective (H.hom m).toLinearMap (H.surjective m)
  rw [← HeckeAlgebraB.finrank_eq_factorial k (q - 1) q m, ← H.hom_injective_iff m]
  constructor
  · intro h
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (H.hom m).toLinearMap)
      h.symm).2 (H.surjective m)
  · intro h
    exact (LinearEquiv.ofBijective (H.hom m).toLinearMap ⟨h, H.surjective m⟩).finrank_eq.symm

include H in
/-- The number of rows is determined by the object `X`. -/
theorem rows_unique {q' : k} {hq' : IsGeneric q'} {n' : ℕ} (H' : HeckeTower hq' n' X) :
    n = n' :=
  eq_of_forall_le_iff fun m =>
    (H.finrank_end_eq_factorial_iff m).symm.trans (H'.finrank_end_eq_factorial_iff m)

end Published5.KazhdanWenzl.HeckeTower
