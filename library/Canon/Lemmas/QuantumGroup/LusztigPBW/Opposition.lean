/-
The PBW monomials of `f` for a longest word and the monomials `E^(n)` of the operators
`T''_{i,1}`: the two conventions give the same sets.
-/
import Canon.Lemmas.QuantumGroup.SimpleRootVector.Lusztig
import Canon.Lemmas.QuantumGroup.LusztigPBW.BraidInverse
import Canon.Lemmas.RootSystem.Opposition
import Canon.QuantumGroup.PBW

/-!
# Lusztig's PBW monomials and the monomials `E^(n)` of a longest word

Two constructions of root vectors of a longest word `w = (i_1, …, i_t)` are in use: Lusztig
applies his operators `T'_{i,-1}` and multiplies in the order of the word, while Habiro–Lê and
Garoufalidis–Lê apply the inverse operators `T_α = T''_{i,1}`, and Habiro–Lê multiply in the
reverse order.  Let `σ` be the opposition involution, `w α_i = -α_(σ i)`.  The word
`x = (σ i_(r+1), …, σ i_t, i_1, …, i_(r-1))` is reduced, stays reduced when `i_r` is appended,
and sends `α_(i_r)` to `α_(σ i_r)`, so the braid automorphism of `x` sends `E_(i_r)` to
`E_(σ i_r)` (`Uq.braidWord_E_eq_E_ratFunc`).  Hence

`T''_(i_1) ⋯ T''_(i_(r-1)) (E_(i_r)) = T'_(σ i_t) ⋯ T'_(σ i_(r+1)) (E_(σ i_r))`:

the root vectors of the second kind for `w` are those of the first kind for the word
`(σ i_t, …, σ i_1)`, at the opposite positions, and the two sets of ordered monomials coincide.

## Main results

* `QuantumGroup.Uq.rootVectorInv_eq_braidWord_symm`: the root vectors of `T'_{i,-1}` through the
  inverses of the braid automorphisms.
* `QuantumGroup.Uq.rootVectorInv_reverse_map_eq_rootVectorE`: the identity of root vectors.
* `QuantumGroup.Uq.prod_dividedPower_rootVectorInv_reverse_map`: the identity of monomials.
* `QuantumGroup.LusztigAlgebraB.image_toUq_pbwMonomials_reverse_map`: the PBW monomials of `f`
  for the word `(σ i_t, …, σ i_1)` are, under `θ_i ↦ E_i`, the monomials `E^(n)` of `w`.
-/

namespace QuantumGroup

namespace Uq

open Finsupp LusztigAlgebraB

open LusztigFree (vParameter)

section inverse

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ}

/-- In finite type and for `q` not a root of unity, the evaluation at the generators of `U_q`
of the substitutions `T'_{i,-1}` of the letters of a word, the first letter outermost, is the
inverse of the braid automorphism of the word read backwards. -/
theorem lift_foldr_braidSubstInv (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (l : List I) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
        (Sum.elim (F k q (RootDatum.rootLattice C))
          (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
            (fun j => K k q (RootDatum.rootLattice C) (single j (-1))))))
        (l.foldr (fun i y => braidSubstInv k q hq C i y) x) =
      (braidWord k q hC hq l.reverse).symm
        (FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
          (Sum.elim (F k q (RootDatum.rootLattice C))
            (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
              (fun j => K k q (RootDatum.rootLattice C) (single j (-1)))))) x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, lift_braidSubstInv_eq_braid_symm hC hq, ih, List.reverse_cons]
    refine ((AlgEquiv.symm_apply_eq _).mpr ?_).symm
    rw [braidWord_append, braidWord_cons, braidWord_nil, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply]

/-- **The root vectors of `T'_{i,-1}` through the braid automorphisms.**  In finite type and for
`q` not a root of unity, the root vector of `rootVectorInv` at a position of a word is the image
of the generator `E` of the letter at that position under the inverse of the braid automorphism
of the letters before it, read backwards. -/
theorem rootVectorInv_eq_braidWord_symm (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (u : List I) (s : Fin u.length) :
    rootVectorInv q hq C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
        (fun j => K k q (RootDatum.rootLattice C) (single j 1))
        (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) u s =
      (braidWord k q hC hq (u.take s).reverse).symm
        (E k q (RootDatum.rootLattice C) (u.get s)) := by
  rw [rootVectorInv, lift_foldr_braidSubstInv hC hq, FreeAlgebra.lift_ι_apply, Sum.elim_inl]

end inverse

section opposition

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- **The two kinds of root vectors of a longest word.**  Let `w` be a longest word of a Cartan
datum of finite type and `σ` its opposition involution: `w` sends `α_i` to `-α_(σ i)`.  In the
quantum group over `ℚ(q)` at `v = q⁻¹`, the root vector of the operators `T'_{i,-1}` at a
position `s` of the word `w` read backwards with `σ` applied to its letters is the root vector of
the operators `T''_{i,1}` at the opposite position `r` of `w`. -/
theorem rootVectorInv_reverse_map_eq_rootVectorE (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) {σ : I → I}
    (hσ : ∀ i, C.wordProd w (single i 1) = -single (σ i) 1) (r : Fin w.length)
    (s : Fin (w.map σ).reverse.length) (hs : (s : ℕ) + r + 1 = w.length) :
    rootVectorInv vParameter inv_mk0_X_pow_ne_one C
        (E (RatFunc ℚ) vParameter (RootDatum.rootLattice C))
        (F (RatFunc ℚ) vParameter (RootDatum.rootLattice C))
        (fun j => K (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (single j 1))
        (fun j => K (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (single j (-1)))
        (w.map σ).reverse s =
      rootVectorE vParameter C (E (RatFunc ℚ) vParameter (RootDatum.rootLattice C))
        (F (RatFunc ℚ) vParameter (RootDatum.rootLattice C))
        (fun j => K (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (single j 1))
        (fun j => K (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (single j (-1))) w r := by
  obtain ⟨hred, hx⟩ := CartanDatum.IsLongestWord.isReducedWord_map_drop_append_take hσ hw r
  have key := braidWord_E_eq_E_ratFunc hC hred hx
  have h1 : ((w.map σ).reverse.take s).reverse = (w.drop (r + 1)).map σ := by
    rw [List.take_reverse, List.reverse_reverse, List.length_map, List.map_drop]
    congr 1
    omega
  have h2 : (w.map σ).reverse.get s = σ (w.get r) := by
    have h : (w.map σ).length - 1 - (s : ℕ) = r := by
      rw [List.length_map]
      omega
    rw [List.get_eq_getElem, List.getElem_reverse, List.getElem_map, List.get_eq_getElem]
    simp only [h]
  rw [rootVectorInv_eq_braidWord_symm hC, rootVectorE_eq_braidWord hC inv_mk0_X_pow_ne_one,
    AlgEquiv.symm_apply_eq, ← braidWord_append, h1, h2]
  exact key.symm

/-- The product of a list of values of a function on `Fin m` is the product, in decreasing order,
of the values of a function on `Fin n` that takes the same values at opposite positions. -/
theorem _root_.List.prod_ofFn_eq_prod_reverse_ofFn {M : Type*} [Monoid M] {m n : ℕ}
    (f : Fin m → M) (g : Fin n → M)
    (hfg : ∀ (s : Fin m) (r : Fin n), (s : ℕ) + r + 1 = n → f s = g r) (h : m = n) :
    (List.ofFn f).prod = (List.ofFn g).reverse.prod := by
  congr 1
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  have hi : i < m := by simpa using h1
  have hi' : n - 1 - i < n := by omega
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
  exact hfg ⟨i, hi⟩ ⟨n - 1 - i, hi'⟩ (by show i + (n - 1 - i) + 1 = n; omega)

/-- **The two kinds of ordered monomials of a longest word.**  With `w` and `σ` as above, the
product in increasing order of the divided powers of the root vectors of `T'_{i,-1}` of the word
`w` read backwards with `σ` applied to its letters is the monomial `E^(n)` of `w`, the product in
decreasing order of the divided powers of the root vectors of `T''_{i,1}`, when the exponents at
opposite positions agree. -/
theorem prod_dividedPower_rootVectorInv_reverse_map (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) {σ : I → I}
    (hσ : ∀ i, C.wordProd w (single i 1) = -single (σ i) 1)
    (c : Fin (w.map σ).reverse.length → ℕ) (n : Fin w.length → ℕ)
    (hcn : ∀ (s : Fin (w.map σ).reverse.length) (r : Fin w.length),
      (s : ℕ) + r + 1 = w.length → c s = n r) :
    (List.ofFn fun s : Fin (w.map σ).reverse.length =>
        dividedPowerB (vParameter ^ C.d ((w.map σ).reverse.get s))
          (rootVectorInv vParameter inv_mk0_X_pow_ne_one C
            (E (RatFunc ℚ) vParameter (RootDatum.rootLattice C))
            (F (RatFunc ℚ) vParameter (RootDatum.rootLattice C))
            (fun j => K (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (single j 1))
            (fun j => K (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (single j (-1)))
            (w.map σ).reverse s) (c s)).prod =
      posDividedMonomial (RatFunc ℚ) vParameter C w n := by
  unfold posDividedMonomial posRootVector
  refine List.prod_ofFn_eq_prod_reverse_ofFn _ _ (fun s r hs => ?_) (by simp)
  have hget : (w.map σ).reverse.get s = σ (w.get r) := by
    have h : (w.map σ).length - 1 - (s : ℕ) = r := by
      rw [List.length_map]
      omega
    rw [List.get_eq_getElem, List.getElem_reverse, List.getElem_map, List.get_eq_getElem]
    simp only [h]
  have hd : C.d (σ (w.get r)) = C.d (w.get r) :=
    (C.d_eq_of_wordProd_single_eq_single
      (CartanDatum.IsLongestWord.isReducedWord_map_drop_append_take hσ hw r).2).symm
  rw [rootVectorInv_reverse_map_eq_rootVectorE hC hw hσ r s hs, hget, hd, hcn s r hs]

end opposition

end Uq

namespace LusztigAlgebraB

open Finsupp

open LusztigFree (vParameter)

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- **The PBW monomials of `f` and the monomials `E^(n)`, for a longest word.**  Let `w` be a
longest word of a Cartan datum of finite type and `σ` its opposition involution: `w` sends `α_i`
to `-α_(σ i)`.  The identification `θ_i ↦ E_i` of `f` with the positive part of the quantum
group over `ℚ(q)` at `v = q⁻¹` carries the PBW monomials of the word `w` read backwards with
`σ` applied to its letters onto the set of the monomials `E^(n)` of `w`. -/
theorem image_toUq_pbwMonomials_reverse_map (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) {σ : I → I}
    (hσ : ∀ i, C.wordProd w (single i 1) = -single (σ i) 1) :
    toUq hC '' pbwMonomials C (w.map σ).reverse =
      Set.range (Uq.posDividedMonomial (RatFunc ℚ) vParameter C w) := by
  have hlen : (w.map σ).reverse.length = w.length := by simp
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, hc⟩ := (mem_pbwMonomials_iff hC _ x).mp hx
    refine ⟨fun r => c ⟨w.length - 1 - r, by have := r.isLt; omega⟩, ?_⟩
    rw [hc]
    simp only [LatticeDatum.rootLattice_root, ← Finsupp.single_neg]
    refine (Uq.prod_dividedPower_rootVectorInv_reverse_map hC hw hσ c _ fun s r hs => ?_).symm
    congr 1
    ext
    show (s : ℕ) = w.length - 1 - r
    omega
  · rintro ⟨n, rfl⟩
    have hmem : Uq.posDividedMonomial (RatFunc ℚ) vParameter C w n ∈
        LinearMap.range (toUq hC).toLinearMap := by
      rw [range_toUq, Uq.posSub_eq_posPart]
      unfold Uq.posDividedMonomial Uq.posRootVector
      refine Subalgebra.list_prod_mem _ fun z hz => ?_
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hz)
      rw [dividedPowerB]
      refine Subalgebra.smul_mem _ (pow_mem ?_ _) _
      rw [Uq.rootVectorE_eq_braidWord hC inv_mk0_X_pow_ne_one]
      exact (Uq.braidWord_take_E_mem_posPart hC inv_mk0_X_pow_ne_one hw.1 r).1
    obtain ⟨x, hx⟩ := hmem
    rw [AlgHom.toLinearMap_apply] at hx
    refine ⟨x, (mem_pbwMonomials_iff hC _ x).mpr
      ⟨fun s => n ⟨w.length - 1 - s, by have := s.isLt; omega⟩, ?_⟩, hx⟩
    rw [hx]
    simp only [LatticeDatum.rootLattice_root, ← Finsupp.single_neg]
    refine (Uq.prod_dividedPower_rootVectorInv_reverse_map hC hw hσ _ n fun s r hs => ?_).symm
    congr 1
    ext
    show w.length - 1 - (s : ℕ) = r
    omega

end LusztigAlgebraB

end QuantumGroup
