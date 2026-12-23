import Canon.Lemmas.SmallIndexSubfactors.Vines.FamilyEquation
import Canon.Lemmas.SmallIndexSubfactors.Vines.Leaf

/-!
# Finished states as translates of a family

A state recorded from an even depth `m` that starts with `r` chain edges and ends in an empty
depth describes a finished graph behind a chain of depths `0, …, m + r`, one translate of it for
each `m`. A certificate gives, in integer polynomials in `d`, the vector that eliminates the
vertices above the chain, the cancelled factor and the family. If `d ^ 2` is cyclotomic, only the
translates that the check of the family leaves open remain.

## Main definitions

* `SmallIndexSubfactors.Vines.FamilyCert`: a certificate.
* `SmallIndexSubfactors.Vines.isFamilyLeaf`: the leaf test.

## Main results

* `SmallIndexSubfactors.Vines.allowed_of_isFamilyLeaf`: its soundness.
-/

open Polynomial Subfactor.Gap SmallIndexSubfactors.Enumeration GapArithmetic

namespace SmallIndexSubfactors.Vines

/-- A certificate that a finished state is a translate of a family. -/
structure FamilyCert where
  /-- The family. -/
  family : Translates.Family
  /-- The vector `y` with `y (d - M) = σ a`, as coefficient lists in `d`. -/
  y : List (List ℤ)
  /-- The polynomial `σ`. -/
  σ : List ℤ
  /-- The factor that is cancelled, in `q`. -/
  factor : List ℤ

/-- The sum of a list of coefficient lists. -/
def sumCoeffs (L : List (List ℤ)) : List ℤ :=
  L.foldr addCoeffs []

/-- The check `y (d - M) = σ a` on coefficient lists in `d`. -/
def eliminationCheck (a : List ℕ) (M : List (List ℕ)) (y : List (List ℤ)) (σ : List ℤ) : Bool :=
  (List.finRange M.length).all fun j =>
    sameCoeffs (0 :: y.getD j [])
      (addCoeffs (σ.map ((a.getD j 0 : ℤ) * ·))
        (sumCoeffs (List.ofFn fun i : Fin M.length =>
          (y.getD i []).map ((entry M i j : ℤ) * ·))))

/-- The coefficient list of `y · a`. -/
def tailSum (a : List ℕ) (M : List (List ℕ)) (y : List (List ℤ)) : List ℤ :=
  sumCoeffs (List.ofFn fun i : Fin M.length => (y.getD i []).map ((a.getD i 0 : ℤ) * ·))

/-- The test of one certificate on the stored levels above a chain of `r` edges. -/
def fitsFamily (r : ℕ) (ok : ℕ → Bool) (T : List (List (List ℕ))) (K : FamilyCert) : Bool :=
  let a := (tailLabels T).map fun b => pieceEntry T (0, 0) b
  let M := (tailLabels T).map fun u => (tailLabels T).map fun v => pieceEntry T u v
  r % 2 == K.family.m₀ % 2 && eliminationCheck a M K.y K.σ &&
    equationCheck K.σ (tailSum a M K.y) K.family.g K.factor &&
    (familyLengths K.family r).all ok

/-- The leaf test on the rows of one graph of a state with `r` chain edges at its start: the last
depth is empty and a certificate leaves only lengths of the chain that pass `ok`. -/
def isFamilyLeaf (r : ℕ) (ok : ℕ → Bool) (cs : List FamilyCert) (T : List (List (List ℕ))) :
    Bool :=
  Nat.ble r T.length && endsEmpty T &&
    cs.any (fitsFamily r ok (T.drop r))

/-- The value of a sum of coefficient lists. -/
theorem aeval_sumCoeffs {R : Type*} [CommRing R] (x : R) : ∀ L : List (List ℤ),
    aeval x (coeffPoly (sumCoeffs L)) = (L.map fun l => aeval x (coeffPoly l)).sum
  | [] => by simp [sumCoeffs, coeffPoly]
  | l :: L => by
    have := aeval_sumCoeffs x L
    simp only [sumCoeffs] at this ⊢
    simp [coeffPoly_addCoeffs, this]

variable {V : Type*} {G : WGraph V} {d : ℝ}

/-- **Soundness of the leaf test.** If the rows of a graph of modulus `d > 2` with cyclotomic
`d ^ 2` from the even depth `m` on pass the test, the length `m + r` of its initial chain passes
`ok`. -/
theorem allowed_of_isFamilyLeaf (hG : G.IsGraded d) (hd : 2 < d)
    (hcyc : ((d ^ 2 : ℝ) : ℂ) ∈ maxCyclotomic ℂ) {m r : ℕ} (hm : Even m) {c : ℕ → V}
    (hc : G.IsChainOf (m + r + 1) c) {ok : ℕ → Bool} {cs : List FamilyCert}
    (hcs : ∀ K ∈ cs, K.family.check = true) {T : List (List (List ℕ))}
    (hleaf : isFamilyLeaf r ok cs T = true) (lv : ℕ → List V)
    (hlv : ∀ i, i ≤ T.length → IsLevelList G (m + i) (lv i))
    (hrows : ∀ i, i < T.length → T.getD i [] = (lv (i + 1)).map (levelRow G (lv i))) :
    ok (m + r) = true := by
  simp only [isFamilyLeaf, fitsFamily, Bool.and_eq_true, Nat.ble_eq, List.any_eq_true,
    beq_iff_eq] at hleaf
  obtain ⟨⟨hr, hempty⟩, K, hK, ⟨⟨hpar, helim⟩, heq⟩, hall⟩ := hleaf
  obtain ⟨hbase, hlv', hrows', hfin⟩ := tail_of_endsEmpty hG hc hr hempty lv hlv hrows
  obtain ⟨f, hrange, ha, hM⟩ :=
    exists_tail_embedding hG hc (fun i => lv (r + i)) hbase hlv' hrows' hfin
  have hrel := chain_relation hG hc f hrange _ _ ha hM
    (fun i => aeval d (coeffPoly (K.y.getD i []))) (aeval d (coeffPoly K.σ)) fun j => ?_
  · obtain ⟨k, rfl⟩ := hm
    refine List.all_eq_true.1 hall _ (mem_familyLengths (hcs K hK) heq hd (Nat.le_add_left r _)
      (by omega) ?_ hcyc)
    rw [tailSum, aeval_sumCoeffs, List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def, coeffPoly_map_mul, map_mul, map_natCast]
    rw [hrel, Finset.sum_congr rfl fun i _ => mul_comm _ _]
  · have h := aeval_eq_of_sameCoeffs
      (List.all_eq_true.1 helim j (List.mem_finRange j)) d
    simp only [coeffPoly, coeffPoly_addCoeffs, coeffPoly_map_mul, map_add, map_mul, aeval_X,
      map_zero, zero_add, aeval_sumCoeffs, List.map_ofFn, List.sum_ofFn, Function.comp_def,
      eq_intCast, Int.cast_natCast] at h
    rw [h, add_sub_assoc, mul_comm]
    simp [mul_comm]

end SmallIndexSubfactors.Vines
