/-
The eigenvalues of the general element of a group are constant along the conjugation.
-/
import Canon.Lemmas.StatementNotions.GenusOne.FlagBundle
import Canon.Lemmas.StatementNotions.GenusOne.FlagPointDense
import Canon.Lemmas.StatementNotions.GenusOne.InvariantField

/-!
# Constants of the field of flags

Lemmas only.  The general element of a reductive group with a flag is conjugate to an element of a
Borel subgroup, whose diagonal consists of eigenvalues.  The tangent vectors of the group move the
matrices of the general element by commutators, so they kill the eigenvalues.

## Main results

* `StatementNotions.GenusOne.etaleExtension_torusGerm_eq_zero`: they kill the germs of the torus.
-/

open HopfAlgebra Matrix
open Multiplicative (ofAdd)

universe u

namespace StatementNotions.GenusOne

/-- **The eigenvalues of the general element are constant** along the conjugation. -/
theorem etaleExtension_torusGerm_eq_zero {k H L ι X Y : Type u} [Field k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [AddCommGroup X] [AddCommGroup Y]
    {D : CellDatum k H ι X Y} {b : D.P.Base} (hb : ∀ i ∈ D.lpos, b.IsPos i) {r : Y}
    (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) [Field L] [Algebra k L] [Algebra H L]
    [IsScalarTower k H L] [Algebra.FormallyEtale H L] [Algebra (torusGerm k X) L]
    [IsScalarTower k (torusGerm k X) L] (s : Multiplicative X →* kˣ) {l : ℕ} (hl : l ≠ 0)
    {a : ι → L} (ha : ∀ f, (D.flagPt ((algebraMap (torusGerm k X) L : _ →* L).comp
      (torusGerm.point s l)) a).toAlgHom f = algebraMap H L f) (v : PointDerivation k H)
    (z : torusGerm k X) : v.conjugationField.etaleExtension L (algebraMap _ L z) = 0 := by
  let ξ := v.conjugationField.etaleExtension L
  let t : Multiplicative X →* L :=
    (algebraMap (torusGerm k X) L : _ →* L).comp (torusGerm.point s l)
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨n, -, V, hV⟩ := exists_weightRep D.torus
  let F : IntermediateField k L :=
    { carrier := {u | ξ u = 0}
      mul_mem' := fun {x y} (hx : ξ x = 0) (hy : ξ y = 0) => by simp [hx, hy]
      add_mem' := fun {x y} (hx : ξ x = 0) (hy : ξ y = 0) => by simp [hx, hy]
      algebraMap_mem' := ξ.map_algebraMap
      inv_mem' := fun x (hx : ξ x = 0) => by simp [Derivation.leibniz_inv, hx] }
  -- the eigenvalues
  have hM (i j : Fin n) : ξ (V.mat (D.flagPt t a) i j) =
      ∑ l, (PointDerivation.toForm k H v (V.c i l) • V.mat (D.flagPt t a) l j -
        PointDerivation.toForm k H v (V.c l j) • V.mat (D.flagPt t a) i l) := by
    have h (i j) : V.mat (D.flagPt t a) i j = algebraMap H L (V.c i j) := ha _
    simp only [h, ξ, Derivation.etaleExtension_algebraMap,
      PointDerivation.conjugationField_comatrix V.isComatrix, map_sum, map_sub, Algebra.smul_def,
      map_mul, ← IsScalarTower.algebraMap_apply]
  have ht (i : Fin n) : t (ofAdd (V.χ i)) ∈ F := by
    have hU := isFlagged_borelPt hb hr V t a
    have h1 : (V.mat (D.flagPt t a)).charpoly.eval (t (ofAdd (V.χ i))) = 0 := by
      rw [CellDatum.flagPt, V.mat_mul, charpoly_mul_comm, V.mat_mul, ← mul_assoc, V.mat_inv_mul,
        one_mul, ← hU.2 i, eval_charpoly_apply_self hU.1]
    rw [eval_charpoly] at h1
    obtain ⟨x, hx0, hx⟩ := exists_mulVec_eq_zero_iff.2 h1
    refine apply_eigenvalue_eq_zero ξ (A := of fun i j => PointDerivation.toForm k H v (V.c i j)) hM
      hx0 ?_
    rw [sub_mulVec, sub_eq_zero] at hx
    simpa using hx.symm
  have h1 (x : Multiplicative X) : t x ∈ F := by
    refine apply_mem_of_tor D (fun f => ?_) x
    refine Algebra.adjoin_le (S := F.toSubalgebra.comap (D.tor t).toAlgHom) ?_
      (hV ▸ Algebra.mem_top)
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change V.mat (D.tor t) i j ∈ F
    rw [V.mat_tor, diagonal_apply]
    split_ifs
    · exact ht i
    · exact zero_mem F
  -- the characters are roots of the coordinates of the general point of the torus
  refine apply_torusGerm_eq_zero (s := Set.univ) (by simp) (fun x _ => ?_) z
  have hc : torusGerm.point s l (ofAdd x) =
      (s (ofAdd x) : k) • torusGerm.char k X (ofAdd x) ^ l := by
    rw [torusGerm.point_apply, torusGerm.char_apply, ← map_pow, AddMonoidAlgebra.single_pow]
    refine .trans ?_ (map_smul (IsScalarTower.toAlgHom k (AddMonoidAlgebra k X) _) _ _)
    simp
  have h2 : ξ (algebraMap _ L ((s (ofAdd x) : k) • torusGerm.char k X (ofAdd x) ^ l)) = 0 :=
    hc ▸ h1 (ofAdd x)
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, ξ.map_smul,
    map_pow, ξ.leibniz_pow] at h2
  have hc0 : algebraMap _ L (torusGerm.char k X (ofAdd x)) ≠ 0 :=
    (((Group.isUnit (ofAdd x)).map _).map _).ne_zero
  simpa [hl, hc0] using h2

end StatementNotions.GenusOne
