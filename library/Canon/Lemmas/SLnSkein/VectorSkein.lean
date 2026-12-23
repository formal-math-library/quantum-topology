/-
The interior skein relations in the category of coloured strands.
-/
import Canon.Lemmas.SLnSkein.VectorRelations

/-!
# The interior skein relations in the category of coloured strands

The four interior relations between webs, at `p = v ^ 2` and `q = p ^ n`, hold for the morphisms
of the category of strands coloured by the vector representation: the crossing relation, the value
of a full twist, the value of a circle and the expansion of a sink next to a source.

## Main results

* `SLnSkein.VectorCat.braiding_skein`: `p X₊ - p⁻¹ X₋ = (q - q⁻¹) ‖`.
* `SLnSkein.VectorCat.twist_gen_eq`: the full twist.
* `SLnSkein.VectorCat.circle`: the circle.
* `SLnSkein.VectorCat.vertexInHom_comp_vertexOutHom`: the sink next to a source.
-/

open CategoryTheory MonoidalCategory
open HeckeAlgebraB.TensorRep (posL posR)
open QuantumGroup (inversions)

noncomputable section

universe u

namespace SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The sum of the weights of the turns is `(-1) ^ (n - 1) [n]`. -/
theorem sum_loopWeight (v : Rˣ) :
    ∑ i : Fin n, (loopWeight v i : R) = (-1) ^ (n - 1) *
      ∑ k ∈ Finset.range n, ((((v ^ 2) ^ n) ^ ((n : ℤ) - 1 - 2 * k) : Rˣ) : R) := by
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
    fun k => (-1 : R) ^ (n - 1) * ((((v ^ 2) ^ n) ^ ((n : ℤ) - 1 - 2 * k) : Rˣ) : R)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  have e : (n : ℤ) - 1 - 2 * (i.val : ℤ) = ((n - 1 : ℕ) : ℤ) - ((2 * i.val : ℕ) : ℤ) := by omega
  rw [loopWeight_coe, ← pow_mul v 2 n, e, zpow_sub, zpow_natCast, zpow_natCast, ← qParam,
    mul_assoc, Units.val_mul, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    ← pow_mul]

namespace VectorCat

variable (v : Rˣ)

/-- **The crossing relation.** -/
theorem braiding_skein (x : Bool) :
    ((v ^ 2 : Rˣ) : R) • (β_ (⟨.gen x⟩ : VectorCat R n v) ⟨.gen x⟩).hom -
      (((v ^ 2)⁻¹ : Rˣ) : R) • (β_ (⟨.gen x⟩ : VectorCat R n v) ⟨.gen x⟩).inv =
      ((((v ^ 2) ^ n : Rˣ) : R) - ((((v ^ 2) ^ n)⁻¹ : Rˣ) : R)) •
        𝟙 ((⟨.gen x⟩ : VectorCat R n v) ⊗ ⟨.gen x⟩) := by
  rw [sub_eq_iff_eq_add]
  refine GenBraiding.RibObj.hom_ext (GenBraiding.NatObj.hom_ext (RMat.hom_ext fun p q => ?_))
  show ((v ^ 2 : Rˣ) : R) * crossWeight v x x p.1 p.2 q.1 q.2 =
    ((((v ^ 2) ^ n : Rˣ) : R) - ((((v ^ 2) ^ n)⁻¹ : Rˣ) : R)) *
      (𝟙 (strandObj R n ⊗ strandObj R n) : _ ⟶ _) p q +
        (((v ^ 2)⁻¹ : Rˣ) : R) * crossInvWeight v x x p.1 p.2 q.1 q.2
  simp only [crossWeight, crossInvWeight, if_true, ← sub_eq_iff_eq_add, ← inv_pow,
    ← pow_mul v 2 n]
  rw [rPos_skein, RMat.id_apply]
  simp only [qParam, inv_pow]
  exact congrArg _ (if_congr ⟨fun h => Prod.ext h.1.symm h.2.symm, fun h => h ▸ ⟨rfl, rfl⟩⟩ rfl rfl)

/-- **The full twist** of a strand. -/
theorem twist_gen_eq (hn : 0 < n) (x : Bool) :
    (twist R n v).hom.app ⟨.gen x⟩ =
      ((-1) ^ (n - 1) * (((v ^ 2) ^ (n ^ 2 - 1) : Rˣ) : R)) •
        𝟙 (⟨.gen x⟩ : VectorCat R n v) := by
  have h : (curlConst n v : R) = (-1) ^ (n - 1) * (((v ^ 2) ^ (n ^ 2 - 1) : Rˣ) : R) := by
    have hle : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
    have e : 2 * ((n : ℤ) ^ 2 - 1) = ((2 * (n ^ 2 - 1) : ℕ) : ℤ) := by push_cast [hle]; ring
    rw [curlConst, e, zpow_natCast, pow_mul, Units.val_mul]
    simp
  rw [twist_gen, h]

/-- **The circle**: a turn, turned round by the crossing and the twist, and a turn. -/
theorem circle (x : Bool) :
    (cup v x ≫ (β_ (⟨.gen x⟩ : VectorCat R n v) ⟨.gen !x⟩).hom ≫
        (twist R n v).hom.app ⟨.gen !x⟩ ▷ (⟨.gen x⟩ : VectorCat R n v) ≫ cap v x).1.1 =
      ((-1) ^ (n - 1) *
          ∑ k ∈ Finset.range n, ((((v ^ 2) ^ n) ^ ((n : ℤ) - 1 - 2 * k) : Rˣ) : R)) •
        𝟙 (𝟙_ (RMat R)) := by
  have h : (cup v x ≫ (β_ (⟨.gen x⟩ : VectorCat R n v) ⟨.gen !x⟩).hom ≫
      (twist R n v).hom.app ⟨.gen !x⟩ ▷ (⟨.gen x⟩ : VectorCat R n v) ≫ cap v x).1.1 =
      (cupMat v : 𝟙_ (RMat R) ⟶ strandObj R n ⊗ strandObj R n) ≫ capMat v := by
    rw [← cup_braiding (R := R) (n := n) v x]
    simp only [GenBraiding.RibObj.comp_val, GenBraiding.NatObj.comp_val, Category.assoc]
    rfl
  rw [h, ← sum_loopWeight]
  refine RMat.hom_ext fun p q => ?_
  rw [RMat.comp_apply, RMat.sum_tensorObj, RMat.smul_apply, RMat.id_apply, if_pos (by rfl),
    mul_one]
  simp only [cupMat, capMat, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Fin.rev_rev]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← wallConst_div_rev, Units.val_mul]

/-- The crossing of two neighbours among `k` strands of one direction. -/
def neighbourBraiding (x : Bool) :
    ∀ (k : ℕ) (_ : Fin (k - 1)), (⟨genPow x k⟩ : VectorCat R n v) ⟶ ⟨genPow x k⟩
  | 0, i => i.elim0
  | 1, i => i.elim0
  | k + 2, i => Fin.cases
      ((α_ (⟨.gen x⟩ : VectorCat R n v) ⟨.gen x⟩ ⟨genPow x k⟩).inv ≫
        (β_ (⟨.gen x⟩ : VectorCat R n v) ⟨.gen x⟩).hom ▷ (⟨genPow x k⟩ : VectorCat R n v) ≫
          (α_ (⟨.gen x⟩ : VectorCat R n v) ⟨.gen x⟩ ⟨genPow x k⟩).hom)
      (fun j => (⟨.gen x⟩ : VectorCat R n v) ◁ neighbourBraiding x (k + 1) j) i

/-- The value of a crossing of neighbours. -/
theorem neighbourBraiding_val (x : Bool) : ∀ (k : ℕ) (i : Fin (k - 1)),
    (neighbourBraiding (R := R) (n := n) v x k i).1.1 = powMat v x k (posOp v (posL i) (posR i))
  | 0, i => i.elim0
  | 1, i => i.elim0
  | k + 2, i => by
    induction i using Fin.cases with
    | zero =>
      rw [show (posL (0 : Fin (k + 1)) : Fin (k + 2)) = 0 from rfl,
        show (posR (0 : Fin (k + 1)) : Fin (k + 2)) = 1 from rfl, powMat_posOp_zero]
      rfl
    | succ j =>
      rw [show (posL (j.succ : Fin (k + 1)) : Fin (k + 2)) = (posL (n := k + 1) j).succ from rfl,
        show (posR (j.succ : Fin (k + 1)) : Fin (k + 2)) = (posR (n := k + 1) j).succ from rfl,
        powMat_posOp_succ, ← neighbourBraiding_val x (k + 1) j]
      rfl

/-- The positive braid of a word in the crossings of neighbours. -/
def braidWordHom (x : Bool) (k : ℕ) :
    List (Fin (k - 1)) → ((⟨genPow x k⟩ : VectorCat R n v) ⟶ ⟨genPow x k⟩)
  | [] => 𝟙 _
  | i :: L => neighbourBraiding v x k i ≫ braidWordHom x k L

/-- The value of the positive braid of a word. -/
theorem braidWordHom_val (x : Bool) (k : ℕ) : ∀ L : List (Fin (k - 1)),
    (braidWordHom (R := R) (n := n) v x k L).1.1 =
      (↑(v⁻¹ ^ 2) * (↑(qParam n v)⁻¹ : R)) ^ L.length •
        powMat v x k (adjWord (qParam n v : R) L)
  | [] => by
    rw [List.length_nil, pow_zero, one_smul, adjWord_nil, powMat_one]
    rfl
  | i :: L => by
    have h : powMat v x k (posOp v (posL i) (posR i)) =
        (↑(v⁻¹ ^ 2) * (↑(qParam n v)⁻¹ : R)) • powMat v x k
          (HeckeAlgebraB.TensorRep.op ((qParam n v : R) ^ 2) (qParam n v : R)
            (fun _ : Fin n => (qParam n v : R) ^ 2) (posL i) (posR i)) := rfl
    rw [braidWordHom, GenBraiding.RibObj.comp_val, GenBraiding.NatObj.comp_val,
      neighbourBraiding_val, braidWordHom_val x k L, h, Linear.comp_smul, Linear.smul_comp,
      smul_smul, ← pow_succ, adjWord_cons, List.length_cons, powMat_mul]

/-- **A sink next to a source** is `(-q) ^ (n choose 2)` times the sum over the permutations `σ`
of `(-p ^ (1 - n)) ^ ℓ(σ)` times the positive braid of `σ`. -/
theorem vertexInHom_comp_vertexOutHom (x : Bool) {L : Equiv.Perm (Fin n) → List (Fin (n - 1))}
    (hperm : ∀ σ, adjPerm (L σ) = σ)
    (hlen : ∀ σ : Equiv.Perm (Fin n), (L σ).length = inversions σ) :
    vertexInHom (R := R) (n := n) v x ≫ vertexOutHom v x =
      ∑ σ : Equiv.Perm (Fin n),
        ((-(((v ^ 2) ^ n : Rˣ) : R)) ^ n.choose 2 *
          (-(((v ^ 2) ^ (1 - (n : ℤ)) : Rˣ) : R)) ^ inversions σ) •
            braidWordHom v x n (L σ) := by
  have hsum : ∀ (s : Finset (Equiv.Perm (Fin n))) (c : Equiv.Perm (Fin n) → R),
      (∑ σ ∈ s, c σ • braidWordHom (R := R) (n := n) v x n (L σ)).1.1 =
        powMat v x n (∑ σ ∈ s, (c σ * (↑(v⁻¹ ^ 2) * (↑(qParam n v)⁻¹ : R)) ^ (L σ).length) •
          adjWord (qParam n v : R) (L σ)) := by
    classical
    intro s c
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      show (c a • braidWordHom (R := R) (n := n) v x n (L a)).1.1 +
        (∑ σ ∈ s, c σ • braidWordHom (R := R) (n := n) v x n (L σ)).1.1 = _
      rw [ih]
      show c a • (braidWordHom (R := R) (n := n) v x n (L a)).1.1 + _ = _
      rw [braidWordHom_val, smul_smul]
      rfl
  have he : (v ^ 2) ^ (1 - (n : ℤ)) = v ^ 2 * (qParam n v)⁻¹ := by
    rw [zpow_sub, zpow_one, zpow_natCast, ← pow_mul, qParam]
  refine GenBraiding.RibObj.hom_ext (GenBraiding.NatObj.hom_ext ?_)
  rw [hsum]
  show vertexInMat v x ≫ vertexOutMat v x = _
  rw [vertexInMat_comp_vertexOutMat v x hperm hlen, he, Nat.choose_two_right, ← pow_mul v 2 n,
    ← qParam, Finset.smul_sum, Units.val_mul]
  simp only [smul_smul, mul_assoc]

end VectorCat

end SLnSkein
