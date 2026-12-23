/-
The scalar of a closed braid coloured by one line of graded vector spaces.
-/
import Canon.Lemmas.Braid.ClosureDiagram.Parity
import Canon.Lemmas.Braid.TrivialJonesComponents
import Canon.Lemmas.BraidRep.Scalar
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.SimpleGroup
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.ReshetikhinTuraev.Invariant

/-!
# One colour in the category of an abelian 3-cocycle

For graded vector spaces with the braiding `c` of an abelian 3-cocycle and their canonical
twist, a closed braid all of whose components have the line of degree `g` as colour has the
scalar `c g g` to the power the writhe of the word, which is the sum of the entries of its
linking matrix.

## Main results

* `ReshetikhinTuraev.endScalar_colouredTrace_vecG_const`: this scalar, and
  `ReshetikhinTuraev.endScalar_colouredTrace_vecG_const_of_isTwist` for any twist.
* `ReshetikhinTuraev.odd_of_unique_component`: a knot with blackboard framing `0` has an odd
  number of strands.
-/

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits TensorCat groupCohomology braidClosureValue

universe u v

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The product of the scalars of the letters of a word is a power with exponent the sum of the
entries of its linking matrix. -/
theorem prod_map_letters_eq_zpow {n : ℕ} (c : kˣ) (w : List (Fin (n - 1) × Bool)) :
    (w.map fun l => if l.2 then (c : k) else (c : k)⁻¹).prod =
      ((c ^ (∑ a, ∑ b, linkingMatrix w a b) : kˣ) : k) := by
  rw [sum_sum_linkingMatrix]
  induction w with
  | nil => simp only [List.map_nil, List.prod_nil, List.countP_nil, Nat.cast_zero, sub_self,
      zpow_zero, Units.val_one]
  | cons l w ih =>
    rw [List.map_cons, List.prod_cons, ih, List.countP_cons, List.countP_cons]
    rcases l with ⟨i, _ | _⟩
    · rw [if_neg Bool.false_ne_true, ← Units.val_inv_eq_inv_val, ← Units.val_mul, ← zpow_neg_one,
        ← zpow_add]
      congr 2
      simp
      ring
    · rw [if_pos rfl, ← Units.val_mul, mul_comm, ← zpow_add_one]
      congr 2
      simp
      ring

/-- For a twist `θ`, with every component coloured by the line of degree `g = d i`, the closure
of a word on `n` strands has the scalar `dim g ^ n * (c g g) ^ e`, `e` the sum of the entries of
its linking matrix. -/
theorem endScalar_colouredTrace_vecG_const_of_isTwist
    {θ : 𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ≅ 𝟭 _} (hθ : IsTwist θ) {J : Type*}
    (d : J → G) [HasBiproduct fun j => VecG.single k (mulAbelianCocycles₃.toCocycle ζ) (d j)]
    (i : J) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    endScalar k (colouredTrace θ
        (fun j => VecG.single k (mulAbelianCocycles₃.toCocycle ζ) (d j)) w fun _ => i) =
      ribbonScalarDim k θ (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) (d i)) ^ n *
        ((ζ.1.2 (d i) (d i) ^ (∑ a, ∑ b, linkingMatrix w a b) : kˣ) : k) := by
  have hpow : ∀ {X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ)} (f : X ⟶ Y) (m : ℕ),
      tensorPowMap m (fun _ => f) = BraidRep.tensorPowMap f m := by
    intro X Y f m
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (fun g => f ⊗ₘ g) ih
  have hdim : ∀ m : ℕ, endScalar k (ribbonDim θ (BraidRep.tensorPow
      (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) (d i)) m)) =
      ribbonScalarDim k θ (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) (d i)) ^ m := by
    intro m
    induction m with
    | zero =>
      change endScalar k (ribbonDim θ (𝟙_ _)) = _
      rw [ribbonDim_unit _ hθ.app_unit, pow_zero]
      exact endScalar_id k (VecG.id_unit_ne_zero _)
    | succ m ih =>
      change endScalar k (ribbonDim θ (_ ⊗ _)) = _
      rw [ribbonDim_tensor hθ, endScalar_comp VecG.unit_end, ih, pow_succ']
      rfl
  rw [show colouredTrace θ
      (fun j => VecG.single k (mulAbelianCocycles₃.toCocycle ζ) (d j)) w (fun _ => i) =
      ribbonTrace θ
        (BraidRep.rep (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) (d i)) n
          (Braid.BraidGroup.mk n (FreeGroup.mk w))).hom by
      change ribbonTrace _ (tensorPowMap n (fun _ => biproduct.π _ i ≫ biproduct.ι _ i) ≫ _) = _
      rw [hpow, BraidRep.tensorPowMap_comp, Category.assoc, ribbonTrace_comm, Category.assoc,
        ← BraidRep.rep_hom_of_retract _ _ (biproduct.ι_π_self
          (fun j => VecG.single k (mulAbelianCocycles₃.toCocycle ζ) (d j)) i)],
    BraidRep.rep_mk_hom_of_braiding_eq_smul (Units.ne_zero _) (VecG.braiding_single_self ζ (d i)),
    ribbonTrace_smul, endScalar_smul VecG.unit_end, prod_map_letters_eq_zpow, mul_comm]
  exact congrArg (· * _) (hdim n)

/-- With every component coloured by the line of degree `g = d i`, the closure of a word has
the scalar `c g g` to the power the sum of the entries of its linking matrix. -/
theorem endScalar_colouredTrace_vecG_const {J : Type*} (d : J → G)
    [HasBiproduct fun j => VecG.single k (mulAbelianCocycles₃.toCocycle ζ) (d j)] (i : J) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    endScalar k (colouredTrace (VecG.twist ζ)
        (fun j => VecG.single k (mulAbelianCocycles₃.toCocycle ζ) (d j)) w fun _ => i) =
      ((ζ.1.2 (d i) (d i) ^ (∑ a, ∑ b, linkingMatrix w a b) : kˣ) : k) := by
  rw [endScalar_colouredTrace_vecG_const_of_isTwist ζ (VecG.isTwist_twist ζ),
    VecG.ribbonScalarDim_twist_single, one_pow, one_mul]

/-- A word whose closure is a knot with blackboard framing `0` has an odd number of strands. -/
theorem odd_of_unique_component {n : ℕ} {w : List (Fin (n - 1) × Bool)} [Unique (Component w)]
    (h : linkingMatrix w default default = 0) : Odd n := by
  have h1 := sum_sum_linkingMatrix w
  rw [Fintype.sum_unique, Fintype.sum_unique, h] at h1
  have h2 := List.length_eq_countP_add_countP (fun x : Fin (n - 1) × Bool => x.2 = true) (l := w)
  have h3 := Braid.even_numCycles_toPerm_add w
  rw [Braid.numCycles_toPerm_mk, ← Braid.natCard_quotient_sameCycle_strandPerm] at h3
  rw [show Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (Braid.strandPerm w))) = 1 from
    Nat.card_unique (α := Component w)] at h3
  have h4 : (w.countP fun x => decide ¬(decide (x.2 = true)) = true) =
      w.countP fun x => x.2 = false := List.countP_congr fun x _ => by simp
  rw [Nat.even_iff] at h3
  rw [Nat.odd_iff]
  omega

end ReshetikhinTuraev
