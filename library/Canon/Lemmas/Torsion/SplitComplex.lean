/-
A family of based chain complexes over a field with explicit homology bases and explicit
auxiliary choices for the torsion.
-/
import Canon.Lemmas.Torsion.Bridge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.StdBasis

/-!
# Split complexes

For sequences `r k : ℕ → ℕ` and scalars `lam i j` (`j < r (i + 1)`), the complex
`Torsion.Split.complex r k lam` has the chain spaces `C_i = F^{r (i + 1)} ⊕ F^{k i} ⊕ F^{r i}`,
with the standard basis, and its differential `C_{i+1} → C_i` sends the `j`-th standard vector of
the third summand of `C_{i+1}` to `lam i j` times the `j`-th standard vector of the first summand
of `C_i`, and the other standard vectors to zero. Every chain complex of finite-dimensional
vector spaces is isomorphic to one of these. For example `r = (0, 1, 0, …)`, `k = 0` and
`lam 0 0 = a` give the complex `F --a--> F` in degrees `1` and `0`.

The file gives the standard vectors `b i` of the third summands, the cycles `z i` given by the
standard vectors of the middle summands, the basis `homologyBasis` of the homology formed by the
classes of these cycles (for `r 0 = 0` and non-zero `lam`), and the determinants of the sequences
`∂(b_{i+1}) z_i b_i`. It rests on Mathlib alone.
-/

open CategoryTheory

namespace Torsion

namespace Split

universe u

variable {F : Type u} [Field F] (r k : ℕ → ℕ) (lam : ∀ i, Fin (r (i + 1)) → F)

/-- The differential `C_{i+1} → C_i` of the split complex. -/
noncomputable def diff (i : ℕ) :
    (Fin (r (i + 1 + 1) + k (i + 1) + r (i + 1)) → F) →ₗ[F] (Fin (r (i + 1) + k i + r i) → F) :=
  (Pi.basisFun F (Fin (r (i + 1 + 1) + k (i + 1) + r (i + 1)))).constr F
    (Fin.append (fun _ => 0)
      (fun j => lam i j • Pi.basisFun F (Fin (r (i + 1) + k i + r i))
        (Fin.castAdd (r i) (Fin.castAdd (k i) j))))

theorem diff_left (i : ℕ) (p : Fin (r (i + 1 + 1) + k (i + 1))) :
    diff r k lam i (Pi.basisFun F _ (Fin.castAdd (r (i + 1)) p)) = 0 := by
  unfold diff
  rw [Module.Basis.constr_basis, Fin.append_left]

theorem diff_right (i : ℕ) (j : Fin (r (i + 1))) :
    diff r k lam i (Pi.basisFun F _ (Fin.natAdd (r (i + 1 + 1) + k (i + 1)) j)) =
      lam i j • Pi.basisFun F (Fin (r (i + 1) + k i + r i))
        (Fin.castAdd (r i) (Fin.castAdd (k i) j)) := by
  unfold diff
  rw [Module.Basis.constr_basis, Fin.append_right]

theorem diff_comp_diff (i : ℕ) : diff r k lam i ∘ₗ diff r k lam (i + 1) = 0 := by
  refine (Pi.basisFun F _).ext fun p => ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  induction p using Fin.addCases with
  | left p => rw [diff_left, map_zero]
  | right j => rw [diff_right, map_smul, diff_left, smul_zero]

/-- The split complex of the sequences `r`, `k` and the scalars `lam`. -/
noncomputable def complex : ChainComplex (ModuleCat.{u} F) ℕ :=
  ChainComplex.of (fun i => ModuleCat.of F (Fin (r (i + 1) + k i + r i) → F))
    (fun i => ModuleCat.ofHom (diff r k lam i))
    (fun i => by rw [← ModuleCat.ofHom_comp, diff_comp_diff]; rfl)

/-- The standard basis of the chain space `C_i` of the split complex. -/
noncomputable def chainBasis (i : ℕ) :
    Module.Basis (Fin (r (i + 1) + k i + r i)) F ((complex r k lam).X i) :=
  Pi.basisFun F (Fin (r (i + 1) + k i + r i))

theorem d_apply (i : ℕ) (x : (complex r k lam).X (i + 1)) :
    ((complex r k lam).d (i + 1) i).hom x = diff r k lam i x := by
  have h : (complex r k lam).d (i + 1) i = ModuleCat.ofHom (diff r k lam i) :=
    ChainComplex.of_d (fun i => ModuleCat.of F (Fin (r (i + 1) + k i + r i) → F))
      (fun i => ModuleCat.ofHom (diff r k lam i)) i
  rw [h]
  rfl

/-- The standard vectors of the third summand of `C_i`. -/
noncomputable def b (i : ℕ) (j : Fin (r i)) : (complex r k lam).X i :=
  chainBasis r k lam i (Fin.natAdd (r (i + 1) + k i) j)

/-- The standard vectors of the middle summand of `C_i`. -/
noncomputable def mid (i : ℕ) (j : Fin (k i)) : (complex r k lam).X i :=
  chainBasis r k lam i (Fin.castAdd (r i) (Fin.natAdd (r (i + 1)) j))

theorem d_b (i : ℕ) (j : Fin (r (i + 1))) :
    ((complex r k lam).d (i + 1) i).hom (b r k lam (i + 1) j) =
      lam i j • chainBasis r k lam i (Fin.castAdd (r i) (Fin.castAdd (k i) j)) := by
  rw [d_apply]
  exact diff_right r k lam i j

theorem d_mid (i l : ℕ) (j : Fin (k i)) : ((complex r k lam).d i l).hom (mid r k lam i j) = 0 := by
  by_cases h : i = l + 1
  · subst h
    rw [d_apply]
    exact diff_left r k lam l _
  · have hz : (complex r k lam).d i l = 0 := (complex r k lam).shape i l fun h' => h h'.symm
    rw [hz]
    rfl

/-- The standard vectors of the middle summand of `C_i`, as cycles. -/
noncomputable def z (i : ℕ) (j : Fin (k i)) : (complex r k lam).cycles i :=
  Nat.casesOn (motive := fun i => ∀ x : (complex r k lam).X i,
      (∀ l, ((complex r k lam).d i l).hom x = 0) → (complex r k lam).cycles i) i
    (fun x _ => (exists_cycle_zero (complex r k lam) x).choose)
    (fun i x hx => (exists_cycle_of_d_eq_zero (complex r k lam) i x (hx i)).choose)
    (mid r k lam i j) (fun l => d_mid r k lam i l j)

theorem iCycles_z (i : ℕ) (j : Fin (k i)) :
    ((complex r k lam).iCycles i).hom (z r k lam i j) = mid r k lam i j := by
  cases i with
  | zero => exact (exists_cycle_zero (complex r k lam) _).choose_spec
  | succ i =>
    exact (exists_cycle_of_d_eq_zero (complex r k lam) i (mid r k lam (i + 1) j)
      (d_mid r k lam (i + 1) i j)).choose_spec

/-- The scalars by which the sequence `∂(b_{i+1}) z_i b_i` differs from the standard basis. -/
def scale (i : ℕ) : Fin (r (i + 1) + k i + r i) → F :=
  Fin.append (Fin.append (lam i) (fun _ => 1)) (fun _ => 1)

/-- The sequence `∂(b_{i+1}) z_i b_i` is the standard basis of `C_i`, with the vectors of the
first summand rescaled by `lam i`. -/
theorem adapted_eq (i : ℕ) :
    Fin.append (Fin.append (fun j => ((complex r k lam).d (i + 1) i).hom (b r k lam (i + 1) j))
      (fun j => ((complex r k lam).iCycles i).hom (z r k lam i j))) (b r k lam i) =
      fun p => scale r k lam i p • chainBasis r k lam i p := by
  funext p
  unfold scale
  induction p using Fin.addCases with
  | left p =>
    induction p using Fin.addCases with
    | left j => simp only [Fin.append_left, d_b]
    | right j => simp only [Fin.append_left, Fin.append_right, iCycles_z, one_smul]; rfl
  | right j => simp only [Fin.append_right, one_smul]; rfl

theorem isUnit_scale (hlam : ∀ i j, lam i j ≠ 0) (i : ℕ) (p : Fin (r (i + 1) + k i + r i)) :
    IsUnit (scale r k lam i p) := by
  unfold scale
  induction p using Fin.addCases with
  | left p =>
    induction p using Fin.addCases with
    | left j => simpa using hlam i j
    | right j => simp
  | right j => simp

/-- For non-zero scalars `lam`, the sequence `∂(b_{i+1}) z_i b_i` is linearly independent. -/
theorem adapted_linearIndependent (hlam : ∀ i j, lam i j ≠ 0) (i : ℕ) :
    LinearIndependent F (Fin.append (Fin.append
      (fun j => ((complex r k lam).d (i + 1) i).hom (b r k lam (i + 1) j))
      (fun j => ((complex r k lam).iCycles i).hom (z r k lam i j))) (b r k lam i)) := by
  rw [adapted_eq]
  have h := ((chainBasis r k lam i).isUnitSMul (isUnit_scale r k lam hlam i)).linearIndependent
  have hfun : ⇑((chainBasis r k lam i).isUnitSMul (isUnit_scale r k lam hlam i)) =
      fun p => scale r k lam i p • chainBasis r k lam i p :=
    funext fun p => Module.Basis.isUnitSMul_apply _ p
  rwa [hfun] at h

/-- For non-zero scalars `lam`, the sequence `∂(b_{i+1}) z_i b_i` spans `C_i`. -/
theorem adapted_span (hlam : ∀ i j, lam i j ≠ 0) (i : ℕ) :
    ⊤ ≤ Submodule.span F (Set.range (Fin.append (Fin.append
      (fun j => ((complex r k lam).d (i + 1) i).hom (b r k lam (i + 1) j))
      (fun j => ((complex r k lam).iCycles i).hom (z r k lam i j))) (b r k lam i))) := by
  rw [adapted_eq]
  have h := ((chainBasis r k lam i).isUnitSMul (isUnit_scale r k lam hlam i)).span_eq
  have hfun : ⇑((chainBasis r k lam i).isUnitSMul (isUnit_scale r k lam hlam i)) =
      fun p => scale r k lam i p • chainBasis r k lam i p :=
    funext fun p => Module.Basis.isUnitSMul_apply _ p
  rw [hfun] at h
  rw [h]

/-- For non-zero scalars `lam`, the vectors `∂(b_{i+1})` are linearly independent. -/
theorem linearIndependent_d_b (hlam : ∀ i j, lam i j ≠ 0) (i : ℕ) :
    LinearIndependent F (fun j => ((complex r k lam).d (i + 1) i).hom (b r k lam (i + 1) j)) :=
  linearIndependent_boundary_of_adapted (adapted_linearIndependent r k lam hlam) i

/-- For non-zero scalars `lam`, the vectors `∂(b_{i+1})` span the image of the differential. -/
theorem range_d_le_span_d_b (hlam : ∀ i j, lam i j ≠ 0) (i : ℕ) :
    LinearMap.range ((complex r k lam).d (i + 1) i).hom ≤ Submodule.span F
      (Set.range (fun j => ((complex r k lam).d (i + 1) i).hom (b r k lam (i + 1) j))) :=
  range_d_le_span_of_adapted (adapted_span r k lam hlam) i

/-- The basis of the homology of the split complex formed by the classes of the standard
vectors of the middle summands, for `r 0 = 0` and non-zero scalars `lam`. -/
noncomputable def homologyBasis (hr : r 0 = 0) (hlam : ∀ i j, lam i j ≠ 0) (i : ℕ) :
    Module.Basis (Fin (k i)) F ((complex r k lam).homology i) :=
  Module.Basis.mk
    (linearIndependent_homologyπ_of_adapted (adapted_linearIndependent r k lam hlam)
      (adapted_span r k lam hlam) i)
    (span_homologyπ_of_adapted hr (adapted_linearIndependent r k lam hlam)
      (adapted_span r k lam hlam) i)

theorem homologyπ_z (hr : r 0 = 0) (hlam : ∀ i j, lam i j ≠ 0) (i : ℕ) (j : Fin (k i)) :
    ((complex r k lam).homologyπ i).hom (z r k lam i j) = homologyBasis r k lam hr hlam i j := by
  unfold homologyBasis
  rw [Module.Basis.mk_apply]

/-- A split complex without middle summands is acyclic, for `r 0 = 0` and non-zero scalars. -/
theorem acyclic (r : ℕ → ℕ) (lam : ∀ i, Fin (r (i + 1)) → F) (hr : r 0 = 0)
    (hlam : ∀ i j, lam i j ≠ 0) : (complex r (fun _ => 0) lam).Acyclic :=
  acyclic_of_basis _ (homologyBasis r (fun _ => 0) lam hr hlam)

/-- The determinant of the sequence `∂(b_{i+1}) z_i b_i` in the standard basis of `C_i` is the
product of the scalars `lam i j`. -/
theorem det_adapted (hlam : ∀ i j, lam i j ≠ 0) (i : ℕ) :
    (chainBasis r k lam i).det (Fin.append (Fin.append
      (fun j => ((complex r k lam).d (i + 1) i).hom (b r k lam (i + 1) j))
      (fun j => ((complex r k lam).iCycles i).hom (z r k lam i j))) (b r k lam i)) =
      ∏ j, lam i j := by
  rw [adapted_eq]
  have h := (chainBasis r k lam i).det_isUnitSMul (isUnit_scale r k lam hlam i)
  have hfun : ⇑((chainBasis r k lam i).isUnitSMul (isUnit_scale r k lam hlam i)) =
      fun p => scale r k lam i p • chainBasis r k lam i p :=
    funext fun p => Module.Basis.isUnitSMul_apply _ p
  rw [hfun] at h
  rw [h]
  unfold scale
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp

/-- The determinant of the sequence `∂(b_{i+1}) z_i b_i`, in the form in which it enters the
torsion. -/
theorem det_adapted_cast (hlam : ∀ i j, lam i j ≠ 0) (i : ℕ) :
    (if h : r (i + 1) + k i + r i = r (i + 1) + k i + r i then
      (chainBasis r k lam i).det (Fin.append (Fin.append
        (fun j => ((complex r k lam).d (i + 1) i).hom (b r k lam (i + 1) j))
        (fun j => ((complex r k lam).iCycles i).hom (z r k lam i j))) (b r k lam i) ∘ Fin.cast h)
      else 0) = ∏ j, lam i j := by
  rw [dif_pos rfl]
  exact det_adapted r k lam hlam i

/-- The chain space of a split complex is zero in a degree where the three summands are. -/
theorem subsingleton_X (i : ℕ) (h : r (i + 1) + k i + r i = 0) :
    Subsingleton ((complex r k lam).X i) := by
  have hempty : IsEmpty (Fin (r (i + 1) + k i + r i)) := by rw [h]; infer_instance
  exact (chainBasis r k lam i).repr.injective.subsingleton

/-- The sequence `r = (0, 1, 0, 0, …)`: with `k = 0` and `lam 0 0 = a` the split complex is
`F --a--> F`, in degrees `1` and `0`. -/
def twoTermRank : ℕ → ℕ := fun i => if i = 1 then 1 else 0

theorem twoTermRank_zero : twoTermRank 0 = 0 := rfl

theorem twoTermRank_eq_zero (i : ℕ) (hi : 2 ≤ i) : twoTermRank i = 0 := by
  unfold twoTermRank
  rw [if_neg (by omega)]

theorem prod_twoTerm (a : F) : ∏ _j : Fin (twoTermRank (0 + 1)), a = a := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_one a

/-- The chain spaces of the split complex `F --a--> F` are lines in the degrees `0` and `1`. -/
theorem twoTerm_card (i : ℕ) :
    twoTermRank (i + 1) + 0 + twoTermRank i = if i < 2 then 1 else 0 := by
  rcases i with _ | _ | i <;> simp [twoTermRank]

/-- In the split complex `F --a--> F`, the differential sends the basis vector of degree `1` to
`a` times the basis vector of degree `0`. -/
theorem twoTerm_d (a : F) (j : Fin (twoTermRank (1 + 1) + 0 + twoTermRank 1))
    (j' : Fin (twoTermRank (0 + 1) + 0 + twoTermRank 0)) :
    ((complex twoTermRank (fun _ => 0) (fun _ _ => a)).d 1 0).hom
        (chainBasis twoTermRank (fun _ => 0) (fun _ _ => a) 1 j) =
      a • chainBasis twoTermRank (fun _ => 0) (fun _ _ => a) 0 j' := by
  have h1 : Subsingleton (Fin (twoTermRank (1 + 1) + 0 + twoTermRank 1)) :=
    (inferInstance : Subsingleton (Fin 1))
  have h0 : Subsingleton (Fin (twoTermRank (0 + 1) + 0 + twoTermRank 0)) :=
    (inferInstance : Subsingleton (Fin 1))
  have h := d_b twoTermRank (fun _ => 0) (fun _ _ => a) 0 ⟨0, by decide⟩
  rw [Subsingleton.elim j' (Fin.castAdd _ (Fin.castAdd _ ⟨0, by decide⟩)), ← h]
  congr 1
  exact congrArg _ (Subsingleton.elim _ _)

/-- The sequence `r = (0, 1, 1, 0, 0, …)` of the example `ℚ --3--> ℚ³ --2--> ℚ`. -/
def exRank : ℕ → ℕ := fun i => if i = 1 ∨ i = 2 then 1 else 0

/-- The sequence `k = (0, 1, 0, 0, …)` of the example `ℚ --3--> ℚ³ --2--> ℚ`. -/
def exBetti : ℕ → ℕ := fun i => if i = 1 then 1 else 0

/-- The scalars of the example `ℚ --3--> ℚ³ --2--> ℚ`: the differential `ℚ³ → ℚ` sends the third
standard vector to `2`, and the differential `ℚ → ℚ³` sends `1` to `3` times the first standard
vector; the second standard vector of `ℚ³` spans the homology. -/
def exScalar : ∀ i, Fin (exRank (i + 1)) → ℚ := fun i _ => if i = 0 then 2 else 3

theorem exRank_zero : exRank 0 = 0 := rfl

theorem exScalar_ne_zero (i : ℕ) (j : Fin (exRank (i + 1))) : exScalar i j ≠ 0 := by
  unfold exScalar
  split_ifs <;> norm_num

theorem exRank_eq_zero (i : ℕ) (hi : 3 ≤ i) : exRank i = 0 ∧ exBetti i = 0 := by
  unfold exRank exBetti
  rw [if_neg (by omega), if_neg (by omega)]
  exact ⟨rfl, rfl⟩

/-- The example `ℚ --3--> ℚ³ --2--> ℚ` vanishes above degree `2`. -/
theorem subsingleton_X_ex (i : ℕ) (hi : 2 < i) :
    Subsingleton ((complex exRank exBetti exScalar).X i) :=
  subsingleton_X exRank exBetti exScalar i (by
    rw [(exRank_eq_zero (i + 1) (by omega)).1, (exRank_eq_zero i (by omega)).1,
      (exRank_eq_zero i (by omega)).2])

theorem prod_exScalar_zero : ∏ j, exScalar 0 j = 2 := by
  unfold exScalar
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

theorem prod_exScalar_one : ∏ j, exScalar 1 j = 3 := by
  unfold exScalar
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

theorem prod_exScalar_two : ∏ j, exScalar 2 j = 1 := by
  have : IsEmpty (Fin (exRank (2 + 1))) := by
    change IsEmpty (Fin 0)
    infer_instance
  exact Finset.prod_of_isEmpty _

/-- The chain spaces of the example `ℚ --3--> ℚ³ --2--> ℚ` have the dimensions `1, 3, 1`. -/
theorem ex_card (i : ℕ) : exRank (i + 1) + exBetti i + exRank i =
    if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 1 else 0 := by
  rcases i with _ | _ | _ | i <;> simp [exRank, exBetti]

/-- The homology of the example `ℚ --3--> ℚ³ --2--> ℚ` has the dimensions `0, 1, 0`. -/
theorem exBetti_eq (i : ℕ) : exBetti i = if i = 1 then 1 else 0 := rfl

/-- The example `ℚ --3--> ℚ³ --2--> ℚ` in terms of its standard vectors: `∂` sends the vector
`u` of `C_2` to three times the first vector `w₀` of `C_1` and the third vector `w₂` of `C_1` to
twice the vector `v` of `C_0`, and the second vector `w₁` of `C_1` is a cycle whose class is the
basis of the homology. -/
theorem ex_spec :
    ∃ (v : Fin (exRank (0 + 1) + exBetti 0 + exRank 0))
      (w₀ w₁ w₂ : Fin (exRank (1 + 1) + exBetti 1 + exRank 1))
      (u : Fin (exRank (2 + 1) + exBetti 2 + exRank 2))
      (y : (complex exRank exBetti exScalar).cycles 1),
      (w₀ < w₁ ∧ w₁ < w₂) ∧
      ((complex exRank exBetti exScalar).d 2 1).hom (chainBasis exRank exBetti exScalar 2 u) =
        (3 : ℚ) • chainBasis exRank exBetti exScalar 1 w₀ ∧
      ((complex exRank exBetti exScalar).d 1 0).hom (chainBasis exRank exBetti exScalar 1 w₂) =
        (2 : ℚ) • chainBasis exRank exBetti exScalar 0 v ∧
      ((complex exRank exBetti exScalar).iCycles 1).hom y =
        chainBasis exRank exBetti exScalar 1 w₁ ∧
      ∀ j, homologyBasis exRank exBetti exScalar exRank_zero exScalar_ne_zero 1 j =
        ((complex exRank exBetti exScalar).homologyπ 1).hom y := by
  refine ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩,
    z exRank exBetti exScalar 1 ⟨0, by decide⟩, ⟨by decide, by decide⟩, ?_, ?_, ?_, ?_⟩
  · exact d_b exRank exBetti exScalar 1 ⟨0, by decide⟩
  · exact d_b exRank exBetti exScalar 0 ⟨0, by decide⟩
  · exact iCycles_z exRank exBetti exScalar 1 ⟨0, by decide⟩
  · intro j
    have hj : j = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.1 (show (j : ℕ) < 1 from j.isLt))
    rw [hj]
    exact (homologyπ_z exRank exBetti exScalar exRank_zero exScalar_ne_zero 1 _).symm

end Split

end Torsion
