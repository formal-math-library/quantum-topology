import Canon.AlgebraicTopology.Spectrum.SModule.Algebra
import Mathlib.Analysis.InnerProductSpace.PiL2
import Canon.Lemmas.StableHomotopy.BasedSets

/-!
# The smash structure of based sets

A model of the structure of `𝕃`-spectra with their smash product: over the universe `ℝ⁰` a
spectrum is a based space, and for the idempotent monad that makes every level indiscrete the
`𝕃`-spectra are the based sets. Their smash product `M ∧ N = (M ∖ *) × (N ∖ *) ⊔ {*}`, with the
sphere `S⁰`, the function objects and the powers, is a closed symmetric smash structure, in which
every object is an S-module; the integers, based at `0`, are an S-algebra under multiplication.
The same model is in `Canon.Models.BasedSetSmash`; this copy lies among the lemma files, for the
files that may import lemma files only.
-/

open CategoryTheory CategoryTheory.Limits CoordinateFree Opposite

open Classical

noncomputable section

namespace BasedSetModel

/-- The closed symmetric smash structure of based sets. -/
def pointedSmash : LSmashStructure indMonad where
  smash := smash
  assoc := assocIso
  assoc_naturality_left f N P := assoc_nat_left f N P
  assoc_naturality_middle M _ _ g P := assoc_nat_middle M g P
  assoc_naturality_right M N _ _ k := assoc_nat_right M N k
  pentagon := pentagon'
  braid := braidIso
  braid_naturality_left f N := braid_nat_left f N
  braid_naturality_right M _ _ g := braid_nat_right M g
  hexagon := hexagon'
  sphere := sphere
  unitMap := unitMap
  unitMap_assoc := unitMap_assoc'
  smash_sphere_nontrivial := ⟨V0, ⟨some (⟨some (), Option.some_ne_none _⟩,
    ⟨some (), Option.some_ne_none _⟩), none, Option.some_ne_none _⟩⟩
  function := function
  adj := adj
  conjugateEquiv_flip_map := conjugate_flip_map
  power := power
  powerAct := powerAct
  powerAct_one j := NatTrans.ext (funext fun _ => hom_ext' fun x => by cases x <;> rfl)
  powerAct_mul j _ _ := NatTrans.ext (funext fun _ => hom_ext' fun x => by cases x <;> rfl)
  powerZero := powerZero
  powerOne := powerOne
  powerSucc := powerSucc
  powerSucc_naturality j _ _ f := powerSucc_naturality' j f
  powerAct_castSucc := powerAct_castSucc'
  powerAct_swap_zero := powerAct_swap_zero'
  powerAct_swap_succ := powerAct_swap_succ'

/-- Every based set is an S-module. -/
theorem isSModule (M : Alg) : pointedSmash.IsSModule M := isIso_unitMapApp M

/-- The based set `(ℤ, 0)`. -/
abbrev intAlg : Alg := mkAlg ℤ 0

/-- A nonzero integer is a non-base point of `(ℤ, 0)`. -/
theorem ofCar_int (n : ℤ) (h : n ≠ 0) : ofCar (M := intAlg) n = some ⟨n, h⟩ := dif_neg h

/-- The unit `S⁰ → ℤ`, `1 ↦ 1`. -/
def intUnit : sphere ⟶ intAlg := toMk sphere (fun x => x.elim 0 fun _ => 1) rfl

/-- The product `ℤ ∧ ℤ → ℤ`, `(a, b) ↦ ab`. -/
def intMul : smObj intAlg intAlg ⟶ intAlg :=
  toMk _ (fun x => x.elim 0 fun p => p.1.1 * p.2.1) rfl

/-- The product of two non-base points of `(ℤ, 0)`. -/
@[simp] theorem fn_intMul_some (a b : Pt intAlg) : fn intMul (some (a, b)) = a.1 * b.1 := rfl
/-- The unit sends the non-base point of `S⁰` to `1`. -/
@[simp] theorem fn_intUnit_some (u : Unit) : fn intUnit (some u) = 1 := rfl

/-- The ring `ℤ` (based at `0`) as an S-algebra over based sets. -/
def intSAlgebra : pointedSmash.SAlgebra where
  carrier := ⟨intAlg, isSModule intAlg⟩
  unit := intUnit
  mul := intMul
  mul_assoc := hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
    · rfl
    · exact absurd rfl h
    · change fn intMul (pair (ofCar (M := intAlg) (a.1 * b.1)) (ofCar (M := intAlg) c.1)) =
        fn intMul (pair (ofCar (M := intAlg) a.1) (ofCar (M := intAlg) (b.1 * c.1)))
      rw [ofCar_int _ (mul_ne_zero a.2 b.2), ofCar_int _ (mul_ne_zero b.2 c.2), ofCar_val,
        ofCar_val, pair_some, pair_some, fn_intMul_some, fn_intMul_some, _root_.mul_assoc]
  unit_mul := hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨⟩, h⟩, m⟩
    · rfl
    · exact absurd rfl h
    · change fn intMul (pair (ofCar (M := intAlg) 1) (ofCar (M := intAlg) m.1)) = m.1
      rw [ofCar_int 1 one_ne_zero, ofCar_val, pair_some, fn_intMul_some, one_mul]
  mul_unit := hom_ext' fun x => by
    rcases x with _ | ⟨m, ⟨_ | ⟨⟩, h⟩⟩
    · rfl
    · exact absurd rfl h
    · change fn intMul (pair (ofCar (M := intAlg) m.1) (ofCar (M := intAlg) 1)) = m.1
      rw [ofCar_int 1 one_ne_zero, ofCar_val, pair_some, fn_intMul_some, mul_one]

/-- The non-base point `1` of `(ℤ, 0)`. -/
def intOne : Pt intAlg := ⟨(1 : ℤ), one_ne_zero⟩

/-- The non-base point `2` of `(ℤ, 0)`. -/
def intTwo : Pt intAlg := ⟨(2 : ℤ), two_ne_zero⟩

end BasedSetModel
