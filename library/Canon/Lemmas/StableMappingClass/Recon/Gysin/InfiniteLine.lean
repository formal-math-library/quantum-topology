/-
The non-zero bounded sequences, a contractible space on which the non-zero scalars act freely.
-/
import Canon.Lemmas.StableMappingClass.Recon.Gysin.CharacterBundle
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Homotopy.Contractible

/-!
# The non-zero bounded sequences

The non-zero bounded complex sequences form a contractible space: the shift deforms it into the
sequences starting with zero, and these into the first basic sequence along segments.  For a
finite family of them the torus acts coordinate by coordinate, and the coordinates give each
character `t ↦ t i` a frame on every product with a space on which the torus acts.

## Main definitions

* `StableMappingClass.Recon.NonzeroSeq`.
* `StableMappingClass.Recon.coordinateFrame`: the frame of a coordinate.

## Main results

* `StableMappingClass.Recon.NonzeroSeq` is contractible.
-/

open Set Topology AlgebraicTopology
open scoped BoundedContinuousFunction

noncomputable section

namespace StableMappingClass.Recon

/-- The non-zero bounded complex sequences. -/
abbrev NonzeroSeq : Type := {v : ℕ →ᵇ ℂ // v ≠ 0}

/-- Non-zero scalars act on non-zero sequences. -/
@[instance_reducible]
def nonzeroSeqAction : MulAction ℂˣ NonzeroSeq where
  smul t v := ⟨(t : ℂ) • v.1, smul_ne_zero t.ne_zero v.2⟩
  one_smul v := Subtype.ext (one_smul ℂ v.1)
  mul_smul t t' v := Subtype.ext (mul_smul (t : ℂ) t' v.1)

attribute [local instance] nonzeroSeqAction

/-- The value of a multiple. -/
theorem smul_nonzeroSeq_apply (t : ℂˣ) (v : NonzeroSeq) (k : ℕ) :
    (t • v).1 k = (t : ℂ) * v.1 k := rfl

instance : ContinuousSMul ℂˣ NonzeroSeq :=
  ⟨((Units.continuous_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

namespace NonzeroSeq

/-- The sequence vanishing at zero only and one elsewhere. -/
def shiftMask : ℕ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun k => if k = 0 then 0 else 1) 1
    fun k => by split_ifs <;> simp

/-- The shift to the right. -/
def shift (v : ℕ →ᵇ ℂ) : ℕ →ᵇ ℂ :=
  shiftMask * v.compContinuous ⟨Nat.pred, continuous_of_discreteTopology⟩

/-- The shift starts with zero. -/
theorem shift_zero (v : ℕ →ᵇ ℂ) : shift v 0 = 0 := by
  simp [shift, shiftMask]

/-- The shift moves the values by one place. -/
theorem shift_succ (v : ℕ →ᵇ ℂ) (k : ℕ) : shift v (k + 1) = v k := by
  simp [shift, shiftMask]

/-- The shift is continuous. -/
theorem continuous_shift : Continuous shift :=
  continuous_const.mul (BoundedContinuousFunction.continuous_compContinuous _)

/-- The first basic sequence. -/
def basic : NonzeroSeq :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun k => if k = 0 then 1 else 0) 1
    fun k => by split_ifs <;> simp, fun h => by simpa using congrArg (fun v : ℕ →ᵇ ℂ => v 0) h⟩

/-- A segment from a sequence to its shift misses zero. -/
theorem segment_shift_ne_zero (v : NonzeroSeq) (a : ℂ) :
    (1 - a) • v.1 + a • shift v.1 ≠ 0 := fun h => by
  refine v.2 (BoundedContinuousFunction.ext fun k => ?_)
  have hk : ∀ k, (1 - a) * v.1 k + a * shift v.1 k = 0 := fun k => by
    simpa using congrArg (fun w : ℕ →ᵇ ℂ => w k) h
  rw [BoundedContinuousFunction.coe_zero, Pi.zero_apply]
  rcases eq_or_ne a 1 with rfl | ha
  · simpa [shift_succ] using hk (k + 1)
  · induction k with
    | zero => simpa [shift_zero, sub_ne_zero.2 (Ne.symm ha)] using hk 0
    | succ k ih => simpa [shift_succ, ih, sub_ne_zero.2 (Ne.symm ha)] using hk (k + 1)

/-- A segment from a shift to the first basic sequence misses zero. -/
theorem segment_basic_ne_zero (v : NonzeroSeq) (a : ℂ) :
    (1 - a) • shift v.1 + a • basic.1 ≠ 0 := fun h => by
  have hk : ∀ k, (1 - a) * shift v.1 k + a * basic.1 k = 0 := fun k => by
    simpa using congrArg (fun w : ℕ →ᵇ ℂ => w k) h
  obtain rfl : a = 0 := by simpa [shift_zero, basic] using hk 0
  refine v.2 (BoundedContinuousFunction.ext fun k => ?_)
  simpa [shift_succ] using hk (k + 1)

instance : ContractibleSpace NonzeroSeq := by
  let S : C(NonzeroSeq, NonzeroSeq) :=
    ⟨fun v => ⟨shift v.1, fun h => segment_shift_ne_zero v 1 (by simp [h])⟩,
      (continuous_shift.comp continuous_subtype_val).subtype_mk _⟩
  have hc : ∀ {f : C(NonzeroSeq, NonzeroSeq)}, Continuous fun p : unitInterval × NonzeroSeq =>
      (1 - ((p.1 : ℝ) : ℂ)) • (f p.2).1 := fun {f} =>
    (continuous_const.sub (Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_fst))).smul
      (continuous_subtype_val.comp (f.continuous.comp continuous_snd))
  have hr : Continuous fun p : unitInterval × NonzeroSeq => ((p.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have h1 : (ContinuousMap.id NonzeroSeq).Homotopic S := ⟨
    { toFun := fun p => ⟨_, segment_shift_ne_zero p.2 ((p.1 : ℝ) : ℂ)⟩
      continuous_toFun := Continuous.subtype_mk ((hc (f := ContinuousMap.id _)).add
        (hr.smul (continuous_shift.comp (continuous_subtype_val.comp continuous_snd)))) _
      map_zero_left := fun v => Subtype.ext (by simp)
      map_one_left := fun v => Subtype.ext (by simp [S]) }⟩
  have h2 : S.Homotopic (ContinuousMap.const _ basic) := ⟨
    { toFun := fun p => ⟨_, segment_basic_ne_zero p.2 ((p.1 : ℝ) : ℂ)⟩
      continuous_toFun := Continuous.subtype_mk ((hc (f := S)).add
        (hr.smul continuous_const)) _
      map_zero_left := fun v => Subtype.ext (by simp [S])
      map_one_left := fun v => Subtype.ext (by simp) }⟩
  exact (contractible_iff_id_nullhomotopic _).2 ⟨basic, h1.trans h2⟩

end NonzeroSeq

instance {ι : Type*} : ContinuousSMul (ι → ℂˣ) (ι → NonzeroSeq) :=
  ⟨continuous_pi fun i => ((continuous_apply i).comp continuous_fst).smul
    ((continuous_apply i).comp continuous_snd)⟩

variable {ι : Type} {P : Type} [TopologicalSpace P] [MulAction (ι → ℂˣ) P]

/-- The frame of a coordinate, on the product of a space with an action of the torus and the
non-zero sequences. -/
def coordinateFrame (K : Subgroup (ι → ℂˣ)) (i : ι) :
    CharacterFrame (P × (ι → NonzeroSeq)) K ((Pi.evalMonoidHom (fun _ : ι => ℂˣ) i).comp
      K.subtype) where
  domain k := {x | (x.2 i).1 k ≠ 0}
  isOpen k := isOpen_ne.preimage ((continuous_eval_const k).comp
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)))
  cover := eq_univ_of_forall fun x => by
    by_contra h
    refine (x.2 i).2 (BoundedContinuousFunction.ext fun k => ?_)
    by_contra hk
    exact h (mem_iUnion.2 ⟨k, hk⟩)
  smul_mem k t x hx := by
    change ((t.1 i) • x.2 i).1 k ≠ 0
    rw [smul_nonzeroSeq_apply]
    exact mul_ne_zero (Units.ne_zero _) hx
  toFun k x := (x.2 i).1 k
  continuousOn k := ((continuous_eval_const k).comp
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).continuousOn
  ne_zero _ _ hx := hx
  smul_eq k t x _ := smul_nonzeroSeq_apply (t.1 i) (x.2 i) k

end StableMappingClass.Recon
