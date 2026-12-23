/-
The levels of a presented planar algebra as algebras of boxes.
-/
import Canon.Lemmas.SharedLemmas.PresentationOperations.Operations
import Canon.Lemmas.SharedLemmas.PresentationOperations.Subfactor

/-!
# The levels of a presented planar algebra

A labelled tangle on `k` strings with its lower strings turned up is a box with `2 k` points. This
identifies the level `P k` of a planar algebra presented on labelled tangles with the star algebra
of boxes with `2 k` points.

## Main definitions and results

* `PresentedBoxes.levelHom`: the identification.
* `PresentedBoxes.levelHom_toFun`: its value on a combination of tangles.
* `PresentedBoxes.levelHom_bijective`, `PresentedBoxes.levelHom_incl`: it is bijective and respects
  the inclusions of the levels.
-/

noncomputable section

namespace SharedLemmas.PresentedBoxes

open PlanarAlgebraB PlanarAlgebraB.GJS

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl} {s : Bool}

variable (Φ) in
/-- A labelled box with its lower strings turned up. -/
def boxLabel (k : ℕ) (l : L k) : Boxes Φ false := boxOf Φ false (Slice.box 0 l :: nestCups k)

/-- A labelled box with its lower strings turned up. -/
theorem valid_boxLabel {k : ℕ} (l : L k) : Valid false (k + k) (Slice.box 0 l :: nestCups k) 0 :=
  ⟨⟨show 0 + k ≤ k + k by omega, rfl⟩,
    (valid_nestCups false 0 k).cast (show 0 + (k + k) = k + k - k + k by omega) rfl⟩

/-- Such a box has twice as many points as the label. -/
theorem boxLabel_mem {k : ℕ} (l : L k) : boxLabel Φ k l ∈ gr Φ false (k + k) :=
  boxOf_mem_gr (valid_boxLabel l)

variable [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}
  (h : Std Φ δ)

/-- A labelled box acts on a list of slices below it. -/
theorem actAt_boxLabel {i k b : ℕ} (l : L k) {v : List (Slice L)} (hv : Valid s b v 0)
    (hb : i + k ≤ b) (hs : shade s i = false) :
    (sliceCalculus h).actAt i k k (boxLabel Φ k l) (boxOf Φ s v) =
      boxOf Φ s (Slice.box i l :: v) := by
  have hs' : false = PlanarEmbedding.shade s i := by rw [← shade_eq, hs]
  have e1 : (sliceCalculus h).actAt i k k (boxLabel Φ k l) (boxOf Φ s v) =
      boxOf Φ s ((nestCaps k).map (Slice.shift (i + k)) ++
        ((Slice.box 0 l :: nestCups k).map (Slice.shift i) ++ v)) := by
    rw [← contractWith_boxOf, ← insertBox_boxOf' h hs' (valid_boxLabel l) hv (by omega)]
    rfl
  have hU : Valid s (b + k + k) ((nestCups k).map (Slice.shift i) ++ v) 0 :=
    (((valid_nestCups (shade s i) 0 k).shift (b - i)).cast (by omega) (by omega)).append hv
  have hC : Valid s b ((nestCaps k).map (Slice.shift (i + k)) ++
      ((nestCups k).map (Slice.shift i) ++ v)) 0 :=
    (((valid_nestCaps (shade s (i + k)) 0 k).shift (b - (i + k))).cast (by omega)
      (by omega)).append hU
  have hw : Valid s b (Slice.box i l :: ((nestCaps k).map (Slice.shift (i + k)) ++
      ((nestCups k).map (Slice.shift i) ++ v))) 0 :=
    ⟨⟨hb, hs⟩, hC.cast (show b = b - k + k by omega) rfl⟩
  have e2 := boxOf_interchange h (s' := false) (a' := k) (b' := k) (t := [Slice.box 0 l])
    ⟨⟨(Nat.zero_add k).le, rfl⟩, show k - k + k = k by omega⟩ (nestCaps k) (i := i) (j := i + k)
    (j' := i + k) rfl rfl (v := (nestCups k).map (Slice.shift i) ++ v) (s := s) (m := b)
    (by simpa only [List.map_cons, List.map_nil, Slice.shift_box, Nat.add_zero, List.cons_append,
      List.nil_append] using hw)
  have e3 := boxOf_isotopic h (by simpa only [List.append_assoc, List.cons_append, List.nil_append]
    using hw) (IsotopicB.zigzag_left k i (i + k) rfl [Slice.box i l] v
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw))
  simp only [List.map_cons, List.map_nil, Slice.shift_box, Nat.add_zero, List.cons_append,
    List.nil_append, List.append_assoc] at e1 e2 e3
  rw [e1, ← e2, e3]

/-- A list of slices acts on the lists below it by stacking. -/
theorem tangleOp_boxOf {a b : ℕ} {w v : List (Slice L)} (hw : Valid s a w b) (hv : Valid s b v 0) :
    (sliceCalculus h).tangleOp (boxLabel Φ) w (boxOf Φ s v) = boxOf Φ s (w ++ v) := by
  induction w generalizing a with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨hg, hw'⟩ := hw
    rw [PlanarEmbedding.SliceCalculus.tangleOp_cons, ih hw']
    rcases g with ⟨i, (_ | _) | ⟨k, l⟩⟩
    · exact cup_boxOf _ _
    · exact cap_boxOf _ _
    · have hg' : i + k ≤ a ∧ shade s i = false := hg
      exact actAt_boxLabel h l (hw'.append hv) (show i + k ≤ a - k + k by omega) hg'.2

open PlanarEmbedding (SubfactorCalculus)
open PlanarEmbedding.SubfactorCalculus (EndBox)

/-- The same in the calculus of boxes. -/
theorem boxLabel_mem_gr (k : ℕ) (l : L k) : boxLabel Φ k l ∈ (starCalculus h).gr false (k + k) :=
  boxLabel_mem l

/-- The value of a tangle: the tangle with its lower strings turned up. -/
def value (k : ℕ) : TangleB L false k k →* (subfactorCalculus h).EndBox k where
  toFun T := EndBox.of ((starCalculus h).tangleVal (boxLabel_mem_gr h) T)
    ((starCalculus h).tangleVal_mem (boxLabel_mem_gr h) T)
  map_one' := EndBox.ext ((starCalculus h).tangleVal_one (boxLabel_mem_gr h))
  map_mul' T T' := EndBox.ext ((starCalculus h).tangleVal_comp (boxLabel_mem_gr h) T T')

/-- The value of a list of slices. -/
theorem val_value {k : ℕ} {w : List (Slice L)} (hw : Valid false k w k) :
    EndBox.val (value h k (TangleB.ofWord w hw)) = boxOf Φ false (w ++ nestCups k) := by
  rw [← tangleOp_boxOf h (hw.add_right k) ((valid_nestCups false 0 k).cast (Nat.zero_add _) rfl),
    ← nestWith_eq_boxOf]
  rfl

/-- The value of a combination of tangles. -/
def combValue (k : ℕ) :
    MonoidAlgebra ℂ (TangleB L false k k) →ₐ[ℂ] (subfactorCalculus h).EndBox k :=
  MonoidAlgebra.lift ℂ _ _ (value h k)

/-- The value of a single tangle. -/
theorem combValue_of {k : ℕ} (T : TangleB L false k k) :
    combValue h k (MonoidAlgebra.of ℂ _ T) = value h k T :=
  MonoidAlgebra.lift_of _ _

/-- The closure of a tangle, as a list of slices. -/
theorem closure_value_eq {k : ℕ} {w : List (Slice L)} (hw : Valid false k w k) :
    EndBox.closure (subfactorCalculus h) k (value h k (TangleB.ofWord w hw)) =
      closedValue Φ false (WordCalc.wd (nestCaps k ++ (w ++ nestCups k))) := by
  rw [EndBox.closure_apply, val_value, ← map_shift_zero (nestCaps k), ← coeff_boxOf,
    ← contractWith_boxOf]
  rfl

/-- The closure of a tangle is a multiple of its trace. -/
theorem closure_value {k : ℕ} {w : List (Slice L)} (hw : Valid false k w k) :
    EndBox.closure (subfactorCalculus h) k (value h k (TangleB.ofWord w hw)) =
      (δ : ℂ) ^ k * Φ.trace k (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.ofWord w hw))) := by
  have hv := valid_nestCaps_append_nestCups hw
  rw [closure_value_eq, closedValue_eq_partitionFunction h hv, Presentation.trace_toFun,
    MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single,
    TangleB.closure_ofWord_eq, h.loop, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h.delta_ne_zero,
    one_pow, one_mul]

/-- The closure of a combination of tangles is a multiple of its trace. -/
theorem closure_combValue (k : ℕ) (y : MonoidAlgebra ℂ (TangleB L false k k)) :
    EndBox.closure (subfactorCalculus h) k (combValue h k y) =
      (δ : ℂ) ^ k * Φ.trace k (Φ.toFun k y) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero =>
    have := Presentation.IsPlanar.trace_smul h.cstar.1 k 0 (0 : P k)
    rw [zero_smul, zero_mul] at this
    rw [map_zero, map_zero, map_zero, this, mul_zero]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg,
      Presentation.IsPlanar.trace_add h.cstar.1, mul_add]
  | single T c =>
    obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
    have e : MonoidAlgebra.single (TangleB.ofWord w hw) c =
      c • MonoidAlgebra.of ℂ (TangleB L false k k) (TangleB.ofWord w hw) := by simp
    rw [e, map_smul, map_smul, map_smul, combValue_of, closure_value,
      Presentation.IsPlanar.trace_smul h.cstar.1, smul_eq_mul, mul_left_comm]

/-- Every box is the value of a combination of tangles. -/
theorem combValue_surjective (k : ℕ) : Function.Surjective (combValue h k) := by
  intro z
  have key : ∀ x ∈ gr Φ false (k + k), ∃ y, EndBox.val (combValue h k y) = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      have hc : Valid (L := L) false k ((nestCaps k).map (Slice.shift k)) (k + k + k) :=
        ((valid_nestCaps (shade false k) 0 k).shift 0).cast (by omega) (by omega)
      have hw : Valid false k ((nestCaps k).map (Slice.shift k) ++ u) k :=
        (hc.append (hu.add_right k)).cast rfl (Nat.zero_add k)
      refine ⟨MonoidAlgebra.of ℂ _ (TangleB.ofWord _ hw), ?_⟩
      rw [combValue_of, val_value, List.append_assoc, ← put_boxOf]
      have e1 := boxOf_interchange h hu (nestCups k) (i := 0) (j := 0) (j' := k + k) (v := [])
        (s := false) (m := k + k + (k + k)) rfl (Nat.zero_add _).symm (by
          rw [map_shift_zero, map_shift_zero, List.append_nil]
          exact (hu.add_right (k + k)).append (valid_nestCups false 0 k))
      rw [map_shift_zero, map_shift_zero, List.append_nil, List.append_nil] at e1
      rw [e1, put_boxOf]
      have hz : Valid false (k + k) ([] ++ ((nestCaps k).map (Slice.shift k) ++
          (nestCups k).map (Slice.shift (k + k))) ++ u) 0 :=
        ((((valid_nestCaps (shade false k) 0 k).shift k).cast (by omega) (by omega)).append
          (((valid_nestCups (shade false (k + k)) 0 k).shift 0).cast (a' := k + k + (k + k))
            (by omega) (by omega))).append hu
      have := boxOf_isotopic h hz (IsotopicB.zigzag k k (k + k) rfl [] u hz)
      simpa only [List.nil_append, List.append_assoc] using this
    | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', hx⟩ := hx
      obtain ⟨y', hy⟩ := hy
      exact ⟨x' + y', by rw [map_add, map_add, hx, hy]⟩
    | smul c x _ hx =>
      obtain ⟨x', hx⟩ := hx
      exact ⟨c • x', by rw [map_smul, map_smul, hx]⟩
  exact (key _ (EndBox.val_mem z)).imp fun _ hy => EndBox.ext hy

/-- The closures of products distinguish boxes. -/
theorem eq_of_closure {k : ℕ} {x y : (subfactorCalculus h).EndBox k}
    (hxy : ∀ z, EndBox.closure (subfactorCalculus h) k (x * z) =
      EndBox.closure (subfactorCalculus h) k (y * z)) : x = y := by
  by_contra hne
  obtain ⟨r, hr, e⟩ := EndBox.closure_star_mul_self_pos (sub_ne_zero.2 hne)
  rw [EndBox.closure_mul_comm, sub_mul, map_sub, hxy, sub_self] at e
  exact hr.ne (Complex.ofReal_eq_zero.1 e.symm).symm

/-- The value of the adjoint of a tangle. -/
theorem value_star {k : ℕ} {w : List (Slice L)} (hw : Valid false k w k) :
    value h k (TangleB.ofWord (starWord w) hw.star) = star (value h k (TangleB.ofWord w hw)) := by
  refine eq_of_closure h fun z => ?_
  obtain ⟨y, rfl⟩ := combValue_surjective h k z
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, mul_zero, mul_zero]
  | add f g hf hg => rw [map_add, mul_add, mul_add, map_add, map_add, hf, hg]
  | single T c =>
    obtain ⟨v, hv, rfl⟩ := T.exists_ofWord
    have e : MonoidAlgebra.single (TangleB.ofWord v hv) c =
      c • MonoidAlgebra.of ℂ (TangleB L false k k) (TangleB.ofWord v hv) := by simp
    rw [e, map_smul, mul_smul_comm, mul_smul_comm, map_smul, map_smul, combValue_of]
    refine congrArg (c • ·) ?_
    have hU : Valid (L := L) false (k + k) (nestCups k) 0 :=
      (valid_nestCups false 0 k).cast (Nat.zero_add _) rfl
    have e1 := coeff_contract_boxOf h ((hw.add_right k).append hU) ((hv.add_right k).append hU)
    have e2 : EndBox.closure (subfactorCalculus h) k (star (value h k (TangleB.ofWord w hw)) *
        value h k (TangleB.ofWord v hv)) = closedValue Φ false
          (WordCalc.wd (starWord (w ++ nestCups k) ++ (v ++ nestCups k))) := by
      rw [← e1, ← val_value h hw, ← val_value h hv]
      rfl
    have e3 : TangleB.ofWord (starWord w) hw.star * TangleB.ofWord v hv =
      TangleB.ofWord (starWord w ++ v) (hw.star.append hv) := rfl
    rw [e2, ← map_mul, e3, closure_value_eq, starWord_append, starWord_nestCups]
    simp only [List.append_assoc]

/-- A combination of tangles has the value zero exactly when its image is zero. -/
theorem combValue_eq_zero_iff {k : ℕ} (y : MonoidAlgebra ℂ (TangleB L false k k)) :
    combValue h k y = 0 ↔ Φ.toFun k y = 0 := by
  constructor
  · intro hy
    obtain ⟨z, hz⟩ := Φ.surjective k (star (Φ.toFun k y))
    have e := closure_combValue h k (y * z)
    rw [map_mul, hy, zero_mul, map_zero, map_mul, hz] at e
    have e' := (mul_eq_zero.1 e.symm).resolve_left (pow_ne_zero _ h.delta_ne_zero)
    refine star_eq_zero.1 (Presentation.IsCStar.eq_zero_of_trace_star_mul_self h.cstar k _ ?_)
    rwa [star_star]
  · intro hy
    refine eq_of_closure h fun z => ?_
    obtain ⟨y', rfl⟩ := combValue_surjective h k z
    rw [← map_mul, closure_combValue, map_mul, hy, zero_mul, zero_mul, map_zero]
    have := Presentation.IsPlanar.trace_smul h.cstar.1 k 0 (0 : P k)
    rw [zero_smul, zero_mul] at this
    rw [this, mul_zero]

/-- Combinations of tangles with the same image have the same value. -/
theorem combValue_eq_of_toFun_eq {k : ℕ} {y z : MonoidAlgebra ℂ (TangleB L false k k)}
    (hyz : Φ.toFun k y = Φ.toFun k z) : combValue h k y = combValue h k z := by
  rw [← sub_eq_zero, ← map_sub, combValue_eq_zero_iff, map_sub, hyz, sub_self]

/-- The value of the adjoint of a combination of tangles. -/
theorem combValue_starCombination {k : ℕ} (y : MonoidAlgebra ℂ (TangleB L false k k)) :
    combValue h k (TangleB.starCombination y) = star (combValue h k y) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [TangleB.starCombination_zero, map_zero, star_zero]
  | add f g hf hg => rw [TangleB.starCombination_add, map_add, map_add, star_add, hf, hg]
  | single T c =>
    obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
    have e : ∀ (S : TangleB L false k k) (d : ℂ),
        combValue h k (MonoidAlgebra.single S d) = d • value h k S := fun S d => by
      rw [← combValue_of, ← map_smul, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single,
        smul_eq_mul, mul_one]
    rw [TangleB.starCombination_single, e, e, star_smul, ← value_star h hw]
    rfl

/-- The levels of the planar algebra are the algebras of boxes. -/
def levelHom (k : ℕ) : P k →⋆ₐ[ℂ] (subfactorCalculus h).EndBox k :=
  have key : ∀ y : MonoidAlgebra ℂ (TangleB L false k k),
      combValue h k (Function.surjInv (Φ.surjective k) (Φ.toFun k y)) = combValue h k y :=
    fun y => combValue_eq_of_toFun_eq h (Function.surjInv_eq (Φ.surjective k) _)
  { toFun := fun x => combValue h k (Function.surjInv (Φ.surjective k) x)
    map_one' := by rw [← map_one (Φ.toFun k), key, map_one]
    map_mul' := fun x y => by
      obtain ⟨a, rfl⟩ := Φ.surjective k x
      obtain ⟨b, rfl⟩ := Φ.surjective k y
      rw [← map_mul, key, key, key, map_mul]
    map_zero' := by rw [← map_zero (Φ.toFun k), key, map_zero]
    map_add' := fun x y => by
      obtain ⟨a, rfl⟩ := Φ.surjective k x
      obtain ⟨b, rfl⟩ := Φ.surjective k y
      rw [← map_add, key, key, key, map_add]
    commutes' := fun r => by rw [← AlgHom.commutes (Φ.toFun k) r, key, AlgHom.commutes]
    map_star' := fun x => by
      obtain ⟨a, rfl⟩ := Φ.surjective k x
      rw [← h.cstar.2.2.2.1, key, key, combValue_starCombination] }

/-- The identification on combinations of tangles. -/
theorem levelHom_toFun {k : ℕ} (y : MonoidAlgebra ℂ (TangleB L false k k)) :
    levelHom h k (Φ.toFun k y) = combValue h k y :=
  combValue_eq_of_toFun_eq h (Function.surjInv_eq (Φ.surjective k) _)

/-- The identification is bijective. -/
theorem levelHom_bijective (k : ℕ) : Function.Bijective (levelHom h k) := by
  refine ⟨(injective_iff_map_eq_zero (levelHom h k)).2 fun x hx => ?_, fun z => ?_⟩
  · obtain ⟨y, rfl⟩ := Φ.surjective k x
    rwa [levelHom_toFun, combValue_eq_zero_iff] at hx
  · obtain ⟨y, rfl⟩ := combValue_surjective h k z
    exact ⟨_, levelHom_toFun h y⟩

/-- The identification respects the inclusions. -/
theorem levelHom_incl {k : ℕ} (x : P k) :
    levelHom h (k + 1) (incl k x) = (subfactorCalculus h).stringHom k (levelHom h k x) := by
  obtain ⟨y, rfl⟩ := Φ.surjective k x
  rw [← Presentation.toFun_mapDomain_addStrand, levelHom_toFun, levelHom_toFun]
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [MonoidAlgebra.mapDomain_zero, map_zero, map_zero, map_zero]
  | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, map_add, hf, hg]
  | single T c =>
    have e : ∀ (j : ℕ) (S : TangleB L false j j),
        combValue h j (MonoidAlgebra.single S c) = c • value h j S := fun j S => by
      rw [← combValue_of, ← map_smul, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single,
        smul_eq_mul, mul_one]
    rw [MonoidAlgebra.mapDomain_single, e, e, map_smul]
    exact congrArg (c • ·) (EndBox.ext ((starCalculus h).tangleVal_addStrand (boxLabel_mem_gr h) T))

end SharedLemmas.PresentedBoxes

end
