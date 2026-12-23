/-
The value of boxes of a presented planar algebra.
-/
import Canon.Lemmas.SharedLemmas.PresentationOperations.Reflection

/-!
# The value of boxes

A box without points is a number of times the empty diagram. In a spherical C*-planar algebra this
value is spherical and positive, and the boxes with a given number of points form a space of finite
dimension. So the boxes are a calculus of cups, caps and insertions with all the properties of a
subfactor planar algebra.

## Main definitions and results

* `PresentedBoxes.coeff`: the value of a box without points.
* `PresentedBoxes.closedValue_eq_partitionFunction`: it is the partition function.
* `PresentedBoxes.coeff_positive`, `PresentedBoxes.spherical`,
  `PresentedBoxes.finiteDimensional_gr`: its properties.
* `PresentedBoxes.subfactorCalculus`: the calculus of a presented planar algebra.
-/

noncomputable section

namespace SharedLemmas.PresentedBoxes

open PlanarAlgebraB PlanarAlgebraB.GJS
open scoped ComplexOrder

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl} {s : Bool}

variable (Φ s) in
/-- The coefficient of the empty diagram in a box without points, extended by zero to the others. -/
def coeff : Boxes Φ s →ₗ[ℂ] ℂ :=
  (Negligible Φ s).liftQ (closedValue Φ s) fun a ha => by
    have := ha 1
    rwa [one_mul] at this

/-- The value of a list of slices. -/
theorem coeff_boxOf (w : List (Slice L)) :
    coeff Φ s (boxOf Φ s w) = closedValue Φ s (WordCalc.wd w) := rfl

variable [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}

section

variable (h : Std Φ δ) {p m n : ℕ} {x y : Boxes Φ s}

include h

/-- The empty diagram has value one. -/
theorem coeff_unit (s : Bool) : coeff Φ s (boxOf Φ s []) = 1 := by
  rw [coeff_boxOf, closedValue_of_valid h (show Valid s 0 [] 0 from rfl), List.map_nil, ev_nil,
    Presentation.IsSpherical.trace_one h.spherical h.cstar.1]

/-- A box without points is its value times the empty diagram. -/
theorem eq_coeff_smul (hy : y ∈ gr Φ s 0) : y = coeff Φ s y • boxOf Φ s [] := by
  refine eqOn_gr (f := LinearMap.id) (g := (coeff Φ s).smulRight (boxOf Φ s [])) (fun w hw => ?_) hy
  rw [LinearMap.id_apply, LinearMap.smulRight_apply, coeff_boxOf]
  refine (Submodule.Quotient.eq _).2 (mem_negligible fun c => ?_)
  rw [mul_sub, mul_smul_comm, map_sub, map_smul, sub_eq_zero, ← WordCalc.wd_append,
    ← WordCalc.wd_append, List.append_nil, smul_eq_mul]
  by_cases hc : Valid s 0 c 0
  · exact closedValue_append h hc hw
  · rw [closedValue_of_not_valid hc, closedValue_of_not_valid, mul_zero]
    intro h0
    obtain ⟨n, h1, h2⟩ := h0.of_append
    exact hc (eq_of_valid h2 hw ▸ h1)

/-- The reflection of a negligible combination is negligible. -/
theorem starL_mem_null' {q : ℕ} {a : V L} (ha : a ∈ Null Φ p q) : starL a ∈ Null Φ q p := by
  refine ⟨starL_mem_hom ha.1, fun b hb => ?_⟩
  have h1 := tauL_mul_comm h (starL_mem_hom ha.1) hb
  rw [show b * starL a = starL (a * starL b) by rw [starL_mul, starL_starL], tauL_starL h,
    ha.2 _ (starL_mem_hom hb), map_zero, mul_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ h.delta_ne_zero)

/-- Combinations that are negligible as tangles are negligible as boxes. -/
theorem mem_negligible_of_null {a : V L} (ha : a ∈ Upper s m)
    (h0 : shiftL s.toNat a ∈ Null Φ (m + s.toNat) s.toNat) : a ∈ Negligible Φ s := by
  refine mem_negligible fun c => ?_
  by_cases hc : Valid s 0 c m
  · have h1 := closedValue_starL_mul (Φ := Φ) (Submodule.subset_span ⟨_, hc.star, rfl⟩ :
      WordCalc.wd (starWord c) ∈ Upper s m) ha
    rw [starL_wd, starWord_involutive] at h1
    rw [h1]
    have h2 := shiftL_mem_hom_toNat (Submodule.subset_span ⟨_, hc.star, rfl⟩ :
      WordCalc.wd (starWord c) ∈ Upper s m)
    have h3 := tauL_mul_comm h (starL_mem_hom h2) h0.1
    rw [h0.2 _ (starL_mem_hom h2), mul_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ h.delta_ne_zero)
  · refine eqOn_upper (f := (closedValue Φ s).comp (LinearMap.mulLeft ℂ (WordCalc.wd c))) (g := 0)
      (fun w hw => ?_) ha
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← WordCalc.wd_append,
      closedValue_of_not_valid]
    · rfl
    · intro h0
      obtain ⟨n, h1, h2⟩ := h0.of_append
      exact hc (eq_of_valid h2 hw ▸ h1)

/-- A combination with the value zero against its own reflection is negligible. -/
theorem mem_negligible_of_closedValue {a : V L} (ha : a ∈ Upper s m)
    (h0 : closedValue Φ s (starL a * a) = 0) : a ∈ Negligible Φ s := by
  refine mem_negligible_of_null h ha ?_
  have := starL_mem_null' h (starL_mem_null h ha h0)
  rwa [starL_starL] at this

/-- A combination with the value zero in a level of the planar algebra is negligible. -/
theorem mem_negligible_of_evL {a : V L} (ha : a ∈ Upper s (n + n))
    (h0 : evL Φ (s.toNat + (n + n)) (shiftL s.toNat a * WordCalc.wd (nestCaps n)) = 0) :
    a ∈ Negligible Φ s := by
  refine mem_negligible_of_null h ha ?_
  have hA := shiftL_mem_hom_toNat ha
  rw [Nat.add_comm] at hA ⊢
  have hC : (WordCalc.wd (nestCaps n) : V L) ∈ Hom s.toNat (s.toNat + (n + n)) :=
    wd_mem_hom (valid_nestCaps _ _ _)
  have hU : (WordCalc.wd (nestCups n) : V L) ∈ Hom (s.toNat + (n + n)) s.toNat :=
    wd_mem_hom (valid_nestCups _ _ _)
  have h1 := Null.mul_right h (null_of_evL_eq_zero h (mul_mem_hom hA hC) h0) hU
  have h2 : WordCalc.wd (nestCaps n) * WordCalc.wd (nestCups n) - (δ : ℂ) ^ n • (1 : V L) ∈
      Null Φ s.toNat s.toNat := by
    refine null_of_evL_eq_zero h (Submodule.sub_mem _ (mul_mem_hom hC hU)
      (Submodule.smul_mem _ _ (one_mem_hom _))) ?_
    rw [map_sub, evL_nestCaps_mul_nestCups h, map_smul, ← WordCalc.wd_nil, evL_wd, ev_nil, sub_self]
  have h3 := Submodule.sub_mem _ h1 (Null.mul_left h hA h2)
  rw [mul_assoc, ← mul_sub, sub_sub_cancel, mul_smul_comm, mul_one] at h3
  exact (Submodule.smul_mem_iff _ (pow_ne_zero _ h.delta_ne_zero)).1 h3

omit h [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
variable (Φ) in
/-- The boxes with `m` points are the classes of combinations of lists of slices. -/
theorem gr_eq_map (s : Bool) (m : ℕ) : gr Φ s m = (Upper s m).map (Negligible Φ s).mkQ := by
  rw [Upper, Submodule.map_span, gr]
  congr 1
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩

/-- The boxes with a given number of points form a space of finite dimension. -/
theorem finiteDimensional_gr (s : Bool) (m : ℕ) : FiniteDimensional ℂ (gr Φ s m) := by
  have e := gr_eq_map Φ s m
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · rw [Nat.two_mul] at e ⊢
    let T : Upper (L := L) s (n + n) →ₗ[ℂ] P (s.toNat + (n + n)) :=
      evL Φ (s.toNat + (n + n)) ∘ₗ LinearMap.mulRight ℂ (WordCalc.wd (nestCaps n)) ∘ₗ
        shiftL s.toNat ∘ₗ (Upper s (n + n)).subtype
    have := h.cstar.2.1 (s.toNat + (n + n))
    have hT := Module.Finite.equiv T.quotKerEquivRange.symm
    let G : (Upper (L := L) s (n + n) ⧸ LinearMap.ker T) →ₗ[ℂ] Boxes Φ s :=
      (LinearMap.ker T).liftQ ((Negligible Φ s).mkQ ∘ₗ (Upper s (n + n)).subtype) fun a ha =>
        (Submodule.Quotient.mk_eq_zero _).2 (mem_negligible_of_evL h a.2 ha)
    have eG : gr Φ s (n + n) = LinearMap.range G := by
      refine Eq.trans ?_ (Submodule.range_liftQ _ _ _).symm
      rw [LinearMap.range_comp, Submodule.range_subtype, e]
    rw [eG]
    exact Module.Finite.range G
  · have hu : Upper (L := L) s (2 * n + 1) = ⊥ := by
      refine (Submodule.span_eq_bot).2 ?_
      rintro _ ⟨w, hw, rfl⟩
      have := hw.shade_eq s
      rw [shade_eq, PlanarEmbedding.shade_succ,
        PlanarEmbedding.shade_even s (even_two_mul n)] at this
      exact absurd this (Bool.not_ne_self s)
    rw [e, hu, Submodule.map_bot]
    infer_instance

/-- The value of a list of slices against the reflection of another one. -/
theorem coeff_contract_boxOf {u v : List (Slice L)} (hu : Valid s (n + n) u 0)
    (hv : Valid s (n + n) v 0) :
    coeff Φ s (PlanarEmbedding.contractWith (W := Boxes Φ) (fun {s} => cap Φ s) 0 n
      (PlanarEmbedding.contractWith (W := Boxes Φ) (fun {s} => cap Φ s) n n
        (insertBox 0 (adjoint h (boxOf Φ s u)) (boxOf Φ s v)))) =
      closedValue Φ s (WordCalc.wd (starWord u ++ v)) := by
  have hi := (IsotopicB.turn_eq hu.star).append_right hv
  rw [adjoint_boxOf h hu, insertBox_boxOf' h (t := s) rfl (valid_halfTurn hu.star) hv
    (Nat.zero_le _), contractWith_boxOf, contractWith_boxOf, coeff_boxOf,
    ← closedValue_isotopic h hi]
  congr 2
  generalize halfTurnWord 0 (n + n) (starWord u) = X
  rw [halfTurnWord, nestCaps_add, List.map_append]
  simp only [map_shift_zero, nestCups, List.range_zero, List.reverse_nil, List.map_nil,
    List.append_nil, List.append_assoc]

/-- The value of a combination against the reflection of another one. -/
theorem coeff_contract_mk {a b : V L} (ha : a ∈ Upper s (n + n)) (hb : b ∈ Upper s (n + n)) :
    coeff Φ s (PlanarEmbedding.contractWith (W := Boxes Φ) (fun {s} => cap Φ s) 0 n
      (PlanarEmbedding.contractWith (W := Boxes Φ) (fun {s} => cap Φ s) n n
        (insertBox 0 (adjoint h (Submodule.Quotient.mk a : Boxes Φ s))
          (Submodule.Quotient.mk b)))) = closedValue Φ s (starL a * b) := by
  let G : Boxes Φ s →ₗ[ℂ] ℂ := coeff Φ s ∘ₗ
    PlanarEmbedding.contractWith (W := Boxes Φ) (fun {s} => cap Φ s) 0 n ∘ₗ
      PlanarEmbedding.contractWith (W := Boxes Φ) (fun {s} => cap Φ s) n n
  have hG : ∀ y, G y = coeff Φ s (PlanarEmbedding.contractWith (W := Boxes Φ)
    (fun {s} => cap Φ s) 0 n (PlanarEmbedding.contractWith (W := Boxes Φ)
      (fun {s} => cap Φ s) n n y)) := fun _ => rfl
  rw [← hG]
  have key : ∀ u v : List (Slice L), Valid s (n + n) u 0 → Valid s (n + n) v 0 →
      G (insertBox 0 (adjoint h (boxOf Φ s u)) (boxOf Φ s v)) =
        closedValue Φ s (WordCalc.wd (starWord u ++ v)) := fun u v hu hv =>
    coeff_contract_boxOf h hu hv
  clear_value G
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    refine eqOn_upper (f := G ∘ₗ insertBox 0 (adjoint h (boxOf Φ s u)) ∘ₗ (Negligible Φ s).mkQ)
      (g := closedValue Φ s ∘ₗ LinearMap.mulLeft ℂ (starL (WordCalc.wd u))) (fun v hv => ?_) hb
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, starL_wd, ← WordCalc.wd_append]
    exact key u v hu hv
  | zero => rw [Submodule.Quotient.mk_zero, map_zero, map_zero, LinearMap.zero_apply, map_zero,
      starL_zero, zero_mul, map_zero]
  | add x y _ _ hx hy => rw [Submodule.Quotient.mk_add, map_add, map_add, LinearMap.add_apply,
      map_add, hx, hy, starL_add, add_mul, map_add]
  | smul c x _ hx => rw [Submodule.Quotient.mk_smul, map_smulₛₗ, map_smul, LinearMap.smul_apply,
      map_smul, hx, starL_smul, smul_mul_assoc, map_smul]

/-- A box closed with its own reflection has a positive value. -/
theorem coeff_positive {x : Boxes Φ s} (hx : x ∈ gr Φ s (n + n)) (h0 : x ≠ 0) : ∃ r : ℝ, 0 < r ∧
    coeff Φ s (PlanarEmbedding.contractWith (W := Boxes Φ) (fun {s} => cap Φ s) 0 n
      (PlanarEmbedding.contractWith (W := Boxes Φ) (fun {s} => cap Φ s) n n
        (insertBox 0 (adjoint h x) x))) = (r : ℂ) := by
  rw [gr_eq_map] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  have h1 := coeff_contract_mk h ha ha
  have h2 : 0 ≤ closedValue Φ s (starL a * a) := by
    have := tauL_mul_starL_nonneg h (starL_mem_hom (shiftL_mem_hom_toNat ha))
    rwa [starL_starL, ← closedValue_starL_mul ha ha] at this
  have h3 : closedValue Φ s (starL a * a) ≠ 0 := fun h3 =>
    h0 ((Submodule.Quotient.mk_eq_zero _).2 (mem_negligible_of_closedValue h ha h3))
  obtain ⟨h4, h5⟩ := Complex.nonneg_iff.1 h2
  refine ⟨(closedValue Φ s (starL a * a)).re, lt_of_le_of_ne h4 fun h6 => h3 ?_, ?_⟩
  · exact Complex.ext h6.symm h5.symm
  · exact h1.trans (Complex.ext rfl h5.symm)

/-- The value of a closed list of slices is the partition function. -/
theorem closedValue_eq_partitionFunction {w : List (Slice L)} (hw : Valid s 0 w 0) :
    closedValue Φ s (WordCalc.wd w) =
      Φ.partitionFunction s (MonoidAlgebra.of ℂ _ (TangleB.ofWord w hw)) := by
  have hs : PlanarAlgebraB.shade false s.toNat = s := by cases s <;> rfl
  obtain ⟨r, hr⟩ := exists_ev_map_shift_eq_smul_one h (k := s.toNat) (n := w)
    (by rw [hs]; exact hw)
  rw [closedValue_of_valid h hw, hr, Presentation.IsPlanar.trace_smul h.cstar.1,
    Presentation.IsSpherical.trace_one h.spherical h.cstar.1, mul_one]
  have hinj : ∀ k, Function.Injective (algebraMap ℂ (P k)) := fun k c d e => by
    have := congrArg (Φ.trace k) e
    rwa [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Presentation.IsPlanar.trace_smul h.cstar.1, Presentation.IsPlanar.trace_smul h.cstar.1,
      Presentation.IsSpherical.trace_one h.spherical h.cstar.1, mul_one, mul_one] at this
  rw [ev_of_valid Φ (valid_toNat_closed hw)] at hr
  symm
  cases s
  · refine Presentation.partitionFunction_false_eq Φ (hinj 0) _ _ ?_
    rw [Algebra.algebraMap_eq_smul_one, ← hr]
    simp only [Bool.toNat_false, map_shift_zero]
  · refine Presentation.partitionFunction_true_eq Φ (hinj 1) _ _ ?_
    rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
    exact hr

/-- A string may be closed around the left or around the right. -/
theorem spherical {x : Boxes Φ false} (hx : x ∈ gr Φ false 2) :
    coeff Φ true (cap Φ true 0 (cap Φ true 0 (insertBox 1 x (cup Φ true 0 (boxOf Φ true []))))) =
      coeff Φ false (cap Φ false 0 x) := by
  refine eqOn_gr (f := coeff Φ true ∘ₗ cap Φ true 0 ∘ₗ cap Φ true 0 ∘ₗ
    (insertBox 1).flip (cup Φ true 0 (boxOf Φ true []))) (g := coeff Φ false ∘ₗ cap Φ false 0)
    (fun u hu => ?_) hx
  -- the tangle with one string whose closures are the two sides
  have hT : Valid false 1 (Slice.cap 1 :: u) 1 := ⟨le_rfl, hu.add_right 1⟩
  have hc : Valid (L := L) true 2 [Slice.cup 0] 0 := ⟨Nat.le_refl 2, rfl⟩
  have hr : Valid false 0 (Slice.cap 0 :: (Slice.cap 1 :: u ++ [Slice.cup 0])) 0 :=
    ⟨Nat.le_refl 0, (hT.add_right 1).append ⟨Nat.le_refl 2, rfl⟩⟩
  have hl : Valid true 0 (Slice.cap 0 :: ((Slice.cap 1 :: u).map (Slice.shift 1) ++
      [Slice.cup 0])) 0 :=
    ⟨Nat.le_refl 0, (hT.shift_left 1).append ⟨Nat.le_refl 2, rfl⟩⟩
  have key := h.spherical false (TangleB.ofWord _ hT)
  have e1 := (closedValue_eq_partitionFunction h hr).trans
    (key.trans (closedValue_eq_partitionFunction h hl).symm)
  have hv := valid_insert (p := 1) (s := true) rfl hu hc one_le_two
  -- the closure around the left
  have e2 : coeff Φ true (boxOf Φ true (Slice.cap 0 :: ((Slice.cap 1 :: u).map (Slice.shift 1) ++
      [Slice.cup 0]))) = coeff Φ true (cap Φ true 0 (cap Φ true 0 (insertBox 1 (boxOf Φ false u)
        (cup Φ true 0 (boxOf Φ true []))))) := by
    rw [cup_boxOf, insertBox_boxOf' h (t := false) (s := true) (p := 1) rfl hu hc one_le_two,
      ← cap_cap h (boxOf_mem_gr hv) le_rfl
      le_rfl, cap_boxOf, cap_boxOf]
    rfl
  -- the closure around the right
  have e3 : coeff Φ false (boxOf Φ false (Slice.cap 0 :: (Slice.cap 1 :: u ++ [Slice.cup 0]))) =
      coeff Φ false (cap Φ false 0 (boxOf Φ false u)) := by
    have e4 := boxOf_interchange h hu [Slice.cup 0] (i := 0) (j := 0) (j' := 2) (v := [])
      (s := false) (m := 4) rfl rfl (by
        rw [map_shift_zero, map_shift_zero]
        exact (hu.add_right 2).append ⟨Nat.le_refl 2, rfl⟩)
    rw [map_shift_zero, map_shift_zero] at e4
    have e5 := cap_cup_succ h (p := 1) (boxOf_mem_gr hu) le_rfl
    rw [cup_boxOf] at e5
    rw [← cap_boxOf, List.cons_append, ← cap_boxOf]
    refine congrArg (fun y => coeff Φ false (cap Φ false 0 y)) (Eq.trans ?_ e5)
    refine congrArg (cap Φ false 1) (e4.trans ?_)
    simp [Slice.shift_cup]
  exact e2.symm.trans (e1.symm.trans e3)

end

/-! ### The calculus -/

/-- The calculus of cups, caps and insertions of a presentation. -/
def sliceCalculus (h : Std Φ δ) : PlanarEmbedding.SliceCalculus (Boxes Φ) where
  gr := gr Φ
  unit s := boxOf Φ s []
  cup {s} := cup Φ s
  cap {s} := cap Φ s
  ins := insertBox
  δ := δ
  unit_mem _ := boxOf_mem_gr rfl
  cup_mem := cup_mem_gr
  cap_mem := cap_mem_gr
  ins_mem := insertBox_mem_gr h
  ins_unit := insertBox_unit h
  unit_ins := unit_insertBox h
  ins_cup := insertBox_cup h
  ins_cap := insertBox_cap h
  ins_ins := insertBox_insertBox h
  ins_comm := insertBox_comm h
  cap_cap := cap_cap h
  cap_ins_left := cap_insertBox_left h
  cap_ins_right := cap_insertBox_right h
  cap_succ_cup := cap_succ_cup h
  cap_cup_succ := cap_cup_succ h
  cap_cup_self := cap_cup_self h
  turn := contractWith_turn h

/-- The same with the reflection in a vertical line. -/
def starCalculus (h : Std Φ δ) : PlanarEmbedding.StarCalculus (Boxes Φ) where
  toSliceCalculus := sliceCalculus h
  adj := adjoint h
  adj_adj := adjoint_adjoint h
  adj_mem := adjoint_mem_gr h
  adj_unit := adjoint_unit h
  adj_cup := adjoint_cup h
  adj_cap := adjoint_cap h
  adj_ins := adjoint_insertBox h

/-- The same with its positive value. -/
def subfactorCalculus (h : Std Φ δ) : PlanarEmbedding.SubfactorCalculus (Boxes Φ) where
  toStarCalculus := starCalculus h
  coeff {s} := coeff Φ s
  coeff_unit := coeff_unit h
  eq_coeff_smul := eq_coeff_smul h
  finite := finiteDimensional_gr h
  δ_pos := h.pos
  spherical := spherical h
  positive := coeff_positive h

end SharedLemmas.PresentedBoxes

end
