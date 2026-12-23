/-
The boxes of a planar algebra on labelled tangles, with all points on the top edge.
-/
import Canon.Lemmas.GJS.Form
import Canon.Lemmas.PlanarAlgebra.HalfTurn
import Canon.Lemmas.PlanarAlgebra.Embedding.Calculus

/-!
# Boxes of a presented planar algebra

A planar algebra presented on labelled tangles gives a number to every closed list of slices
(`PresentedBoxes.closedValue`), with outer region of either shading. The boxes with all their points
on the top edge are the formal combinations of lists of slices without points below, two of them
being equal when all their closures have the same value (`PresentedBoxes.Boxes`). Putting slices on
top, inserting one box into another and reflecting in a vertical line are defined on these spaces.

## Main definitions and results

* `PresentedBoxes.Boxes`: the spaces of boxes.
* `PresentedBoxes.put`, `PresentedBoxes.insertBox`, `PresentedBoxes.adjoint`: slices on top of a
  box, insertion and reflection.
* `PresentedBoxes.boxOf_isotopic`: isotopic lists of slices are the same box.
* `PresentedBoxes.insertBox_boxOf`, `PresentedBoxes.adjoint_boxOf`: insertion and reflection on
  lists of slices.
-/

noncomputable section

namespace SharedLemmas.PresentedBoxes

open PlanarAlgebraB PlanarAlgebraB.GJS

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)}

/-- The value of a closed list of slices whose outer region has shading `s`, extended to formal
combinations; lists that are not closed have value zero. -/
def closedValue (Φ : Presentation ℂ L P incl) (s : Bool) : V L →ₗ[ℂ] ℂ :=
  ofWords fun w => if Valid s 0 w 0 then tau Φ (w.map (Slice.shift s.toNat)) else 0

/-- The formal combinations all of whose closures have value zero. -/
def Negligible (Φ : Presentation ℂ L P incl) (s : Bool) : Submodule ℂ (V L) where
  carrier := {a | ∀ b, closedValue Φ s (b * a) = 0}
  add_mem' := fun {a a'} ha ha' b => by rw [mul_add, map_add, ha b, ha' b, add_zero]
  zero_mem' := fun b => by rw [mul_zero, map_zero]
  smul_mem' := fun c a ha b => by rw [mul_smul_comm, map_smul, ha b, smul_zero]

/-- The boxes with all points on the top edge. -/
abbrev Boxes (Φ : Presentation ℂ L P incl) (s : Bool) : Type u :=
  V L ⧸ Negligible Φ s

variable {Φ : Presentation ℂ L P incl} {s : Bool}

/-- What is put on top of a negligible combination leaves it negligible. -/
theorem mul_mem_negligible (a : V L) {b : V L} (hb : b ∈ Negligible Φ s) :
    a * b ∈ Negligible Φ s := fun c => by
  rw [← mul_assoc]
  exact hb (c * a)

variable (Φ s) in
/-- Formal combinations may be put on top of boxes. -/
theorem exists_put : ∃ f : V L →ₗ[ℂ] Boxes Φ s →ₗ[ℂ] Boxes Φ s,
    ∀ a b, f a (Submodule.Quotient.mk b) = Submodule.Quotient.mk (a * b) :=
  ⟨{ toFun := fun a => (Negligible Φ s).mapQ (Negligible Φ s) (LinearMap.mulLeft ℂ a) fun _ =>
       mul_mem_negligible a
     map_add' := fun a b => by
       refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
       exact congrArg (Submodule.Quotient.mk (p := Negligible Φ s)) (add_mul a b c)
     map_smul' := fun r a => by
       refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
       exact congrArg (Submodule.Quotient.mk (p := Negligible Φ s)) (smul_mul_assoc r a c) },
    fun _ _ => rfl⟩

variable (Φ s) in
/-- Formal combinations put on top of boxes. -/
def put : V L →ₗ[ℂ] Boxes Φ s →ₗ[ℂ] Boxes Φ s := (exists_put Φ s).choose

/-- A combination on top of another one is their product. -/
theorem put_mk (a b : V L) : put Φ s a (Submodule.Quotient.mk b) = Submodule.Quotient.mk (a * b) :=
  (exists_put Φ s).choose_spec a b

/-! ### Lists of slices -/

variable (Φ s) in
/-- The box of a list of slices without points below. -/
def boxOf (w : List (Slice L)) : Boxes Φ s := Submodule.Quotient.mk (WordCalc.wd w)

/-- A list of slices put on top of a box. -/
theorem put_boxOf (c w : List (Slice L)) :
    put Φ s (WordCalc.wd c) (boxOf Φ s w) = boxOf Φ s (c ++ w) := by
  rw [boxOf, put_mk, ← WordCalc.wd_append, boxOf]

/-- The value of a list of slices. -/
theorem closedValue_wd (w : List (Slice L)) : closedValue Φ s (WordCalc.wd w) =
    if Valid s 0 w 0 then tau Φ (w.map (Slice.shift s.toNat)) else 0 :=
  ofWords_wd _ _

/-- A list of slices that is not closed has value zero. -/
theorem closedValue_of_not_valid {w : List (Slice L)} (hw : ¬ Valid s 0 w 0) :
    closedValue Φ s (WordCalc.wd w) = 0 := by
  rw [closedValue_wd, if_neg hw]

/-- It is enough to close a combination by lists of slices. -/
theorem mem_negligible {a : V L}
    (h : ∀ c : List (Slice L), closedValue Φ s (WordCalc.wd c * a) = 0) :
    a ∈ Negligible Φ s := fun b => by
  have e : (closedValue Φ s).comp (LinearMap.mulRight ℂ a) = 0 :=
    WordCalc.ext_wd fun c => h c
  exact LinearMap.congr_fun e b

/-- The number of points above a list of slices is determined by the list and the number of
points below. -/
theorem eq_of_valid {m m' n : ℕ} {t t' : Bool} {w : List (Slice L)} (h : Valid t m w n)
    (h' : Valid t' m' w n) : m = m' := by
  have := valid_sum_eq h
  have := valid_sum_eq h'
  omega

/-- A far left region of shading `s` has as many strings on its left as needed. -/
theorem shade_toNat (s : Bool) : shade s s.toNat = false := by cases s <;> rfl

/-- A list of slices put behind the strings on its left. -/
theorem valid_toNat {m n : ℕ} {w : List (Slice L)} (h : Valid s m w n) :
    Valid false (m + s.toNat) (w.map (Slice.shift s.toNat)) (n + s.toNat) := by
  have := h.shift_left s.toNat
  rwa [shade_toNat] at this

section Std

variable [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}

/-- Isotopic closed lists have the same value. -/
theorem closedValue_isotopic (h : Std Φ δ) {w w' : List (Slice L)} (hi : IsotopicB s 0 0 w w') :
    closedValue Φ s (WordCalc.wd w) = closedValue Φ s (WordCalc.wd w') := by
  by_cases hw : Valid s 0 w 0
  · rw [closedValue_wd, closedValue_wd, if_pos hw, if_pos ((IsotopicB.valid_iff hi).1 hw)]
    cases s
    · exact tau_isotopic h (by simpa only [Bool.toNat_false, map_shift_zero] using hi)
        (valid_toNat hw)
    · exact tau_isotopic h hi.shift_one (valid_toNat hw)
  · rw [closedValue_of_not_valid hw,
      closedValue_of_not_valid fun h' => hw ((IsotopicB.valid_iff hi).2 h')]

/-- Isotopic lists of slices are the same box. -/
theorem boxOf_isotopic (h : Std Φ δ) {m : ℕ} {w w' : List (Slice L)} (hw : Valid s m w 0)
    (hi : IsotopicB s m 0 w w') : boxOf Φ s w = boxOf Φ s w' := by
  refine (Submodule.Quotient.eq _).2 (mem_negligible fun c => ?_)
  have hw' := (IsotopicB.valid_iff hi).1 hw
  rw [mul_sub, ← WordCalc.wd_append, ← WordCalc.wd_append, map_sub, sub_eq_zero]
  by_cases hc : Valid s 0 c m
  · exact closedValue_isotopic h (hi.append_left hc)
  · have key : ∀ {v : List (Slice L)}, Valid s m v 0 → ¬ Valid s 0 (c ++ v) 0 := by
      intro v hv h0
      obtain ⟨n, h1, h2⟩ := h0.of_append
      exact hc (eq_of_valid h2 hv ▸ h1)
    rw [closedValue_of_not_valid (key hw), closedValue_of_not_valid (key hw')]

omit [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- A closed list of slices behind the strings on its left. -/
theorem valid_toNat_closed {w : List (Slice L)} (hw : Valid s 0 w 0) :
    Valid false s.toNat (w.map (Slice.shift s.toNat)) s.toNat := by
  simpa only [Nat.zero_add] using valid_toNat hw

/-- The value of a closed list of slices is a normalised trace. -/
theorem closedValue_of_valid (h : Std Φ δ) {w : List (Slice L)} (hw : Valid s 0 w 0) :
    closedValue Φ s (WordCalc.wd w) =
      Φ.trace s.toNat (ev Φ s.toNat (w.map (Slice.shift s.toNat))) := by
  rw [closedValue_wd, if_pos hw, tau_of_valid h (valid_toNat_closed hw)]

/-- A closed loop may be removed from a closed list of slices at the price of `δ`. -/
theorem closedValue_loop (h : Std Φ δ) {i : ℕ} {u w : List (Slice L)}
    (hv : Valid s 0 (u ++ [Slice.cap i, Slice.cup i] ++ w) 0) (hv' : Valid s 0 (u ++ w) 0) :
    closedValue Φ s (WordCalc.wd (u ++ [Slice.cap i, Slice.cup i] ++ w)) =
      δ * closedValue Φ s (WordCalc.wd (u ++ w)) := by
  have hs := valid_toNat_closed hv
  rw [closedValue_of_valid h hv, closedValue_of_valid h hv']
  simp only [List.map_append] at hs ⊢
  rw [← Presentation.IsPlanar.trace_smul h.cstar.1, ← ev_loop Φ h hs]
  rfl

/-- The value of two closed lists of slices is the product of the values. -/
theorem closedValue_append (h : Std Φ δ) {c w : List (Slice L)} (hc : Valid s 0 c 0)
    (hw : Valid s 0 w 0) : closedValue Φ s (WordCalc.wd (c ++ w)) =
      closedValue Φ s (WordCalc.wd w) * closedValue Φ s (WordCalc.wd c) := by
  have hs : PlanarAlgebraB.shade false s.toNat = s := by cases s <;> rfl
  obtain ⟨r, hr⟩ := exists_ev_map_shift_eq_smul_one h (k := s.toNat) (n := w)
    (by rw [hs]; exact hw)
  rw [closedValue_of_valid h (hc.append hw), closedValue_of_valid h hw, closedValue_of_valid h hc,
    List.map_append, ev_append Φ (valid_toNat_closed hc) (valid_toNat_closed hw), hr,
    mul_smul_comm, mul_one, Presentation.IsPlanar.trace_smul h.cstar.1,
    Presentation.IsPlanar.trace_smul h.cstar.1,
    Presentation.IsSpherical.trace_one h.spherical h.cstar.1, mul_one]

end Std

/-- The combinations of lists of slices with `m` points above and none below. -/
def Upper (s : Bool) (m : ℕ) : Submodule ℂ (V L) :=
  Submodule.span ℂ {a | ∃ w : List (Slice L), Valid s m w 0 ∧ WordCalc.wd w = a}

/-- Linear maps that agree on the lists of slices agree on their combinations. -/
theorem eqOn_upper {M : Type*} [AddCommMonoid M] [Module ℂ M] {f g : V L →ₗ[ℂ] M} {m : ℕ}
    (hfg : ∀ w : List (Slice L), Valid s m w 0 → f (WordCalc.wd w) = g (WordCalc.wd w)) {a : V L}
    (ha : a ∈ Upper s m) : f a = g a :=
  LinearMap.eqOn_span (by rintro _ ⟨w, hw, rfl⟩; exact hfg w hw) ha

/-- Combinations put behind the strings on their left. -/
theorem shiftL_mem_hom_toNat {m : ℕ} {a : V L} (ha : a ∈ Upper s m) :
    shiftL s.toNat a ∈ Hom (m + s.toNat) s.toNat := by
  have h : Upper (L := L) s m ≤ (Hom (m + s.toNat) s.toNat).comap (shiftL s.toNat) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, shiftL_wd]
    exact wd_mem_hom (by simpa only [Nat.zero_add] using valid_toNat hw)
  exact h ha

section Std

variable [∀ k, InvolutiveStar (L k)]

/-- A combination below the reflection of another one, as a trace. -/
theorem closedValue_starL_mul {m : ℕ} {a b : V L} (ha : a ∈ Upper s m) (hb : b ∈ Upper s m) :
    closedValue Φ s (starL a * b) =
      tauL Φ (starL (shiftL s.toNat a) * shiftL s.toNat b) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    refine eqOn_upper (f := (closedValue Φ s).comp (LinearMap.mulLeft ℂ (starL (WordCalc.wd u))))
      (g := (tauL Φ).comp ((LinearMap.mulLeft ℂ (starL (shiftL s.toNat (WordCalc.wd u)))).comp
        (shiftL s.toNat))) (fun w hw => ?_) hb
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, starL_wd, shiftL_wd,
      GJS.starWord_map_shift, ← WordCalc.wd_append, closedValue_wd, if_pos (hu.star.append hw),
      tauL_wd, List.map_append]
  | zero => rw [map_zero, starL_zero, zero_mul, zero_mul, map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, starL_add, starL_add, add_mul, add_mul, map_add, map_add,
      hx, hy]
  | smul c x _ hx => rw [map_smul, starL_smul, starL_smul, smul_mul_assoc, smul_mul_assoc,
      map_smul, map_smul, hx]

variable [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}

/-- A combination with the value zero against its own reflection is negligible. -/
theorem starL_mem_null (h : Std Φ δ) {m : ℕ} {a : V L} (ha : a ∈ Upper s m)
    (h0 : closedValue Φ s (starL a * a) = 0) :
    starL (shiftL s.toNat a) ∈ Null Φ s.toNat (m + s.toNat) := by
  have hx := starL_mem_hom (shiftL_mem_hom_toNat ha)
  have hle : s.toNat ≤ m + s.toNat := Nat.le_add_left _ _
  refine null_of_gram_self h hle hx ?_
  rw [gram_of_mem hle hx hx, starL_starL, ← closedValue_starL_mul ha ha, h0]

/-- Negligible combinations stay negligible behind an even number of strings. -/
theorem shiftL_mem_null (h : Std Φ δ) {d p q : ℕ} (hd : Even d) (hpq : p ≤ q) {u : V L}
    (hu : u ∈ Null Φ p q) : shiftL d u ∈ Null Φ (d + p) (d + q) := by
  have hm := shiftL_mem_hom hd hu.1
  have hle : d + p ≤ d + q := by omega
  refine null_of_gram_self h hle hm ?_
  rw [gram_of_mem hle hm hm, starL_shiftL, ← shiftL_mul,
    tauL_shiftL h hd (mul_mem_hom hu.1 (starL_mem_hom hu.1))]
  exact (Null.tauL_mul_starL h hu hu.1).1

omit [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- The strings on the left of a place with a given shading. -/
theorem exists_even_add_toNat {t : Bool} {p : ℕ} (ht : shade s p = t) :
    ∃ d, Even d ∧ d + t.toNat = p + s.toNat := by
  subst ht
  induction p with
  | zero => exact ⟨0, ⟨0, rfl⟩, rfl⟩
  | succ p ih =>
    obtain ⟨d, hd, e⟩ := ih
    show ∃ d, Even d ∧ d + (!shade s p).toNat = p + 1 + s.toNat
    revert e
    cases shade s p
    · exact fun e => ⟨d, hd, congrArg (· + 1) e |>.trans (by omega)⟩
    · exact fun e => ⟨d + 2, hd.add ⟨1, rfl⟩, congrArg (· + 1) e |>.trans (by omega)⟩

/-- Inserting a combination with the value zero against its own reflection gives zero. -/
theorem closedValue_insert (h : Std Φ δ) {t : Bool} {p m j : ℕ} (ht : shade s p = t) {a : V L}
    (ha : a ∈ Upper t j) (h0 : closedValue Φ t (starL a * a) = 0) {c v : List (Slice L)}
    (hc : Valid s 0 c (m + j)) (hv : Valid s m v 0) (hp : p ≤ m) :
    closedValue Φ s (WordCalc.wd c * shiftL p a * WordCalc.wd v) = 0 := by
  obtain ⟨d, hd, e⟩ := exists_even_add_toNat ht
  -- the inserted combination is negligible among the strings on its left and right
  have h1 := Null.add h (shiftL_mem_null h hd (Nat.le_add_left _ _) (starL_mem_null h ha h0))
    (m - p)
  rw [← starL_shiftL, shiftL_shiftL, e] at h1
  have hc' : WordCalc.wd (c.map (Slice.shift s.toNat)) ∈ Hom (L := L) s.toNat (m + j + s.toNat) :=
    wd_mem_hom (by simpa only [Nat.zero_add] using valid_toNat hc)
  have hv' : WordCalc.wd (v.map (Slice.shift s.toNat)) ∈ Hom (L := L) (m + s.toNat) s.toNat :=
    wd_mem_hom (by simpa only [Nat.zero_add] using valid_toNat hv)
  have e1 : p + s.toNat + (m - p) = m + s.toNat := by omega
  have e2 : d + (j + t.toNat) + (m - p) = m + j + s.toNat := by omega
  rw [e1, e2] at h1
  have h2 := (Null.mul_left h (starL_mem_hom hv') h1).2 _ (starL_mem_hom hc')
  -- the value as a trace
  have key : closedValue Φ s (WordCalc.wd c * shiftL p a * WordCalc.wd v) =
      tauL Φ (WordCalc.wd (c.map (Slice.shift s.toNat)) * shiftL (p + s.toNat) a *
        WordCalc.wd (v.map (Slice.shift s.toNat))) := by
    refine eqOn_upper (f := (closedValue Φ s).comp ((LinearMap.mulRight ℂ (WordCalc.wd v)).comp
        ((LinearMap.mulLeft ℂ (WordCalc.wd c)).comp (shiftL p))))
      (g := (tauL Φ).comp ((LinearMap.mulRight ℂ (WordCalc.wd (v.map (Slice.shift s.toNat)))).comp
        ((LinearMap.mulLeft ℂ (WordCalc.wd (c.map (Slice.shift s.toNat)))).comp
          (shiftL (p + s.toNat))))) (fun w hw => ?_) ha
    have hw' : Valid s (m + j) (w.map (Slice.shift p)) m := by
      have := (show Valid (shade s p) j w 0 by rw [ht]; exact hw).shift (m - p)
      exact this.cast (by omega) (by omega)
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, shiftL_wd,
      ← WordCalc.wd_append, closedValue_wd, if_pos ((hc.append hw').append hv), tauL_wd,
      List.map_append, map_shift_map_shift, Nat.add_comm s.toNat p]
  rw [key, ← starL_starL (WordCalc.wd (c.map _) * _ * _), tauL_starL h, starL_mul, starL_mul,
    ← mul_assoc, h2, map_zero]

end Std

/-! ### Inserting boxes -/

/-- The part of a combination with `m` points above and none below. -/
def part (s : Bool) (m : ℕ) : V L →ₗ[ℂ] V L :=
  ofWords fun w => if Valid s m w 0 then WordCalc.wd w else 0

/-- A list of slices with `m` points above is its own part. -/
theorem part_wd_of_valid {m : ℕ} {w : List (Slice L)} (hw : Valid s m w 0) :
    part s m (WordCalc.wd w) = WordCalc.wd w :=
  (ofWords_wd _ _).trans (if_pos hw)

/-- A list of slices of another kind has no part with `m` points above. -/
theorem part_wd_of_not_valid {m : ℕ} {w : List (Slice L)} (hw : ¬ Valid s m w 0) :
    part s m (WordCalc.wd w) = 0 :=
  (ofWords_wd _ _).trans (if_neg hw)

/-- The part with `m` points above is a combination of such lists. -/
theorem part_mem_upper (m : ℕ) (a : V L) : part s m a ∈ Upper s m := by
  induction a using WordCalc.induction_wd with
  | zero => rw [map_zero]; exact zero_mem _
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | smul_wd c w =>
    rw [map_smul]
    refine Submodule.smul_mem _ c ?_
    by_cases hw : Valid s m w 0
    · rw [part_wd_of_valid hw]
      exact Submodule.subset_span ⟨w, hw, rfl⟩
    · rw [part_wd_of_not_valid hw]
      exact zero_mem _

/-- Closing the part with `m` points above by a list of slices. -/
theorem closedValue_mul_part (m : ℕ) (c : List (Slice L)) (a : V L) :
    closedValue Φ s (WordCalc.wd c * part s m a) =
      if Valid s 0 c m then closedValue Φ s (WordCalc.wd c * a) else 0 := by
  induction a using WordCalc.induction_wd with
  | zero => simp only [map_zero, mul_zero, ite_self]
  | add f g hf hg =>
    rw [map_add, mul_add, map_add, hf, hg, mul_add, map_add]
    split_ifs
    · rfl
    · exact add_zero 0
  | smul_wd r w =>
    rw [map_smul, mul_smul_comm, mul_smul_comm, map_smul, map_smul, ← WordCalc.wd_append]
    by_cases hw : Valid s m w 0
    · rw [part_wd_of_valid hw, ← WordCalc.wd_append]
      by_cases hc : Valid s 0 c m
      · rw [if_pos hc]
      · rw [if_neg hc, closedValue_of_not_valid, smul_zero]
        intro h0
        obtain ⟨n, h1, h2⟩ := h0.of_append
        exact hc (eq_of_valid h2 hw ▸ h1)
    · rw [part_wd_of_not_valid hw, mul_zero, map_zero, smul_zero]
      by_cases hc : Valid s 0 c m
      · rw [if_pos hc, closedValue_of_not_valid, smul_zero]
        intro h0
        obtain ⟨n, h1, h2⟩ := h0.of_append
        have := valid_sum_eq hc
        have := valid_sum_eq h1
        exact hw (by rwa [show m = n by omega])
      · rw [if_neg hc]

/-- The parts of a negligible combination are negligible. -/
theorem part_mem_negligible (m : ℕ) {a : V L} (ha : a ∈ Negligible Φ s) :
    part s m a ∈ Negligible Φ s :=
  mem_negligible fun c => by rw [closedValue_mul_part, ha, ite_self]

/-- The combinations of lists of slices without points below. -/
def Uppers (s : Bool) : Submodule ℂ (V L) :=
  Submodule.span ℂ {a | ∃ (m : ℕ) (w : List (Slice L)), Valid s m w 0 ∧ WordCalc.wd w = a}

/-- Linear maps that agree on the lists of slices agree on their combinations. -/
theorem eqOn_uppers {M : Type*} [AddCommMonoid M] [Module ℂ M] {f g : V L →ₗ[ℂ] M}
    (hfg : ∀ (m : ℕ) (w : List (Slice L)), Valid s m w 0 →
      f (WordCalc.wd w) = g (WordCalc.wd w)) {a : V L} (ha : a ∈ Uppers s) : f a = g a :=
  LinearMap.eqOn_span (by rintro _ ⟨m, w, hw, rfl⟩; exact hfg m w hw) ha

variable (Φ s) in
/-- Every box is represented by lists of slices without points below. -/
theorem exists_section : ∃ σ : Boxes Φ s →ₗ[ℂ] V L, ∀ x, σ x ∈ Uppers s ∧
    Submodule.Quotient.mk (σ x) = x := by
  have hsurj : Function.Surjective
      ((Negligible Φ s).mkQ ∘ₗ (Uppers (L := L) s).subtype) := by
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    induction a using WordCalc.induction_wd with
    | zero => exact ⟨0, rfl⟩
    | add f g hf hg =>
      obtain ⟨f', hf⟩ := hf
      obtain ⟨g', hg⟩ := hg
      exact ⟨f' + g', by rw [map_add, hf, hg]; rfl⟩
    | smul_wd c w =>
      by_cases hw : ∃ m, Valid s m w 0
      · obtain ⟨m, hw⟩ := hw
        exact ⟨c • ⟨WordCalc.wd w, Submodule.subset_span ⟨m, w, hw, rfl⟩⟩, rfl⟩
      · refine ⟨0, ?_⟩
        rw [map_zero]
        refine ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem _ c
          (mem_negligible fun v => ?_))).symm
        rw [← WordCalc.wd_append, closedValue_of_not_valid]
        exact fun h0 => hw (h0.of_append.imp fun _ => And.right)
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.2 hsurj)
  exact ⟨(Uppers s).subtype ∘ₗ g, fun x => ⟨(g x).2, LinearMap.congr_fun hg x⟩⟩

section Std

variable [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}

/-- Inserting a negligible combination gives a negligible one. -/
theorem insert_mem_negligible (h : Std Φ δ) {t : Bool} {p m : ℕ} (ht : shade s p = t) {a : V L}
    (ha : a ∈ Uppers t) (h0 : a ∈ Negligible Φ t) {v : List (Slice L)} (hv : Valid s m v 0)
    (hp : p ≤ m) : shiftL p a * WordCalc.wd v ∈ Negligible Φ s := by
  refine mem_negligible fun c => ?_
  -- the values that appear, as a linear map
  let F : V L →ₗ[ℂ] ℂ := (closedValue Φ s).comp ((LinearMap.mulRight ℂ (WordCalc.wd v)).comp
    ((LinearMap.mulLeft ℂ (WordCalc.wd c)).comp (shiftL p)))
  have hF : ∀ b, F b = closedValue Φ s (WordCalc.wd c * shiftL p b * WordCalc.wd v) := fun _ => rfl
  clear_value F
  have key : ∀ {i : ℕ} {u : List (Slice L)}, Valid t i u 0 → ¬ Valid s 0 c (m + i) →
      F (WordCalc.wd u) = 0 := by
    intro i u hu hc
    rw [hF, shiftL_wd, mul_assoc, ← WordCalc.wd_append, ← WordCalc.wd_append,
      closedValue_of_not_valid]
    intro h1
    obtain ⟨n, h2, h3⟩ := h1.of_append
    have hu' := (show Valid (shade s p) i u 0 by rw [ht]; exact hu).shift (m - p)
    have := eq_of_valid h3 ((hu'.cast (a' := m + i) (b' := m) (by omega) (by omega)).append hv)
    exact hc (by rwa [← this])
  rw [← mul_assoc, ← hF]
  by_cases hc : ∃ j, Valid s 0 c (m + j)
  · obtain ⟨j, hc⟩ := hc
    have e : F a = (F ∘ₗ part t j) a := by
      refine eqOn_uppers (fun i u hu => ?_) ha
      rw [LinearMap.comp_apply]
      by_cases hij : Valid t j u 0
      · rw [part_wd_of_valid hij]
      · rw [part_wd_of_not_valid hij, map_zero, key hu]
        intro h1
        have := valid_sum_eq hc
        have := valid_sum_eq h1
        exact hij (by rwa [show j = i by omega])
    rw [e, LinearMap.comp_apply, hF]
    exact closedValue_insert h ht (part_mem_upper j a) (part_mem_negligible j h0 _) hc hv hp
  · exact eqOn_uppers (g := 0) (fun i u hu => key hu fun h1 => hc ⟨i, h1⟩) ha

end Std

variable (Φ s) in
/-- A box may be represented by lists of slices and put on top of another one. -/
theorem exists_insertBox (t : Bool) (p : ℕ) : ∃ f : Boxes Φ t →ₗ[ℂ] Boxes Φ s →ₗ[ℂ] Boxes Φ s,
    ∀ x, f x = put Φ s (shiftL p ((exists_section Φ t).choose x)) :=
  ⟨put Φ s ∘ₗ shiftL p ∘ₗ (exists_section Φ t).choose, fun _ => rfl⟩

/-- Insertion of a box between the points `p - 1` and `p` of another one. -/
def insertBox {t : Bool} (p : ℕ) : Boxes Φ t →ₗ[ℂ] Boxes Φ s →ₗ[ℂ] Boxes Φ s :=
  (exists_insertBox Φ s t p).choose

section Std

variable [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}

/-- Insertion on lists of slices. -/
theorem insertBox_boxOf (h : Std Φ δ) {t : Bool} {p m j : ℕ} (ht : shade s p = t)
    {u v : List (Slice L)} (hu : Valid t j u 0) (hv : Valid s m v 0) (hp : p ≤ m) :
    insertBox p (boxOf Φ t u) (boxOf Φ s v) = boxOf Φ s (u.map (Slice.shift p) ++ v) := by
  obtain ⟨hσ, hσ'⟩ := (exists_section Φ t).choose_spec (boxOf Φ t u)
  have h0 := (Submodule.Quotient.eq _).1 hσ'
  have hm := Submodule.sub_mem _ hσ (Submodule.subset_span ⟨j, u, hu, rfl⟩)
  have key := insert_mem_negligible h ht hm h0 hv hp
  rw [insertBox, (exists_insertBox Φ s t p).choose_spec]
  refine (put_mk _ _).trans ((Submodule.Quotient.eq _).2 ?_)
  rwa [map_sub, sub_mul, shiftL_wd, ← WordCalc.wd_append] at key

end Std

/-! ### The graded pieces -/

variable (Φ s) in
/-- The boxes with `m` points. -/
def gr (m : ℕ) : Submodule ℂ (Boxes Φ s) :=
  Submodule.span ℂ {y | ∃ w : List (Slice L), Valid s m w 0 ∧ boxOf Φ s w = y}

/-- A list of slices with `m` points above is a box with `m` points. -/
theorem boxOf_mem_gr {m : ℕ} {w : List (Slice L)} (hw : Valid s m w 0) : boxOf Φ s w ∈ gr Φ s m :=
  Submodule.subset_span ⟨w, hw, rfl⟩

/-- Semilinear maps that agree on lists of slices agree on the boxes with `m` points. -/
theorem eqOn_gr {σ : ℂ →+* ℂ} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {f g : Boxes Φ s →ₛₗ[σ] M} {m : ℕ}
    (hfg : ∀ w : List (Slice L), Valid s m w 0 → f (boxOf Φ s w) = g (boxOf Φ s w))
    {y : Boxes Φ s} (hy : y ∈ gr Φ s m) : f y = g y :=
  LinearMap.eqOn_span (by rintro _ ⟨w, hw, rfl⟩; exact hfg w hw) hy

/-- Bilinear maps that agree on lists of slices agree on boxes. -/
theorem eqOn_gr₂ {M : Type*} [AddCommMonoid M] [Module ℂ M] {t : Bool}
    {f g : Boxes Φ t →ₗ[ℂ] Boxes Φ s →ₗ[ℂ] M} {j m : ℕ}
    (hfg : ∀ u v : List (Slice L), Valid t j u 0 → Valid s m v 0 →
      f (boxOf Φ t u) (boxOf Φ s v) = g (boxOf Φ t u) (boxOf Φ s v))
    {x : Boxes Φ t} (hx : x ∈ gr Φ t j) {y : Boxes Φ s} (hy : y ∈ gr Φ s m) : f x y = g x y :=
  eqOn_gr (f := f.flip y) (g := g.flip y)
    (fun u hu => eqOn_gr (fun v hv => hfg u v hu hv) hy) hx

/-- A semilinear map that sends lists of slices to boxes with `n` points does so with all boxes
with `m` points. -/
theorem map_mem_gr {σ : ℂ →+* ℂ} [RingHomSurjective σ] {t : Bool} {f : Boxes Φ s →ₛₗ[σ] Boxes Φ t}
    {m n : ℕ} (hf : ∀ w : List (Slice L), Valid s m w 0 → f (boxOf Φ s w) ∈ gr Φ t n)
    {y : Boxes Φ s} (hy : y ∈ gr Φ s m) : f y ∈ gr Φ t n := by
  have h : gr Φ s m ≤ (gr Φ t n).comap f :=
    Submodule.span_le.2 (by rintro _ ⟨w, hw, rfl⟩; exact hf w hw)
  exact h hy

/-! ### Reflection -/

/-- Strings on the left of a list are strings on the right of the half-turned list, and
conversely. -/
theorem halfTurnWord_shift {a b : ℕ} {t t' : List (Slice L)} (h : Valid s a t b)
    (ht : IsotopicB (shade s b) b a (halfTurnWord a b t) t') (p q : ℕ) :
    IsotopicB (shade s (b + q)) (b + q + p) (a + q + p)
      (halfTurnWord (a + q + p) (b + q + p) (t.map (Slice.shift p))) (t'.map (Slice.shift q)) := by
  induction p with
  | zero =>
    rw [map_shift_zero]
    induction q with
    | zero => rwa [map_shift_zero]
    | succ q ih =>
      have e : (t'.map (Slice.shift q)).map (Slice.shift 1) = t'.map (Slice.shift (q + 1)) := by
        rw [map_shift_map_shift, Nat.add_comm]
      rw [← e]
      exact (IsotopicB.halfTurnWord_add_one (h.add_right q)).trans ih.shift_one
  | succ p ih =>
    have e : (t.map (Slice.shift p)).map (Slice.shift 1) = t.map (Slice.shift (p + 1)) := by
      rw [map_shift_map_shift, Nat.add_comm]
    have hs : ∀ n, shade (shade s p) (n + p) = shade s n := by
      intro n
      induction n with
      | zero => rw [Nat.zero_add, shade_shade]; rfl
      | succ n ih =>
        rw [Nat.add_right_comm]
        exact congrArg (fun x => !x) ih
    have h1 := IsotopicB.halfTurnWord_shift_one ((h.add_right q).shift_left p)
    rw [hs, e] at h1
    exact h1.trans ih.add_one

/-- The half-turn of a list of slices without points above. -/
theorem halfTurnWord_zero (m : ℕ) (t : List (Slice L)) :
    halfTurnWord 0 m t = t.map (Slice.shift m) ++ nestCups m := rfl

/-- A list of slices without points above, turned half-way, has no points below. -/
theorem valid_halfTurn {m : ℕ} {t : List (Slice L)} (ht : Valid s 0 t m) :
    Valid s m (halfTurnWord 0 m t) 0 := by
  have h := valid_halfTurnWord ht
  rwa [← ht.shade_eq s] at h

/-- The number of points below a list of slices is determined by the list and the number of
points above. -/
theorem eq_of_valid' {m n n' : ℕ} {t t' : Bool} {w : List (Slice L)} (h : Valid t m w n)
    (h' : Valid t' m w n') : n = n' := by
  have := valid_sum_eq h
  have := valid_sum_eq h'
  omega

/-- The half-turn of the lists of slices without points above. -/
def halfTurn (s : Bool) : V L →ₗ[ℂ] V L :=
  ofWords fun t => if Valid s 0 t (deg t) then WordCalc.wd (halfTurnWord 0 (deg t) t) else 0

/-- The half-turn of a list of slices. -/
theorem halfTurn_wd {m : ℕ} {t : List (Slice L)} (ht : Valid s 0 t m) :
    halfTurn s (WordCalc.wd t) = WordCalc.wd (halfTurnWord 0 m t) := by
  obtain rfl : deg t = m := deg_of_valid ht
  exact (ofWords_wd _ _).trans (if_pos ht)

section Std

variable [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}

/-- The reflected list has the conjugate value. -/
theorem closedValue_starWord (h : Std Φ δ) (w : List (Slice L)) :
    closedValue Φ s (WordCalc.wd (starWord w)) =
      starRingEnd ℂ (closedValue Φ s (WordCalc.wd w)) := by
  by_cases hw : Valid s 0 w 0
  · rw [closedValue_wd, closedValue_wd, if_pos hw, if_pos hw.star, ← tau_starWord h,
      GJS.starWord_map_shift]
  · rw [closedValue_of_not_valid hw, closedValue_of_not_valid, map_zero]
    intro hw'
    exact hw (by simpa only [starWord_involutive] using hw'.star)

/-- Closing the half-turned reflection of a list of slices. -/
theorem closedValue_mul_halfTurn (h : Std Φ δ) (c w : List (Slice L)) :
    closedValue Φ s (WordCalc.wd c * halfTurn s (WordCalc.wd (starWord w))) =
      starRingEnd ℂ (if Valid s 0 c (deg c) then
        closedValue Φ s (WordCalc.wd (nestCaps (deg c) ++ starWord c ++ w)) else 0) := by
  have hcap : ∀ {m : ℕ}, Valid s 0 c m →
      Valid s 0 (nestCaps m ++ starWord c) m := fun {m} hc =>
    (valid_nestCaps s 0 m).append ((hc.star.add_right m).cast (by omega) (by omega))
  by_cases hw : ∃ m, Valid s m w 0
  · obtain ⟨m, hw⟩ := hw
    rw [halfTurn_wd hw.star, ← WordCalc.wd_append]
    by_cases hc : Valid s 0 c m
    · rw [deg_of_valid hc, Nat.sub_zero, if_pos hc, ← closedValue_starWord h]
      have hv : Valid s 0 ([] ++ (c.map (Slice.shift 0) ++ (starWord w).map (Slice.shift m)) ++
          nestCups m) 0 := by
        have := hc.append (valid_halfTurn hw.star)
        simpa only [halfTurnWord_zero, List.nil_append, map_shift_zero, List.append_assoc]
          using this
      have hi := IsotopicB.interchange c hc (starWord w) 0 m 0 (Nat.zero_add m).symm rfl [] _ hv
      have := closedValue_isotopic (Φ := Φ) h hi
      simpa only [halfTurnWord_zero, List.nil_append, map_shift_zero, List.append_assoc,
        starWord_append, starWord_involutive, starWord_nestCaps] using this
    · rw [closedValue_of_not_valid]
      · split_ifs with hc'
        · rw [closedValue_of_not_valid, map_zero]
          intro h0
          obtain ⟨n, h1, h2⟩ := h0.of_append
          have e1 := eq_of_valid' h1 (hcap hc')
          have e2 := eq_of_valid h2 hw
          exact hc (by rwa [← e2, e1])
        · rw [map_zero]
      · intro h0
        obtain ⟨n, h1, h2⟩ := h0.of_append
        exact hc (eq_of_valid h2 (valid_halfTurn hw.star) ▸ h1)
  · have ht : halfTurn s (WordCalc.wd (starWord w)) = 0 := by
      refine (ofWords_wd _ _).trans (if_neg fun h0 => hw ⟨deg (starWord w), ?_⟩)
      simpa only [starWord_involutive] using h0.star
    rw [ht, mul_zero, map_zero]
    split_ifs with hc'
    · rw [closedValue_of_not_valid, map_zero]
      exact fun h0 => hw (h0.of_append.imp fun _ => And.right)
    · rw [map_zero]

/-- The half-turned reflection of a negligible combination is negligible. -/
theorem halfTurn_starL_mem_negligible (h : Std Φ δ) {a : V L} (ha : a ∈ Negligible Φ s) :
    halfTurn s (starL a) ∈ Negligible Φ s := by
  refine mem_negligible fun c => ?_
  have key : ∀ b : V L, closedValue Φ s (WordCalc.wd c * halfTurn s (starL b)) =
      starRingEnd ℂ (if Valid s 0 c (deg c) then
        closedValue Φ s (WordCalc.wd (nestCaps (deg c) ++ starWord c) * b) else 0) := by
    intro b
    induction b using WordCalc.induction_wd with
    | zero => simp only [starL_zero, map_zero, mul_zero, ite_self]
    | add f g hf hg =>
      rw [starL_add, map_add, mul_add, map_add, hf, hg]
      split_ifs
      · rw [mul_add, map_add, map_add]
      · rw [map_zero, add_zero]
    | smul_wd r w =>
      rw [starL_smul, map_smul, mul_smul_comm, map_smul, starL_wd, closedValue_mul_halfTurn h,
        mul_smul_comm, map_smul, ← WordCalc.wd_append, smul_eq_mul, ← map_mul, smul_eq_mul,
        mul_ite, mul_zero]
  rw [key, ha, ite_self, map_zero]

/-- The reflection of boxes in a vertical line, with adjoint labels. -/
def adjoint (h : Std Φ δ) : Boxes Φ s →ₗ⋆[ℂ] Boxes Φ s :=
  (Negligible Φ s).liftQ
    { toFun := fun a => Submodule.Quotient.mk (halfTurn s (starL a))
      map_add' := fun a b => by rw [starL_add, map_add]; rfl
      map_smul' := fun r a => by rw [starL_smul, map_smul]; rfl }
    fun _ ha => (Submodule.Quotient.mk_eq_zero _).2 (halfTurn_starL_mem_negligible h ha)

/-- The reflection of a list of slices is its half-turned adjoint. -/
theorem adjoint_boxOf (h : Std Φ δ) {m : ℕ} {w : List (Slice L)} (hw : Valid s m w 0) :
    adjoint h (boxOf Φ s w) = boxOf Φ s (halfTurnWord 0 m (starWord w)) :=
  congrArg Submodule.Quotient.mk (by rw [starL_wd, halfTurn_wd hw.star])

end Std

end SharedLemmas.PresentedBoxes

end
