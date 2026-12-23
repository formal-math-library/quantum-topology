/-
The dual of a planar algebra, after V. F. R. Jones, Planar algebras I, section 3.2.
-/
import Canon.Lemmas.Checks.PlanarAlgebra.StraightStrings
import Canon.Lemmas.Checks.PlanarAlgebra.TangleOperation
import Canon.Lemmas.PlanarAlgebra.PresentationOfHom
import Canon.Lemmas.PlanarAlgebra.ThroughString
import Canon.Lemmas.PlanarAlgebra.TraceBasics

/-!
# The dual of a planar algebra

In a planar algebra presented on itself, the elements whose first string is straight are the
levels of another planar algebra, its dual.  A tangle whose boxes carry such elements is put on
the right of a straight string; as this exchanges the shading, the first string of each box is
closed around the left, and the value is divided by a closed loop for each box.

## Main definitions and results

* `PlanarAlgebraB.Dual.tilde`: the tangle that a tangle of the dual becomes.
* `PlanarAlgebraB.Dual.exists_presentation`: the dual is a general planar algebra.
* `PlanarAlgebraB.Dual.isPlanar`: the dual is a planar algebra, with the loop parameters exchanged.
-/

namespace PlanarAlgebraB

open Checks.PlanarAlgebra

universe u v w

namespace Dual

variable {L : ℕ → Type u} {N : ℕ → Type v}

/-! ### Tangles beside straight strings, whatever the shading -/

/-- Isotopic lists stay isotopic when moved to the right among straight strings. -/
theorem isotopic_map_shift {s : Bool} {i a b : ℕ} {t t' : List (Slice L)}
    (h : IsotopicB (shade s i) a b t t') (r : ℕ) :
    IsotopicB s (i + a + r) (i + b + r) (t.map (Slice.shift i)) (t'.map (Slice.shift i)) := by
  induction h with
  | rel x y h => exact Relation.EqvGen.rel _ _ ⟨h.1.shift r, h.2.1.shift r, h.2.2.map_shift i⟩
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- A tangle among straight strings makes a full turn, whatever the shading. -/
theorem isotopic_turn_right {s : Bool} {i j r : ℕ} {t : List (Slice L)}
    (ht : Valid (shade s i) j t j) :
    IsotopicB s (i + j + r) (i + j + r) ((nestCaps (j + j)).map (Slice.shift (i + j)) ++
      t.map (Slice.shift (i + (j + j))) ++ (nestCups (j + j)).map (Slice.shift i))
      (t.map (Slice.shift i)) := by
  have e : halfTurnWord j j (halfTurnWord j j t) =
      (nestCaps (j + j)).map (Slice.shift j) ++ t.map (Slice.shift (j + j)) ++
        nestCups (j + j) := by
    simp only [halfTurnWord, nestCaps_add, nestCups_add, List.map_append,
      map_shift_map_shift, List.append_assoc]
  have h := IsotopicB.turn_eq ht
  rw [e] at h
  have h' := isotopic_map_shift h r
  simpa only [List.map_append, map_shift_map_shift, List.nil_append, List.append_nil,
    List.append_assoc] using h'

/-- A tangle among straight strings makes a full turn the other way. -/
theorem isotopic_turn_left {s : Bool} {i j r : ℕ} {t : List (Slice L)}
    (ht : Valid (shade s i) j t j) :
    IsotopicB s (i + j + r) (i + j + r) ((nestCaps (j + j)).map (Slice.shift i) ++
      t.map (Slice.shift (i + (j + j))) ++ (nestCups (j + j)).map (Slice.shift (i + j)))
      (t.map (Slice.shift i)) := by
  let _ : ∀ k, InvolutiveStar (L k) := fun _ => { star := id, star_involutive := fun _ => rfl }
  have h := (isotopic_turn_right (r := r)
    (starWord_involutive t ▸ ht.star : Valid (shade s i) j (starWord t) j)).reflect
  simpa only [starWord_append, starWord_map_shift, starWord_nestCaps, starWord_nestCups,
    starWord_involutive, List.append_assoc] using h

/-- Lists that fit between shaded regions may be put into the boxes of a list when the shading is
exchanged. -/
theorem valid_substitute {t : ∀ k, N k → List (Slice L)} (ht : ∀ k n, Valid true k (t k n) k)
    {s : Bool} {a b : ℕ} {w : List (Slice N)} (hw : Valid s a w b) :
    Valid (!s) a (substitute t w) b := by
  induction w generalizing a with
  | nil => exact hw
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := hw
    rw [substitute, List.flatMap_cons]
    refine Valid.append ?_ (ih hw)
    obtain ⟨p, (_ | _) | ⟨m, n⟩⟩ := g
    · exact ⟨hg, rfl⟩
    · exact ⟨hg, rfl⟩
    · have hpm : p + m ≤ a := hg.1
      have hs : shade (!s) p = true := (shade_not s p).trans (congrArg Bool.not hg.2)
      have h := Valid.shift (s := !s) (i := p) (hs ▸ ht m n) (a - (p + m))
      change Valid (!s) a ((t m n).map (Slice.shift p)) (a - m + m)
      rwa [show a - m + m = a by omega, ← show p + m + (a - (p + m)) = a by omega]

/-- A slice that fits is replaced by a list that fits on the same strings. -/
theorem valid_substituteSlice {t : ∀ k, N k → List (Slice L)} (ht : ∀ k n, Valid true k (t k n) k)
    {a : ℕ} {g : Slice N} (hg : g.Fits false a) :
    Valid true (g.pos + g.top) (substituteSlice t g) (g.pos + g.bot) := by
  have h := valid_substitute ht (a := g.pos + g.top) (b := g.pos + g.bot) (w := [g])
    ⟨hg.of_le le_rfl, by
      show g.pos + g.top - g.top + g.bot = g.pos + g.bot
      rw [Nat.add_sub_cancel]⟩
  rwa [substitute, List.flatMap_singleton] at h

/-- What takes the place of a slice moves with it. -/
theorem substituteSlice_add (t : ∀ k, N k → List (Slice L)) (p q : ℕ) (κ : Bool ⊕ Sigma N) :
    substituteSlice t (p + q, κ) = (substituteSlice t (q, κ)).map (Slice.shift p) := by
  rcases κ with c | x
  · rfl
  · exact (map_shift_map_shift _ _ _).symm

/-- What takes the place of a list moves with it. -/
theorem substitute_map_shift (t : ∀ k, N k → List (Slice L)) (p : ℕ) (w : List (Slice N)) :
    substitute t (w.map (Slice.shift p)) = (substitute t w).map (Slice.shift p) := by
  rw [substitute, substitute, List.flatMap_map, List.map_flatMap]
  exact congrArg (List.flatMap · w) (funext fun g => substituteSlice_add t p g.1 g.2)

/-- The labels of a list do not change when it moves. -/
theorem boxLabels_map_shift (p : ℕ) (w : List (Slice L)) :
    boxLabels (w.map (Slice.shift p)) = boxLabels w := by
  rw [boxLabels, boxLabels, List.filterMap_map]
  rfl

/-- Caps and cups are kept. -/
theorem flatMap_map_inl (t : ∀ k, N k → List (Slice L)) (c : Bool) (f : ℕ → ℕ) (l : List ℕ) :
    (l.map fun x => ((f x, Sum.inl c) : Slice N)).flatMap (substituteSlice t) =
      l.map fun x => ((f x, Sum.inl c) : Slice L) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.flatMap_cons, ih]; rfl

/-- Putting lists into the boxes respects isotopies. -/
theorem isotopic_substitute {t : ∀ k, N k → List (Slice L)} (ht : ∀ k n, Valid true k (t k n) k)
    {a b : ℕ} {w w' : List (Slice N)} (h : IsotopicB false a b w w') :
    IsotopicB true a b (substitute t w) (substitute t w') := by
  induction h with
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  | rel x y h =>
    obtain ⟨hx, -, u, v, l, l', rfl, rfl, hs⟩ := h
    have ex := valid_substitute ht hx
    obtain ⟨c', hul, hv⟩ := hx.of_append
    obtain ⟨c, hu, hl⟩ := hul.of_append
    simp only [substitute, List.flatMap_append] at ex ⊢
    rcases hs with ⟨hl', rfl⟩ | ⟨⟨p, κ'⟩, κ, d, rfl, rfl⟩ | ⟨i, k, x, -, rfl, hr⟩
    · rw [List.flatMap_nil, List.append_nil]
      refine IsotopicB.of_snake ?_ ex
      obtain ⟨i, rfl | rfl⟩ := hl'
      exacts [⟨i, Or.inl rfl⟩, ⟨i, Or.inr rfl⟩]
    · have e₁ : [((p, κ') : Slice N), (Slice.pos ((p, κ') : Slice N) +
          Slice.bot ((p, κ') : Slice N) + d, κ)].flatMap (substituteSlice t) =
          substituteSlice t (p, κ') ++
            (substituteSlice t (d, κ)).map (Slice.shift (p + Slice.bot ((p, κ') : Slice N))) := by
        rw [List.flatMap_cons, List.flatMap_singleton, substituteSlice_add]
        rfl
      have e₂ : [((Slice.pos ((p, κ') : Slice N) + Slice.top ((p, κ') : Slice N) + d, κ) : Slice N),
          (p, κ')].flatMap (substituteSlice t) =
          (substituteSlice t (d, κ)).map (Slice.shift (p + Slice.top ((p, κ') : Slice N))) ++
            substituteSlice t (p, κ') := by
        rw [List.flatMap_cons, List.flatMap_singleton, substituteSlice_add]
        rfl
      rw [e₁] at ex ⊢
      rw [e₂]
      exact IsotopicB.block_up_list _ (valid_substituteSlice ht hl.1) _ _ _ ex
    · have hl' : (i + k ≤ c ∧ shade false i = false) ∧ c - k + k = c' := hl
      obtain rfl : c = c' := by omega
      have hs : shade true i = true := (shade_not false i).trans (congrArg Bool.not hl'.1.2)
      have hx : Valid (shade true i) k (t k x) k := by rw [hs]; exact ht k x
      have hc : i + k + (c - (i + k)) = c := by omega
      refine ((?_ : IsotopicB true c c _ _).append_left (valid_substitute ht hu)).append_right
        (valid_substitute ht hv)
      rcases hr with rfl | rfl
      · have h := (isotopic_turn_left (r := c - (i + k)) hx).symm
        rw [hc] at h
        simp only [Slice.cap, Slice.cup, List.flatMap_append, List.flatMap_cons, flatMap_map_inl]
        simpa [nestCaps, nestCups, substituteSlice, Slice.box, Slice.cap, Slice.cup, Slice.shift,
          Function.comp_def] using h
      · have h := (isotopic_turn_right (r := c - (i + k)) hx).symm
        rw [hc] at h
        simp only [Slice.cap, Slice.cup, List.flatMap_append, List.flatMap_cons, flatMap_map_inl]
        simpa [nestCaps, nestCups, substituteSlice, Slice.box, Slice.cap, Slice.cup, Slice.shift,
          Function.comp_def] using h

/-! ### The levels of the dual -/

section Levels

variable {K : Type w} [Field K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)} {Φ : Presentation K L P incl}

/-- The value of a list on the right of a straight string has a straight first string. -/
theorem wordValue_map_shift_mem {k : ℕ} {r : List (Slice L)} (hr : Valid true k r k) :
    Φ.wordValue (k + 1) (r.map (Slice.shift 1)) ∈ Φ.straight 1 (k + 1) := by
  rw [Φ.wordValue_of_valid (hr.shift_left 1)]
  exact Algebra.subset_adjoin ⟨_, hr.shift_left 1, fun p hp => (passWord_map_shift r hr).1 hp, rfl⟩

/-- In a planar algebra the elements whose first string is straight are the combinations of the
tangles on the right of a straight string. -/
theorem mem_span_wordValue (hΦ : Φ.IsPlanar) {k : ℕ} {y : P (k + 1)}
    (hy : y ∈ Φ.straight 1 (k + 1)) :
    y ∈ Submodule.span K {y | ∃ r : List (Slice L), Valid true k r k ∧
      Φ.wordValue (k + 1) (r.map (Slice.shift 1)) = y} := by
  let S : Submonoid (P (k + 1)) :=
    { carrier := {y | ∃ r : List (Slice L), Valid true k r k ∧
        Φ.wordValue (k + 1) (r.map (Slice.shift 1)) = y}
      one_mem' := ⟨[], rfl, Φ.wordValue_nil _⟩
      mul_mem' := by
        rintro _ _ ⟨r, hr, rfl⟩ ⟨r', hr', rfl⟩
        exact ⟨r ++ r', hr.append hr', by
          rw [List.map_append, Φ.wordValue_append (hr.shift_left 1) (hr'.shift_left 1)]⟩ }
  have h : Φ.straight 1 (k + 1) ≤ Algebra.adjoin K (S : Set (P (k + 1))) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨w, hw, hp, rfl⟩
    obtain ⟨wL, wR, n, n', hn, hn', hL, hR, iso⟩ :=
      IsotopicB.exists_split w hw (Nat.succ_pos k) (hp 0 Nat.zero_lt_one)
    obtain rfl : n = k := by omega
    obtain rfl : n' = n := by omega
    have h₁ : Valid false (n' + 1) ([] ++ wL.map (Slice.shift 0) ++ wR.map (Slice.shift 1))
        (n' + 1) := by
      rw [map_shift_zero]
      exact (iso.valid_iff).1 hw
    have h₂ := Presentation.IsPlanar.toFun_ofWord_network hΦ (k := n' + 1) (c := n' + 1) (i := 0)
      rfl (u := []) (v := wR.map (Slice.shift 1)) (n := wL) rfl (hR.shift_left 1) (Nat.zero_le _)
      hL h₁
    rw [← Φ.wordValue_of_valid, ← Φ.wordValue_of_valid, map_shift_zero] at h₂
    rw [← Φ.wordValue_of_valid, Φ.wordValue_eq_of_isotopic iso]
    have hR' : Φ.wordValue (n' + 1) (wR.map (Slice.shift 1)) ∈ (S : Set (P (n' + 1))) :=
      ⟨wR, hR, rfl⟩
    exact h₂ ▸ Subalgebra.smul_mem _ (Algebra.subset_adjoin hR') _
  have h' := h hy
  rwa [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at h'

end Levels

/-! ### The dual -/

section Dual

variable {K : Type w} [Field K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)} (Φ : Presentation K P P incl)

/-- The levels of the dual: the elements whose first string is straight. -/
abbrev Level (k : ℕ) : Type v :=
  Φ.straight 1 (k + 1)

/-- What a box of the dual becomes: the box of the element that is its label, with the first string
closed around the left. -/
def block (k : ℕ) (y : Level Φ k) : List (Slice P) :=
  [Slice.cap 0, Slice.box 1 (y : P (k + 1)), Slice.cup 0]

/-- The tangle that a tangle of the dual becomes: a straight string on the left, and the box of an
element in the place of each box, with the first string closed around the left. -/
def tilde (w : List (Slice (Level Φ))) : List (Slice P) :=
  (substitute (block Φ) w).map (Slice.shift 1)

/-- The block of a label fits on the right of a shaded region. -/
theorem valid_block (k : ℕ) (y : Level Φ k) : Valid true k (block Φ k y) k := by
  refine ⟨Nat.zero_le k, ⟨?_, rfl⟩, ?_, ?_⟩
  · show 1 + (k + 1) ≤ k + 2
    omega
  · show 0 + 2 ≤ k - 0 + 2 - (k + 1) + (k + 1)
    omega
  · show k - 0 + 2 - (k + 1) + (k + 1) - 2 + 0 = k
    omega

variable {Φ}

/-- The tangle that a tangle of the dual becomes has one more string. -/
theorem valid_tilde {a b : ℕ} {w : List (Slice (Level Φ))} (hw : Valid false a w b) :
    Valid false (a + 1) (tilde Φ w) (b + 1) :=
  (valid_substitute (valid_block Φ) hw).shift_left 1

/-- Stacked tangles become stacked tangles. -/
theorem tilde_append (w w' : List (Slice (Level Φ))) :
    tilde Φ (w ++ w') = tilde Φ w ++ tilde Φ w' := by
  rw [tilde, substitute, List.flatMap_append, List.map_append]
  rfl

/-- A tangle among straight strings becomes a tangle among straight strings. -/
theorem tilde_map_shift (p : ℕ) (w : List (Slice (Level Φ))) :
    tilde Φ (w.map (Slice.shift p)) = (tilde Φ w).map (Slice.shift p) := by
  rw [tilde, tilde, substitute_map_shift, map_shift_map_shift, map_shift_map_shift, Nat.add_comm]

variable (Φ)

/-- The value in the dual of a tangle: the value of the tangle it becomes, divided by a closed loop
for each box. -/
noncomputable def value (k : ℕ) : TangleB (Level Φ) false k k →* Level Φ k where
  toFun := Quot.lift (fun w => ⟨(Φ.loopParameter true)⁻¹ ^ (boxLabels w.1).card •
      Φ.wordValue (k + 1) (tilde Φ w.1), Subalgebra.smul_mem _ (wordValue_map_shift_mem
        (valid_substitute (valid_block Φ) w.2)) _⟩) fun w w' h => Subtype.ext (by
    show _ • Φ.wordValue (k + 1) (tilde Φ w.1) = _ • Φ.wordValue (k + 1) (tilde Φ w'.1)
    rw [boxLabels_eq_of_step h, Φ.wordValue_eq_of_isotopic]
    have := isotopic_map_shift (s := false) (i := 1) (isotopic_substitute (valid_block Φ)
      (Relation.EqvGen.rel _ _ ⟨w.2, w'.2, h⟩ : IsotopicB false k k w.1 w'.1)) 0
    rwa [Nat.add_zero, Nat.add_comm] at this)
  map_one' := Subtype.ext (by
    show _ • Φ.wordValue (k + 1) [] = 1
    rw [Φ.wordValue_nil, boxLabels_nil, Multiset.card_zero, pow_zero, one_smul])
  map_mul' := by
    rintro ⟨w⟩ ⟨w'⟩
    refine Subtype.ext ?_
    show _ • Φ.wordValue (k + 1) (tilde Φ (w.1 ++ w'.1)) =
      (_ • Φ.wordValue (k + 1) (tilde Φ w.1)) * (_ • Φ.wordValue (k + 1) (tilde Φ w'.1))
    rw [tilde_append, Φ.wordValue_append (valid_tilde w.2) (valid_tilde w'.2), boxLabels_append,
      Multiset.card_add, pow_add, smul_mul_smul_comm]

variable {Φ}

/-- In a planar algebra, closing the first string around the left behind a new first string
multiplies an element whose first string is straight by a closed loop. -/
theorem apply_eq_smul (hΦ : Φ.IsPlanar) {k : ℕ} {F : P (k + 1) →ₗ[K] P (k + 1)}
    (hF : ∀ t : List (Slice P), Valid false (k + 1) t (k + 1) → F (Φ.wordValue (k + 1) t) =
      Φ.wordValue (k + 1) ([Slice.cap 1] ++ t.map (Slice.shift 2) ++ [Slice.cup 1]))
    {y : P (k + 1)} (hy : y ∈ Φ.straight 1 (k + 1)) : F y = Φ.loopParameter true • y := by
  have hy' := mem_span_wordValue hΦ hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨r, hr, rfl⟩ := hy
    have h₀ : Valid false (k + 1) ([Slice.cap 1] ++ (r.map (Slice.shift 1)).map (Slice.shift 2) ++
        [Slice.cup 1]) (k + 1) :=
      ⟨Nat.le_add_left 1 k, (valid_shift_two (hr.shift_left 1)).append ⟨Nat.le_add_left 3 k, rfl⟩⟩
    have h₁ : Valid false (k + 1) ([] ++ [Slice.cap 1, Slice.cup 1] ++ r.map (Slice.shift 1))
        (k + 1) :=
      Valid.append (b := k + 1) ⟨Nat.le_add_left 1 k, Nat.le_add_left 3 k, rfl⟩ (hr.shift_left 1)
    have h₂ := Presentation.IsPlanar.toFun_ofWord_loop hΦ (k := k + 1) (c := k + 1) (i := 1)
      (u := []) (v := r.map (Slice.shift 1)) rfl (hr.shift_left 1) (Nat.le_add_left 1 k) h₁
    rw [hF _ (hr.shift_left 1), Φ.wordValue_of_valid h₀, Φ.wordValue_of_valid (hr.shift_left 1)]
    exact (congrArg (fun T => Φ.toFun (k + 1) (MonoidAlgebra.of K _ T))
      (TangleB.capLeft_addStrandLeft (TangleB.ofWord r hr))).trans h₂
  | zero => rw [map_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, hx, smul_comm]

/-- The value of a box in the dual is its label. -/
theorem value_box (hΦ : Φ.IsPlanar)
    (hbox : ∀ k x, Φ.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x) {k : ℕ} (y : Level Φ k) :
    value Φ k (TangleB.box y) = y := by
  have hδ : Φ.loopParameter true ≠ 0 := Presentation.IsPlanar.loopParameter_ne_zero hΦ true
  obtain ⟨F, hF⟩ := Φ.exists_context (i := 2) (j := k + 1) (k := k + 1) (c := k + 3)
    (U := [Slice.cap 1]) (V := [Slice.cup 1]) ⟨Nat.le_add_left 1 k, rfl⟩ (by omega) rfl
    ⟨Nat.le_add_left 3 k, rfl⟩
  have hb : Valid false (k + 1) [Slice.box 0 (y : P (k + 1))] (k + 1) :=
    ⟨⟨Nat.le_of_eq (Nat.zero_add _), rfl⟩, by show k + 1 - (k + 1) + (k + 1) = k + 1; omega⟩
  refine Subtype.ext ?_
  have h := hF _ hb
  rw [Φ.wordValue_box, hbox, apply_eq_smul hΦ hF y.2] at h
  show (Φ.loopParameter true)⁻¹ ^ 1 • Φ.wordValue (k + 1) [Slice.cap 1, Slice.box 2 (y : P (k + 1)),
    Slice.cup 1] = y
  rw [pow_one, inv_smul_eq_iff₀ hδ]
  exact h.symm

/-- The inclusion of the levels of the dual. -/
def inclusion (k : ℕ) : Level Φ k →ₐ[K] Level Φ (k + 1) :=
  ((incl (k + 1)).comp (Φ.straight 1 (k + 1)).val).codRestrict (Φ.straight 1 (k + 2)) fun y => by
    have h : Φ.straight 1 (k + 1) ≤ (Φ.straight 1 (k + 2)).comap (incl (k + 1)) := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨w, hw, hp, rfl⟩
      exact Algebra.subset_adjoin ⟨w, hw.add_right 1, hp, Φ.map_addStrand _ (TangleB.ofWord w hw)⟩
    exact h y.2

/-- Lists above and below a place with an unshaded region on its left act linearly on the elements
whose first string is straight, when they become lists on the right of a straight string. -/
theorem exists_context (hΦ : Φ.IsPlanar) {j k c p : ℕ} {U V : List (Slice (Level Φ))}
    (hU : Valid false k U c) (hp : p + j ≤ c) (hs : shade false p = false)
    (hV : Valid false c V k) :
    ∃ F : Level Φ j →ₗ[K] Level Φ k, ∀ (y : Level Φ j) (t : List (Slice (Level Φ))),
      Valid false j t j → Φ.wordValue (j + 1) (tilde Φ t) = y →
        (F y : P (k + 1)) = Φ.wordValue (k + 1) (tilde Φ (U ++ t.map (Slice.shift p) ++ V)) := by
  obtain ⟨F, hF⟩ := Φ.exists_context (i := p) (j := j + 1) (k := k + 1) (c := c + 1)
    (valid_tilde hU) (by omega) hs (valid_tilde hV)
  have hs' : shade true p = true := (shade_not false p).trans (congrArg Bool.not hs)
  have hmem : ∀ y ∈ Φ.straight 1 (j + 1), F y ∈ Φ.straight 1 (k + 1) := fun y hy => by
    have hy' := mem_span_wordValue hΦ hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r, hr, rfl⟩ := hy
      have hr' : Valid true c (r.map (Slice.shift p)) c := by
        have h := Valid.shift (s := true) (i := p) (a := j) (b := j) (w := r) (by rwa [hs'])
          (c - (p + j))
        rwa [show p + j + (c - (p + j)) = c by omega] at h
      rw [hF _ (hr.shift_left 1)]
      have h := wordValue_map_shift_mem (Φ := Φ) (((valid_substitute (valid_block Φ) hU).append
        hr').append (valid_substitute (valid_block Φ) hV))
      rwa [List.map_append, List.map_append, map_shift_map_shift, Nat.add_comm 1 p,
        ← map_shift_map_shift] at h
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Subalgebra.smul_mem _ hx c
  refine ⟨{ toFun := fun y => ⟨F y, hmem y y.2⟩
            map_add' := fun x y => Subtype.ext (map_add F _ _)
            map_smul' := fun c x => Subtype.ext (map_smul F _ _) }, fun y t ht h => ?_⟩
  show F y = _
  rw [← h, hF _ (valid_tilde ht), tilde_append, tilde_append, tilde_map_shift]

/-- **The dual of a planar algebra** (Jones, Proposition 3.2.2).  Let a planar algebra be
presented on itself by a map that takes a box to its label.  The elements whose first string is
straight are a general planar algebra, presented on itself by the values in the dual. -/
theorem exists_presentation (hΦ : Φ.IsPlanar)
    (hbox : ∀ k x, Φ.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x) :
    ∃ Ψ : Presentation K (Level Φ) (Level Φ) inclusion, ∀ (k : ℕ) (T : TangleB (Level Φ) false k k),
      Ψ.toFun k (MonoidAlgebra.of K _ T) = value Φ k T := by
  refine Presentation.exists_of_monoidHom (value Φ) (fun k y => ?_) (fun k y y' h => ?_)
    (fun k T => ?_) fun j k A => ?_
  · refine ⟨MonoidAlgebra.single (TangleB.box y) 1, ?_⟩
    rw [MonoidAlgebra.lift_single, one_smul, value_box hΦ hbox]
  · exact Subtype.ext (Φ.incl_injective (k + 1) (congrArg Subtype.val h))
  · obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
    refine Subtype.ext ?_
    show (Φ.loopParameter true)⁻¹ ^ (boxLabels w).card • Φ.wordValue (k + 1 + 1) (tilde Φ w) =
      incl (k + 1) ((Φ.loopParameter true)⁻¹ ^ (boxLabels w).card • Φ.wordValue (k + 1) (tilde Φ w))
    rw [map_smul, Φ.wordValue_of_valid (valid_tilde hw), ← Φ.map_addStrand,
      Φ.wordValue_of_valid ((valid_tilde hw).add_right 1)]
    rfl
  · obtain ⟨U, V, p, c, hU, hp, hs, hV, hA⟩ := A.exists_act_eq_context
    obtain ⟨F, hF⟩ := exists_context hΦ hU hp hs hV
    refine ⟨(Φ.loopParameter true)⁻¹ ^ ((boxLabels U).card + (boxLabels V).card) • F, fun T => ?_⟩
    obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
    obtain ⟨h', e⟩ := hA t ht
    rw [e]
    have ht' : value Φ j (TangleB.ofWord t ht) = (Φ.loopParameter true)⁻¹ ^ (boxLabels t).card •
        (⟨Φ.wordValue (j + 1) (tilde Φ t), wordValue_map_shift_mem
          (valid_substitute (valid_block Φ) ht)⟩ : Level Φ j) := rfl
    refine Subtype.ext ?_
    show (Φ.loopParameter true)⁻¹ ^ (boxLabels (U ++ t.map (Slice.shift p) ++ V)).card •
      Φ.wordValue (k + 1) (tilde Φ (U ++ t.map (Slice.shift p) ++ V)) = _
    rw [LinearMap.smul_apply, ht', map_smul, smul_smul, ← pow_add, Subalgebra.coe_smul,
      hF _ t ht rfl, boxLabels_append, boxLabels_append, Multiset.card_add, Multiset.card_add,
      boxLabels_map_shift]
    congr 2
    omega

/-- The value of a closed loop beside straight strings. -/
theorem wordValue_loop (hΦ : Φ.IsPlanar) {k i : ℕ} (hi : i ≤ k) :
    Φ.wordValue k [Slice.cap i, Slice.cup i] = Φ.loopParameter (shade false i) • 1 := by
  have hv : Valid (L := P) false k ([] ++ [Slice.cap i, Slice.cup i] ++ []) k :=
    ⟨hi, Nat.add_le_add_right hi 2, rfl⟩
  exact (Φ.wordValue_of_valid hv).trans ((Presentation.IsPlanar.toFun_ofWord_loop hΦ (u := [])
    (v := []) rfl rfl hi hv).trans (congrArg _ (Φ.toFun_of_one k)))

/-- The value in the dual of a closed network on the right of a straight string is a scalar. -/
theorem value_addStrandLeft (hΦ : Φ.IsPlanar) {w : List (Slice (Level Φ))} (hw : Valid true 0 w 0) :
    value Φ 1 (TangleB.ofWord w hw).addStrandLeft = algebraMap K _
      ((Φ.loopParameter true)⁻¹ ^ (boxLabels w).card * Φ.partitionFunction false
        (MonoidAlgebra.of K _ (TangleB.ofWord _ (valid_substitute (valid_block Φ) hw)))) := by
  have e : tilde Φ (w.map (Slice.shift 1)) = (substitute (block Φ) w).map (Slice.shift 2) := by
    rw [tilde_map_shift, tilde, map_shift_map_shift]
  have h₁ : Valid false 2 ([] ++ (substitute (block Φ) w).map (Slice.shift 2) ++ []) 2 := by
    rw [List.append_nil, List.nil_append, ← e]
    exact valid_tilde (hw.shift_left 1)
  have h₂ := Presentation.IsPlanar.toFun_ofWord_network hΦ (k := 2) (c := 2) (i := 2) (s := false)
    rfl (u := []) (v := []) rfl rfl le_rfl (valid_substitute (valid_block Φ) hw) h₁
  rw [← Φ.wordValue_of_valid, ← Φ.wordValue_of_valid, List.append_nil, List.append_nil,
    Φ.wordValue_nil, List.nil_append, ← e] at h₂
  refine Subtype.ext ?_
  show (Φ.loopParameter true)⁻¹ ^ (boxLabels (w.map (Slice.shift 1))).card •
    Φ.wordValue 2 (tilde Φ (w.map (Slice.shift 1))) = algebraMap K (P 2) _
  rw [boxLabels_map_shift, h₂, smul_smul, Algebra.algebraMap_eq_smul_one]

/-- **The dual of a planar algebra is a planar algebra, with the loop parameters exchanged.** -/
theorem isPlanar (hΦ : Φ.IsPlanar) {Ψ : Presentation K (Level Φ) (Level Φ) inclusion}
    (hΨ : ∀ (k : ℕ) (T : TangleB (Level Φ) false k k),
      Ψ.toFun k (MonoidAlgebra.of K _ T) = value Φ k T) :
    Ψ.IsPlanar ∧ ∀ s, Ψ.loopParameter s = Φ.loopParameter (!s) := by
  have n1 : Nontrivial (P 1) := nontrivial_of_ne _ _ hΦ.2.2.2
  have n2 : Nontrivial (P 2) := (Φ.incl_injective 1).nontrivial
  have hδ := Presentation.IsPlanar.loopParameter_ne_zero hΦ
  have h0 : Module.finrank K (Level Φ 0) = 1 := hΦ.2.1
  have hbot : (⊥ : Subalgebra K (Level Φ 0)) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one h0
  have l0 : Ψ.toFun 0 (MonoidAlgebra.of K _ (TangleB.closeRight 1)) =
      algebraMap K _ (Φ.loopParameter true) := by
    rw [hΨ]
    refine Subtype.ext ?_
    show (Φ.loopParameter true)⁻¹ ^ 0 • Φ.wordValue 1 [Slice.cap 1, Slice.cup 1] =
      algebraMap K (P 1) _
    rw [pow_zero, one_smul, wordValue_loop hΦ le_rfl, Algebra.algebraMap_eq_smul_one]
    rfl
  have l1 : Ψ.toFun 1 (MonoidAlgebra.of K _ (TangleB.addStrandLeft
      (TangleB.closeRight (1 : TangleB (Level Φ) true 1 1)))) =
      algebraMap K _ (Φ.loopParameter false) := by
    rw [hΨ]
    refine Subtype.ext ?_
    show (Φ.loopParameter true)⁻¹ ^ 0 • Φ.wordValue 2 [Slice.cap 2, Slice.cup 2] =
      algebraMap K (P 2) _
    rw [pow_zero, one_smul, wordValue_loop hΦ le_rfl, Algebra.algebraMap_eq_smul_one]
    rfl
  refine ⟨⟨h0, ?_, ?_, ?_⟩, fun s => ?_⟩
  · refine Ψ.finrank_straight_one_one (fun T => hbot ▸ Algebra.mem_top) fun T => ?_
    obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
    rw [hΨ, value_addStrandLeft hΦ]
    exact Subalgebra.algebraMap_mem _ _
  · rw [l0]
    exact (map_ne_zero_iff _ (algebraMap K (Level Φ 0)).injective).2 (hδ true)
  · rw [l1]
    exact (map_ne_zero_iff _ (algebraMap K (Level Φ 1)).injective).2 (hδ false)
  · cases s
    · exact Presentation.partitionFunction_false_eq Ψ (algebraMap K (Level Φ 0)).injective _ _ l0
    · refine Presentation.partitionFunction_true_eq Ψ (algebraMap K (Level Φ 1)).injective _ _ ?_
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
      exact l1

end Dual

end Dual

end PlanarAlgebraB
