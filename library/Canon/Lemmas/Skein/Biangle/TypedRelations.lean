/-
The relations between the elementary pieces of a biangle, as identities between typed operators.
-/
import Canon.Lemmas.Skein.Biangle.Typed
import Canon.Lemmas.Skein.Biangle.Relations

/-!
# The ribbon relations between typed operators

The relations between the elementary pieces of a picture of a biangle (Snake Moves, Reidemeister
moves, a crossing turning around a returning arc, kinks) are identities between biangle
invariants with an arbitrary continuation of the picture.  This file restates them as
identities between the operators of short words on the lists of a fixed length, and derives
from them the relations of a ribbon category in the form in which a presentation by crossings,
cups and caps uses them: the braid relation for both crossings, a strand passing over or under
a returning arc, and the curls on the two sides of a strand.

The two crossings are treated together: `Skein.Biangle.crossPiece e` is
`Skein.Biangle.Piece.cross` for `e = true` and `Skein.Biangle.Piece.crossInv` for `e = false`.
-/

noncomputable section

namespace Skein

namespace Biangle

variable {R : Type*} [CommRing R]

/-! ### Identities between invariants and identities between operators -/

/-- An identity between the invariants of two pictures, on the edges with `n` ends, is an
identity between their operators on the lists of length `n`. -/
theorem op_comp_lengthProj_eq_smul (w : Rˣ) (n : ℕ) (X X' : List Slice) (c : R)
    (h : ∀ s t : List ℤˣ, s.length = n → eval w X s t = c * eval w X' s t) :
    op (R := R) w X ∘ₗ lengthProj n = c • (op w X' ∘ₗ lengthProj n) := by
  refine Finsupp.lhom_ext fun s d => ?_
  by_cases hs : s.length = n
  · have h1 : Finsupp.single s d = d • Finsupp.single s (1 : R) := by simp
    have h2 : op w X (Finsupp.single s 1) = c • op w X' (Finsupp.single s 1) := by
      ext t
      simpa [eval] using h s t hs
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      lengthProj_single_of_length n s d hs, h1, map_smul, map_smul, h2, smul_comm]
  · simp [lengthProj_single_of_ne n s d hs]

theorem op_comp_lengthProj_eq (w : Rˣ) (n : ℕ) (X X' : List Slice)
    (h : ∀ s t : List ℤˣ, s.length = n → eval w X s t = eval w X' s t) :
    op (R := R) w X ∘ₗ lengthProj n = op w X' ∘ₗ lengthProj n := by
  have := op_comp_lengthProj_eq_smul w n X X' 1 (by simpa using h)
  simpa using this

/-- The operator of a concatenation of pictures on the lists of length `n`: the second picture
acts on the lists of length `n + shift X`. -/
theorem op_append_comp_lengthProj (w : Rˣ) (X Y : List Slice) (n n' : ℕ)
    (h : (n' : ℤ) = n + shift X) :
    op (R := R) w (X ++ Y) ∘ₗ lengthProj n =
      (op w Y ∘ₗ lengthProj n') ∘ₗ (op w X ∘ₗ lengthProj n) := by
  rw [op_append, LinearMap.comp_assoc, LinearMap.comp_assoc]
  congr 1
  exact (isTyped_op_comp_lengthProj w X n n' h).2.symm

/-- An identity between operators may be applied after a common beginning of two pictures. -/
theorem op_append_left_congr (w : Rˣ) (U X X' : List Slice) (n n' : ℕ) (c : R)
    (hn : (n' : ℤ) = n + shift U)
    (h : op (R := R) w X ∘ₗ lengthProj n' = c • (op w X' ∘ₗ lengthProj n')) :
    op (R := R) w (U ++ X) ∘ₗ lengthProj n = c • (op w (U ++ X') ∘ₗ lengthProj n) := by
  rw [op_append_comp_lengthProj w U X n n' hn, op_append_comp_lengthProj w U X' n n' hn, h,
    LinearMap.smul_comp]

/-- An identity between operators may be applied before a common end of two pictures. -/
theorem op_append_right_congr (w : Rˣ) (X X' V : List Slice) (n n' : ℕ) (c : R)
    (hn : (n' : ℤ) = n + shift X) (hn' : (n' : ℤ) = n + shift X')
    (h : op (R := R) w X ∘ₗ lengthProj n = c • (op w X' ∘ₗ lengthProj n)) :
    op (R := R) w (X ++ V) ∘ₗ lengthProj n = c • (op w (X' ++ V) ∘ₗ lengthProj n) := by
  rw [op_append_comp_lengthProj w X V n n' hn, op_append_comp_lengthProj w X' V n n' hn', h,
    LinearMap.comp_smul]

theorem op_append_left_congr' (w : Rˣ) (U X X' : List Slice) (n n' : ℕ)
    (hn : (n' : ℤ) = n + shift U)
    (h : op (R := R) w X ∘ₗ lengthProj n' = op w X' ∘ₗ lengthProj n') :
    op (R := R) w (U ++ X) ∘ₗ lengthProj n = op w (U ++ X') ∘ₗ lengthProj n := by
  have := op_append_left_congr w U X X' n n' 1 hn (by simpa using h)
  simpa using this

theorem op_append_right_congr' (w : Rˣ) (X X' V : List Slice) (n n' : ℕ)
    (hn : (n' : ℤ) = n + shift X) (hn' : (n' : ℤ) = n + shift X')
    (h : op (R := R) w X ∘ₗ lengthProj n = op w X' ∘ₗ lengthProj n) :
    op (R := R) w (X ++ V) ∘ₗ lengthProj n = op w (X' ++ V) ∘ₗ lengthProj n := by
  have := op_append_right_congr w X X' V n n' 1 hn hn' (by simpa using h)
  simpa using this

/-! ### The two crossings -/

/-- The two crossings, indexed by a Boolean: `cross` for `true` and `crossInv` for `false`. -/
def crossPiece (e : Bool) : Piece :=
  if e then .cross else .crossInv

@[simp] theorem crossPiece_true : crossPiece true = .cross := rfl

@[simp] theorem crossPiece_false : crossPiece false = .crossInv := rfl

@[simp] theorem source_crossPiece (e : Bool) : (crossPiece e).source = 2 := by
  cases e <;> rfl

@[simp] theorem target_crossPiece (e : Bool) : (crossPiece e).target = 2 := by
  cases e <;> rfl

/-- The scalar by which a kink with the crossing `crossPiece e` multiplies an arc returning to
the left edge: `-A⁻³ = -w⁶` for `cross` and `-A³ = -w⁻⁶` for `crossInv`. -/
def kinkScalar (w : Rˣ) (e : Bool) : R :=
  if e then -((w ^ 6 : Rˣ) : R) else -((w⁻¹ ^ 6 : Rˣ) : R)

theorem kinkScalar_mul_not (w : Rˣ) (e : Bool) :
    kinkScalar (R := R) w e * kinkScalar w (!e) = 1 := by
  have h : ((w ^ 6 : Rˣ) : R) * ((w⁻¹ ^ 6 : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
  cases e
  · simp only [kinkScalar, Bool.false_eq_true, if_false, Bool.not_false, if_true, neg_mul_neg]
    rw [mul_comm]
    exact h
  · simp only [kinkScalar, if_true, Bool.not_true, Bool.false_eq_true, if_false, neg_mul_neg]
    exact h

/-! ### The relations of the pieces on the lists of a fixed length -/

/-- The Snake Move, first type. -/
theorem op_snake (w : Rˣ) (n k : ℕ) (hk : k < n) :
    op (R := R) w [⟨k, .returnRight⟩, ⟨k + 1, .returnLeft⟩] ∘ₗ lengthProj n = lengthProj n :=
  (op_comp_lengthProj_eq w n _ []
    (fun s t hs => eval_snake w k [] s t (by omega))).trans (by simp)

/-- The Snake Move, second type. -/
theorem op_snake' (w : Rˣ) (n k : ℕ) (hk : k < n) :
    op (R := R) w [⟨k + 1, .returnRight⟩, ⟨k, .returnLeft⟩] ∘ₗ lengthProj n = lengthProj n :=
  (op_comp_lengthProj_eq w n _ []
    (fun s t hs => eval_snake' w k [] s t (by omega))).trans (by simp)

/-- The second Reidemeister move. -/
theorem op_cross_cross_not (w : Rˣ) (e : Bool) (n k : ℕ) (hk : k + 2 ≤ n) :
    op (R := R) w [⟨k, crossPiece e⟩, ⟨k, crossPiece (!e)⟩] ∘ₗ lengthProj n = lengthProj n := by
  cases e
  · exact (op_comp_lengthProj_eq w n _ []
      (fun s t hs => eval_crossInv_cross w k [] s t (by omega))).trans (by simp)
  · exact (op_comp_lengthProj_eq w n _ []
      (fun s t hs => eval_cross_crossInv w k [] s t (by omega))).trans (by simp)

/-- A crossing turns around an arc returning to the right edge. -/
theorem op_returnRight_cross (w : Rˣ) (e : Bool) (n k : ℕ) :
    op (R := R) w [⟨k + 1, .returnRight⟩, ⟨k, crossPiece e⟩] ∘ₗ lengthProj n =
      op w [⟨k, .returnRight⟩, ⟨k + 1, crossPiece (!e)⟩] ∘ₗ lengthProj n := by
  cases e
  · exact op_comp_lengthProj_eq w n _ _
      (fun s t _ => eval_returnRight_crossInv_succ w k [] s t)
  · exact op_comp_lengthProj_eq w n _ _
      (fun s t _ => eval_returnRight_cross_succ w k [] s t)

/-- A crossing turns around an arc returning to the left edge. -/
theorem op_cross_returnLeft (w : Rˣ) (e : Bool) (n k : ℕ) :
    op (R := R) w [⟨k, crossPiece e⟩, ⟨k + 1, .returnLeft⟩] ∘ₗ lengthProj n =
      op w [⟨k + 1, crossPiece (!e)⟩, ⟨k, .returnLeft⟩] ∘ₗ lengthProj n := by
  cases e
  · exact op_comp_lengthProj_eq w n _ _
      (fun s t _ => eval_crossInv_returnLeft_succ w k [] s t)
  · exact op_comp_lengthProj_eq w n _ _
      (fun s t _ => eval_cross_returnLeft_succ w k [] s t)

/-- A kink on an arc returning to the left edge. -/
theorem op_cross_returnLeft_same (w : Rˣ) (e : Bool) (n k : ℕ) :
    op (R := R) w [⟨k, crossPiece e⟩, ⟨k, .returnLeft⟩] ∘ₗ lengthProj n =
      kinkScalar w e • (op w [⟨k, .returnLeft⟩] ∘ₗ lengthProj n) := by
  cases e
  · exact op_comp_lengthProj_eq_smul w n _ _ _
      (fun s t _ => eval_crossInv_returnLeft w k [] s t)
  · exact op_comp_lengthProj_eq_smul w n _ _ _
      (fun s t _ => eval_cross_returnLeft w k [] s t)

/-- A curl on a through strand, the returning arcs above the strand. -/
theorem op_curl (w : Rˣ) (e : Bool) (n k : ℕ) (hk : k < n) :
    op (R := R) w [⟨k + 1, .returnRight⟩, ⟨k, crossPiece e⟩, ⟨k + 1, .returnLeft⟩] ∘ₗ
        lengthProj n = kinkScalar w (!e) • lengthProj n := by
  cases e
  · exact (op_comp_lengthProj_eq_smul w n _ [] _
      (fun s t hs => eval_curlInv w k [] s t (by omega))).trans
        (by rw [op_nil, LinearMap.id_comp]; rfl)
  · exact (op_comp_lengthProj_eq_smul w n _ [] _
      (fun s t hs => eval_curl w k [] s t (by omega))).trans
        (by rw [op_nil, LinearMap.id_comp]; rfl)

/-! ### The relations of a ribbon category -/

/-- A crossing followed by the opposite crossing may be removed from a picture. -/
theorem op_cancel (w : Rˣ) (U V : List Slice) (e : Bool) (n m k : ℕ)
    (hm : (m : ℤ) = n + shift U) (hk : k + 2 ≤ m) :
    op (R := R) w (U ++ ([⟨k, crossPiece e⟩, ⟨k, crossPiece (!e)⟩] ++ V)) ∘ₗ lengthProj n =
      op w (U ++ V) ∘ₗ lengthProj n := by
  refine op_append_left_congr' w U _ V n m hm ?_
  have h := op_append_right_congr' (R := R) w [⟨k, crossPiece e⟩, ⟨k, crossPiece (!e)⟩] [] V m m
    (by simp) (by simp) ((op_cross_cross_not w e m k hk).trans (by simp))
  simpa using h

/-- A strand below an arc returning to the right edge passes above it. -/
theorem op_cupRight (w : Rˣ) (e : Bool) :
    op (R := R) w [⟨1, .returnRight⟩, ⟨0, crossPiece e⟩, ⟨1, crossPiece e⟩] ∘ₗ lengthProj 1 =
      op w [⟨0, .returnRight⟩] ∘ₗ lengthProj 1 := by
  have h1 := op_append_right_congr' (R := R) w [⟨1, .returnRight⟩, ⟨0, crossPiece e⟩]
    [⟨0, .returnRight⟩, ⟨1, crossPiece (!e)⟩] [⟨1, crossPiece e⟩] 1 3 (by simp) (by simp)
    (op_returnRight_cross w e 1 0)
  have h2 := op_cancel (R := R) w [⟨0, .returnRight⟩] [] (!e) 1 3 1 (by simp) le_rfl
  rw [Bool.not_not] at h2
  exact h1.trans h2

/-- A strand above an arc returning to the right edge passes below it. -/
theorem op_cupLeft (w : Rˣ) (e : Bool) :
    op (R := R) w [⟨0, .returnRight⟩, ⟨1, crossPiece e⟩, ⟨0, crossPiece e⟩] ∘ₗ lengthProj 1 =
      op w [⟨1, .returnRight⟩] ∘ₗ lengthProj 1 := by
  have h0 := op_returnRight_cross (R := R) w (!e) 1 0
  rw [Bool.not_not] at h0
  have h1 := op_append_right_congr' (R := R) w [⟨0, .returnRight⟩, ⟨1, crossPiece e⟩]
    [⟨1, .returnRight⟩, ⟨0, crossPiece (!e)⟩] [⟨0, crossPiece e⟩] 1 3 (by simp) (by simp)
    h0.symm
  have h2 := op_cancel (R := R) w [⟨1, .returnRight⟩] [] (!e) 1 3 0 (by simp) (by omega)
  rw [Bool.not_not] at h2
  exact h1.trans h2

/-- A strand below an arc returning to the left edge passes above it. -/
theorem op_capRight (w : Rˣ) (e : Bool) :
    op (R := R) w [⟨0, crossPiece e⟩, ⟨1, crossPiece e⟩, ⟨0, .returnLeft⟩] ∘ₗ lengthProj 3 =
      op w [⟨1, .returnLeft⟩] ∘ₗ lengthProj 3 := by
  have h0 := op_cross_returnLeft (R := R) w (!e) 3 0
  rw [Bool.not_not] at h0
  have h1 := op_append_left_congr' (R := R) w [⟨0, crossPiece e⟩]
    [⟨1, crossPiece e⟩, ⟨0, .returnLeft⟩] [⟨0, crossPiece (!e)⟩, ⟨1, .returnLeft⟩] 3 3 (by simp)
    h0.symm
  have h2 := op_cancel (R := R) w [] [⟨1, .returnLeft⟩] e 3 3 0 (by simp) (by omega)
  exact h1.trans h2

/-- A strand above an arc returning to the left edge passes below it. -/
theorem op_capLeft (w : Rˣ) (e : Bool) :
    op (R := R) w [⟨1, crossPiece e⟩, ⟨0, crossPiece e⟩, ⟨1, .returnLeft⟩] ∘ₗ lengthProj 3 =
      op w [⟨0, .returnLeft⟩] ∘ₗ lengthProj 3 := by
  have h1 := op_append_left_congr' (R := R) w [⟨1, crossPiece e⟩]
    [⟨0, crossPiece e⟩, ⟨1, .returnLeft⟩] [⟨1, crossPiece (!e)⟩, ⟨0, .returnLeft⟩] 3 3 (by simp)
    (op_cross_returnLeft w e 3 0)
  have h2 := op_cancel (R := R) w [] [⟨0, .returnLeft⟩] e 3 3 1 (by simp) le_rfl
  exact h1.trans h2

/-- A curl on a through strand, the returning arcs below the strand. -/
theorem op_curl_below (w : Rˣ) (e : Bool) :
    op (R := R) w [⟨0, .returnRight⟩, ⟨1, crossPiece e⟩, ⟨0, .returnLeft⟩] ∘ₗ lengthProj 1 =
      kinkScalar w (!e) • lengthProj 1 := by
  have h0 := op_returnRight_cross (R := R) w (!e) 1 0
  rw [Bool.not_not] at h0
  have h1 := op_append_right_congr' (R := R) w [⟨0, .returnRight⟩, ⟨1, crossPiece e⟩]
    [⟨1, .returnRight⟩, ⟨0, crossPiece (!e)⟩] [⟨0, .returnLeft⟩] 1 3 (by simp) (by simp)
    h0.symm
  have h2 := op_append_left_congr (R := R) w [⟨1, .returnRight⟩]
    [⟨0, crossPiece (!e)⟩, ⟨0, .returnLeft⟩] [⟨0, .returnLeft⟩] 1 3 (kinkScalar w (!e))
    (by simp) (op_cross_returnLeft_same w (!e) 3 0)
  have h3 := op_snake' (R := R) w 1 0 Nat.one_pos
  exact (h1.trans h2).trans (congrArg (fun f => kinkScalar w (!e) • f) h3)

/-- Two opposite curls on a through strand cancel. -/
theorem op_curl_curl (w : Rˣ) (e : Bool) :
    op (R := R) w ([⟨1, .returnRight⟩, ⟨0, crossPiece e⟩, ⟨1, .returnLeft⟩] ++
        [⟨1, .returnRight⟩, ⟨0, crossPiece (!e)⟩, ⟨1, .returnLeft⟩]) ∘ₗ lengthProj 1 =
      lengthProj 1 := by
  have h1 := op_curl (R := R) w e 1 0 Nat.one_pos
  have h2 := op_curl (R := R) w (!e) 1 0 Nat.one_pos
  rw [Bool.not_not] at h2
  rw [op_append_comp_lengthProj w _ _ 1 1 (by simp), h1, h2, LinearMap.smul_comp,
    LinearMap.comp_smul, smul_smul, kinkScalar_mul_not, one_smul]
  exact LinearMap.ext fun x => lengthProj_lengthProj 1 x

/-- The braid relation for each of the two crossings. -/
theorem op_braid (w : Rˣ) (e : Bool) :
    op (R := R) w [⟨0, crossPiece e⟩, ⟨1, crossPiece e⟩, ⟨0, crossPiece e⟩] ∘ₗ lengthProj 3 =
      op w [⟨1, crossPiece e⟩, ⟨0, crossPiece e⟩, ⟨1, crossPiece e⟩] ∘ₗ lengthProj 3 := by
  have hX : op (R := R) w [⟨0, .cross⟩, ⟨1, .cross⟩, ⟨0, .cross⟩] ∘ₗ lengthProj 3 =
      op w [⟨1, .cross⟩, ⟨0, .cross⟩, ⟨1, .cross⟩] ∘ₗ lengthProj 3 :=
    op_comp_lengthProj_eq w 3 _ _ (fun s t _ => eval_braid w 0 [] s t)
  cases e
  · -- the inverse of each side of the braid relation for `cross`
    have hA : op (R := R) w ([⟨0, .crossInv⟩, ⟨1, .crossInv⟩, ⟨0, .crossInv⟩] ++
        [⟨0, .cross⟩, ⟨1, .cross⟩, ⟨0, .cross⟩]) ∘ₗ lengthProj 3 = op w [] ∘ₗ lengthProj 3 := by
      have a1 := op_cancel (R := R) w [⟨0, .crossInv⟩, ⟨1, .crossInv⟩] [⟨1, .cross⟩, ⟨0, .cross⟩]
        false 3 3 0 (by simp) (by omega)
      have a2 := op_cancel (R := R) w [⟨0, .crossInv⟩] [⟨0, .cross⟩] false 3 3 1 (by simp) le_rfl
      have a3 := op_cancel (R := R) w [] [] false 3 3 0 (by simp) (by omega)
      exact a1.trans (a2.trans a3)
    have hB : op (R := R) w ([⟨1, .cross⟩, ⟨0, .cross⟩, ⟨1, .cross⟩] ++
        [⟨1, .crossInv⟩, ⟨0, .crossInv⟩, ⟨1, .crossInv⟩]) ∘ₗ lengthProj 3 =
        op w [] ∘ₗ lengthProj 3 := by
      have b1 := op_cancel (R := R) w [⟨1, .cross⟩, ⟨0, .cross⟩] [⟨0, .crossInv⟩, ⟨1, .crossInv⟩]
        true 3 3 1 (by simp) le_rfl
      have b2 := op_cancel (R := R) w [⟨1, .cross⟩] [⟨1, .crossInv⟩] true 3 3 0 (by simp)
        (by omega)
      have b3 := op_cancel (R := R) w [] [] true 3 3 1 (by simp) le_rfl
      exact b1.trans (b2.trans b3)
    have c1 := op_append_right_congr' (R := R) w _ _
      [⟨1, .crossInv⟩, ⟨0, .crossInv⟩, ⟨1, .crossInv⟩] 3 3 (by simp) (by simp) hA
    have c2 := op_append_right_congr' (R := R) w _ _
      [⟨1, .crossInv⟩, ⟨0, .crossInv⟩, ⟨1, .crossInv⟩] 3 3 (by simp) (by simp) hX
    have c3 := op_append_left_congr' (R := R) w [⟨0, .crossInv⟩, ⟨1, .crossInv⟩, ⟨0, .crossInv⟩]
      _ _ 3 3 (by simp) c2
    have c4 := op_append_left_congr' (R := R) w [⟨0, .crossInv⟩, ⟨1, .crossInv⟩, ⟨0, .crossInv⟩]
      _ _ 3 3 (by simp) hB
    simp only [List.append_assoc, List.nil_append, List.append_nil] at c1 c3 c4
    exact (c1.symm.trans (c3.trans c4)).symm
  · exact hX

end Biangle

end Skein
