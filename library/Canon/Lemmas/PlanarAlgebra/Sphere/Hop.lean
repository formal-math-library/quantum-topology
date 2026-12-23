/-
Colourings of a picture on the sphere when a strand passes over infinity.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Loops

/-!
# A strand passes over infinity

On the sphere the region that holds the point at infinity is not special. If in a closed picture,
cut along a row of `n + 1` strands, the first strand is led around both halves, then the picture is
the same on the sphere: its colourings are those of the first picture, and the region on the left of
all strands is the one that was on the right of the first strand.

## Main definitions

* `FurtherNotions.PlanarIsotopy.SphereCarries`: the colourings of a list of slices give those of another
  one, strand by strand and gap by gap.

## Main results

* `FurtherNotions.PlanarIsotopy.exists_sphereCarries_turnBy`: the first strands of a row are led around.
-/

open ShadedPlanar

namespace FurtherNotions.PlanarIsotopy

variable {ι : Type} {X : ι → Colour}

/-! ### Rows that fit together -/

section Fits

variable {α : Type*} {P : Slice ι → α → α → Prop} {u v w : List (Slice ι)} {F F' : ℕ → α}

/-- The values `F 0`, `F 1`, … are related by `P` at the slices of `w`. -/
def Fits (P : Slice ι → α → α → Prop) (w : List (Slice ι)) (F : ℕ → α) : Prop :=
  ∀ k, (hk : k < w.length) → P w[k] (F k) (F (k + 1))

/-- The empty list has one row, on which there is no condition. -/
theorem fits_nil : Fits P [] F :=
  fun k hk => absurd hk (Nat.not_lt_zero k)

/-- The rows at the first slice and those of the other slices. -/
theorem fits_cons {g : Slice ι} :
    Fits P (g :: w) F ↔ P g (F 0) (F 1) ∧ Fits P w fun k => F (k + 1) := by
  refine ⟨fun h => ⟨h 0 (by simp), fun k hk => h (k + 1) (by simpa using hk)⟩, fun h k hk => ?_⟩
  cases k with
  | zero => exact h.1
  | succ k => exact h.2 k (by simpa using hk)

/-- The rows of two lists of slices, one above the other. -/
theorem fits_append :
    Fits P (u ++ v) F ↔ Fits P u F ∧ Fits P v fun k => F (u.length + k) := by
  induction u generalizing F with
  | nil => simp [fits_nil]
  | cons g u ih =>
    rw [List.cons_append, fits_cons, fits_cons, ih, and_assoc]
    simp only [List.length_cons, Nat.add_right_comm]

/-- The condition depends on the rows of the list alone. -/
theorem Fits.congr (h : Fits P w F) (h' : ∀ k ≤ w.length, F' k = F k) :
    Fits P w F' := fun k hk => by
  rw [h' k hk.le, h' (k + 1) hk]
  exact h k hk

/-- The rows of a list of slices that is moved to the right. -/
theorem fits_sh {p : ℕ} :
    Fits P (sh p w) F ↔ ∀ k, (hk : k < w.length) → P (w[k].shift p) (F k) (F (k + 1)) := by
  simp [Fits, sh]

/-- A strand is led around a list of slices: a minimum below the list and a maximum above it. -/
theorem turnBy_one (w : List (Slice ι)) : turnBy 1 w = .min 0 :: (sh 1 w ++ [.max 0]) := by
  simp [turnBy, mins, maxes]

/-- The rows of a picture in which the first strand of a row is led around. -/
theorem fits_turnBy : Fits P (turnBy 1 u ++ turnBy 1 v) F ↔
    (P (.min 0) (F 0) (F 1) ∧ Fits P (sh 1 u) (fun k => F (k + 1)) ∧
      P (.max 0) (F (u.length + 1)) (F (u.length + 2))) ∧
    P (.min 0) (F (u.length + 2)) (F (u.length + 3)) ∧
      Fits P (sh 1 v) (fun k => F (u.length + k + 3)) ∧
      P (.max 0) (F ((u ++ v).length + 3)) (F ((u ++ v).length + 4)) := by
  simp only [turnBy_one, fits_append, fits_cons, List.length_cons, List.length_append, length_sh,
    List.length_nil, fits_nil, and_true, Nat.add_zero, Nat.zero_add]
  simp only [show ∀ k, u.length + 1 + 1 + (k + 1) = u.length + k + 3 by omega]
  exact Iff.rfl

/-- The rows of a picture in which the first strand of the row `l` is led around: the row `f k`
comes from the row `k` of the given picture, the row `b` lies between both parts of the new picture,
and `a` is its first and its last row. -/
def hopSeq (l m : ℕ) (a b : α) (f : ℕ → α) (k : ℕ) : α :=
  if k = 0 then a else if k ≤ l + 1 then f (k - 1) else if k = l + 2 then b
  else if k ≤ m + 3 then f (k - 3) else a

section HopSeq

variable {l m k : ℕ} {a b : α} {f : ℕ → α}

/-- The first row. -/
theorem hopSeq_zero : hopSeq l m a b f 0 = a :=
  if_pos rfl

/-- The rows of the lower part. -/
theorem hopSeq_lower (hk : k ≤ l) : hopSeq l m a b f (k + 1) = f k := by
  rw [hopSeq, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]

/-- The row between both parts. -/
theorem hopSeq_middle : hopSeq l m a b f (l + 2) = b := by
  rw [hopSeq, if_neg (by omega), if_neg (by omega), if_pos rfl]

/-- The rows of the upper part. -/
theorem hopSeq_upper (hk : l ≤ k) (hk' : k ≤ m) : hopSeq l m a b f (k + 3) = f k := by
  rw [hopSeq, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    Nat.add_sub_cancel]

/-- The last row. -/
theorem hopSeq_top (hk : l ≤ m) : hopSeq l m a b f (m + 4) = a := by
  rw [hopSeq, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- The rows of the given picture between two more strands give rows of the new picture. -/
theorem fits_hopSeq (h₁ : P (.min 0) a (f 0)) (h₂ : Fits P (sh 1 (u ++ v)) f)
    (h₃ : P (.max 0) (f u.length) b) (h₄ : P (.min 0) b (f u.length))
    (h₅ : P (.max 0) (f (u ++ v).length) a) :
    Fits P (turnBy 1 u ++ turnBy 1 v) (hopSeq u.length (u ++ v).length a b f) := by
  have hl : u.length ≤ (u ++ v).length := by simp
  rw [sh_append, fits_append, length_sh] at h₂
  rw [fits_turnBy, hopSeq_zero, hopSeq_middle, hopSeq_top hl, hopSeq_lower (Nat.zero_le _),
    hopSeq_lower le_rfl, hopSeq_upper le_rfl hl, hopSeq_upper hl le_rfl]
  refine ⟨⟨h₁, h₂.1.congr fun k hk => hopSeq_lower (by rwa [length_sh] at hk), h₃⟩, h₄,
    h₂.2.congr fun k hk => hopSeq_upper (Nat.le_add_right _ _) ?_, h₅⟩
  rw [length_sh] at hk
  rw [List.length_append]
  omega

end HopSeq

/-- The numbers of strands below and above a slice. -/
def CountRule (X : ι → Colour) (g : Slice ι) (a b : ℕ) : Prop :=
  g.pos + g.inp ≤ a ∧ b = a - g.inp + g.out X

/-- The numbers of strands of the rows show that the slices fit. -/
theorem Fits.runs {n : ℕ → ℕ} (h : Fits (CountRule X) w n) : Runs X (n 0) w (n w.length) := by
  induction w generalizing n with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨h₁, h₂⟩ := fits_cons.1 h
    exact ⟨h₁.1, h₁.2 ▸ ih h₂⟩

/-- Slices that fit have numbers of strands. -/
theorem exists_counts {a b : ℕ} (h : Runs X a w b) :
    ∃ n, Fits (CountRule X) w n ∧ n 0 = a ∧ n w.length = b := by
  induction w generalizing a with
  | nil => exact ⟨fun _ => a, fits_nil, rfl, h⟩
  | cons g w ih =>
    obtain ⟨n, h₁, h₂, h₃⟩ := ih h.2
    exact ⟨fun | 0 => a | k + 1 => n k, fits_cons.2 ⟨⟨h.1, h₂⟩, h₁⟩, rfl, h₃⟩

/-- The places of a row are numbered by its strands. -/
theorem Fits.isPlace_iff {n : ℕ → ℕ} (h : Fits (CountRule X) w n) (h₀ : n 0 = 0) {k t : ℕ} :
    IsPlace X w (k, t) ↔ k ≤ w.length ∧ t < n k := by
  refine and_congr_right fun hk => ?_
  have h₁ : Fits (CountRule X) (w.take k) n := fun j hj => by
    rw [List.getElem_take]
    exact h j (hj.trans_le (List.length_take_le' k w))
  have h₂ := h₁.runs
  rw [h₀, List.length_take, min_eq_left hk] at h₂
  exact ⟨fun ⟨a, ha, hta⟩ => h₂.eq ha ▸ hta, fun ht => ⟨_, h₂, ht⟩⟩

end Fits

/-! ### Rows of colours -/

section Rows

variable {K : Type*} {ε n n' t : ℕ} {d : ι → ℕ → K} {u v w : List (Slice ι)} {N : ℕ → ℕ}
  {F H : ℕ → ℕ → K} {γ : K} {f : ℕ → K}

/-- The colours `f` of the places in a row of `n` strands, with the colours `c` beyond. -/
def padRow (ε : ℕ) (c : ℕ → K) (n : ℕ) (f : ℕ → K) (t : ℕ) : K :=
  if t + ε ≤ n then f t else c (t - n)

/-- The places in the row have the colours `f`. -/
theorem padRow_of_le {c : ℕ → K} (h : t + ε ≤ n) : padRow ε c n f t = f t :=
  if_pos h

/-- The places beyond the row have the colours `c`. -/
theorem padRow_of_lt {c : ℕ → K} (h : n < t + ε) : padRow ε c n f t = c (t - n) :=
  if_neg (by omega)

/-- The colours beyond the rows may be changed. -/
theorem SliceCol.pad (hε : ε ≤ 1) {g : Slice ι} {f f' : ℕ → K} (h : SliceCol ε X d g f f')
    (hn : CountRule X g n n') (c : ℕ → K) :
    SliceCol ε X d g (padRow ε c n f) (padRow ε c n' f') := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨hn, hn'⟩ := hn
  refine ⟨fun t ht => ?_, fun t ht => ?_, inner_congr hε (fun k hk => ?_) (fun k hk => ?_) h₃⟩
  · rw [padRow_of_le (by omega), padRow_of_le (by omega), h₁ t ht]
  · by_cases h : t + g.inp + ε ≤ n
    · rw [padRow_of_le h, padRow_of_le (by omega), h₂ t ht]
    · rw [padRow_of_lt (by omega), padRow_of_lt (by omega)]
      exact congrArg c (by omega)
  · exact padRow_of_le (by omega)
  · exact padRow_of_le (by omega)

/-- The colours `f` of a row of `n` strands between two more strands, which lie at the places `0`
and `n + 1`: the gaps outside these strands, for `ε = 0`, or these strands, for `ε = 1`, have the
colour `γ`. -/
def wrapRow (ε : ℕ) (γ : K) (n : ℕ) (f : ℕ → K) : ℕ → K
  | 0 => γ
  | t + 1 => padRow ε (fun _ => γ) n f t

/-- Behind the first strand the row has the colours `f`, up to the last strand. -/
theorem wrapRow_succ : wrapRow ε γ n f (t + 1) = padRow ε (fun _ => γ) n f t :=
  rfl

/-- The places between the two strands. -/
theorem wrapRow_of_le (h : t + ε ≤ n) : wrapRow ε γ n f (t + 1) = f t :=
  wrapRow_succ.trans (padRow_of_le h)

/-- The places at the last strand and beyond. -/
theorem wrapRow_of_lt (h : n < t + ε) : wrapRow ε γ n f (t + 1) = γ :=
  wrapRow_succ.trans (padRow_of_lt h)

/-- The rows of a picture between two more strands are those of the picture moved to the right. -/
theorem Fits.wrap (hε : ε ≤ 1) (h : Fits (SliceCol ε X d) w F) (hN : Fits (CountRule X) w N)
    (γ : K) : Fits (SliceCol ε X d) (sh 1 w) fun k => wrapRow ε γ (N k) (F k) := by
  refine fits_sh.2 fun k hk => (sliceCol_shift hε).2 ?_
  have h' := (h k hk).pad hε (hN k hk) fun _ => γ
  refine ⟨fun t ht => ?_, ?_⟩
  · cases t with
    | zero => rfl
    | succ t => exact h'.1 t (by omega)
  · simpa only [Nat.add_comm 1, wrapRow_succ] using h'

/-- The colours below and above a minimum at the left end of a row. -/
theorem sliceCol_min_zero (hε : ε ≤ 1) {c c' : ℕ → K} : SliceCol ε X d (.min 0) c c' ↔
    (∀ t, c' (t + 2) = c t) ∧ c' 0 = c' (2 - ε) := by
  constructor
  · rintro ⟨-, h, h'⟩
    exact ⟨fun t => h t (Nat.zero_le t), by simpa [inner, Slice.pos] using h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨fun t ht => ?_, fun t _ => h t, by simpa [inner, Slice.pos] using h'⟩
    obtain ⟨rfl, rfl⟩ : t = 0 ∧ ε = 0 := by simpa [Slice.pos] using ht
    exact h'.trans (h 0)

/-- The colours below and above a maximum at the left end of a row. -/
theorem sliceCol_max_zero (hε : ε ≤ 1) {c c' : ℕ → K} : SliceCol ε X d (.max 0) c c' ↔
    (∀ t, c' t = c (t + 2)) ∧ c 0 = c (2 - ε) := by
  constructor
  · rintro ⟨-, h, h'⟩
    exact ⟨fun t => h t (Nat.zero_le t), by simpa [inner, Slice.pos] using h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨fun t ht => ?_, fun t _ => h t, by simpa [inner, Slice.pos] using h'⟩
    obtain ⟨rfl, rfl⟩ : t = 0 ∧ ε = 0 := by simpa [Slice.pos] using ht
    exact (h 0).trans h'.symm

/-- The colours of a picture in which the first strand of the row `l` is led around. The colour `γ`
is that of this strand or of the gap on its right. -/
def hopRows (ε : ℕ) (γ : K) (N : ℕ → ℕ) (l m : ℕ) (F : ℕ → ℕ → K) : ℕ → ℕ → K :=
  hopSeq l m (fun _ => γ) (fun t => wrapRow ε γ (N l) (F l) (t + 2))
    fun k => wrapRow ε γ (N k) (F k)

/-- The colours of a picture give colours of the picture in which the first strand of a row is led
around. -/
theorem Fits.hop (hε : ε ≤ 1) (h : Fits (SliceCol ε X d) (u ++ v) F)
    (hN : Fits (CountRule X) (u ++ v) N) (h₀ : N 0 = 0) (h₁ : 0 < N u.length)
    (h₂ : N (u ++ v).length = 0) (hγ : γ = F u.length (1 - ε)) :
    Fits (SliceCol ε X d) (turnBy 1 u ++ turnBy 1 v)
      (hopRows ε γ N u.length (u ++ v).length F) := by
  have hε' : 2 - ε = 1 - ε + 1 := by omega
  have h₃ : γ = wrapRow ε γ (N u.length) (F u.length) (2 - ε) := by
    rw [hε', wrapRow_of_le (by omega), hγ]
  have h₄ : ∀ f : ℕ → K, γ = wrapRow ε γ 0 f (2 - ε) := fun f => by
    rw [hε', wrapRow_of_lt (by omega)]
  refine fits_hopSeq ?_ (h.wrap hε hN γ) ?_ ?_ ?_
  · rw [sliceCol_min_zero hε, h₀]
    exact ⟨fun t => wrapRow_of_lt (by omega), h₄ _⟩
  · exact (sliceCol_max_zero hε).2 ⟨fun t => rfl, h₃⟩
  · exact (sliceCol_min_zero hε).2 ⟨fun t => rfl, h₃⟩
  · rw [sliceCol_max_zero hε, h₂]
    exact ⟨fun t => (wrapRow_of_lt (by omega)).symm, h₄ _⟩

/-- The numbers of strands when the first strand of the row `l` is led around. -/
def hopCounts (N : ℕ → ℕ) (l m : ℕ) : ℕ → ℕ :=
  hopSeq l m 0 (N l) fun k => N k + 2

/-- The numbers of strands of the picture in which the first strand of a row is led around. -/
theorem Fits.counts_hop (hN : Fits (CountRule X) (u ++ v) N) (h₀ : N 0 = 0)
    (h₂ : N (u ++ v).length = 0) : Fits (CountRule X) (turnBy 1 u ++ turnBy 1 v)
      (hopCounts N u.length (u ++ v).length) := by
  refine fits_hopSeq ?_ (fits_sh.2 fun k hk => ?_) ?_ ?_ ?_
  · rw [h₀]
    exact ⟨le_rfl, rfl⟩
  · obtain ⟨h₁, h₂⟩ := hN k hk
    simp only [CountRule, pos_shift, inp_shift, out_shift]
    omega
  · exact ⟨Nat.le_add_left _ _, rfl⟩
  · exact ⟨Nat.zero_le _, rfl⟩
  · rw [h₂]
    exact ⟨le_rfl, rfl⟩

/-- A strand on the left of a picture has one colour. -/
theorem Fits.left {k : ℕ} (h : Fits (SliceCol ε X d) (sh 1 w) F) (hε : ε ≤ 1) (hk : k ≤ w.length)
    (ht : t + ε ≤ 1) : F k t = F 0 t := by
  induction k with
  | zero => rfl
  | succ k ih => exact (((sliceCol_shift hε).1 (fits_sh.1 h k hk)).1 t ht).trans (ih (by omega))

/-- Strands on the right of a picture keep their colours. -/
theorem Fits.right {k : ℕ} (h : Fits (SliceCol ε X d) w F) (hN : Fits (CountRule X) w N)
    (hk : k ≤ w.length) (t : ℕ) : F k (N k + t) = F 0 (N 0 + t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := hN k hk
    have h₃ := (h k hk).2.1 (N k + t - w[k].inp) (by omega)
    rw [← ih (by omega), show N (k + 1) + t = N k + t - w[k].inp + w[k].out X by omega, h₃]
    exact congrArg (F k) (by omega)

/-- The colours of a picture moved by one strand, without this strand. -/
theorem Fits.of_sh (h : Fits (SliceCol ε X d) (sh 1 w) F) (hε : ε ≤ 1) :
    Fits (SliceCol ε X d) w fun k t => F k (t + 1) := fun k hk => by
  simpa only [Nat.add_comm 1] using ((sliceCol_shift hε).1 (fits_sh.1 h k hk)).2

/-- The strands on both sides of a picture are joined where the picture has no strand. -/
theorem Fits.outer {i j k : ℕ} (h : Fits (SliceCol ε X d) (sh 1 w) F) (hε : ε ≤ 1)
    (hN : Fits (CountRule X) w N) (hi : i ≤ w.length) (hj : j ≤ w.length) (hk : k ≤ w.length)
    (h₀ : N i = 0) (h₁ : F i 0 = F i (2 - ε)) (h₂ : F j 0 = F j (2 - ε)) :
    F j 1 = F j (N j + 1) ∧ F k 0 = F j 0 ∧ F k (N k + (2 - ε)) = F j 0 := by
  have hl : ∀ k ≤ w.length, F k 0 = F 0 0 := fun k hk => h.left hε hk (by omega)
  have hr : ∀ k ≤ w.length, ∀ t, F k (N k + t + 1) = F i (t + 1) := fun k hk t => by
    rw [(h.of_sh hε).right hN hk, ← (h.of_sh hε).right hN hi, h₀, Nat.zero_add]
  refine ⟨?_, (hl k hk).trans (hl j hj).symm, ?_⟩
  · rw [hr j hj 0]
    obtain rfl | rfl : ε = 0 ∨ ε = 1 := by omega
    · rw [h.left hε hj le_rfl, h.left hε hi le_rfl]
    · exact h₂.symm.trans ((hl j hj).trans ((hl i hi).symm.trans h₁))
  · rw [show N k + (2 - ε) = N k + (1 - ε) + 1 by omega, hr k hk, show 1 - ε + 1 = 2 - ε by omega,
      ← h₁, hl i hi, hl j hj]

/-- The rows of a picture and of the one in which the first strand of the row `l` is led around. -/
theorem hopSeq_induction {l m : ℕ} {p : ℕ → Prop} (h₀ : p 0)
    (h₁ : ∀ k ≤ l, p (k + 1)) (h₂ : p (l + 2)) (h₃ : ∀ k, l ≤ k → k ≤ m → p (k + 3))
    (h₄ : p (m + 4)) {k : ℕ} (hk : k ≤ m + 4) : p k := by
  obtain rfl | h : k = 0 ∨ 0 < k := by omega
  · exact h₀
  obtain h | rfl | h : k ≤ l + 1 ∨ k = l + 2 ∨ l + 3 ≤ k := by omega
  · exact Nat.sub_add_cancel (Nat.succ_le_of_lt ‹0 < k›) ▸ h₁ (k - 1) (by omega)
  · exact h₂
  obtain rfl | hk' : k = m + 4 ∨ k ≤ m + 3 := by omega
  · exact h₄
  · exact Nat.sub_add_cancel (show 3 ≤ k by omega) ▸ h₃ (k - 3) (by omega) (by omega)

/-- Every colouring of the picture in which the first strand of a row is led around comes from one
of the given picture. -/
theorem Fits.exists_eq_hopRows (hε : ε ≤ 1)
    (h : Fits (SliceCol ε X d) (turnBy 1 u ++ turnBy 1 v) H) (hN : Fits (CountRule X) (u ++ v) N)
    (h₀ : N 0 = 0) (h₁ : 0 < N u.length) (h₂ : N (u ++ v).length = 0) :
    ∃ F, Fits (SliceCol ε X d) (u ++ v) F ∧ ∀ k ≤ (u ++ v).length + 4, ∀ t,
      t + ε ≤ hopCounts N u.length (u ++ v).length k →
        H k t = hopRows ε (F u.length (1 - ε)) N u.length (u ++ v).length F k t := by
  have hl : (u ++ v).length = u.length + v.length := List.length_append
  obtain ⟨⟨p₁, p₂, p₃⟩, p₄, p₅, p₆⟩ := fits_turnBy.1 h
  rw [sliceCol_min_zero hε] at p₁ p₄
  rw [sliceCol_max_zero hε] at p₃ p₆
  obtain ⟨hNu, hNv⟩ := fits_append.1 hN
  have q₁ := fun k hk => p₂.outer (k := k) hε hNu (Nat.zero_le _) le_rfl hk h₀ p₁.2 p₃.2
  have q₂ := fun k hk => p₅.outer (k := k) hε hNv le_rfl (Nat.zero_le _) hk (hl ▸ h₂) (hl ▸ p₆.2)
    p₄.2
  beta_reduce at q₁ q₂
  set γ := H (u.length + 1) 0
  -- the rows below and above the cut are the same
  have e : H (u.length + 3) = H (u.length + 1) := by
    have e₁ : ∀ t, H (u.length + 3) (t + 2) = H (u.length + 1) (t + 2) := fun t =>
      (p₄.1 t).trans (p₃.1 t)
    have e₂ : ∀ t, 2 ≤ t → H (u.length + 3) t = H (u.length + 1) t := fun t ht => by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
      exact e₁ t
    have e₃ : H (u.length + 3) 1 = H (u.length + 3) (N u.length + 1) := (q₂ 0 (Nat.zero_le _)).1
    have e₄ : H (u.length + 3) (N u.length + (2 - ε)) = H (u.length + 3) 0 :=
      (q₂ 0 (Nat.zero_le _)).2.2
    funext t
    obtain _ | _ | t := t
    · exact e₄.symm.trans ((e₂ _ (by omega)).trans (q₁ _ le_rfl).2.2)
    · exact e₃.trans ((e₂ _ (by omega)).trans (q₁ _ le_rfl).1.symm)
    · exact e₁ t
  -- the rows of the given picture with two more strands
  obtain ⟨G, g₁, g₂⟩ : ∃ G : ℕ → ℕ → K, (∀ k ≤ u.length, G k = H (k + 1)) ∧
      ∀ k, u.length ≤ k → G k = H (k + 3) := by
    refine ⟨fun k => if k ≤ u.length then H (k + 1) else H (k + 3), fun k hk => if_pos hk,
      fun k hk => ?_⟩
    obtain rfl | hk := hk.eq_or_lt
    · exact (if_pos le_rfl).trans e.symm
    · exact if_neg (not_le.2 hk)
  have g₃ : Fits (SliceCol ε X d) (sh 1 (u ++ v)) G := by
    rw [sh_append, fits_append, length_sh]
    refine ⟨p₂.congr fun k hk => g₁ k (by rwa [length_sh] at hk), p₅.congr fun k _ => g₂ _ ?_⟩
    exact Nat.le_add_right _ _
  have g₄ : ∀ k ≤ (u ++ v).length, G k 0 = γ ∧ G k (N k + (2 - ε)) = γ := fun k hk => by
    obtain h | h := le_total k u.length
    · rw [g₁ k h]
      exact (q₁ k h).2
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [g₂ _ h]
      have h₃ := (q₂ k (by omega)).2
      rwa [Nat.add_zero, e] at h₃
  set F : ℕ → ℕ → K := fun k => padRow ε (fun _ => γ) (N k) fun t => G k (t + 1) with hF
  have f₁ : ∀ k ≤ (u ++ v).length, ∀ t, t + ε ≤ N k + 2 → G k t = wrapRow ε γ (N k) (F k) t := by
    intro k hk t ht
    obtain _ | t := t
    · exact (g₄ k hk).1
    obtain h | h := le_or_gt (t + ε) (N k)
    · rw [wrapRow_of_le h]
      exact (padRow_of_le (f := fun t => G k (t + 1)) h).symm
    · rw [wrapRow_of_lt h, ← (g₄ k hk).2]
      exact congrArg (G k) (by omega)
  have f₂ : F u.length (1 - ε) = γ := by
    refine (padRow_of_le (by omega)).trans ?_
    rw [g₁ _ le_rfl, show 1 - ε + 1 = 2 - ε by omega]
    exact p₃.2.symm
  refine ⟨F, fun k hk => (g₃.of_sh hε k hk).pad hε (hN k hk) fun _ => γ, fun k hk => ?_⟩
  · rw [f₂]
    refine hopSeq_induction (l := u.length) (p := fun k => ∀ t,
      t + ε ≤ hopCounts N u.length (u ++ v).length k →
        H k t = hopRows ε γ N u.length (u ++ v).length F k t) (fun t ht => ?_) (fun k hk t ht => ?_)
      (fun t ht => ?_) (fun k hk hk' t ht => ?_) (fun t ht => ?_) hk
    · rw [hopCounts, hopSeq_zero] at ht
      obtain ⟨rfl, rfl⟩ : t = 0 ∧ ε = 0 := by omega
      rw [hopRows, hopSeq_zero, ← (g₄ 0 (Nat.zero_le _)).1, g₁ _ (Nat.zero_le _)]
      exact ((p₁.1 0).symm.trans p₁.2.symm)
    · rw [hopCounts, hopSeq_lower hk] at ht
      rw [hopRows, hopSeq_lower hk, ← g₁ k hk, f₁ k (by omega) t ht]
    · rw [hopCounts, hopSeq_middle] at ht
      rw [hopRows, hopSeq_middle, ← f₁ _ (by omega) _ (by omega), g₁ _ le_rfl, p₃.1]
    · rw [hopCounts, hopSeq_upper hk hk'] at ht
      rw [hopRows, hopSeq_upper hk hk', ← g₂ k hk, f₁ k hk' t ht]
    · rw [hopCounts, hopSeq_top (by omega)] at ht
      obtain ⟨rfl, rfl⟩ : t = 0 ∧ ε = 0 := by omega
      rw [hopRows, hopSeq_top (by omega), ← (g₄ _ le_rfl).1, g₂ _ (by omega)]
      exact (p₆.1 0).trans p₆.2.symm

end Rows

/-! ### Pictures on the sphere -/

section Sphere

variable {K K' : Type*} {u v w w' w'' : List (Slice ι)} {N : ℕ → ℕ}
  {R R' G G' : ℕ × ℕ → ℕ × ℕ → Prop}

/-- Every colouring of `w` gives a colouring of `w'` with the same colours at the discs, such that
strands related by `R` and their sides have the same colours, and gaps related by `G` have the same
colour. Every strand of `w'` is related to one of `w`. -/
structure SphereCarries (X : ι → Colour) (w w' : List (Slice ι)) (R G : ℕ × ℕ → ℕ × ℕ → Prop) :
    Prop where
  exists_place : ∀ x', IsPlace X w' x' → ∃ x, IsPlace X w x ∧ R x x'
  exists_colouring : ∀ {K : Type} {d e : ι → ℕ → K} {F : ℕ → ℕ → Prop → K},
    IsFullColouring X w d e F → ∃ F', IsFullColouring X w' d e F' ∧
      (∀ x x', R x x' → view F' x' = view F x) ∧
        ∀ y y', G y y' → F' y'.1 y'.2 False = F y.1 y.2 False

/-- Colourings are given on from picture to picture. -/
theorem SphereCarries.trans (h : SphereCarries X w w' R G) (h' : SphereCarries X w' w'' R' G') :
    SphereCarries X w w'' (Relation.Comp R R') (Relation.Comp G G') := by
  refine ⟨fun x'' hx'' => ?_, fun hF => ?_⟩
  · obtain ⟨x', hx', h₁⟩ := h'.exists_place x'' hx''
    obtain ⟨x, hx, h₂⟩ := h.exists_place x' hx'
    exact ⟨x, hx, x', h₂, h₁⟩
  · obtain ⟨F', hF', h₁, h₂⟩ := h.exists_colouring hF
    obtain ⟨F'', hF'', h₃, h₄⟩ := h'.exists_colouring hF'
    exact ⟨F'', hF'', fun x x'' ⟨x', h₅, h₆⟩ => (h₃ _ _ h₆).trans (h₁ _ _ h₅),
      fun x x'' ⟨x', h₅, h₆⟩ => (h₄ _ _ h₆).trans (h₂ _ _ h₅)⟩

/-- The converse of a composition of relations. -/
theorem flip_comp {α β γ : Type*} (r : α → β → Prop) (s : β → γ → Prop) :
    flip (Relation.Comp r s) = Relation.Comp (flip s) (flip r) := by
  funext c a
  exact propext ⟨fun ⟨b, h, h'⟩ => ⟨b, h', h⟩, fun ⟨b, h, h'⟩ => ⟨b, h', h⟩⟩

/-- Colourings of the gaps, row by row. -/
theorem isGapColouring_iff {d : ι → ℕ → K} {F : ℕ → ℕ → K} :
    IsGapColouring X w d F ↔ Fits (SliceCol 0 X d) w F :=
  forall₂_congr fun _ _ => gapRule_iff

/-- Colourings of the strands, row by row. -/
theorem isStrandColouring_iff {d : ι → ℕ → K} {F : ℕ → ℕ → K} :
    IsStrandColouring X w d F ↔ Fits (SliceCol 1 X d) w F :=
  forall₂_congr fun _ _ => strandRule_iff

/-- A map is applied to the colours of a row between two more strands. -/
theorem wrapRow_map {ε n t : ℕ} (f : K → K') {γ : K} {c : ℕ → K} :
    wrapRow ε (f γ) n (fun t => f (c t)) t = f (wrapRow ε γ n c t) := by
  cases t with
  | zero => rfl
  | succ t =>
    simp only [wrapRow_succ, padRow]
    split_ifs <;> rfl

/-- A map is applied to the colours of the rows of the new picture. -/
theorem hopRows_map {ε l m k t : ℕ} (f : K → K') {γ : K} {F : ℕ → ℕ → K} :
    hopRows ε (f γ) N l m (fun k t => f (F k t)) k t = f (hopRows ε γ N l m F k t) := by
  simp only [hopRows, hopSeq]
  split_ifs <;> first | rfl | exact wrapRow_map f

/-- The colours at a strand of a row between two more strands. -/
theorem view_wrapRow {d e : ι → ℕ → K} {F : ℕ → ℕ → Prop → K} (hF : IsFullColouring X w d e F)
    (hN : Fits (CountRule X) w N) (h₀ : N 0 = 0) {k l t : ℕ} (hk : k ≤ w.length) (hl : l ≤ w.length)
    (ht : t < N k + 2) : (wrapRow 1 (F l 0 True) (N k) (fun t => F k t True) t,
      ({wrapRow 0 (F l 1 False) (N k) (fun t => F k t False) t,
        wrapRow 0 (F l 1 False) (N k) (fun t => F k t False) (t + 1)} : Set K)) =
      view F (wrapRow 1 (l, 0) (N k) (Prod.mk k) t) := by
  have h₁ : ∀ k ≤ w.length, F k 0 False = F 0 0 False := fun k hk => hF.gap.left hk
  have h₂ : F k (N k) False = F 0 0 False := by
    have h := (isGapColouring_iff.1 hF.gap).right hN hk 0
    rwa [h₀] at h
  obtain _ | t := t
  · rw [wrapRow_of_le (Nat.zero_le _), h₁ k hk, ← h₁ l hl]
    exact congrArg (Prod.mk _) (Set.pair_comm _ _)
  · obtain h | h : t + 1 ≤ N k ∨ t = N k := by omega
    · rw [wrapRow_of_le (ε := 1) h, wrapRow_of_le (ε := 1) h,
        wrapRow_of_le (ε := 0) (Nat.le_of_succ_le h), wrapRow_of_le (ε := 0) h]
      rfl
    · subst h
      rw [wrapRow_of_lt (ε := 1) (Nat.lt_succ_self _), wrapRow_of_lt (ε := 1) (Nat.lt_succ_self _),
        wrapRow_of_le (ε := 0) (n := N k) (t := N k) le_rfl,
        wrapRow_of_lt (ε := 0) (Nat.lt_succ_self _), h₂, ← h₁ l hl]
      rfl

/-- The strand of the given picture that is seen at a place of the picture in which the first strand
of the row `l` is led around. -/
def hopPlace (N : ℕ → ℕ) (l m : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  hopRows 1 (l, 0) N l m Prod.mk x.1 x.2

/-- The gap of the given picture that is seen at a gap of the picture in which the first strand of
the row `l` is led around. -/
def hopGap (N : ℕ → ℕ) (l m : ℕ) (y : ℕ × ℕ) : ℕ × ℕ :=
  hopRows 0 (l, 1) N l m Prod.mk y.1 y.2

/-- The colours seen at a place of the new picture are those at the strand of the given one. -/
theorem view_hopPlace {d e : ι → ℕ → K} {F F' : ℕ → ℕ → Prop → K} (hF : IsFullColouring X w d e F)
    (hN : Fits (CountRule X) w N) (h₀ : N 0 = 0) {l : ℕ} (hl : l ≤ w.length)
    (hg : ∀ k ≤ w.length + 4, ∀ t ≤ hopCounts N l w.length k, F' k t False =
      hopRows 0 (F l 1 False) N l w.length (fun k t => F k t False) k t)
    (hs : ∀ k ≤ w.length + 4, ∀ t < hopCounts N l w.length k, F' k t True =
      hopRows 1 (F l 0 True) N l w.length (fun k t => F k t True) k t) {x : ℕ × ℕ}
    (hx : x.1 ≤ w.length + 4) (hx' : x.2 < hopCounts N l w.length x.1) :
    view F' x = view F (hopPlace N l w.length x) := by
  have key : ∀ k ≤ w.length + 4, ∀ t < hopCounts N l w.length k,
      (hopRows 1 (F l 0 True) N l w.length (fun k t => F k t True) k t,
        ({hopRows 0 (F l 1 False) N l w.length (fun k t => F k t False) k t,
          hopRows 0 (F l 1 False) N l w.length (fun k t => F k t False) k (t + 1)} : Set K)) =
        view F (hopRows 1 (l, 0) N l w.length Prod.mk k t) := by
    intro k hk
    refine hopSeq_induction (l := l) (p := fun k => ∀ t < hopCounts N l w.length k,
      (hopRows 1 (F l 0 True) N l w.length (fun k t => F k t True) k t,
        ({hopRows 0 (F l 1 False) N l w.length (fun k t => F k t False) k t,
          hopRows 0 (F l 1 False) N l w.length (fun k t => F k t False) k (t + 1)} : Set K)) =
        view F (hopRows 1 (l, 0) N l w.length Prod.mk k t)) (fun t ht => ?_) (fun k hk t ht => ?_)
      (fun t ht => ?_) (fun k hk hk' t ht => ?_) (fun t ht => ?_) hk
    · rw [hopCounts, hopSeq_zero] at ht
      exact absurd ht (Nat.not_lt_zero t)
    · rw [hopCounts, hopSeq_lower hk] at ht
      simp only [hopRows, hopSeq_lower hk]
      exact view_wrapRow hF hN h₀ (hk.trans hl) hl ht
    · rw [hopCounts, hopSeq_middle] at ht
      simp only [hopRows, hopSeq_middle]
      exact view_wrapRow hF hN h₀ hl hl (Nat.add_lt_add_right ht 2)
    · rw [hopCounts, hopSeq_upper hk hk'] at ht
      simp only [hopRows, hopSeq_upper hk hk']
      exact view_wrapRow hF hN h₀ hk' hl ht
    · rw [hopCounts, hopSeq_top hl] at ht
      exact absurd ht (Nat.not_lt_zero t)
  rw [view, hs _ hx _ hx', hg _ hx _ hx'.le, hg _ hx _ hx']
  exact key _ hx _ hx'

/-- Every strand of the new picture is a strand of the given one. -/
theorem isPlace_hopPlace (hN : Fits (CountRule X) w N) (h₀ : N 0 = 0) {l : ℕ} (hl : l ≤ w.length)
    (h₁ : 0 < N l) {x : ℕ × ℕ} (hx : x.1 ≤ w.length + 4) :
    IsPlace X w (hopPlace N l w.length x) := by
  have h₂ : IsPlace X w (l, 0) := (hN.isPlace_iff h₀).2 ⟨hl, h₁⟩
  have h₃ : ∀ k ≤ w.length, ∀ t, IsPlace X w (wrapRow 1 (l, 0) (N k) (Prod.mk k) t) := by
    intro k hk t
    obtain _ | t := t
    · exact h₂
    · rw [wrapRow_succ, padRow]
      split_ifs with h
      · exact (hN.isPlace_iff h₀).2 ⟨hk, h⟩
      · exact h₂
  rw [hopPlace]
  refine hopSeq_induction (l := l) (p := fun k => ∀ t,
    IsPlace X w (hopRows 1 (l, 0) N l w.length Prod.mk k t)) (fun t => ?_) (fun k hk t => ?_)
      (fun t => ?_) (fun k hk hk' t => ?_) (fun t => ?_) hx _
  · rwa [hopRows, hopSeq_zero]
  · rw [hopRows, hopSeq_lower hk]
    exact h₃ _ (hk.trans hl) _
  · rw [hopRows, hopSeq_middle]
    exact h₃ _ hl _
  · rw [hopRows, hopSeq_upper hk hk']
    exact h₃ _ hk' _
  · rwa [hopRows, hopSeq_top hl]

/-- A colouring of the gaps and one of the strands. -/
theorem exists_isFullColouring {d e : ι → ℕ → K} {f g : ℕ → ℕ → K}
    (hf : Fits (SliceCol 0 X d) w f) (hg : Fits (SliceCol 1 X e) w g) :
    ∃ F, IsFullColouring X w d e F ∧ (∀ k t, F k t False = f k t) ∧ ∀ k t, F k t True = g k t := by
  classical
  refine ⟨fun k t P => if P then g k t else f k t, ⟨?_, ?_⟩, fun k t => if_neg not_false,
    fun k t => if_pos trivial⟩
  · simpa using isGapColouring_iff.2 hf
  · simpa using isStrandColouring_iff.2 hg

/-- **The first strand of a row passes over infinity.** -/
theorem exists_sphereCarries_turnBy_one {a : ℕ} (hu : Runs X 0 u (a + 1))
    (hv : Runs X (a + 1) v 0) :
    ∃ R G, SphereCarries X (u ++ v) (turnBy 1 u ++ turnBy 1 v) R G ∧
      SphereCarries X (turnBy 1 u ++ turnBy 1 v) (u ++ v) (flip R) (flip G) ∧
      G (u.length, 1) ((turnBy 1 u ++ turnBy 1 v).length, 0) ∧
      ∀ t ≤ a, G (u.length, t + 1) ((turnBy 1 u).length, t) := by
  obtain ⟨N, hN, h₀, h₂⟩ := exists_counts (hu.append hv)
  have h₁ : N u.length = a + 1 := by
    have h := (fits_append.1 hN).1.runs
    rw [h₀] at h
    exact h.eq hu
  have hl : u.length ≤ (u ++ v).length := by simp
  have hlen : (turnBy 1 u ++ turnBy 1 v).length = (u ++ v).length + 4 := by
    simp only [turnBy_one, List.length_append, List.length_cons, length_sh, List.length_nil]
    omega
  have hpos : 0 < N u.length := h₁ ▸ Nat.succ_pos a
  have hN' := hN.counts_hop h₀ h₂
  have h₀' : hopCounts N u.length (u ++ v).length 0 = 0 := hopSeq_zero
  refine ⟨fun x x' => IsPlace X (turnBy 1 u ++ turnBy 1 v) x' ∧
      x = hopPlace N u.length (u ++ v).length x', fun y y' => (y'.1 ≤ (u ++ v).length + 4 ∧
        y'.2 ≤ hopCounts N u.length (u ++ v).length y'.1) ∧
          y = hopGap N u.length (u ++ v).length y',
    ⟨fun x' hx' => ⟨_, isPlace_hopPlace hN h₀ hl hpos (hlen ▸ hx'.1), hx', rfl⟩,
      @fun K d e F hF => ?_⟩, ⟨fun x hx => ?_, fun hF => ?_⟩, ?_, fun t ht => ?_⟩
  · obtain ⟨F', hF', h₃, h₄⟩ := exists_isFullColouring
      ((isGapColouring_iff.1 hF.gap).hop (Nat.zero_le 1) hN h₀ hpos h₂ rfl)
      ((isStrandColouring_iff.1 hF.strand).hop le_rfl hN h₀ hpos h₂ rfl)
    refine ⟨F', hF', ?_, ?_⟩
    · rintro _ x' ⟨hx', rfl⟩
      exact view_hopPlace hF hN h₀ hl (fun k _ t _ => h₃ k t) (fun k _ t _ => h₄ k t) (hlen ▸ hx'.1)
        ((hN'.isPlace_iff h₀').1 hx').2
    · rintro _ y' ⟨-, rfl⟩
      exact (h₃ _ _).trans (hopRows_map (F := Prod.mk) (γ := (u.length, 1))
        fun y : ℕ × ℕ => F y.1 y.2 False)
  · obtain ⟨k, t⟩ := x
    obtain ⟨hk, ht⟩ := (hN.isPlace_iff h₀).1 hx
    obtain h | h := le_total k u.length
    · have h₃ : IsPlace X (turnBy 1 u ++ turnBy 1 v) (k + 1, t + 1) := by
        rw [hN'.isPlace_iff h₀', hopCounts, hopSeq_lower h]
        omega
      refine ⟨_, h₃, h₃, ?_⟩
      rw [hopPlace, hopRows, hopSeq_lower h, wrapRow_of_le (by omega)]
    · have h₃ : IsPlace X (turnBy 1 u ++ turnBy 1 v) (k + 3, t + 1) := by
        rw [hN'.isPlace_iff h₀', hopCounts, hopSeq_upper h hk]
        omega
      refine ⟨_, h₃, h₃, ?_⟩
      rw [hopPlace, hopRows, hopSeq_upper h hk, wrapRow_of_le (by omega)]
  · obtain ⟨f, hf, h₃⟩ :=
      (isGapColouring_iff.1 hF.gap).exists_eq_hopRows (Nat.zero_le 1) hN h₀ hpos h₂
    obtain ⟨g, hg, h₄⟩ :=
      (isStrandColouring_iff.1 hF.strand).exists_eq_hopRows le_rfl hN h₀ hpos h₂
    obtain ⟨F', hF', h₅, h₆⟩ := exists_isFullColouring hf hg
    refine ⟨F', hF', ?_, ?_⟩
    · rintro x' _ ⟨hx', rfl⟩
      refine (view_hopPlace hF' hN h₀ hl (fun k hk t ht => ?_) (fun k hk t ht => ?_) (hlen ▸ hx'.1)
        ((hN'.isPlace_iff h₀').1 hx').2).symm
      · simp only [h₅]
        exact h₃ k hk t ht
      · simp only [h₆]
        exact h₄ k hk t ht
    · rintro y' _ ⟨⟨hy, hy'⟩, rfl⟩
      rw [h₃ _ hy _ hy', h₅]
      exact (hopRows_map (F := Prod.mk) (γ := (u.length, 1)) fun y : ℕ × ℕ => f y.1 y.2).symm
  · refine ⟨⟨hlen.le, Nat.zero_le _⟩, ?_⟩
    rw [hlen, hopGap, hopRows, hopSeq_top hl]
  · have h₃ : (turnBy 1 u).length = u.length + 2 := by simp [turnBy_one]
    rw [h₃]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · rw [hopCounts, hopSeq_middle]
      omega
    · rw [hopGap, hopRows, hopSeq_middle, wrapRow_of_le (by omega)]

/-- The gap on the left of all strands is the same in all rows. -/
theorem sphereCarries_refl (X : ι → Colour) (w : List (Slice ι)) :
    SphereCarries X w w Eq fun y y' =>
      y = y' ∨ (y.1 ≤ w.length ∧ y.2 = 0) ∧ y'.1 ≤ w.length ∧ y'.2 = 0 := by
  refine ⟨fun x hx => ⟨x, hx, rfl⟩, @fun K d e F hF => ⟨F, hF, fun x x' h => h ▸ rfl, ?_⟩⟩
  rintro y ⟨k, t⟩ (rfl | ⟨⟨h₁, h₂⟩, h₃, h₄⟩)
  · rfl
  · obtain rfl : t = 0 := h₄
    rw [h₂, hF.gap.left h₁]
    exact hF.gap.left h₃

/-- A closed list of slices with strands led around it is closed. -/
theorem Runs.led_closed {a : ℕ} (h : Runs X a v 0) (n : ℕ) : Runs X a (turnBy n v) 0 :=
  ((runs_mins (Nat.zero_le a) n).append (h.sh_of (by omega) (by omega))).append
    (maxes_runs_zero X n)

/-- **The first strands of a row pass over infinity.** -/
theorem exists_sphereCarries_turnBy {a j : ℕ} (hu : Runs X 0 u a) (hv : Runs X a v 0) (hj : j ≤ a) :
    ∃ R G, SphereCarries X (u ++ v) (turnBy j u ++ turnBy j v) R G ∧
      SphereCarries X (turnBy j u ++ turnBy j v) (u ++ v) (flip R) (flip G) ∧
      G (u.length, j) ((turnBy j u ++ turnBy j v).length, 0) ∧
      ∀ t, t + j ≤ a → G (u.length, t + j) ((turnBy j u).length, t) := by
  induction j with
  | zero =>
    rw [turnBy_zero, turnBy_zero]
    have h := sphereCarries_refl X (u ++ v)
    refine ⟨_, _, h, ?_, Or.inr ⟨⟨by simp, rfl⟩, le_rfl, rfl⟩, fun t _ => Or.inl rfl⟩
    convert h using 1
    · funext x x'
      exact propext eq_comm
    · funext y y'
      exact propext (or_congr eq_comm and_comm)
  | succ j ih =>
    obtain ⟨R, G, h₁, h₂, -, h₃⟩ := ih (by omega)
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a by omega)
    obtain ⟨R', G', h₁', h₂', h₃', h₄'⟩ :=
      exists_sphereCarries_turnBy_one (hu.led j) (hv.led_closed j)
    rw [Nat.add_comm j, turnBy_add, turnBy_add]
    refine ⟨_, _, h₁.trans h₁', ?_, ⟨_, h₃ 1 (by omega), h₃'⟩, fun t ht =>
      ⟨_, ?_, h₄' t (by omega)⟩⟩
    · rw [flip_comp, flip_comp]
      exact h₂'.trans h₂
    · exact Nat.add_assoc t 1 j ▸ h₃ (t + 1) (by omega)

/-- Closed pictures whose colourings correspond on the sphere, with the same region on the left,
correspond in the plane. -/
theorem SphereCarries.carries (h : SphereCarries X w w' R G) (hw' : Runs X 0 w' 0)
    (hG : G (w.length, 0) (w'.length, 0)) :
    Carries X w w' fun x x' => R x x' ∧ IsPlace X w x ∧ IsPlace X w' x' := by
  obtain ⟨N, hN, h₀, h₁⟩ := exists_counts hw'
  refine ⟨fun x' hx' => ?_, @fun K d e F hF => ?_⟩
  · obtain ⟨x, hx, h₂⟩ := h.exists_place x' hx'
    exact ⟨x, hx, h₂, hx, hx'⟩
  · obtain ⟨F', hF', h₂, h₃⟩ := h.exists_colouring hF
    obtain ⟨F'', hF'', h₄, h₅⟩ := exists_isFullColouring
      (fun k hk => ((isGapColouring_iff.1 hF'.gap) k hk).pad (Nat.zero_le 1) (hN k hk)
        fun t => F w.length t False)
      (fun k hk => ((isStrandColouring_iff.1 hF'.strand) k hk).pad le_rfl (hN k hk)
        fun t => F w.length t True)
    refine ⟨F'', hF'', ?_, ?_⟩
    · funext t P
      by_cases hP : P
      · rw [eq_true hP, h₅, h₁, padRow_of_lt (Nat.succ_pos t), Nat.sub_zero]
      · rw [eq_false hP, h₄, h₁]
        obtain _ | t := t
        · exact (padRow_of_le le_rfl).trans (h₃ _ _ hG)
        · exact padRow_of_lt (Nat.succ_pos t)
    · rintro x x' ⟨hx, -, hx'⟩
      have h₆ := ((hN.isPlace_iff h₀).1 hx').2
      rw [← h₂ x x' hx, view, view, h₄, h₄, h₅, padRow_of_le h₆, padRow_of_le h₆.le,
        padRow_of_le (ε := 0) h₆]

/-- **Closed pictures on the sphere.** If the colourings of two closed pictures correspond on the
sphere, such that the gap `j` of a row of the first one is the region on the left of the second one,
then the second one is isotopic to the first one with the first `j` strands of this row led
around. -/
theorem isoIn_turnBy_of_sphereCarries {a j : ℕ} (hu : Runs X 0 u a) (hv : Runs X a v 0)
    (hw' : Runs X 0 w' 0) (hd : (discs (u ++ v)).Nodup) (hd' : (discs w').Nodup)
    (hi : ∀ i, i ∈ discs (u ++ v) ↔ i ∈ discs w') (h : SphereCarries X (u ++ v) w' R G)
    (h' : SphereCarries X w' (u ++ v) (flip R) (flip G)) (hj : j ≤ a)
    (hG : G (u.length, j) (w'.length, 0)) : IsoIn X 0 0 (turnBy j u ++ turnBy j v) w' := by
  obtain ⟨R', G', h₁, h₂, h₃, -⟩ := exists_sphereCarries_turnBy hu hv hj
  have hw : Runs X 0 (turnBy j u ++ turnBy j v) 0 := (hu.led j).append (hv.led_closed j)
  have k₁ := (h₂.trans h).carries hw' ⟨_, h₃, hG⟩
  have k₂ := (h'.trans h₁).carries hw ⟨_, hG, h₃⟩
  have hdiscs : discs (turnBy j u ++ turnBy j v) = discs (u ++ v) := by
    simp [turnBy, discs_append]
  refine isoIn_of_carries hw hw' (hdiscs ▸ hd) hd' (hdiscs ▸ hi) k₁ ?_
  convert k₂ using 1
  funext x x'
  refine propext ⟨fun ⟨⟨y, h₄, h₅⟩, h₆, h₇⟩ => ⟨⟨y, h₅, h₄⟩, h₇, h₆⟩,
    fun ⟨⟨y, h₄, h₅⟩, h₆, h₇⟩ => ⟨⟨y, h₅, h₄⟩, h₇, h₆⟩⟩

end Sphere

end FurtherNotions.PlanarIsotopy
