/-
The maps used to pass from genus `n` to genus `n + 1` in the normal generation of the Torelli
group.
-/
import Canon.Lemmas.StableMappingClass.Torelli.Window
import Canon.Lemmas.StableMappingClass.Twists.HandleTwist

/-!
# Level maps

In the model of the mapping class group on the stabiliser of the surface word the twists of the
chain give `levelA g k : b k ↦ b k (a k)⁻¹`, `levelB g k : a k ↦ a k b k` and the twist `levelC g k`
between the handles `k` and `k + 1`.  From them come the twist `levelD g s` of class
`a (s + 1) - a s`, the pushes `push g s` and `pushB g s` of one foot of the handle `s + 1` along
`a s` and along `b s`, their defect `pushDefect g s`, and the half turn `halfTurn g k`.  The feet of
a handle are the two circles that are left when it is cut open along `a (s + 1)`.  One of them moves
and the other stays, so these pushes act on homology; they are not the bounding pair maps that push
a whole handle.

All of them are carried to the maps of shifted handles by extension along a window.

## Main results

* `StableMappingClass.Torelli.levelA_apply`, `levelB_apply`, `levelC_apply`, `halfTurn_apply`
* `StableMappingClass.Torelli.ext_window_levelA` and its companions.
-/

open scoped commutatorElement

noncomputable section

namespace StableMappingClass.Torelli

open Surface.Johnson (wordStabilizer genA genB)
open StableMappingClass.Handles (ext)

variable {g : ℕ}

/-- The twist `b k ↦ b k (a k)⁻¹`. -/
def levelA (g k : ℕ) : wordStabilizer g := Twists.chainTwist g (2 * k)

/-- The twist `a k ↦ a k b k`. -/
def levelB (g k : ℕ) : wordStabilizer g := Twists.handleTwist g k

/-- The twist between the handles `k` and `k + 1`. -/
def levelC (g k : ℕ) : wordStabilizer g := Twists.chainTwist g (2 * k + 1)

/-- The twist of class `a (s + 1) - a s` that fixes `a s`. -/
def levelD (g s : ℕ) : wordStabilizer g :=
  (levelB g s * levelB g (s + 1))⁻¹ * levelC g s * (levelB g s * levelB g (s + 1))

/-- The push of one foot of the handle `s + 1` along `a s`, with an inverse twist about the foot.
It takes the class `b (s + 1)` to `b (s + 1) + a s`, so it is not in the Torelli group. -/
def push (g s : ℕ) : wordStabilizer g :=
  levelD g s * (levelA g s)⁻¹ * (levelA g (s + 1))⁻¹

/-- The half turn `A B A` of the handle `k`. -/
def halfTurn (g k : ℕ) : wordStabilizer g := levelA g k * levelB g k * levelA g k

/-- The push of one foot of the handle `s + 1` along `b s`. -/
def pushB (g s : ℕ) : wordStabilizer g := halfTurn g s * push g s * (halfTurn g s)⁻¹

/-- The exchange of the handles `r` and `r + 1`: `a r ↦ c a (r + 1) c⁻¹`, `a (r + 1) ↦ a r`,
with `c` the commutator of the handle `r`. -/
def swapHandles (r : ℕ) (hr : r + 1 + 1 ≤ g) : wordStabilizer g := (rot r 1 1 hr)⁻¹

/-- The push of one foot of the handle `r + 2` along the image of `a r` beside the handle
`r + 1`. -/
def pushFar (r : ℕ) (hr : r + 2 < g) : wordStabilizer g :=
  swapHandles r (by omega) * push g (r + 1) * (swapHandles r (by omega))⁻¹

/-- The commutator of the two pushes times the square of the twist of the moving handle. -/
def pushDefect (g s : ℕ) : wordStabilizer g :=
  push g s * pushB g s * (push g s)⁻¹ * (pushB g s)⁻¹ * (levelA g (s + 1) * levelA g (s + 1))

/-- The element that carries the defect of the pushes to a bounding pair map. -/
def defectMove (g s : ℕ) : wordStabilizer g :=
  levelA g (s + 1) * levelB g (s + 1) *
    (levelB g (s + 1) * levelA g (s + 1) * levelD g s * levelC g s * levelA g s * levelB g s *
      (levelA g (s + 1))⁻¹ * (levelB g (s + 1))⁻¹ * levelC g s * levelB g (s + 1) * levelA g s *
      levelC g s * (levelA g s)⁻¹ * levelA g (s + 1) * levelB g (s + 1))

/-! ### Values -/

/-- The twist `levelA` on the handles. -/
theorem levelA_apply {k i : ℕ} (hk : k < g) (hi : i < g) :
    (levelA g k : MulAut (HandleFree g)) (handleA g i) = handleA g i ∧
      (levelA g k : MulAut (HandleFree g)) (handleB g i) =
        if i = k then handleB g k * (handleA g k)⁻¹ else handleB g i := by
  have e := Twists.chainTwist_even (g := g) ⟨k, hk⟩
  have h₁ := e (.inl ⟨i, hi⟩)
  have h₂ := e (.inr ⟨i, hi⟩)
  simp only [levelA, handleA, handleB, dif_pos hi, dif_pos hk]
  refine ⟨h₁.trans (if_neg (by simp)), h₂.trans ?_⟩
  simp [Fin.ext_iff]

/-- The twist `levelB` on the handles. -/
theorem levelB_apply {k i : ℕ} (hk : k < g) (hi : i < g) :
    (levelB g k : MulAut (HandleFree g)) (handleA g i) =
        (if i = k then handleA g k * handleB g k else handleA g i) ∧
      (levelB g k : MulAut (HandleFree g)) (handleB g i) = handleB g i := by
  have e := Twists.handleTwist_of (g := g) ⟨k, hk⟩
  have h₁ := e (.inl ⟨i, hi⟩)
  have h₂ := e (.inr ⟨i, hi⟩)
  simp only [levelB, handleA, handleB, dif_pos hi, dif_pos hk]
  refine ⟨h₁.trans ?_, h₂.trans (if_neg (by simp))⟩
  simp [Fin.ext_iff]

/-- The word of the gap after the handle `k`. -/
def gapWord (g k : ℕ) : HandleFree g :=
  (handleA g k)⁻¹ * (handleB g k)⁻¹ * handleA g (k + 1) * handleB g (k + 1)

/-- The twist `levelC` on the handles. -/
theorem levelC_apply {k i : ℕ} (hk : k + 1 < g) (hi : i < g) :
    (levelC g k : MulAut (HandleFree g)) (handleA g i) =
        (if i = k then handleA g k * (gapWord g k)⁻¹
        else if i = k + 1 then gapWord g k * handleA g (k + 1) else handleA g i) ∧
      (levelC g k : MulAut (HandleFree g)) (handleB g i) =
        (if i = k then gapWord g k * handleB g k
        else if i = k + 1 then handleB g (k + 1) * (gapWord g k)⁻¹ else handleB g i) := by
  have hk' : k < g := by omega
  have e := Twists.chainTwist_odd (g := g) (k := ⟨k, hk'⟩) (k' := ⟨k + 1, hk⟩) rfl
  have h₁ := e (.inl ⟨i, hi⟩)
  have h₂ := e (.inr ⟨i, hi⟩)
  simp only [levelC, gapWord, handleA, handleB, dif_pos hi, dif_pos hk, dif_pos hk']
  exact ⟨h₁.trans (by simp [Fin.ext_iff]), h₂.trans (by simp [Fin.ext_iff])⟩

/-- The half turn on its handle. -/
theorem halfTurn_apply {k : ℕ} (hk : k < g) :
    (halfTurn g k : MulAut (HandleFree g)) (handleA g k) =
        handleA g k * handleB g k * (handleA g k)⁻¹ ∧
      (halfTurn g k : MulAut (HandleFree g)) (handleB g k) = (handleA g k)⁻¹ := by
  simp only [halfTurn, Subgroup.coe_mul, MulAut.mul_apply, levelA_apply hk hk, levelB_apply hk hk,
    if_pos, map_mul, map_inv]
  constructor <;> group

/-- The half turn fixes the other handles. -/
theorem halfTurn_out {k i : ℕ} (hk : k < g) (hi : i < g) (hne : i ≠ k) :
    (halfTurn g k : MulAut (HandleFree g)) (handleA g i) = handleA g i ∧
      (halfTurn g k : MulAut (HandleFree g)) (handleB g i) = handleB g i := by
  simp only [halfTurn, Subgroup.coe_mul, MulAut.mul_apply, levelA_apply hk hi, levelB_apply hk hi,
    if_neg hne, and_self]

/-! ### Extension along windows -/

variable {k r : ℕ}

/-- A window carries `levelA` to that of the shifted handle. -/
theorem ext_window_levelA (h : r + k ≤ g) {j : ℕ} (hj : j < k) :
    ext (window r h) (levelA k j : MulAut (HandleFree k)) =
      (levelA g (r + j) : MulAut (HandleFree g)) := by
  refine eq_ext_window h (fun i hi => ?_) fun i hi ho => ?_
  · simp only [levelA_apply hj hi, levelA_apply (show r + j < g by omega)
      (show r + i < g by omega), Nat.add_left_cancel_iff, (shift_handle h hi).1, true_and]
    split_ifs <;> simp [shift_handle h hi, shift_handle h hj]
  · simp only [levelA_apply (show r + j < g by omega) hi, if_neg (show i ≠ r + j by omega),
      and_self]

/-- A window carries `levelB` to that of the shifted handle. -/
theorem ext_window_levelB (h : r + k ≤ g) {j : ℕ} (hj : j < k) :
    ext (window r h) (levelB k j : MulAut (HandleFree k)) =
      (levelB g (r + j) : MulAut (HandleFree g)) := by
  refine eq_ext_window h (fun i hi => ?_) fun i hi ho => ?_
  · simp only [levelB_apply hj hi, levelB_apply (show r + j < g by omega)
      (show r + i < g by omega), Nat.add_left_cancel_iff, (shift_handle h hi).2, and_true]
    split_ifs <;> simp [shift_handle h hi, shift_handle h hj]
  · simp only [levelB_apply (show r + j < g by omega) hi, if_neg (show i ≠ r + j by omega),
      and_self]

/-- A window carries `levelC` to that of the shifted handles. -/
theorem ext_window_levelC (h : r + k ≤ g) {j : ℕ} (hj : j + 1 < k) :
    ext (window r h) (levelC k j : MulAut (HandleFree k)) =
      (levelC g (r + j) : MulAut (HandleFree g)) := by
  have hj' : j < k := by omega
  refine eq_ext_window h (fun i hi => ?_) fun i hi ho => ?_
  · simp only [levelC_apply hj hi, levelC_apply (show r + j + 1 < g by omega)
      (show r + i < g by omega), Nat.add_left_cancel_iff, Nat.add_assoc]
    constructor <;> split_ifs <;>
      simp [gapWord, shift_handle h hi, shift_handle h hj, shift_handle h hj', Nat.add_assoc]
  · simp only [levelC_apply (show r + j + 1 < g by omega) hi, if_neg (show i ≠ r + j by omega),
      if_neg (show i ≠ r + j + 1 by omega), and_self]

/-- A window carries `levelD` to that of the shifted handles. -/
theorem ext_window_levelD (h : r + k ≤ g) {j : ℕ} (hj : j + 1 < k) :
    ext (window r h) (levelD k j : MulAut (HandleFree k)) =
      (levelD g (r + j) : MulAut (HandleFree g)) := by
  simp only [levelD, Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv,
    ext_window_levelB h (show j < k by omega), ext_window_levelB h hj, ext_window_levelC h hj,
    Nat.add_assoc]

/-- A window carries `push` to that of the shifted handles. -/
theorem ext_window_push (h : r + k ≤ g) {j : ℕ} (hj : j + 1 < k) :
    ext (window r h) (push k j : MulAut (HandleFree k)) =
      (push g (r + j) : MulAut (HandleFree g)) := by
  simp only [push, Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv,
    ext_window_levelD h hj, ext_window_levelA h hj, ext_window_levelA h (show j < k by omega),
    Nat.add_assoc]

/-- A window carries the half turn to that of the shifted handle. -/
theorem ext_window_halfTurn (h : r + k ≤ g) {j : ℕ} (hj : j < k) :
    ext (window r h) (halfTurn k j : MulAut (HandleFree k)) =
      (halfTurn g (r + j) : MulAut (HandleFree g)) := by
  simp only [halfTurn, Subgroup.coe_mul, map_mul, ext_window_levelA h hj, ext_window_levelB h hj]

/-- A window carries `pushB` to that of the shifted handles. -/
theorem ext_window_pushB (h : r + k ≤ g) {j : ℕ} (hj : j + 1 < k) :
    ext (window r h) (pushB k j : MulAut (HandleFree k)) =
      (pushB g (r + j) : MulAut (HandleFree g)) := by
  simp only [pushB, Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv,
    ext_window_push h hj, ext_window_halfTurn h (show j < k by omega)]

/-- A window carries the defect of the pushes to that of the shifted handles. -/
theorem ext_window_pushDefect (h : r + k ≤ g) {j : ℕ} (hj : j + 1 < k) :
    ext (window r h) (pushDefect k j : MulAut (HandleFree k)) =
      (pushDefect g (r + j) : MulAut (HandleFree g)) := by
  simp only [pushDefect, Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv,
    ext_window_push h hj, ext_window_pushB h hj, ext_window_levelA h hj, Nat.add_assoc]

/-- A window carries `defectMove` to that of the shifted handles. -/
theorem ext_window_defectMove (h : r + k ≤ g) {j : ℕ} (hj : j + 1 < k) :
    ext (window r h) (defectMove k j : MulAut (HandleFree k)) =
      (defectMove g (r + j) : MulAut (HandleFree g)) := by
  simp only [defectMove, Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv,
    ext_window_levelA h hj, ext_window_levelB h hj, ext_window_levelA h (show j < k by omega),
    ext_window_levelB h (show j < k by omega), ext_window_levelC h hj, ext_window_levelD h hj,
    Nat.add_assoc]

/-- A window carries a separating twist to that of the shifted block. -/
theorem ext_window_sepTwist (h : r + k ≤ g) {p q : ℕ} (hq : q ≤ k) :
    ext (window r h) (sepTwist p q hq : MulAut (HandleFree k)) =
      (sepTwist (r + p) (r + q) (show r + q ≤ g by omega) : MulAut (HandleFree g)) := by
  have hq' : r + q ≤ g := by omega
  refine eq_ext_window h (fun i hi => ?_) fun i hi ho =>
    (sepTwist_out (hq := hq') hi (by omega)).1
  rcases (show (i < p ∨ q ≤ i) ∨ (p ≤ i ∧ i < q) by omega) with ho | ⟨h₁, h₂⟩
  · simp only [(sepTwist_out (hq := hq) hi ho).1,
      (sepTwist_out (hq := hq') (show r + i < g by omega)
        (show r + i < r + p ∨ r + q ≤ r + i by omega)).1, shift_handle h hi, and_self]
  · simp only [(sepTwist_mem (hq := hq) h₁ h₂).1,
      (sepTwist_mem (hq := hq') (show r + p ≤ r + i by omega) (show r + i < r + q by omega)).1,
      map_mul, map_inv, shift_handle h hi, shift_seg h hq, and_self]

/-- A window carries a bounding pair map to that of the shifted block. -/
theorem ext_window_bpMap (h : r + k ≤ g) {p m : ℕ} (hm : m < k) :
    ext (window r h) (bpMap p m hm : MulAut (HandleFree k)) =
      (bpMap (r + p) (r + m) (show r + m < g by omega) : MulAut (HandleFree g)) := by
  have hm' : r + m < g := by omega
  refine eq_ext_window h (fun i hi => ?_) fun i hi ho =>
    (bpMap_out (hh := hm') hi (by omega)).1
  rcases (show (i < p ∨ m < i) ∨ (p ≤ i ∧ i < m) ∨ (i = m ∧ p ≤ m) by omega) with
    ho | ⟨h₁, h₂⟩ | ⟨rfl, hpm⟩
  · simp only [(bpMap_out (hh := hm) hi ho).1,
      (bpMap_out (hh := hm') (show r + i < g by omega)
        (show r + i < r + p ∨ r + m < r + i by omega)).1, shift_handle h hi, and_self]
  · simp only [(bpMap_mem (hh := hm) h₁ h₂).1,
      (bpMap_mem (hh := hm') (show r + p ≤ r + i by omega) (show r + i < r + m by omega)).1,
      pivotWord, map_mul, map_inv, shift_handle h hi, shift_handle h hm, shift_seg h hm.le,
      and_self]
  · simp only [(bpMap_pivot (hh := hi) hpm).1,
      (bpMap_pivot (hh := hm') (show r + p ≤ r + i by omega)).1, map_mul, shift_handle h hi,
      shift_seg h hi.le, and_self]

/-- A window carries the exchange of two neighbours to that of the shifted handles. -/
theorem ext_window_swapHandles (h : r + k ≤ g) {j : ℕ} (hj : j + 1 + 1 ≤ k) :
    ext (window r h) (swapHandles j hj : MulAut (HandleFree k)) =
      (swapHandles (r + j) (show r + j + 1 + 1 ≤ g by omega) : MulAut (HandleFree g)) := by
  have hj' : r + j + 1 + 1 ≤ g := by omega
  simp only [swapHandles, InvMemClass.coe_inv, map_inv, inv_inj]
  refine eq_ext_window h (fun i hi => ?_) fun i hi ho =>
    (rot_out (hq := hj') hi (by omega)).1
  rcases (show (i < j ∨ j + 1 + 1 ≤ i) ∨ i = j ∨ i = j + 1 by omega) with ho | hij | hij
  · simp only [(rot_out (hq := hj) hi ho).1,
      (rot_out (hq := hj') (show r + i < g by omega)
        (show r + i < r + j ∨ r + j + 1 + 1 ≤ r + i by omega)).1, shift_handle h hi, and_self]
  · subst hij
    simp only [rot_mem_fst (hq := hj) le_rfl (Nat.lt_succ_self i),
      rot_mem_fst (hq := hj') le_rfl (Nat.lt_succ_self (r + i)),
      shift_handle h (show i + 1 < k by omega), Nat.add_assoc, and_self]
  · subst hij
    obtain ⟨e₁, e₂⟩ := rot_mem_snd (hq := hj') (i := r + j + 1) le_rfl (Nat.lt_succ_self _)
    simp only [rot_mem_snd (hq := hj) le_rfl (Nat.lt_succ_self (j + 1)), e₁, e₂,
      Nat.add_sub_cancel, ← Nat.add_assoc, map_mul, map_inv, shift_handle h (show j < k by omega),
      shift_seg h hj, and_self]

/-- A window carries the far push to that of the shifted handles. -/
theorem ext_window_pushFar (h : r + k ≤ g) {j : ℕ} (hj : j + 2 < k) :
    ext (window r h) (pushFar j hj : MulAut (HandleFree k)) =
      (pushFar (r + j) (show r + j + 2 < g by omega) : MulAut (HandleFree g)) := by
  simp only [pushFar, Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv,
    ext_window_swapHandles h (show j + 1 + 1 ≤ k by omega),
    ext_window_push h (show j + 1 + 1 < k from hj), Nat.add_assoc]

end StableMappingClass.Torelli
