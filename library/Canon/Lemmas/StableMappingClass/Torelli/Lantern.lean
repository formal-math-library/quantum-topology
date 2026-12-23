/-
The lantern identity and the normal closure of a bounding pair map of genus one.
-/
import Canon.Lemmas.StableMappingClass.Torelli.SegmentMaps

/-!
# Separating twists and bounding pair maps from one of genus one

Let `N` be a normal subgroup of the stabiliser of the surface word that contains the bounding pair
map of the first handle.  Then it contains every bounding pair map `bpMap p h` and, for three or
more handles, every separating twist `sepTwist p q`: a bounding pair map is a product of ones of
genus one, the twist about one handle is a product of three bounding pair maps (lantern), and the
twist about one handle more differs from the product of two twists by a commutator of bounding
pair maps.

## Main results

* `StableMappingClass.Torelli.lantern`: `T` is a product of three bounding pair maps.
* `StableMappingClass.Torelli.commutator_bpMap`: the commutator of the pushes round one handle.
* `StableMappingClass.Torelli.bpMap_mem_normal`, `StableMappingClass.Torelli.sepTwist_mem_normal`.
-/

open scoped commutatorElement

noncomputable section

namespace StableMappingClass.Torelli

open Surface.Johnson (wordStabilizer)

variable {g : ℕ}

/-! ### Three changes of basis -/

/-- The images of `a` under the slide of the handle `h` to the front of the block `l, …, h`. -/
def slideImageA (g l h i : ℕ) : HandleFree g :=
  if i = l then handleA g h else (handleA g h)⁻¹ * handleA g (i - 1) * handleA g h

/-- The images of `b` under the slide. -/
def slideImageB (g l h i : ℕ) : HandleFree g :=
  if i = l then (handleA g h)⁻¹ * seg g l h * handleA g h * handleB g h
  else (handleA g h)⁻¹ * handleB g (i - 1) * handleA g h

/-- The images of `a` under the inverse slide. -/
def slideInvImageA (g l h i : ℕ) : HandleFree g :=
  if i = h then handleA g l else handleA g l * handleA g (i + 1) * (handleA g l)⁻¹

/-- The images of `b` under the inverse slide. -/
def slideInvImageB (g l h i : ℕ) : HandleFree g :=
  if i = h then (seg g (l + 1) (h + 1))⁻¹ * handleB g l
  else handleA g l * handleB g (i + 1) * (handleA g l)⁻¹

private theorem slide_seg {l h : ℕ} (hlh : l ≤ h) (hh : h < g) :
    (blockEndo l (h + 1) (slideImageA g l h) (slideImageB g l h) (seg g (l + 1) (h + 1)) =
        (handleA g h)⁻¹ * seg g l h * handleA g h ∧
      blockEndo l (h + 1) (slideImageA g l h) (slideImageB g l h) (seg g l (h + 1)) =
        seg g l (h + 1)) ∧
    blockEndo l (h + 1) (slideInvImageA g l h) (slideInvImageB g l h) (seg g l h) =
      handleA g l * seg g (l + 1) (h + 1) * (handleA g l)⁻¹ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hlh
  have e₁ : blockEndo l (l + n + 1) (slideImageA g l (l + n)) (slideImageB g l (l + n))
      (seg g (l + 1) (l + n + 1)) =
        (handleA g (l + n))⁻¹ * seg g l (l + n) * handleA g (l + n) := by
    have := map_seg (g := g)
      (blockEndo l (l + n + 1) (slideImageA g l (l + n)) (slideImageB g l (l + n)))
      (handleA g (l + n))⁻¹ (p := l + 1) (p' := l) (n := n) fun m hm => by
        simp [blockEndo_mem (p := l) (q := l + n + 1) _ _ (show l + 1 + m < g by omega)
          (by omega) (by omega), slideImageA, slideImageB, show l + 1 + m ≠ l by omega,
          show l + 1 + m - 1 = l + m by omega]
    rwa [inv_inv, show l + 1 + n = l + n + 1 by omega] at this
  refine ⟨⟨e₁, ?_⟩, ?_⟩
  · conv_lhs => rw [← seg_trans (g := g) (Nat.le_succ l) (show l + 1 ≤ l + n + 1 by omega)]
    rw [seg_succ (Nat.le_add_right l n), map_mul, e₁, seg_single, map_commutatorElement]
    simp only [blockEndo_mem (p := l) (q := l + n + 1) _ _ (show l < g by omega) le_rfl
      (show l < l + n + 1 by omega), slideImageA, slideImageB, if_pos, commutatorElement_def]
    group
  · have := map_seg (g := g)
      (blockEndo l (l + n + 1) (slideInvImageA g l (l + n)) (slideInvImageB g l (l + n)))
      (handleA g l) (p := l) (p' := l + 1) (n := n) fun m hm => by
        simp [blockEndo_mem (p := l) (q := l + n + 1) _ _ (show l + m < g by omega)
          (by omega) (by omega), slideInvImageA, slideInvImageB, show m ≠ n by omega,
          show l + m + 1 = l + 1 + m by omega]
    rwa [show l + 1 + n = l + n + 1 by omega] at this

/-- The slide of the handle `h` to the front of the block `l, …, h`, in which its curve
`a b a⁻¹` is replaced by `c a b a⁻¹`, `c` the word of the handles passed. -/
def slide (l h : ℕ) (hh : h < g) : wordStabilizer g :=
  blockMap l (h + 1) hh (slideImageA g l h) (slideImageB g l h) (slideInvImageA g l h)
    (slideInvImageB g l h)
    (fun i h₁ h₂ => by
      have e := fun m (hm : l ≤ m) (hm' : m < h + 1) => blockEndo_mem (p := l) (q := h + 1)
        (slideInvImageA g l h) (slideInvImageB g l h) (show m < g by omega) hm hm'
      obtain ⟨-, hs⟩ := slide_seg (g := g) (l := l) (h := h) (by omega) hh
      rcases eq_or_ne i l with rfl | h₃
      · simp [slideImageA, slideImageB, hs, e h (by omega) (by omega), slideInvImageA,
          slideInvImageB, mul_assoc]
      · simp [slideImageA, slideImageB, h₃, e h (by omega) (by omega),
          e (i - 1) (by omega) (by omega), slideInvImageA, slideInvImageB,
          show i - 1 ≠ h by omega, show i - 1 + 1 = i by omega, mul_assoc])
    (fun i h₁ h₂ => by
      have e := fun m (hm : l ≤ m) (hm' : m < h + 1) => blockEndo_mem (p := l) (q := h + 1)
        (slideImageA g l h) (slideImageB g l h) (show m < g by omega) hm hm'
      obtain ⟨⟨hs, -⟩, -⟩ := slide_seg (g := g) (l := l) (h := h) (by omega) hh
      rcases eq_or_ne i h with rfl | h₃
      · simp [slideInvImageA, slideInvImageB, hs, e l le_rfl (by omega), slideImageA,
          slideImageB, mul_assoc]
      · simp [slideInvImageA, slideInvImageB, h₃, e l le_rfl (by omega),
          e (i + 1) (by omega) (by omega), slideImageA, slideImageB,
          show i + 1 ≠ l by omega, mul_assoc])
    (by
      rcases le_or_gt l h with hlh | hlh
      · exact (slide_seg hlh hh).1.2
      · simp [seg_of_le (show h + 1 ≤ l by omega)])

/-- The quarter turn of the handle `h`. -/
def turn (h : ℕ) (hh : h < g) : wordStabilizer g :=
  blockMap h (h + 1) hh (fun i => (handleB g i)⁻¹)
    (fun i => handleB g i * handleA g i * (handleB g i)⁻¹)
    (fun i => handleA g i * handleB g i * (handleA g i)⁻¹) (fun i => (handleA g i)⁻¹)
    (fun i h₁ h₂ => by
      simp [blockEndo_mem (p := h) (q := h + 1) _ _ (show i < g by omega) h₁ h₂, mul_assoc])
    (fun i h₁ h₂ => by
      simp [blockEndo_mem (p := h) (q := h + 1) _ _ (show i < g by omega) h₁ h₂, mul_assoc])
    (by
      rw [seg_single, map_commutatorElement]
      simp only [blockEndo_mem (p := h) (q := h + 1) _ _ hh le_rfl (Nat.lt_succ_self h),
        commutatorElement_def]
      group)

/-- The images of `a` under the change of basis of the lantern. -/
def lanternImageA (g h i : ℕ) : HandleFree g :=
  if i = h then handleA g (h + 1)
  else (handleA g (h + 1))⁻¹ * handleA g h * seg g (h + 1) (h + 2)

/-- The images of `b` under the change of basis of the lantern. -/
def lanternImageB (g h i : ℕ) : HandleFree g :=
  if i = h then
    (handleA g (h + 1))⁻¹ * (handleA g h * handleB g h * (handleA g h)⁻¹) * handleA g (h + 1) *
      handleB g (h + 1)
  else (seg g (h + 1) (h + 2))⁻¹ * handleB g h * seg g (h + 1) (h + 2)

/-- The image of the word of the second handle under the inverse change of basis. -/
def lanternInvWord (g h : ℕ) : HandleFree g :=
  ⁅handleA g h,
    handleA g (h + 1) * (handleB g (h + 1))⁻¹ * (handleA g (h + 1))⁻¹ * handleB g h⁆

/-- The images of `a` under the inverse change of basis. -/
def lanternInvImageA (g h i : ℕ) : HandleFree g :=
  if i = h then handleA g h * handleA g (h + 1) * (lanternInvWord g h)⁻¹ else handleA g h

/-- The images of `b` under the inverse change of basis. -/
def lanternInvImageB (g h i : ℕ) : HandleFree g :=
  if i = h then lanternInvWord g h * handleB g (h + 1) * (lanternInvWord g h)⁻¹
  else handleA g (h + 1) * (handleB g (h + 1))⁻¹ * (handleA g (h + 1))⁻¹ * handleB g h

/-- The change of basis of two handles that carries `a b a⁻¹` to the product of the two. -/
def lanternMove (h : ℕ) (hh : h + 1 < g) : wordStabilizer g :=
  blockMap h (h + 2) hh (lanternImageA g h) (lanternImageB g h) (lanternInvImageA g h)
    (lanternInvImageB g h)
    (fun i h₁ h₂ => by
      have e := blockEndo_mem (p := h) (q := h + 2) (lanternInvImageA g h) (lanternInvImageB g h)
        (show h < g by omega) le_rfl (by omega)
      have e' := blockEndo_mem (p := h) (q := h + 2) (lanternInvImageA g h) (lanternInvImageB g h)
        hh (by omega) (by omega)
      rcases (show i = h ∨ i = h + 1 by omega) with hih | hih
      all_goals
        rw [hih]
        simp only [lanternImageA, lanternImageB, lanternInvImageA, lanternInvImageB,
          lanternInvWord, seg_single, map_mul, map_inv, e, e',
          commutatorElement_def, if_pos, if_neg (show h + 1 ≠ h by omega)]
        constructor <;> group)
    (fun i h₁ h₂ => by
      have e := blockEndo_mem (p := h) (q := h + 2) (lanternImageA g h) (lanternImageB g h)
        (show h < g by omega) le_rfl (by omega)
      have e' := blockEndo_mem (p := h) (q := h + 2) (lanternImageA g h) (lanternImageB g h)
        hh (by omega) (by omega)
      rcases (show i = h ∨ i = h + 1 by omega) with hih | hih
      all_goals
        rw [hih]
        simp only [lanternImageA, lanternImageB, lanternInvImageA, lanternInvImageB,
          lanternInvWord, seg_single, map_mul, map_inv, e, e',
          commutatorElement_def, if_pos, if_neg (show h + 1 ≠ h by omega)]
        constructor <;> group)
    (by
      rw [seg_succ (show h ≤ h + 1 by omega), seg_single, map_mul, map_commutatorElement,
        map_commutatorElement]
      simp only [blockEndo_mem (p := h) (q := h + 2) _ _ (show h < g by omega) le_rfl
        (show h < h + 2 by omega), blockEndo_mem (p := h) (q := h + 2) _ _ hh
        (show h ≤ h + 1 by omega) (show h + 1 < h + 2 by omega), lanternImageA, lanternImageB,
        seg_single, commutatorElement_def, if_pos, if_neg (show h + 1 ≠ h by omega)]
      group)

/-- The slide on the first handle of its block. -/
theorem slide_first {l h : ℕ} {hh : h < g} (hlh : l ≤ h) :
    (slide l h hh : MulAut (HandleFree g)) (handleA g l) = handleA g h ∧
      (slide l h hh : MulAut (HandleFree g)) (handleB g l) =
        (handleA g h)⁻¹ * seg g l h * handleA g h * handleB g h := by
  obtain ⟨e₁, e₂⟩ := (blockMap_mem (p := l) (q := h + 1) (hq := hh) (fA := slideImageA g l h)
    (fB := slideImageB g l h) (gA := slideInvImageA g l h) (gB := slideInvImageB g l h)
    le_rfl (Nat.lt_succ_of_le hlh)).1
  simp only [slideImageA, slideImageB, if_pos] at e₁ e₂
  exact ⟨e₁, e₂⟩

/-- The slide on a later handle of its block. -/
theorem slide_succ {l h : ℕ} {hh : h < g} {i : ℕ} (h₁ : l < i) (h₂ : i ≤ h) :
    (slide l h hh : MulAut (HandleFree g)) (handleA g i) =
        (handleA g h)⁻¹ * handleA g (i - 1) * handleA g h ∧
      (slide l h hh : MulAut (HandleFree g)) (handleB g i) =
        (handleA g h)⁻¹ * handleB g (i - 1) * handleA g h := by
  obtain ⟨e₁, e₂⟩ := (blockMap_mem (p := l) (q := h + 1) (hq := hh) (fA := slideImageA g l h)
    (fB := slideImageB g l h) (gA := slideInvImageA g l h) (gB := slideInvImageB g l h)
    h₁.le (Nat.lt_succ_of_le h₂)).1
  simp only [slideImageA, slideImageB, if_neg h₁.ne'] at e₁ e₂
  exact ⟨e₁, e₂⟩

/-- The slide fixes the handles outside its block. -/
theorem slide_out {l h : ℕ} {hh : h < g} {i : ℕ} (hi : i < g) (ho : i < l ∨ h < i) :
    (slide l h hh : MulAut (HandleFree g)) (handleA g i) = handleA g i ∧
      (slide l h hh : MulAut (HandleFree g)) (handleB g i) = handleB g i :=
  (blockMap_out (p := l) (q := h + 1) hi ho).1

/-- The quarter turn and its inverse on their handle. -/
theorem turn_apply {h : ℕ} {hh : h < g} :
    ((turn h hh : MulAut (HandleFree g)) (handleA g h) = (handleB g h)⁻¹ ∧
      (turn h hh : MulAut (HandleFree g)) (handleB g h) =
        handleB g h * handleA g h * (handleB g h)⁻¹) ∧
    ((turn h hh : MulAut (HandleFree g))⁻¹ (handleA g h) =
        handleA g h * handleB g h * (handleA g h)⁻¹ ∧
      (turn h hh : MulAut (HandleFree g))⁻¹ (handleB g h) = (handleA g h)⁻¹) :=
  blockMap_mem le_rfl (Nat.lt_succ_self h)

/-- The quarter turn and its inverse fix the other handles. -/
theorem turn_out {h : ℕ} {hh : h < g} {i : ℕ} (hi : i < g) (ho : i < h ∨ h < i) :
    ((turn h hh : MulAut (HandleFree g)) (handleA g i) = handleA g i ∧
      (turn h hh : MulAut (HandleFree g)) (handleB g i) = handleB g i) ∧
    ((turn h hh : MulAut (HandleFree g))⁻¹ (handleA g i) = handleA g i ∧
      (turn h hh : MulAut (HandleFree g))⁻¹ (handleB g i) = handleB g i) :=
  blockMap_out (p := h) (q := h + 1) hi ho

/-- The change of basis of the lantern and its inverse on a handle of theirs. -/
theorem lanternMove_apply {h : ℕ} {hh : h + 1 < g} {i : ℕ} (h₁ : h ≤ i) (h₂ : i < h + 2) :
    ((lanternMove h hh : MulAut (HandleFree g)) (handleA g i) = lanternImageA g h i ∧
      (lanternMove h hh : MulAut (HandleFree g)) (handleB g i) = lanternImageB g h i) ∧
    ((lanternMove h hh : MulAut (HandleFree g))⁻¹ (handleA g i) = lanternInvImageA g h i ∧
      (lanternMove h hh : MulAut (HandleFree g))⁻¹ (handleB g i) = lanternInvImageB g h i) :=
  blockMap_mem h₁ h₂

/-- The change of basis of the lantern and its inverse fix the other handles. -/
theorem lanternMove_out {h : ℕ} {hh : h + 1 < g} {i : ℕ} (hi : i < g)
    (ho : i < h ∨ h + 2 ≤ i) :
    ((lanternMove h hh : MulAut (HandleFree g)) (handleA g i) = handleA g i ∧
      (lanternMove h hh : MulAut (HandleFree g)) (handleB g i) = handleB g i) ∧
    ((lanternMove h hh : MulAut (HandleFree g))⁻¹ (handleA g i) = handleA g i ∧
      (lanternMove h hh : MulAut (HandleFree g))⁻¹ (handleB g i) = handleB g i) :=
  blockMap_out (p := h) (q := h + 2) hi ho

/-! ### Relations -/

/-- A bounding pair map is a conjugate of one of genus one times the map with one handle fewer. -/
theorem bpMap_eq_conj_mul {j h : ℕ} (hjh : j < h) (hh : h < g) :
    bpMap j h hh = slide (j + 1) h hh * bpMap j (j + 1) (by omega) * (slide (j + 1) h hh)⁻¹ *
      bpMap (j + 1) h hh := by
  suffices key : bpMap j h hh * (bpMap (j + 1) h hh)⁻¹ * slide (j + 1) h hh =
      slide (j + 1) h hh * bpMap j (j + 1) (by omega) by
    rw [← key]; group
  have hj : j + 1 ≤ h := hjh
  have hj' : j + 1 < g := by omega
  have hcs : seg g j h = seg g j (j + 1) * seg g (j + 1) h :=
    (seg_trans (Nat.le_succ j) hj).symm
  obtain ⟨⟨eA, eB⟩, -⟩ := bpMap_pivot (g := g) (hh := hh) hjh.le
  obtain ⟨-, ⟨fA, fB⟩⟩ := bpMap_pivot (g := g) (hh := hh) hj
  have eu : (bpMap j h hh : MulAut (HandleFree g)) (seg g (j + 1) h) =
      pivotWord g j h * seg g (j + 1) h * (pivotWord g j h)⁻¹ :=
    map_seg_conj _ _ fun i h₁ h₂ => (bpMap_mem (by omega) h₂).1
  have eu' := (bpMap_seg (g := g) (p := j + 1) (hh := hh)).2
  have sd : (slide (j + 1) h hh : MulAut (HandleFree g)) (seg g j (j + 1)) = seg g j (j + 1) :=
    map_seg_self _ fun i _ h₂ => slide_out (by omega) (Or.inl h₂)
  obtain ⟨sA, sB⟩ := slide_first (g := g) (hh := hh) hj
  refine ext_handles fun i hi => ?_
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, MulAut.mul_apply]
  rcases (show (i < j ∨ h < i) ∨ i = j ∨ i = j + 1 ∨ (j + 1 < i ∧ i ≤ h) by omega) with
    ho | rfl | rfl | ⟨h₁, h₂⟩
  · simp only [slide_out (hh := hh) hi (show i < j + 1 ∨ h < i by omega),
      bpMap_out (hh := hh) hi ho, bpMap_out (hh := hh) hi (show i < j + 1 ∨ h < i by omega),
      bpMap_out (hh := hj') hi (show i < j ∨ j + 1 < i by omega), and_self]
  · simp only [slide_out (hh := hh) hi (show i < i + 1 ∨ h < i by omega),
      bpMap_out (hh := hh) hi (show i < i + 1 ∨ h < i by omega),
      (bpMap_mem (g := g) (hh := hh) le_rfl hjh).1,
      (bpMap_mem (g := g) (hh := hj') le_rfl (Nat.lt_succ_self i)).1,
      map_mul, map_inv, pivotWord, sd, sA, sB, hcs]
    constructor <;> group
  · simp only [sA, sB, (bpMap_pivot (g := g) (hh := hi) (Nat.le_succ j)).1, map_mul, map_inv,
      sd, eA, eB, eu, eu', fA, fB, pivotWord, hcs]
    constructor <;> group
  · simp only [slide_succ (g := g) (hh := hh) h₁ h₂, map_mul, map_inv,
      bpMap_out (hh := hj') hi (show i < j ∨ j + 1 < i by omega),
      (bpMap_mem (g := g) (hh := hh) (show j ≤ i - 1 by omega) (show i - 1 < h by omega)).1,
      (bpMap_mem (g := g) (hh := hh) (show j + 1 ≤ i - 1 by omega) (show i - 1 < h by omega)).2,
      eA, eB, eu, fA, pivotWord, hcs]
    constructor <;> group

/-- The block shift carries the bounding pair map of the first handle to that of the handle `j`. -/
theorem rot_mul_bpMap {j : ℕ} (hj : j + 1 < g) :
    rot 0 2 j (by omega) * bpMap 0 1 (by omega) = bpMap j (j + 1) hj * rot 0 2 j (by omega) := by
  have hq : 0 + 2 + j ≤ g := by omega
  have h1 : 1 < g := by omega
  refine ext_handles fun i hi => ?_
  simp only [Subgroup.coe_mul, MulAut.mul_apply]
  have r0 := rot_mem_fst (g := g) (hq := hq) (i := 0) le_rfl (by omega)
  have r1 := rot_mem_fst (g := g) (hq := hq) (i := 1) (Nat.zero_le _) (by omega)
  simp only [Nat.zero_add, Nat.add_comm 1 j] at r0 r1
  have c0 : seg g 0 1 = ⁅handleA g 0, handleB g 0⁆ := seg_single 0
  rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < 2 + j) ∨ 2 + j ≤ i by omega) with
    rfl | rfl | ⟨h₁, h₂⟩ | h₁
  · simp only [r0, r1, (bpMap_mem (g := g) (hh := h1) le_rfl Nat.zero_lt_one).1,
      (bpMap_mem (g := g) (hh := hj) le_rfl (Nat.lt_succ_self j)).1,
      pivotWord, c0, seg_single, map_mul, map_inv, map_commutatorElement, and_self]
  · simp only [r0, r1, (bpMap_pivot (g := g) (hh := h1) (Nat.zero_le 1)).1,
      (bpMap_pivot (g := g) (hh := hj) (Nat.le_succ j)).1,
      c0, seg_single, map_mul, map_commutatorElement, and_self]
  · obtain ⟨e₁, e₂⟩ := rot_mem_snd (g := g) (hq := hq) (i := i) (by omega) (by omega)
    simp only [Nat.zero_add] at e₁ e₂
    have eQ : (bpMap j (j + 1) hj : MulAut (HandleFree g)) (seg g j (j + 2)) =
        seg g j (j + 2) := bpMap_seg_block
    simp only [bpMap_out (hh := h1) hi (show i < 0 ∨ 1 < i by omega), e₁, e₂, map_mul, map_inv,
      eQ, bpMap_out (hh := hj) (show i - 2 < g by omega)
        (show i - 2 < j ∨ j + 1 < i - 2 by omega), and_self]
  · simp only [bpMap_out (hh := h1) hi (show i < 0 ∨ 1 < i by omega),
      rot_out (hq := hq) hi (show i < 0 ∨ 0 + 2 + j ≤ i by omega),
      bpMap_out (hh := hj) hi (show i < j ∨ j + 1 < i by omega), and_self]

/-- The block shift carries a twist to that of the shifted block. -/
theorem rot_mul_sepTwist {p k : ℕ} (hpk : p + k ≤ g) :
    rot 0 k p (by omega) * sepTwist 0 k (by omega) =
      sepTwist p (p + k) hpk * rot 0 k p (by omega) := by
  have hq : 0 + k + p ≤ g := by omega
  have hk : k ≤ g := by omega
  have eQ : (rot 0 k p hq : MulAut (HandleFree g)) (seg g 0 k) = seg g p (p + k) := by
    simpa using rot_seg_fst (g := g) (hq := hq)
  refine ext_handles fun i hi => ?_
  simp only [Subgroup.coe_mul, MulAut.mul_apply]
  rcases (show i < k ∨ (k ≤ i ∧ i < k + p) ∨ k + p ≤ i by omega) with h₁ | ⟨h₁, h₂⟩ | h₁
  · simp only [(sepTwist_mem (g := g) (hq := hk) (Nat.zero_le i) h₁).1, map_mul, map_inv, eQ,
      rot_mem_fst (g := g) (hq := hq) (Nat.zero_le i) (show i < 0 + k by omega),
      (sepTwist_mem (g := g) (hq := hpk) (show p ≤ i + p by omega)
        (show i + p < p + k by omega)).1, and_self]
  · obtain ⟨e₁, e₂⟩ := rot_mem_snd (g := g) (hq := hq) (i := i) (by omega) (by omega)
    simp only [Nat.zero_add] at e₁ e₂
    simp only [sepTwist_out (hq := hk) hi (show i < 0 ∨ k ≤ i by omega), e₁, e₂, map_mul,
      map_inv, (sepTwist_fix_seg (g := g) (hq := hpk)).1,
      sepTwist_out (hq := hpk) (show i - k < g by omega)
        (show i - k < p ∨ p + k ≤ i - k by omega), and_self]
  · simp only [sepTwist_out (hq := hk) hi (show i < 0 ∨ k ≤ i by omega),
      rot_out (hq := hq) hi (show i < 0 ∨ 0 + k + p ≤ i by omega),
      sepTwist_out (hq := hpk) hi (show i < p ∨ p + k ≤ i by omega), and_self]

/-- The lantern: two bounding pair maps with the pivot in neighbouring handles give, after a
change of basis, a third one times the twist about the handles between. -/
theorem lantern {p h : ℕ} (hph : p ≤ h) (hh : h + 1 < g) :
    rot h 1 1 (by omega) * bpMap p h (by omega) * (rot h 1 1 (by omega))⁻¹ *
        bpMap p h (by omega) =
      lanternMove h hh * bpMap p h (by omega) * (lanternMove h hh)⁻¹ *
        sepTwist p h (by omega) := by
  have hq : h + 1 + 1 ≤ g := by omega
  have h0 : h < g := by omega
  have a0 := rot_mem_fst (g := g) (hq := hq) (i := h) le_rfl (by omega)
  have a1 := rot_mem_snd (g := g) (hq := hq) (i := h + 1) le_rfl (by omega)
  have b0 := rot_inv_mem_fst (g := g) (hq := hq) (i := h) le_rfl (by omega)
  have b1 := rot_inv_mem_snd (g := g) (hq := hq) (i := h + 1) le_rfl (by omega)
  simp only [Nat.add_sub_cancel, seg_single] at a1 b0 b1
  have B := (bpMap_pivot (g := g) (hh := h0) hph).1
  have B' := (bpMap_out (g := g) (p := p) (hh := h0) hh (Or.inr (Nat.lt_succ_self h))).1
  have Bc := (bpMap_seg (g := g) (p := p) (hh := h0)).1
  have L := lanternMove_apply (g := g) (hh := hh) (i := h) le_rfl (by omega)
  have L' := lanternMove_apply (g := g) (hh := hh) (i := h + 1) (by omega) (by omega)
  simp only [lanternImageA, lanternImageB, lanternInvImageA, lanternInvImageB, if_pos,
    if_neg (show h + 1 ≠ h by omega), lanternInvWord, seg_single] at L L'
  have T := (sepTwist_out (g := g) (p := p) (hq := h0.le) h0 (Or.inr le_rfl)).1
  have T' := (sepTwist_out (g := g) (p := p) (hq := h0.le) hh (Or.inr (Nat.le_succ h))).1
  have ec : (rot h 1 1 hq : MulAut (HandleFree g)) (seg g p h) = seg g p h :=
    map_seg_self _ fun i _ h₂ => (rot_out (by omega) (Or.inl h₂)).1
  have eci : (rot h 1 1 hq : MulAut (HandleFree g))⁻¹ (seg g p h) = seg g p h :=
    map_seg_self _ fun i _ h₂ => (rot_out (by omega) (Or.inl h₂)).2
  have lc : (lanternMove h hh : MulAut (HandleFree g)) (seg g p h) = seg g p h :=
    map_seg_self _ fun i _ h₂ => (lanternMove_out (by omega) (Or.inl h₂)).1
  have lci : (lanternMove h hh : MulAut (HandleFree g))⁻¹ (seg g p h) = seg g p h :=
    map_seg_self _ fun i _ h₂ => (lanternMove_out (by omega) (Or.inl h₂)).2
  refine ext_handles fun i hi => ?_
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, MulAut.mul_apply]
  rcases (show (i < p ∨ h + 2 ≤ i) ∨ (p ≤ i ∧ i < h) ∨ i = h ∨ i = h + 1 by omega) with
    ho | ⟨h₁, h₂⟩ | rfl | rfl
  · simp only [bpMap_out (hh := h0) hi (show i < p ∨ h < i by omega),
      rot_out (hq := hq) hi (show i < h ∨ h + 1 + 1 ≤ i by omega),
      lanternMove_out (hh := hh) hi (show i < h ∨ h + 2 ≤ i by omega),
      sepTwist_out (hq := h0.le) hi (show i < p ∨ h ≤ i by omega), and_self]
  · simp only [(bpMap_mem (g := g) (hh := h0) h₁ h₂).1,
      rot_out (hq := hq) hi (show i < h ∨ h + 1 + 1 ≤ i by omega),
      lanternMove_out (hh := hh) hi (show i < h ∨ h + 2 ≤ i by omega),
      (sepTwist_mem (g := g) (hq := h0.le) h₁ h₂).1, map_mul, map_inv,
      pivotWord, a0, a1, b0, B, B', Bc, L, ec, eci, lc, lci, commutatorElement_def]
    constructor <;> group
  · simp only [map_mul, map_inv,
      pivotWord, a0, a1, b0, B, B', Bc, L, L', T, ec, eci, lc, commutatorElement_def]
    constructor <;> group
  · simp only [map_mul, map_inv,
      a0, b1, B, B', L, L', T', ec, lc, commutatorElement_def]
    constructor <;> group

/-- The commutator of the pushes of the pivot handle along its two generators: it is the twist
about the handles `p, …, h` times the one about `p, …, h - 1` over that about the handle `h`. -/
theorem commutator_bpMap {p h : ℕ} (hph : p ≤ h) (hh : h < g) :
    turn h hh * bpMap p h hh * (turn h hh)⁻¹ * (bpMap p h hh)⁻¹ *
        (turn h hh * (bpMap p h hh)⁻¹ * (turn h hh)⁻¹) * bpMap p h hh =
      sepTwist p (h + 1) hh * sepTwist p h hh.le * (sepTwist h (h + 1) hh)⁻¹ := by
  have B := bpMap_pivot (g := g) (hh := hh) hph
  have Bc := bpMap_seg (g := g) (p := p) (hh := hh)
  have U := turn_apply (g := g) (hh := hh)
  have uc : (turn h hh : MulAut (HandleFree g)) (seg g p h) = seg g p h :=
    map_seg_self _ fun i _ h₂ => (turn_out (by omega) (Or.inl h₂)).1
  have uci : (turn h hh : MulAut (HandleFree g))⁻¹ (seg g p h) = seg g p h :=
    map_seg_self _ fun i _ h₂ => (turn_out (by omega) (Or.inl h₂)).2
  have Tlo' := (sepTwist_out (g := g) (p := p) (hq := hh.le) hh (Or.inr le_rfl)).1
  have Thi := (sepTwist_mem (g := g) (hq := hh) hph (Nat.lt_succ_self h)).1
  have T1 := (sepTwist_mem (g := g) (hq := hh) le_rfl (Nat.lt_succ_self h)).2
  have Thic : (sepTwist p (h + 1) hh : MulAut (HandleFree g)) (seg g p h) =
      seg g p (h + 1) * seg g p h * (seg g p (h + 1))⁻¹ :=
    map_seg_conj _ _ fun i h₁ h₂ => (sepTwist_mem h₁ (by omega)).1
  have hs : seg g p (h + 1) = seg g p h * ⁅handleA g h, handleB g h⁆ := seg_succ hph
  refine ext_handles fun i hi => ?_
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, MulAut.mul_apply]
  rcases (show (i < p ∨ h + 1 ≤ i) ∨ (p ≤ i ∧ i < h) ∨ i = h by omega) with
    ho | ⟨h₁, h₂⟩ | rfl
  · simp only [bpMap_out (hh := hh) hi (show i < p ∨ h < i by omega),
      turn_out (hh := hh) hi (show i < h ∨ h < i by omega),
      sepTwist_out (hq := hh) hi (show i < p ∨ h + 1 ≤ i by omega),
      sepTwist_out (hq := hh.le) hi (show i < p ∨ h ≤ i by omega),
      sepTwist_out (hq := hh) hi (show i < h ∨ h + 1 ≤ i by omega), and_self]
  · simp only [bpMap_mem (g := g) (hh := hh) h₁ h₂,
      turn_out (hh := hh) hi (show i < h ∨ h < i by omega),
      sepTwist_out (hq := hh) hi (show i < h ∨ h + 1 ≤ i by omega),
      (sepTwist_mem (g := g) (hq := hh.le) h₁ h₂).1,
      (sepTwist_mem (g := g) (hq := hh) h₁ (Nat.lt_succ_of_lt h₂)).1,
      map_mul, map_inv, pivotWord, B, Bc, U, uc, uci, Thic, hs,
      commutatorElement_def]
    constructor <;> group
  · simp only [map_mul, map_inv, pivotWord, B, Bc, U, uc, uci,
      Tlo', Thi, T1, hs, seg_single, commutatorElement_def]
    constructor <;> group

/-! ### The normal subgroup -/

/-- A bounding pair map with no handle between its circles is trivial. -/
theorem bpMap_of_le {p h : ℕ} (hph : h ≤ p) (hh : h < g) : bpMap p h hh = 1 := by
  refine ext_handles fun i hi => ?_
  rcases (show (i < p ∨ h < i) ∨ (p = h ∧ i = h) by omega) with ho | ⟨rfl, rfl⟩
  · simp [bpMap_out (hh := hh) hi ho]
  · simp [bpMap_pivot (g := g) (hh := hh) le_rfl, seg_of_le]

/-- The twist about an empty block is trivial. -/
theorem sepTwist_of_le {p q : ℕ} (hpq : q ≤ p) (hq : q ≤ g) : sepTwist p q hq = 1 :=
  ext_handles fun i hi => by
    simp [sepTwist_out (hq := hq) hi (show i < p ∨ q ≤ i by omega)]

variable (N : Subgroup (wordStabilizer g)) [hN : N.Normal] {h1 : 1 < g} (hB : bpMap 0 1 h1 ∈ N)
include hN hB

/-- The bounding pair maps of genus one lie in a normal subgroup containing one of them. -/
theorem bpMap_succ_mem_normal {j : ℕ} (hj : j + 1 < g) : bpMap j (j + 1) hj ∈ N := by
  have h := hN.conj_mem _ hB (rot 0 2 j (by omega))
  rwa [rot_mul_bpMap hj, mul_inv_cancel_right] at h

/-- All bounding pair maps lie in a normal subgroup containing one of genus one. -/
theorem bpMap_mem_normal {p h : ℕ} (hh : h < g) : bpMap p h hh ∈ N := by
  rcases le_or_gt h p with hle | hlt
  · rw [bpMap_of_le hle]; exact one_mem N
  induction hm : h - p generalizing p with
  | zero => omega
  | succ m ih =>
    rw [bpMap_eq_conj_mul hlt hh]
    refine mul_mem (hN.conj_mem _ (bpMap_succ_mem_normal N hB _) _) ?_
    rcases le_or_gt h (p + 1) with hle | hlt'
    · rw [bpMap_of_le hle]; exact one_mem N
    · exact ih hlt' (by omega)

/-- For at least three handles all separating twists lie in a normal subgroup containing a
bounding pair map of genus one. -/
theorem sepTwist_mem_normal (hg : 3 ≤ g) {p q : ℕ} (hq : q ≤ g) : sepTwist p q hq ∈ N := by
  have hshift : ∀ {p k : ℕ} (hpk : p + k ≤ g),
      sepTwist 0 k (by omega : k ≤ g) ∈ N → sepTwist p (p + k) hpk ∈ N := fun {p k} hpk hk => by
    have h := hN.conj_mem _ hk (rot 0 k p (by omega))
    rwa [rot_mul_sepTwist hpk, mul_inv_cancel_right] at h
  have hone : sepTwist 0 1 (by omega : 1 ≤ g) ∈ N := by
    have hB' : ∀ c : wordStabilizer g, c * bpMap 0 1 h1 * c⁻¹ ∈ N := hN.conj_mem _ hB
    have h := lantern (g := g) (p := 0) (h := 1) (Nat.zero_le 1) (show 1 + 1 < g by omega)
    rw [eq_inv_mul_of_mul_eq h.symm]
    exact mul_mem (inv_mem (hB' _)) (mul_mem (hB' _) hB)
  have hzero : ∀ {k : ℕ} (hk : k ≤ g), sepTwist 0 k hk ∈ N := by
    intro k
    induction k with
    | zero => intro hk; rw [sepTwist_of_le le_rfl]; exact one_mem N
    | succ k ih =>
      intro hk
      have hb : bpMap 0 k (by omega : k < g) ∈ N := bpMap_mem_normal N hB _
      have h := commutator_bpMap (g := g) (p := 0) (h := k) (Nat.zero_le k) hk
      rw [eq_mul_inv_of_mul_eq (eq_mul_inv_iff_mul_eq.1 h).symm]
      exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (hN.conj_mem _ hb _) (inv_mem hb))
        (hN.conj_mem _ (inv_mem hb) _)) hb) (hshift _ hone)) (inv_mem (ih _))
  rcases le_or_gt q p with hle | hlt
  · rw [sepTwist_of_le hle]; exact one_mem N
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
    exact hshift hq (hzero _)

end StableMappingClass.Torelli
