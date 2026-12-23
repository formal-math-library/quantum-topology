import Canon.Other.Proofs.Lemmas.FiniteType.Finger.Lump

/-!
# Pulling back a finger with one crossing

When the layers between two fingers meet the right finger in a single crossing, of its two
upward parts, the finger is pulled back: the class is that of the layers without the crossing,
between the left finger and a straight last arc.
-/

noncomputable section

open Set Function
open scoped ContDiff Topology Manifold
open Real (smoothTransition)

namespace Canon.BraidWord.Finger

open Layer

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ}

/-- The crossing of the two upward parts of the right finger. -/
def crossR (m : ℕ) : Layer (m + 4) := some (⟨m + 1, by omega⟩, 1)

/-- Intervals in which the crossing is narrow. -/
def tight : Fin 6 → ℝ := ![2 / 3, 3 / 5, 19 / 36, 17 / 36, 2 / 5, 1 / 3]

/-- A curve moved sideways by a lump. -/
def lumped (S Λ : ℝ → V) (t : ℝ) : V := S (Λ t 2) + !₂[Λ t 0, Λ t 1, 0]

lemma crossR_facts (m : ℕ) :
    bottom [crossR m] (col m (m + 1)) = col m (m + 2) ∧
      bottom [crossR m] (col m (m + 2)) = col m (m + 1) ∧
      (∀ j, j ≠ col m (m + 1) → j ≠ col m (m + 2) →
        bottom [crossR m] j = j ∧ ∀ u, x [crossR m] j u = (j : ℝ) + 1 ∧ y [crossR m] j u = 0) ∧
      (∀ u, x [crossR m] (col m (m + 2)) u = (m : ℝ) + 2 + (1 - smoothTransition u) ∧
        y [crossR m] (col m (m + 2)) u = -(layerBump u / 2)) ∧
      ∀ u, x [crossR m] (col m (m + 1)) u = (m : ℝ) + 2 + smoothTransition u ∧
        y [crossR m] (col m (m + 1)) u = layerBump u / 2 := by
  have h₁ : (col m (m + 1) : ℕ) = m + 1 := col_val (by omega)
  have h₂ : (col m (m + 2) : ℕ) = m + 2 := col_val (by omega)
  have hl : BraidGroup.left (⟨m + 1, by omega⟩ : Fin (m + 4 - 1)) = col m (m + 1) :=
    Fin.ext (by rw [h₁]; rfl)
  have hr : BraidGroup.right (⟨m + 1, by omega⟩ : Fin (m + 4 - 1)) = col m (m + 2) :=
    Fin.ext (by rw [h₂]; rfl)
  have hne : col m (m + 2) ≠ col m (m + 1) := fun e => by
    simpa [h₁, h₂] using congrArg Fin.val e
  have hn : (crossR m).perm = Equiv.swap (col m (m + 1)) (col m (m + 2)) := by
    simp only [crossR, Layer.perm, hl, hr]
  refine ⟨by simp [Layer.bottom, hn], by simp [Layer.bottom, hn], fun j j₁ j₂ => ?_,
    fun u => ?_, fun u => ?_⟩
  · have e : (crossR m).perm j = j := by rw [hn, Equiv.swap_apply_of_ne_of_ne j₁ j₂]
    refine ⟨by simp [Layer.bottom, e], fun u => ?_⟩
    simp [x, y, e]
    simp [crossR, push, hl, hr, j₁, j₂]
  · simp only [x, y, hn, Equiv.swap_apply_right, h₁, h₂]
    simp [crossR, push, hl, hr, hne]
    ring
  · simp only [x, y, hn, Equiv.swap_apply_left, h₁, h₂]
    simp [crossR, push, hl]
    ring

lemma isSigned_crossR (m : ℕ) : IsSigned [crossR m] := fun l hl => by
  simp [crossR] at hl
  simp [hl, coeff]

variable {a b : List (Layer (m + 4))} {l : Bool}

/-- Layers that may stand on the two sides of the crossing. -/
structure IsBeside (a b : List (Layer (m + 4))) (l : Bool) : Prop where
  two_le : 2 ≤ m
  signed₁ : IsSigned a
  signed₂ : IsSigned b
  below₁ : IsBelow (m + 2) a
  below₂ : IsBelow (m + 2) b
  fix₁ : bottom a (col m (m + 1)) = col m (m + 1)
  fix₂ : bottom b (col m (m + 1)) = col m (m + 1)
  fitsLeft : FitsLeft l (bottom (a ++ b))
  inner : FixesInner (bottom (a ++ b))

lemma isLayout_tight (a b c : List (Layer (m + 4))) : IsLayout a b c tight :=
  by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp only [tight, Matrix.cons_val] <;>
    norm_num

lemma tight_values : tight 0 = 2 / 3 ∧ tight 1 = 3 / 5 ∧ tight 2 = 19 / 36 ∧
    tight 3 = 17 / 36 ∧ tight 4 = 2 / 5 ∧ tight 5 = 1 / 3 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace IsBeside

variable (h : IsBeside a b l)

include h

lemma fixed {u : List (Layer (m + 4))} (hu : u = a ∨ u = b) :
    bottom u (col m (m + 1)) = col m (m + 1) ∧ bottom u (col m (m + 2)) = col m (m + 2) := by
  have h₂ : (col m (m + 2) : ℕ) = m + 2 := col_val (by omega)
  rcases hu with rfl | rfl
  · exact ⟨h.fix₁, ((coord_below h.below₁ _).1 h₂.ge).1⟩
  · exact ⟨h.fix₂, ((coord_below h.below₂ _).1 h₂.ge).1⟩

lemma off {u : List (Layer (m + 4))} (hu : u = a ∨ u = b) {j : Fin (m + 4)}
    (h₁ : j ≠ col m (m + 1)) (h₂ : j ≠ col m (m + 2)) :
    bottom u j ≠ col m (m + 1) ∧ bottom u j ≠ col m (m + 2) :=
  ⟨fun e => h₁ ((bottom u).injective (e.trans (h.fixed hu).1.symm)),
    fun e => h₂ ((bottom u).injective (e.trans (h.fixed hu).2.symm))⟩

/-- Away from the two crossing positions the crossing is not seen. -/
lemma agree {j : Fin (m + 4)} (h₁ : j ≠ col m (m + 1)) (h₂ : j ≠ col m (m + 2)) :
    bottom (a ++ [crossR m] ++ b) j = bottom (a ++ b) j ∧
      (blockStrands a [crossR m] b tight) j = (blockStrands a [] b tight) j := by
  obtain ⟨e₁, e₂⟩ := h.off (Or.inl rfl) h₁ h₂
  obtain ⟨-, -, hc, -, -⟩ := crossR_facts m
  obtain ⟨eb, ec⟩ := hc _ e₁ e₂
  refine ⟨by rw [bottom_append, bottom_append, bottom_append]; simp [eb], funext fun z => ?_⟩
  simp only [blockStrands, eb, (ec _).1, (ec _).2]
  simp [Layer.bottom, x, y]

lemma bottom_right : bottom (a ++ [crossR m] ++ b) (col m (m + 1)) = col m (m + 2) ∧
    bottom (a ++ [crossR m] ++ b) (col m (m + 2)) = col m (m + 1) ∧
    bottom (a ++ [crossR m] ++ b) (col m (m + 3)) = col m (m + 3) ∧
    bottom (a ++ b) (col m (m + 1)) = col m (m + 1) := by
  obtain ⟨c₁, c₂, hc, -, -⟩ := crossR_facts m
  obtain ⟨a₁, a₂⟩ := h.fixed (Or.inl rfl)
  obtain ⟨b₁, b₂⟩ := h.fixed (Or.inr rfl)
  have h₃ : (col m (m + 3) : ℕ) = m + 3 := col_val le_rfl
  have hne : ∀ i, i ≤ m + 2 → col m (m + 3) ≠ col m i := fun i hi e => by
    simp [col, Fin.ext_iff] at e; omega
  have a₃ := ((coord_below h.below₁ (col m (m + 3))).1 (by omega)).1
  have b₃ := ((coord_below h.below₂ (col m (m + 3))).1 (by omega)).1
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals simp only [bottom_append, Equiv.Perm.mul_apply]
  · rw [a₁, c₁, b₂]
  · rw [a₂, c₂, b₁]
  · rw [a₃, (hc _ (hne _ (by omega)) (hne _ le_rfl)).1, b₃]
  · rw [a₁, b₁]

lemma fits : FitsLeft l (bottom (a ++ [crossR m] ++ b)) ∧
    FitsRight true (bottom (a ++ [crossR m] ++ b)) ∧
    FixesInner (bottom (a ++ [crossR m] ++ b)) ∧ FitsRight false (bottom (a ++ b)) := by
  have hm := h.two_le
  have hne : ∀ {i k : ℕ}, i ≤ m → m + 1 ≤ k → k ≤ m + 3 → col m i ≠ col m k :=
    fun hi hk hk' e => by simp [col, Fin.ext_iff] at e; omega
  have e : ∀ i, i ≤ 2 → bottom (a ++ [crossR m] ++ b) (col m i) = bottom (a ++ b) (col m i) :=
    fun i hi => (h.agree (hne (by omega) le_rfl (by omega))
        (hne (by omega) (by omega) (by omega))).1
  obtain ⟨r₁, r₂, r₃, r₄⟩ := h.bottom_right
  refine ⟨?_, by simp [FitsRight]; exact ⟨by simpa using r₁, by simpa using r₂, by simpa using r₃⟩,
    fun j hj hj' => ?_, by simpa [FitsRight] using r₄⟩
  · have := h.fitsLeft
    cases l <;> simp only [FitsLeft, if_true, Bool.false_eq_true, if_false] at this ⊢
    · rwa [e 2 le_rfl]
    · rwa [e 2 le_rfl, e 1 (by norm_num), e 0 (by norm_num)]
  · have hj₁ : j ≠ col m (m + 1) := fun e => by
      rw [e, col_val (show m + 1 ≤ m + 3 by omega)] at hj'; omega
    have hj₂ : j ≠ col m (m + 2) := fun e => by
      rw [e, col_val (show m + 2 ≤ m + 3 by omega)] at hj'; omega
    rw [(h.agree hj₁ hj₂).1]
    exact h.inner j hj hj'

lemma isWide_with : IsWideStrands (blockStrands a [crossR m] b tight)
    (bottom (a ++ [crossR m] ++ b)) :=
  isWideStrands_blockStrands h.signed₁ (isSigned_crossR m) h.signed₂ (isLayout_tight _ _ _)
    (by rw [tight_values.1]) (by rw [tight_values.2.2.2.2.2])

lemma isWide_without : IsWideStrands (blockStrands a [] b tight) (bottom (a ++ b)) := by
  simpa using isWideStrands_blockStrands h.signed₁ (fun _ hl => absurd hl List.not_mem_nil)
    h.signed₂ (isLayout_tight a [] b) (by rw [tight_values.1]) (by rw [tight_values.2.2.2.2.2])

/-- The strands of the crossing, the straight ones, and those that are left. -/
lemma values (z : ℝ) :
    (blockStrands a [crossR m] b tight) (col m (m + 3)) z = !₂[(m : ℝ) + 4, 0, z] ∧
    (19 / 36 ≤ z → (blockStrands a [crossR m] b tight) (col m (m + 2)) z = !₂[(m : ℝ) + 3, 0, z] ∧
      (blockStrands a [crossR m] b tight) (col m (m + 1)) z = (blockStrands a [] b tight)
          (col m (m + 1)) z) ∧
    (z ≤ 17 / 36 → (blockStrands a [crossR m] b tight) (col m (m + 1)) z = !₂[(m : ℝ) + 3, 0, z] ∧
      (blockStrands a [crossR m] b tight) (col m (m + 2)) z = (blockStrands a [] b tight)
          (col m (m + 1)) z) ∧
    (z ∈ Icc (2 / 5 : ℝ) (3 / 5) →
      (blockStrands a [] b tight) (col m (m + 1)) z = !₂[(m : ℝ) + 2, 0, z] ∧
      (∀ p : Fin (m + 4), (p = col m (m + 1) ∨ p = col m (m + 2)) →
        (blockStrands a [crossR m] b tight) p z = layerPoint [crossR m] p (18 * (19 / 36 - z)) z))
            := by
  obtain ⟨c₁, c₂, hc, hP, hR⟩ := crossR_facts m
  obtain ⟨a₁, a₂⟩ := h.fixed (Or.inl rfl)
  obtain ⟨b₁, b₂⟩ := h.fixed (Or.inr rfl)
  have h₁ : (col m (m + 1) : ℕ) = m + 1 := col_val (by omega)
  have h₂ : (col m (m + 2) : ℕ) = m + 2 := col_val (by omega)
  have h₃ : (col m (m + 3) : ℕ) = m + 3 := col_val le_rfl
  obtain ⟨a₃, sa₃⟩ := (coord_below h.below₁ (col m (m + 3))).1 (by omega)
  obtain ⟨b₃, sb₃⟩ := (coord_below h.below₂ (col m (m + 3))).1 (by omega)
  obtain ⟨-, sa₂⟩ := (coord_below h.below₁ (col m (m + 2))).1 h₂.ge
  obtain ⟨-, sb₂⟩ := (coord_below h.below₂ (col m (m + 2))).1 h₂.ge
  obtain ⟨c₃, sc₃⟩ := hc (col m (m + 3)) (fun e => by simp [Fin.ext_iff, h₁, h₃] at e)
    (fun e => by simp [Fin.ext_iff, h₂, h₃] at e)
  obtain ⟨t₀, t₁, t₂, t₃, t₄, t₅⟩ := tight_values
  have hL := isLayout_tight a [crossR m] b
  have hL₀ := isLayout_tight a [] b
  refine ⟨?_, fun hz => ?_, fun hz => ?_, fun hz => ⟨?_, fun p hp => ?_⟩⟩
  · simp [blockStrands, (sa₃ _).1, (sa₃ _).2, a₃, (sc₃ _).1, (sc₃ _).2, c₃, (sb₃ _).1,
      (sb₃ _).2, h₃]
    ring
  · rw [blockStrands_first hL _ (by rwa [t₂]), blockStrands_first hL _ (by rwa [t₂]),
      blockStrands_first hL₀ _ (by rwa [t₂])]
    refine ⟨?_, rfl⟩
    simp [layerPoint, (sa₂ _).1, (sa₂ _).2, h₂]
    ring
  · rw [blockStrands_third hL _ (by rwa [t₃]), blockStrands_third hL _ (by rwa [t₃]),
      blockStrands_third hL₀ _ (by rwa [t₃]), a₁, a₂, c₁, c₂]
    refine ⟨?_, by simp [Layer.bottom]⟩
    simp [layerPoint, (sb₂ _).1, (sb₂ _).2, h₂]
    ring
  · rw [blockStrands_second hL₀ _ (by rw [t₁]; exact hz.2) (by rw [t₄]; exact hz.1), a₁]
    simp [layerPoint, x, y, h₁]
    ring
  · rw [blockStrands_second hL _ (by rw [t₁]; exact hz.2) (by rw [t₄]; exact hz.1), t₂, t₃]
    have e : bottom a p = p := by rcases hp with rfl | rfl <;> assumption
    rw [e]
    congr 1
    simp [depth]
    ring

/-- The right finger with a shrunk height can turn beside the crossing. -/
lemma isFingered {k : ℝ} (hk : k ∈ Icc (1 / 6 : ℝ) 1) :
    IsFingered (blockStrands a [crossR m] b tight) (col m (m + 1)) (col m (m + 2)) (col m (m + 3))
      (fun t => shrink k (height t)) ((m : ℝ) + 2) ((m : ℝ) + 3) ((m : ℝ) + 4) := by
  have hcap : ∀ t ∈ Icc (7 / 24 : ℝ) (3 / 8), 19 / 36 ≤ shrink k (height t) := fun t ht => by
    obtain ⟨g₁, g₂⟩ := height_cap_mem ht
    rw [shrink_of_mem k ⟨by linarith, g₂⟩]
    nlinarith [hk.1]
  have hcup : ∀ t ∈ Icc (5 / 8 : ℝ) (17 / 24), shrink k (height t) ≤ 17 / 36 := fun t ht => by
    obtain ⟨g₁, g₂⟩ := height_cup_mem ht
    rw [shrink_of_mem k ⟨g₁, by linarith⟩]
    nlinarith [hk.1]
  refine
    { cap := fun t ht => ⟨((h.values _).2.1 (hcap t ht)).1, (h.values _).1⟩
      cup := fun t ht => ⟨(h.values _).1, ((h.values _).2.2.1 (hcup t ht)).1⟩
      free := fun t ht j => ?_
      bottom := fun z hz => by
        rw [h.isWide_with.bottom _ z (by linarith), h.bottom_right.2.1,
          col_val (show m + 1 ≤ m + 3 by omega)]
        push_cast
        rw [show ((m : ℝ) + 1 + 1) = (m : ℝ) + 2 by ring]
      top := fun z hz => by
        rw [h.isWide_with.top _ z (by linarith), col_val (show m + 1 ≤ m + 3 by omega)]
        push_cast
        rw [show ((m : ℝ) + 1 + 1) = (m : ℝ) + 2 by ring] }
  rw [min_eq_left (by linarith : (m : ℝ) + 3 ≤ m + 4),
    max_eq_right (by linarith : (m : ℝ) + 3 ≤ m + 4)]
  have key : ∀ u : List (Layer (m + 4)), IsBelow (m + 2) u → ∀ (p : Fin (m + 4)) (d z : ℝ),
      layerPoint u p d z 0 ∉ Ioo ((m : ℝ) + 3) (m + 4) := by
    intro u hu p d z
    simp only [layerPoint, Matrix.cons_val_zero]
    rcases Nat.lt_or_ge (p : ℕ) (m + 2) with hp | hp
    · have := ((coord_below hu p).2 hp).2 d
      push_cast at this
      exact fun hm => by linarith [hm.1]
    · rw [(((coord_below hu p).1 hp).2 d).1]
      have := notMem_Ioo_of_nat (k := (p : ℕ) + 1) (x := (m : ℝ) + 3) (y := (m : ℝ) + 4)
        ⟨m + 3, by simp⟩ (by ring)
      simpa using this
  obtain ⟨-, -, t₂, t₃, -, -⟩ := tight_values
  rcases ht with ht | ht
  · rw [blockStrands_first (isLayout_tight _ _ _) j (by rw [t₂]; exact hcap t ht)]
    exact key a h.below₁ _ _ _
  · rw [blockStrands_third (isLayout_tight _ _ _) j (by rw [t₃]; exact hcup t ht)]
    exact key b h.below₂ _ _ _

/-- Shrunk as far as it goes, the finger is the straight strand with a lump. -/
lemma finger_tight (t : ℝ) :
    finger (blockStrands a [crossR m] b tight) (col m (m + 1)) (col m (m + 2)) (col m (m + 3))
        (fun t => shrink (1 / 6) (height t)) t =
      lumped ((blockStrands a [] b tight) (col m (m + 1))) (lump 0 0) t := by
  have hk : (1 / 6 : ℝ) ∈ Icc (1 / 6 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hF := h.isFingered hk
  have hmono := (shrink_strictMono (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num)).monotone
  obtain ⟨-, -, -, hP, hR⟩ := crossR_facts m
  have eΛ : lump 0 0 t = !₂[lumpX t, lumpY t, shrink (1 / 6) (height t)] := by simp [lump]
  simp only [lumped, eΛ, Matrix.cons_val]
  set z := shrink (1 / 6) (height t) with hz
  have hband : height t ∈ Icc (1 / 16 : ℝ) (15 / 16) → z ∈ Icc (2 / 5 : ℝ) (3 / 5) ∧
      18 * (19 / 36 - z) = 2 - 3 * height t := fun hh => by
    refine ⟨shrink_band_zone hh, ?_⟩
    rw [hz, shrink_of_mem _ hh]
    ring
  have hlow : height t ≤ 1 / 3 → z ≤ 17 / 36 := fun hh =>
    (hmono hh).trans_eq (by rw [shrink_of_mem _ ⟨by norm_num, by norm_num⟩]; norm_num)
  have hhigh : 2 / 3 ≤ height t → 19 / 36 ≤ z := fun hh =>
    le_trans (le_of_eq (by rw [shrink_of_mem _ ⟨by norm_num, by norm_num⟩]; norm_num)) (hmono hh)
  have hzero : ∀ v : V, v + !₂[0, 0, 0] = v := fun v => by
    ext i
    fin_cases i <;> simp
  rcases le_or_gt t (7 / 24) with ht | ht
  · rw [finger_first ht]
    obtain ⟨ex, ey⟩ := lump_first ht
    rcases le_or_gt (height t) (1 / 3) with hh | hh
    · obtain ⟨hc, hd⟩ := crossing_of_le hh
      rw [ex, ey, hc, hd, sub_self, neg_zero, hzero]
      exact ((h.values z).2.2.1 (hlow hh)).2
    · obtain ⟨hz', hu⟩ := hband ⟨by linarith, (height_first_le ht).trans (by norm_num)⟩
      obtain ⟨e₀, e₁⟩ := (h.values z).2.2.2 hz'
      rw [e₁ _ (Or.inr rfl), e₀, hu, ex, ey]
      ext i
      fin_cases i <;> simp [layerPoint, (hP _).1, (hP _).2, crossing, crossingDepth]
  rcases le_or_gt (17 / 24) t with ht' | ht'
  · rw [finger_last ht']
    obtain ⟨ex, ey⟩ := lump_last ht'
    rcases le_or_gt (2 / 3) (height t) with hh | hh
    · obtain ⟨hc, hd⟩ := crossing_of_ge hh
      rw [ex, ey, hc, hd, hzero]
      exact ((h.values z).2.1 (hhigh hh)).2
    · obtain ⟨hz', hu⟩ := hband ⟨le_trans (by norm_num) (height_last_ge ht'), by linarith⟩
      obtain ⟨e₀, e₁⟩ := (h.values z).2.2.2 hz'
      rw [e₁ _ (Or.inl rfl), e₀, hu, ex, ey]
      ext i
      fin_cases i <;> simp [layerPoint, (hR _).1, (hR _).2, crossing, crossingDepth]
  obtain ⟨hz', -⟩ := hband (height_mem_band ⟨ht.le, ht'.le⟩)
  rw [((h.values z).2.2.2 hz').1]
  rcases le_or_gt t (3 / 8) with h₂ | h₂
  · obtain ⟨ex, ey⟩ := lump_cap ⟨ht.le, h₂⟩
    rw [finger_cap hF ⟨ht.le, h₂⟩, ex, ey]
    ext i
    fin_cases i <;> simp [hz]
    all_goals ring
  rcases le_or_gt t (5 / 8) with h₃ | h₃
  · obtain ⟨ex, ey⟩ := lump_middle ⟨h₂.le, h₃⟩
    rw [finger_middle ⟨h₂.le, h₃⟩, ex, ey, (h.values _).1]
    ext i
    fin_cases i <;> simp [hz]
    all_goals ring
  · obtain ⟨ex, ey⟩ := lump_cup ⟨h₃.le, ht'.le⟩
    rw [finger_cup hF ⟨h₃.le, ht'.le⟩, ex, ey]
    ext i
    fin_cases i <;> simp [hz]
    all_goals ring

/-- The strand with a lump is a component beside the others. -/
lemma isComponent_lumped {Λ : ℝ → V} (hΛ : IsLump Λ) :
    IsComponent (blockStrands a [] b tight) (rightOwn m)
      {v | (m : ℝ) + 2 ≤ v 0 ∧ v 2 ∈ Icc (2 / 5 : ℝ) (3 / 5)} ((m : ℝ) + 2)
      (lumped ((blockStrands a [] b tight) (col m (m + 1))) Λ) := by
  set R := col m (m + 1)
  have hS := h.isWide_without
  have hR : (R : ℕ) = m + 1 := col_val (by omega)
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast h.two_le
  have hzone : ∀ {z : ℝ}, z ∈ Icc (2 / 5 : ℝ) (3 / 5) →
      (blockStrands a [] b tight) R z = !₂[(m : ℝ) + 2, 0, z] := fun hz => ((h.values _).2.2.2 hz).1
  have hoff : ∀ t, (Λ t 0 = 0 ∧ Λ t 1 = 0) ∨ Λ t 2 ∈ Icc (2 / 5 : ℝ) (3 / 5) := fun t => by
    by_cases hz : Λ t 0 ≠ 0 ∨ Λ t 1 ≠ 0
    · exact Or.inr (hΛ.zone t hz)
    · push Not at hz
      exact Or.inl hz
  have hsm : ContDiff ℝ ∞ (lumped ((blockStrands a [] b tight) R) Λ) := by
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun t => Λ t i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hΛ.contDiff
    refine ((hS.contDiff R).comp (hc 2)).add (contDiff_euclidean.2 fun i => ?_)
    fin_cases i <;> simp
    exacts [hc 0, hc 1, contDiff_const]
  have htwo : ∀ t, lumped ((blockStrands a [] b tight) R) Λ t 2 = Λ t 2 := fun t => by
    simp [lumped, hS.height]
  have hle : ∀ z, (blockStrands a [] b tight) R z 0 ≤ (m : ℝ) + 2 := fun z => by
    obtain ⟨-, t₁, t₂, t₃, t₄, -⟩ := tight_values
    rcases le_or_gt (19 / 36) z with hz | hz
    · rw [blockStrands_first (isLayout_tight _ _ _) R (by rwa [t₂])]
      have := ((coord_below h.below₁ R).2 (by omega)).2
        (depth a.length (tight 0) (tight 1) z)
      push_cast at this
      simpa [layerPoint] using this
    rcases le_or_gt z (17 / 36) with hz' | hz'
    · rw [blockStrands_third (isLayout_tight _ _ _) R (by rwa [t₃])]
      have := ((coord_below h.below₂ R).2 (by omega)).2
        (depth b.length (tight 4) (tight 5) z)
      push_cast at this
      have hf : bottom a R = R := h.fix₁
      simpa [layerPoint, Layer.bottom, hf] using this
    · rw [hzone ⟨by linarith, by linarith⟩]
      simp
  have hout : ∀ t ∉ Ioo (0 : ℝ) 1, (blockStrands a [] b tight) R t = !₂[(m : ℝ) + 2, 0, t] := fun
      t ht => by
    simp only [mem_Ioo, not_and_or, not_lt] at ht
    rcases ht with ht | ht
    · rw [hS.bottom R t (by linarith), h.bottom_right.2.2.2, hR]
      push_cast
      rw [show ((m : ℝ) + 1 + 1) = (m : ℝ) + 2 by ring]
    · rw [hS.top R t (by linarith), hR]
      push_cast
      rw [show ((m : ℝ) + 1 + 1) = (m : ℝ) + 2 by ring]
  refine
    { contDiff := hsm
      deriv_ne_zero := fun t h0 => ?_
      straight := fun t ht => ?_
      mem := fun t ht => ?_
      injective := fun s hs t ht e => ?_
      cert := fun t _ => ?_
      apart := ?_ }
  · apply hΛ.deriv_ne_zero t
    have hd : HasDerivAt Λ (deriv Λ t) t := (hΛ.contDiff.differentiable (by simp) t).hasDerivAt
    have hc : ∀ i : Fin 3, HasDerivAt (fun s => Λ s i) (deriv Λ t i) t := fun i => by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd
    have hn : ∀ i : Fin 3, HasDerivAt (fun s => lumped ((blockStrands a [] b tight) R) Λ s i) 0 t
        := fun i => by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
          (h0 ▸ (hsm.differentiable (by simp) t).hasDerivAt :
            HasDerivAt (lumped ((blockStrands a [] b tight) R) Λ) (0 : V) t)
    have e₂ : deriv Λ t 2 = 0 := (hc 2).unique (by simpa [htwo] using hn 2)
    have hS' : HasDerivAt (fun s => (blockStrands a [] b tight) R (Λ s 2)) (0 : V) t := by
      have h' := ((hS.contDiff R).differentiable (by simp) (Λ t 2)).hasDerivAt.scomp t (hc 2)
      rw [e₂, zero_smul] at h'
      exact h'
    have hS'' : ∀ i : Fin 3, HasDerivAt (fun s => (blockStrands a [] b tight) R (Λ s 2) i) 0 t :=
        fun i => by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hS'
    have e₀ := ((hS'' 0).add (hc 0)).unique (by simpa [lumped, Pi.add_def] using hn 0)
    have e₁ := ((hS'' 1).add (hc 1)).unique (by simpa [lumped, Pi.add_def] using hn 1)
    ext i
    fin_cases i
    · simpa using e₀
    · simpa using e₁
    · simpa using e₂
  · rw [lumped, hΛ.outside t ht]
    simp only [Matrix.cons_val]
    rw [hout t ht]
    ext i
    fin_cases i <;> simp
  · obtain ⟨hx, hy⟩ := hΛ.bounds t
    obtain ⟨bx, bby⟩ := hS.bounds R (Λ t 2)
    rw [htwo]
    refine ⟨hΛ.mem t ht, ?_, ?_, fun hb => ?_⟩
    · have := hle (Λ t 2)
      simp [lumped]
      constructor <;> linarith [bx.1, hx.1, hx.2]
    · rcases hoff t with ⟨-, e⟩ | hz
      · simpa [lumped, e] using bby
      · simpa [lumped, hzone hz] using hy
    · rcases hoff t with ⟨e, -⟩ | hz
      · simp only [mem_Icc, not_and_or, not_le] at hb
        have e' : (blockStrands a [] b tight) R (Λ t 2) 0 = (m : ℝ) + 2 := by
          rcases hb with hb | hb
          · rw [hS.bottom R _ (by linarith), h.bottom_right.2.2.2, hR]; simp; ring
          · rw [hS.top R _ (by linarith), hR]; simp; ring
        simp [lumped, e, e']
        linarith
      · exact absurd ⟨by linarith [hz.1], by linarith [hz.2]⟩ hb
  · apply hΛ.injective hs ht
    have e₂ : Λ s 2 = Λ t 2 := by rw [← htwo, e, htwo]
    have e₀ := congrArg (fun v : V => v 0) e
    have e₁ := congrArg (fun v : V => v 1) e
    simp [lumped, e₂] at e₀ e₁
    ext i
    fin_cases i
    exacts [e₀, e₁, e₂]
  · rw [htwo]
    rcases hoff t with ⟨e₀, e₁⟩ | hz
    · refine Or.inl ⟨R, by simp [rightOwn, hR], ?_⟩
      ext i
      fin_cases i <;> simp [lumped, e₀, e₁]
    · refine Or.inr ⟨?_, by rwa [htwo]⟩
      simp [lumped, hzone hz, (hΛ.bounds t).1.1]
  · rintro j hj z ⟨hx, hz⟩
    simp only [rightOwn, mem_ofPred_eq, not_le] at hj
    rw [hS.height] at hz
    obtain ⟨-, t₁, -, -, t₄, -⟩ := tight_values
    rw [blockStrands_second (isLayout_tight _ _ _) j (by rw [t₁]; exact hz.2)
      (by rw [t₄]; exact hz.1)] at hx
    simp [layerPoint, x] at hx
    have hlt := ((coord_below h.below₁ j).2 (by omega)).1
    have hne : bottom a j ≠ R := fun e => by
      have := congrArg Fin.val ((bottom a).injective (e.trans h.fix₁.symm))
      omega
    have : ((bottom a j : ℕ) : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      have := Fin.val_ne_of_ne hne
      exact_mod_cast (show (bottom a j : ℕ) + 1 ≤ m + 1 by omega)
    linarith

/-- The picture with the straight strand, moved by a lump. -/
lemma isArcs_lumped {Λ : ℝ → V} (hΛ : IsLump Λ) :
    IsArcs (drawing (blockStrands a [] b tight) (leftArc l (blockStrands a [] b tight))
      (lumped ((blockStrands a [] b tight) (col m (m + 1))) Λ)) := by
  obtain ⟨UA, hA, hA'⟩ := exists_isComponent_leftArc h.isWide_without h.two_le h.fitsLeft
  refine isArcs_drawing h.two_le h.isWide_without h.inner hA (h.isComponent_lumped hΛ)
    (disjoint_left.2 fun v hv hv' => ?_)
  have : (2 : ℝ) ≤ m := by exact_mod_cast h.two_le
  linarith [hA' v hv, hv'.1]

/-- The picture with the shrunk finger. -/
lemma isArcs_shrunk {k : ℝ} (hk : k ∈ Icc (1 / 6 : ℝ) 1) :
    IsArcs (drawing (blockStrands a [crossR m] b tight)
        (leftArc l (blockStrands a [crossR m] b tight))
      (finger (blockStrands a [crossR m] b tight) (col m (m + 1)) (col m (m + 2)) (col m (m + 3))
        fun t => shrink k (height t))) := by
  obtain ⟨hl, -, hi, -⟩ := h.fits
  obtain ⟨UA, hA, hA'⟩ := exists_isComponent_leftArc h.isWide_with h.two_le hl
  have hne : ∀ {i k : ℕ}, i ≤ m + 3 → k ≤ m + 3 → i ≠ k → col m i ≠ col m k :=
    fun hi hk hik e => hik (by simpa [col_val hi, col_val hk] using congrArg Fin.val e)
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast h.two_le
  have hB := isComponent_finger h.isWide_with (isHeight_shrink (by linarith [hk.1]) hk.2)
    (h.isFingered hk) (hne (by omega) (by omega) (by omega)) (hne (by omega) le_rfl (by omega))
    (hne (by omega) le_rfl (by omega)) (by linarith) ⟨by linarith, le_rfl⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (rightOwn m)
    ⟨by simp [rightOwn, col], by simp [rightOwn, col], by simp [rightOwn, col]⟩
  refine isArcs_drawing h.two_le h.isWide_with hi hA hB (disjoint_left.2 fun v hv hv' => ?_)
  have h3 := hv'.1.1
  rw [min_eq_left (by linarith : (m : ℝ) + 3 ≤ m + 4)] at h3
  linarith [hA' v hv]

end IsBeside

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a₀ : ℕ}
  {e : V → M} {L : ProperLink J M c a₀}

/-- The finger is shrunk. -/
theorem arcsClass_shrink (h : SeesBraidIn e ([] : BraidWord m) L) (hab : IsBeside a b l) :
    h.arcsClass (drawing (blockStrands a [crossR m] b tight)
        (leftArc l (blockStrands a [crossR m] b tight))
        (finger (blockStrands a [crossR m] b tight) (col m (m + 1)) (col m (m + 2))
            (col m (m + 3)) height)) =
      h.arcsClass (drawing (blockStrands a [crossR m] b tight)
          (leftArc l (blockStrands a [crossR m] b tight))
        (finger (blockStrands a [crossR m] b tight) (col m (m + 1)) (col m (m + 2)) (col m (m + 3))
          fun t => shrink (1 / 6) (height t))) := by
  set S := (blockStrands a [crossR m] b tight) with hSdef
  set k : ℝ → ℝ := fun s => 1 - 5 / 6 * smoothTransition s with hk
  have hkc : ContDiff ℝ ∞ k :=
    contDiff_const.sub (contDiff_const.mul smoothTransition.contDiff)
  have hkm : ∀ s, k s ∈ Icc (1 / 6 : ℝ) 1 := fun s =>
    ⟨by simp only [hk]; linarith [smoothTransition.le_one s],
      by simp only [hk]; linarith [smoothTransition.nonneg s]⟩
  set B : ℝ → ℝ → V := fun s => finger S (col m (m + 1)) (col m (m + 2)) (col m (m + 3))
    fun t => shrink (k s) (height t)
  have hS : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => (fun _ : ℝ => S) q.1 j q.2 := fun j =>
    (hab.isWide_with.contDiff j).comp contDiff_snd
  have hZ : ContDiff ℝ ∞ fun q : ℝ × ℝ => (fun s t => shrink (k s) (height t)) q.1 q.2 :=
    ContDiff.comp (g := fun q : ℝ × ℝ => shrink q.1 q.2) (f := fun q : ℝ × ℝ => (k q.1, height q.2))
      contDiff_shrink ((hkc.comp contDiff_fst).prodMk (contDiff_height.comp contDiff_snd))
  have hB : ContDiff ℝ ∞ fun q : ℝ × ℝ => B q.1 q.2 :=
    contDiff_finger (S := fun _ => S) (Z := fun s t => shrink (k s) (height t)) hS hZ
  have key := arcsClass_move h (P := fun s => drawing S (leftArc l S) (B s))
    (contDiff_wide (S := fun _ => S) (A := fun _ => leftArc l S) (B := B) hS
      (contDiff_leftArc l (S := fun _ => S) hS) hB)
    fun s => hab.isArcs_shrunk (hkm s)
  have k₀ : k 0 = 1 := by simp [hk]
  have k₁ : k 1 = 1 / 6 := by simp [hk]; norm_num
  simpa only [B, k₀, k₁, shrink_one] using key

/-- A family of lumps does not change the class. -/
theorem arcsClass_lumps (h : SeesBraidIn e ([] : BraidWord m) L) (hab : IsBeside a b l)
    {Λ : ℝ → ℝ → V} (hΛ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Λ q.1 q.2) (hs : ∀ s, IsLump (Λ s)) :
    h.arcsClass (drawing (blockStrands a [] b tight) (leftArc l (blockStrands a [] b tight))
        (lumped ((blockStrands a [] b tight) (col m (m + 1))) (Λ 0))) =
      h.arcsClass (drawing (blockStrands a [] b tight) (leftArc l (blockStrands a [] b tight))
        (lumped ((blockStrands a [] b tight) (col m (m + 1))) (Λ 1))) := by
  set S := (blockStrands a [] b tight) with hSdef
  set R := col m (m + 1)
  have hS : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => (fun _ : ℝ => S) q.1 j q.2 := fun j =>
    (hab.isWide_without.contDiff j).comp contDiff_snd
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × ℝ => Λ q.1 q.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hΛ
  have hB : ContDiff ℝ ∞ fun q : ℝ × ℝ => lumped (S R) (Λ q.1) q.2 := by
    refine ((hab.isWide_without.contDiff R).comp (hc 2)).add (contDiff_euclidean.2 fun i => ?_)
    fin_cases i <;> simp
    exacts [hc 0, hc 1, contDiff_const]
  exact arcsClass_move h (P := fun s => drawing S (leftArc l S) (lumped (S R) (Λ s)))
    (contDiff_wide (S := fun _ => S) (A := fun _ => leftArc l S)
      (B := fun s => lumped (S R) (Λ s)) hS (contDiff_leftArc l (S := fun _ => S) hS) hB)
    fun s => hab.isArcs_lumped (hs s)

/-- The lump is straightened. -/
theorem arcsClass_straighten (h : SeesBraidIn e ([] : BraidWord m) L) (hab : IsBeside a b l) :
    h.arcsClass (drawing (blockStrands a [] b tight) (leftArc l (blockStrands a [] b tight))
        (lumped ((blockStrands a [] b tight) (col m (m + 1))) (lump 0 0))) =
      h.arcsClass (drawing (blockStrands a [] b tight) (leftArc l (blockStrands a [] b tight))
        ((blockStrands a [] b tight) (col m (m + 1)))) := by
  set σ := smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hσc : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ q.1 := smoothTransition.contDiff.comp contDiff_fst
  set k : ℝ → ℝ := fun s => 1 / 6 + 5 / 6 * σ s with hk
  have hkc : ContDiff ℝ ∞ k := contDiff_const.add (contDiff_const.mul smoothTransition.contDiff)
  set line : ℝ → ℝ → V := fun s t => !₂[0, 0, shrink (k s) t] with hline
  have hlc : ContDiff ℝ ∞ fun q : ℝ × ℝ => line q.1 q.2 := by
    have := ContDiff.comp (g := fun q : ℝ × ℝ => shrink q.1 q.2)
        (f := fun q : ℝ × ℝ => (k q.1, q.2))
      contDiff_shrink ((hkc.comp contDiff_fst).prodMk contDiff_snd)
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [line]
    exacts [contDiff_const, contDiff_const, this]
  have h₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ => (fun s => lump (σ s) 0) q.1 q.2 :=
    ContDiff.comp (g := fun q : ℝ × ℝ × ℝ => lump q.1 q.2.1 q.2.2)
      (f := fun q : ℝ × ℝ => (σ q.1, 0, q.2))
      contDiff_lump (hσc.prodMk (contDiff_const.prodMk contDiff_snd))
  have h₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ => (fun s => lump 1 (σ s)) q.1 q.2 :=
    ContDiff.comp (g := fun q : ℝ × ℝ × ℝ => lump q.1 q.2.1 q.2.2)
      (f := fun q : ℝ × ℝ => (1, σ q.1, q.2))
      contDiff_lump (contDiff_const.prodMk (hσc.prodMk contDiff_snd))
  have h₃ : ContDiff ℝ ∞ fun q : ℝ × ℝ => (fun s => flatLump (σ s)) q.1 q.2 :=
    ContDiff.comp (g := fun q : ℝ × ℝ => flatLump q.1 q.2) (f := fun q : ℝ × ℝ => (σ q.1, q.2))
      contDiff_flatLump (hσc.prodMk contDiff_snd)
  have σ₀ : σ 0 = 0 := smoothTransition.zero
  have σ₁ : σ 1 = 1 := smoothTransition.one
  have m₁ := arcsClass_lumps h hab h₁ fun s =>
    isLump_lump (hσ s) ⟨le_rfl, zero_le_one⟩ (Or.inl rfl)
  have m₂ := arcsClass_lumps h hab h₂ fun s =>
    isLump_lump ⟨zero_le_one, le_rfl⟩ (hσ s) (Or.inr rfl)
  have m₃ := arcsClass_lumps h hab h₃ fun s => isLump_flatLump (hσ s)
  have m₄ := arcsClass_lumps h hab hlc fun s =>
    isLump_line (by simp only [hk]; linarith [(hσ s).1]) (by simp only [hk]; linarith [(hσ s).2])
  have l₁ : lump 1 1 = flatLump 0 := by
    funext t; ext i; fin_cases i <;> simp [lump, flatLump]
  have l₂ : flatLump 1 = line 0 := by
    funext t; ext i; fin_cases i <;> simp [flatLump, line, hk, σ₀]
  have l₃ : lumped ((blockStrands a [] b tight) (col m (m + 1))) (line 1) =
      (blockStrands a [] b tight) (col m (m + 1)) := by
    have k₁ : k 1 = 1 := by simp [hk, σ₁]; norm_num
    funext t
    ext i
    fin_cases i <;> simp [lumped, line, k₁, shrink_one]
  simp only [σ₀, σ₁] at m₁ m₂ m₃
  rw [m₁, m₂, l₁, m₃, l₂, m₄, l₃]

/-- The right finger with one crossing is pulled back. -/
theorem fingerClass_retract_right (h : SeesBraidIn e ([] : BraidWord m) L)
    (hab : IsBeside a b l) :
    fingerClass h l true (a ++ [crossR m] ++ b) = fingerClass h l false (a ++ b) := by
  have hm := hab.two_le
  obtain ⟨hl₁, hr₁, hi₁, hr₀⟩ := hab.fits
  obtain ⟨t₀, -, -, -, -, t₅⟩ := tight_values
  set R := col m (m + 1)
  set P := col m (m + 2)
  set N := col m (m + 3)
  have e₁ : fingerClass h l true (a ++ [crossR m] ++ b) =
      h.arcsClass (drawing (blockStrands a [crossR m] b tight)
          (leftArc l (blockStrands a [crossR m] b tight))
        (finger (blockStrands a [crossR m] b tight) R P N height)) := by
    rw [fingerClass, slab_eq_blockStrands, arcsClass_layouts h hm hab.signed₁ (isSigned_crossR m)
      hab.signed₂ hl₁ hr₁ hi₁ (isLayout_contiguous _ _ _ (by norm_num : (1 / 3 : ℝ) < 2 / 3))
      (isLayout_tight _ _ _) ⟨(contiguous_bounds _ _ _).1, t₀.le⟩
      ⟨(contiguous_bounds _ _ _).2, t₅.ge⟩]
    simp [rightArc, R, P, N]
  have e₃ : drawing (blockStrands a [crossR m] b tight)
      (leftArc l (blockStrands a [crossR m] b tight))
        (finger (blockStrands a [crossR m] b tight) R P N fun t => shrink (1 / 6) (height t)) =
      drawing (blockStrands a [] b tight) (leftArc l (blockStrands a [] b tight))
        (lumped ((blockStrands a [] b tight) R) (lump 0 0)) := by
    funext p t
    simp only [drawing]
    congr 1
    simp only [wide]
    have hne : ∀ i, i ≤ m → col m i ≠ R ∧ col m i ≠ P := fun i hi =>
      ⟨fun e => by simp [R, col, Fin.ext_iff] at e; omega,
        fun e => by simp [P, col, Fin.ext_iff] at e; omega⟩
    have hag : ∀ i, i ≤ m → (blockStrands a [crossR m] b tight) (col m i) =
        (blockStrands a [] b tight) (col m i) := fun i hi =>
      (hab.agree (hne i hi).1 (hne i hi).2).2
    have := p.isLt
    split_ifs with h₀ h₁
    · cases l
      · simp [leftArc, hag 2 (by omega)]
      · simp [leftArc, finger, hag 2 (by omega), hag 1 (by omega), hag 0 (by omega)]
    · exact hab.finger_tight t
    · rw [hag _ (by omega)]
  have e₄ : fingerClass h l false (a ++ b) =
      h.arcsClass (drawing (blockStrands a [] b tight) (leftArc l (blockStrands a [] b tight))
          ((blockStrands a [] b tight) R)) := by
    have hs := slab_eq_blockStrands a [] b
    simp only [List.append_nil] at hs
    rw [fingerClass, hs, arcsClass_layouts h hm hab.signed₁
      (fun _ hl => absurd hl List.not_mem_nil) hab.signed₂ (by simpa using hab.fitsLeft)
      (by simpa using hr₀) (by simpa using hab.inner)
      (isLayout_contiguous _ _ _ (by norm_num : (1 / 3 : ℝ) < 2 / 3))
      (isLayout_tight _ _ _) ⟨(contiguous_bounds _ _ _).1, t₀.le⟩
      ⟨(contiguous_bounds _ _ _).2, t₅.ge⟩]
    simp [rightArc, R]
  rw [e₁, arcsClass_shrink h hab, e₃, arcsClass_straighten h hab, e₄]

end Canon.BraidWord.Finger
