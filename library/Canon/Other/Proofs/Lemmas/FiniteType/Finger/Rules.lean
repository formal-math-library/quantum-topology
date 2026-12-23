import Canon.Other.Proofs.Lemmas.FiniteType.Finger.Insert
import Canon.Other.Proofs.Lemmas.FiniteType.Finger.Mirror
import Canon.Other.Proofs.Lemmas.FiniteType.Finger.Plain

/-!
# Rules for words between two fingers

The class of a word between two fingers, up to some moves, depends on its braid modulo the
negligible braids only, and a finger that a single crossing of the word meets is pulled back.
-/

noncomputable section

open Set Function
open scoped ContDiff Topology Manifold

namespace Canon.BraidWord.Finger

open Layer

variable {m : ℕ}

/-- The crossing word of the left finger, or its inverse. -/
def wordL (m : ℕ) (b : Bool) : BraidWord (m + 4) := [(⟨1, by omega⟩, b)]

/-- The crossing word of the right finger, or its inverse. -/
def wordR (m : ℕ) (b : Bool) : BraidWord (m + 4) := [(⟨m + 1, by omega⟩, b)]

/-- The exchanges of positions that fit two arcs, with or without fingers. -/
def sideSwaps (m : ℕ) (l r : Bool) : Equiv.Perm (Fin (m + 4)) :=
  (if l then Equiv.swap (col m 1) (col m 2) else 1) *
    (if r then Equiv.swap (col m (m + 1)) (col m (m + 2)) else 1)

/-- The generators of a word have their indices in an interval. -/
def IndicesIn (lo hi : ℕ) (u : BraidWord (m + 4)) : Prop :=
  ∀ g ∈ u, lo ≤ (g.1 : ℕ) ∧ (g.1 : ℕ) ≤ hi

lemma IndicesIn.append {lo hi : ℕ} {u v : BraidWord (m + 4)} (hu : IndicesIn lo hi u)
    (hv : IndicesIn lo hi v) : IndicesIn lo hi (u ++ v) := fun g hg =>
  (List.mem_append.1 hg).elim (hu g) (hv g)

lemma IndicesIn.mono {lo hi lo' hi' : ℕ} {u : BraidWord (m + 4)} (hu : IndicesIn lo hi u)
    (h₁ : lo' ≤ lo) (h₂ : hi ≤ hi') : IndicesIn lo' hi' u := fun g hg =>
  ⟨h₁.trans (hu g hg).1, (hu g hg).2.trans h₂⟩

lemma indicesIn_shiftTwo (w : BraidWord m) : IndicesIn 2 m (shiftTwo w) := by
  intro g hg
  obtain ⟨⟨i, b⟩, -, rfl⟩ := List.mem_map.1 hg
  have := i.isLt
  constructor <;> simp
  omega

lemma toPerm_letter {n : ℕ} (i : Fin (n - 1)) (b : Bool) :
    BraidGroup.toPerm (BraidGroup.ofWord ([(i, b)] : BraidWord n)) =
      Equiv.swap (BraidGroup.left i) (BraidGroup.right i) := by
  cases b <;> simp [BraidGroup.ofWord, map_inv]

lemma toPerm_wordL (m : ℕ) (b : Bool) : BraidGroup.toPerm (BraidGroup.ofWord (wordL m b)) =
    Equiv.swap (col m 1) (col m 2) := by
  have h₁ : BraidGroup.left (⟨1, by omega⟩ : Fin (m + 4 - 1)) = col m 1 :=
    Fin.ext (by rw [col_val (by omega)]; rfl)
  have h₂ : BraidGroup.right (⟨1, by omega⟩ : Fin (m + 4 - 1)) = col m 2 :=
    Fin.ext (by rw [col_val (by omega)]; rfl)
  rw [wordL, toPerm_letter, h₁, h₂]

lemma toPerm_wordR (m : ℕ) (b : Bool) : BraidGroup.toPerm (BraidGroup.ofWord (wordR m b)) =
    Equiv.swap (col m (m + 1)) (col m (m + 2)) := by
  have h₁ : BraidGroup.left (⟨m + 1, by omega⟩ : Fin (m + 4 - 1)) = col m (m + 1) :=
    Fin.ext (by rw [col_val (by omega)]; rfl)
  have h₂ : BraidGroup.right (⟨m + 1, by omega⟩ : Fin (m + 4 - 1)) = col m (m + 2) :=
    Fin.ext (by rw [col_val (by omega)]; rfl)
  rw [wordR, toPerm_letter, h₁, h₂]

lemma swap_col_apply {i j : ℕ} (hi : i ≤ m + 3) (hj : j ≤ m + 3) {p : Fin (m + 4)}
    (h₁ : (p : ℕ) ≠ i) (h₂ : (p : ℕ) ≠ j) : Equiv.swap (col m i) (col m j) p = p :=
  Equiv.swap_apply_of_ne_of_ne (fun e => h₁ (by rw [e, col_val hi]))
    fun e => h₂ (by rw [e, col_val hj])

lemma swap_col_col {i j k : ℕ} (hi : i ≤ m + 3) (hj : j ≤ m + 3) (hk : k ≤ m + 3) (h₁ : k ≠ i)
    (h₂ : k ≠ j) : Equiv.swap (col m i) (col m j) (col m k) = col m k :=
  swap_col_apply hi hj (by rwa [col_val hk]) (by rwa [col_val hk])

lemma fits_of_toPerm (hm : 2 ≤ m) {l r : Bool} {u : BraidWord (m + 4)}
    (hu : BraidGroup.toPerm (BraidGroup.ofWord u) = sideSwaps m l r) :
    FitsLeft l (bottom (Layer.ofWord u)) ∧ FitsRight r (bottom (Layer.ofWord u)) ∧
      FixesInner (bottom (Layer.ofWord u)) := by
  set π := bottom (Layer.ofWord u) with hπ
  have e : π = (if r then Equiv.swap (col m (m + 1)) (col m (m + 2)) else 1) *
      (if l then Equiv.swap (col m 1) (col m 2) else 1) := by
    rw [hπ, bottom_ofWord, hu, sideSwaps, mul_inv_rev]
    cases l <;> cases r <;> simp
  refine ⟨?_, ?_, fun j hj hj' => ?_⟩
  · cases l <;> cases r <;> simp (disch := omega) [FitsLeft, e, swap_col_col]
  · cases l <;> cases r <;> simp (disch := omega) [FitsRight, e, swap_col_col]
  · cases l <;> cases r <;> simp (disch := omega) [e, swap_col_apply]

lemma inv_apply_of_fixed {n : ℕ} {π : Equiv.Perm (Fin n)} {p : Fin n} (h : π p = p) :
    π⁻¹ p = p := by
  conv_lhs => rw [← h]
  exact π.symm_apply_apply p

variable {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}
  {e : EuclideanSpace ℝ (Fin 3) → M} {L : ProperLink J M c a}

/-- The class of a word between two arcs, up to the moves. -/
def wordClass (G : ProperLink J M c a → ProperLink J M c a → Prop)
    (h : SeesBraidIn e ([] : BraidWord m) L)
    (l r : Bool) (u : BraidWord (m + 4)) :
    Quot fun g g' : ProperLink J M c a => g.IsMoveEquivalent G g' :=
  (fingerClass h l r (Layer.ofWord u)).moveClass G

variable {o : ManifoldOrientation J M} {G : ProperLink J M c a → ProperLink J M c a → Prop}
  (h : SeesBraidIn e ([] : BraidWord m) L)

include h

/-- The right finger is pulled back from a word that crosses it once. -/
theorem wordClass_retract_right (hm : 2 ≤ m) {l : Bool} {u v : BraidWord (m + 4)}
    (hu : IndicesIn 0 m u) (hv : IndicesIn 0 m v)
    (hπ : BraidGroup.toPerm (BraidGroup.ofWord (u ++ v)) = sideSwaps m l false)
    (hfix : BraidGroup.toPerm (BraidGroup.ofWord u) (col m (m + 1)) = col m (m + 1)) :
    wordClass G h l true (u ++ wordR m true ++ v) = wordClass G h l false (u ++ v) := by
  obtain ⟨hl, hr, hi⟩ := fits_of_toPerm hm hπ
  have below : ∀ {w : BraidWord (m + 4)}, IndicesIn 0 m w → IsBelow (m + 2) (Layer.ofWord w) := by
    intro w hw r hr q hq
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hr
    obtain rfl := Option.some_injective _ hq
    have := (hw g hg).2
    simp only
    omega
  have hfix₁ : bottom (Layer.ofWord u) (col m (m + 1)) = col m (m + 1) := by
    rw [bottom_ofWord]
    exact inv_apply_of_fixed hfix
  have hofW : Layer.ofWord (u ++ v : BraidWord (m + 4)) = Layer.ofWord u ++ Layer.ofWord v :=
    List.map_append
  rw [hofW] at hl hr hi
  have hbe : IsBeside (Layer.ofWord u) (Layer.ofWord v) l :=
    { two_le := hm
      signed₁ := isSigned_ofWord u
      signed₂ := isSigned_ofWord v
      below₁ := below hu
      below₂ := below hv
      fix₁ := hfix₁
      fix₂ := by
        simpa [FitsRight, bottom_append, hfix₁] using hr
      fitsLeft := hl
      inner := hi }
  have key := fingerClass_retract_right h hbe
  simp only [wordClass, hofW, ← key]
  congr 2
  simp [Layer.ofWord, wordR, crossR]

/-- The left finger is pulled back from a word that crosses it once. -/
theorem wordClass_retract_left (hm : 2 ≤ m) {r : Bool} {u v : BraidWord (m + 4)}
    (hu : IndicesIn 2 (m + 3) u) (hv : IndicesIn 2 (m + 3) v)
    (hπ : BraidGroup.toPerm (BraidGroup.ofWord (u ++ v)) = sideSwaps m false r)
    (hfix : BraidGroup.toPerm (BraidGroup.ofWord u) (col m 2) = col m 2) :
    wordClass G h true r (u ++ wordL m true ++ v) = wordClass G h false r (u ++ v) := by
  obtain ⟨hl, hr, hi⟩ := fits_of_toPerm hm hπ
  have below : ∀ {w : BraidWord (m + 4)}, IndicesIn 2 (m + 3) w →
      IsBelow (m + 2) ((Layer.ofWord w).map mirror) := by
    intro w hw r hr q hq
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hr'
    obtain rfl := Option.some_injective _ hq
    have := (hw g hg).1
    have := g.1.isLt
    simp [Fin.val_rev]
    omega
  have hmir : ∀ (w : List (Layer (m + 4))) (p : Fin (m + 4)),
      bottom (w.map mirror) p = (bottom w p.rev).rev := fun w p => by
    have := (coord_mirror w p.rev).1
    rwa [Fin.rev_rev] at this
  have hofW : Layer.ofWord (u ++ v : BraidWord (m + 4)) = Layer.ofWord u ++ Layer.ofWord v :=
    List.map_append
  rw [hofW] at hl hr hi
  have c₁ : (col m (m + 1)).rev = col m 2 := by rw [col_rev (by omega)]; congr 1; omega
  have c₂ : (col m 2).rev = col m (m + 1) := by rw [col_rev (by omega)]; congr 1
  have d₁ : (col m 1).rev = col m (m + 2) := by rw [col_rev (by omega)]; congr 1
  have d₂ : (col m (m + 2)).rev = col m 1 := by rw [col_rev (by omega)]; congr 1; omega
  have d₀ : (col m 0).rev = col m (m + 3) := by rw [col_rev (by omega)]; congr 1
  have d₃ : (col m (m + 3)).rev = col m 0 := by rw [col_rev le_rfl]; congr 1; omega
  have hfix₁ : bottom (Layer.ofWord u) (col m 2) = col m 2 := by
    rw [bottom_ofWord]
    exact inv_apply_of_fixed hfix
  have hfix₂ : bottom (Layer.ofWord v) (col m 2) = col m 2 := by
    simpa [FitsLeft, bottom_append, hfix₁] using hl
  have hbe : IsBeside ((Layer.ofWord u).map mirror) ((Layer.ofWord v).map mirror) r :=
    { two_le := hm
      signed₁ := isSigned_mirror (isSigned_ofWord u)
      signed₂ := isSigned_mirror (isSigned_ofWord v)
      below₁ := below hu
      below₂ := below hv
      fix₁ := by rw [hmir, c₁, hfix₁, c₂]
      fix₂ := by rw [hmir, c₁, hfix₂, c₂]
      fitsLeft := by
        rw [← List.map_append]
        cases r
        · simp [FitsRight] at hr
          simp only [FitsLeft, Bool.false_eq_true, if_false, hmir, c₂, hr, c₁]
        · simp [FitsRight] at hr
          obtain ⟨r₁, r₂, r₃⟩ := hr
          simp only [FitsLeft, if_true, hmir, c₂, d₁, d₀, r₁, r₂, r₃, d₂, c₁, d₃, and_self]
      inner := by
        intro j hj hj'
        have := j.isLt
        have e := hi j.rev (by rw [Fin.val_rev]; omega) (by rw [Fin.val_rev]; omega)
        rw [← List.map_append, hmir, e, Fin.rev_rev] }
  have key := fingerClass_retract_left h hbe
  simp only [wordClass, hofW, ← key]
  congr 2
  simp [Layer.ofWord, wordL, crossL]

/-- Between two fingers only the braid modulo negligible braids matters. -/
theorem wordClass_congr (hpos : Skein.IsPositiveEmbedding o e) (hm : 2 ≤ m)
    {u u' : BraidWord (m + 4)}
    (hu : BraidGroup.toPerm (BraidGroup.ofWord u) = sideSwaps m true true)
    (hu' : BraidGroup.toPerm (BraidGroup.ofWord u') = sideSwaps m true true)
    (hg : (BraidGroup.ofWord u)⁻¹ * BraidGroup.ofWord u' ∈
      negligibleSubgroup o G (m + 4)) :
    wordClass G h true true u = wordClass G h true true u' := by
  obtain ⟨l₁, r₁, i₁⟩ := fits_of_toPerm hm hu
  obtain ⟨l₂, r₂, i₂⟩ := fits_of_toPerm hm hu'
  have hnil : IsSigned ([] : List (Layer (m + 4))) := fun l hl => absurd hl List.not_mem_nil
  have n₁ : IsNegligible o G (BraidGroup.ofWord (invWord u ++ u')) := by
    rw [BraidGroup.ofWord_append, braid_invWord]
    exact hg
  have n₂ : IsNegligible o G (BraidGroup.ofWord (u ++ invWord u)) := by
    rw [BraidGroup.ofWord_append, braid_invWord, mul_inv_cancel]
    exact (negligibleSubgroup o G (m + 4)).one_mem
  have e₁ := moveClass_fingerClass_negligible h hpos hm (isSigned_ofWord u) hnil
    (by simpa using l₁) (by simpa using r₁) (by simpa using i₁) n₁
  have e₂ := moveClass_fingerClass_negligible h hpos hm hnil (isSigned_ofWord u')
    (by simpa using l₂) (by simpa using r₂) (by simpa using i₂) n₂
  simp only [List.append_nil, List.nil_append] at e₁ e₂
  have hofW : ∀ v w : BraidWord (m + 4),
      Layer.ofWord (v ++ w : BraidWord (m + 4)) = Layer.ofWord v ++ Layer.ofWord w :=
    fun v w => List.map_append
  simp only [hofW, List.append_assoc] at e₁ e₂
  exact e₁.symm.trans e₂

end Canon.BraidWord.Finger
