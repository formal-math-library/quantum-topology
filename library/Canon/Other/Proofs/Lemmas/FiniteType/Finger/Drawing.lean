import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.BlockStrands
import Canon.Other.Proofs.Lemmas.FiniteType.Finger.Arcs

/-!
# Layers drawn between two fingers

Layers on the wider positions, drawn in the middle third of the height, give arcs in a box in
which the first and the last one may have a finger; the class of a link with these arcs is a
function of the layers.
-/

noncomputable section

open Set Function
open scoped ContDiff Topology Manifold

namespace Canon.BraidWord.Finger

open Layer

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ}

/-- The first arc: with a finger or straight. -/
def leftArc (l : Bool) (S : Fin (m + 4) → ℝ → V) : ℝ → V :=
  if l then finger S (col m 2) (col m 1) (col m 0) height else S (col m 2)

/-- The last arc: with a finger or straight. -/
def rightArc (r : Bool) (S : Fin (m + 4) → ℝ → V) : ℝ → V :=
  if r then finger S (col m (m + 1)) (col m (m + 2)) (col m (m + 3)) height else S (col m (m + 1))

/-- The positions of the first arc at the bottom fit its finger. -/
def FitsLeft (l : Bool) (π : Equiv.Perm (Fin (m + 4))) : Prop :=
  if l then π (col m 2) = col m 1 ∧ π (col m 1) = col m 2 ∧ π (col m 0) = col m 0
    else π (col m 2) = col m 2

/-- The positions of the last arc at the bottom fit its finger. -/
def FitsRight (r : Bool) (π : Equiv.Perm (Fin (m + 4))) : Prop :=
  if r then π (col m (m + 1)) = col m (m + 2) ∧ π (col m (m + 2)) = col m (m + 1) ∧
      π (col m (m + 3)) = col m (m + 3)
    else π (col m (m + 1)) = col m (m + 1)

/-- The inner positions stay. -/
def FixesInner (π : Equiv.Perm (Fin (m + 4))) : Prop :=
  ∀ j : Fin (m + 4), 3 ≤ (j : ℕ) → (j : ℕ) ≤ m → π j = j

lemma notMem_Ioo_of_nat {k : ℕ} {x y : ℝ} (hx : ∃ i : ℕ, x = i) (hy : y = x + 1) :
    ((k : ℝ)) ∉ Ioo x y := by
  obtain ⟨i, rfl⟩ := hx
  rintro ⟨h₁, h₂⟩
  rw [hy] at h₂
  have : i < k := by exact_mod_cast h₁
  have : k < i + 1 := by exact_mod_cast h₂
  omega

variable {S : Fin (m + 4) → ℝ → V} {π : Equiv.Perm (Fin (m + 4))} (hS : IsWideStrands S π)

include hS

/-- The first arc is a component in a region to the left of `2`. -/
theorem exists_isComponent_leftArc (hm : 2 ≤ m) {l : Bool} (hl : FitsLeft l π) :
    ∃ U, IsComponent S (leftOwn m) U 3 (leftArc l S) ∧ ∀ v ∈ U, v 0 < 2 := by
  have h₂ : (col m 2 : ℕ) = 2 := col_val (by omega)
  have h₁ : (col m 1 : ℕ) = 1 := col_val (by omega)
  have h₀ : (col m 0 : ℕ) = 0 := col_val (by omega)
  cases l
  · refine ⟨∅, ?_, fun v hv => absurd hv (notMem_empty v)⟩
    have hc := hS.isComponent_inner (j := col m 2) (by simpa [FitsLeft] using hl) (by rw [h₂])
      (by rw [h₂]; omega)
    simp only [h₂] at hc
    norm_num at hc
    exact
      { contDiff := hc.contDiff
        deriv_ne_zero := hc.deriv_ne_zero
        straight := hc.straight
        mem := hc.mem
        injective := hc.injective
        cert := fun t ht => Or.inl ⟨col m 2, by simp [leftOwn, h₂], by
          simp [leftArc, hS.height]⟩
        apart := fun _ _ _ => id }
  · have hv : ((col m 2 : Fin (m + 4)) : ℝ) + 1 = 3 ∧ ((col m 1 : Fin (m + 4)) : ℝ) + 1 = 2 ∧
        ((col m 0 : Fin (m + 4)) : ℝ) + 1 = 1 := by
      simp only [h₂, h₁, h₀]; norm_num
    have hF := isFingered_height (S := S) hS hv (by simpa [FitsLeft] using hl) fun j => by
      rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 2), max_eq_left (by norm_num : (1 : ℝ) ≤ 2)]
      have := notMem_Ioo_of_nat (k := (j : ℕ) + 1) (x := 1) (y := 2) ⟨1, by simp⟩ (by norm_num)
      simpa using this
    have hne : ∀ i k : ℕ, i ≤ 2 → k ≤ 2 → i ≠ k → col m i ≠ col m k := fun i k hi hk hik e =>
      hik (by simpa [col_val (show i ≤ m + 3 by omega), col_val (show k ≤ m + 3 by omega)] using
        congrArg Fin.val e)
    have hm' : (1 : ℝ) ≤ m + 4 ∧ (2 : ℝ) ≤ m + 4 := by
      have := (Nat.cast_nonneg m : (0 : ℝ) ≤ _)
      constructor <;> linarith
    refine ⟨turns height 2 1, ?_, fun v hv => ?_⟩
    · have hc := isComponent_finger hS isHeight_height hF (hne 2 1 le_rfl (by norm_num) (by norm_num))
        (hne 2 0 le_rfl (by norm_num) (by norm_num)) (hne 1 0 (by norm_num) (by norm_num) one_ne_zero)
        (by norm_num)
      refine hc ⟨le_rfl, ?_⟩ ⟨by norm_num, hm'.2⟩ ⟨le_rfl, hm'.1⟩ _
        ⟨by simp [leftOwn, h₂], by simp [leftOwn, h₁], by simp [leftOwn, h₀]⟩
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    · obtain ⟨⟨-, h⟩, -⟩ := hv
      simpa using h

/-- The last arc is a component in a region to the right of `m + 3`. -/
theorem exists_isComponent_rightArc (hm : 2 ≤ m) {r : Bool} (hr : FitsRight r π) :
    ∃ U, IsComponent S (rightOwn m) U (m + 2) (rightArc r S) ∧ ∀ v ∈ U, 2 < v 0 := by
  have h₁ : (col m (m + 1) : ℕ) = m + 1 := col_val (by omega)
  have h₂ : (col m (m + 2) : ℕ) = m + 2 := col_val (by omega)
  have h₃ : (col m (m + 3) : ℕ) = m + 3 := col_val le_rfl
  cases r
  · refine ⟨∅, ?_, fun v hv => absurd hv (notMem_empty v)⟩
    have hc := hS.isComponent_inner (j := col m (m + 1)) (by simpa [FitsRight] using hr)
      (by rw [h₁]; omega) (by rw [h₁])
    have e : ((col m (m + 1) : Fin (m + 4)) : ℝ) + 1 = (m : ℝ) + 2 := by
      rw [h₁]; push_cast; ring
    rw [e] at hc
    exact
      { contDiff := hc.contDiff
        deriv_ne_zero := hc.deriv_ne_zero
        straight := hc.straight
        mem := hc.mem
        injective := hc.injective
        cert := fun t ht => Or.inl ⟨col m (m + 1), by simp [rightOwn, h₁], by
          simp [rightArc, hS.height]⟩
        apart := fun _ _ _ => id }
  · have hv : ((col m (m + 1) : Fin (m + 4)) : ℝ) + 1 = (m : ℝ) + 2 ∧
        ((col m (m + 2) : Fin (m + 4)) : ℝ) + 1 = (m : ℝ) + 3 ∧
        ((col m (m + 3) : Fin (m + 4)) : ℝ) + 1 = (m : ℝ) + 4 := by
      rw [h₁, h₂, h₃]; push_cast; refine ⟨?_, ?_, ?_⟩ <;> ring
    have hle : (m : ℝ) + 3 ≤ m + 4 := by linarith
    have hF := isFingered_height (S := S) hS hv (by simpa [FitsRight] using hr) fun j => by
      rw [min_eq_left hle, max_eq_right hle]
      have := notMem_Ioo_of_nat (k := (j : ℕ) + 1) (x := (m : ℝ) + 3) (y := (m : ℝ) + 4)
        ⟨m + 3, by simp⟩ (by ring)
      simpa using this
    have hne : ∀ i k : ℕ, i ≤ m + 3 → k ≤ m + 3 → i ≠ k → col m i ≠ col m k :=
      fun i k hi hk hik e => hik (by simpa [col_val hi, col_val hk] using congrArg Fin.val e)
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    refine ⟨turns height (m + 3) (m + 4), isComponent_finger hS isHeight_height hF
      (hne _ _ (by omega) (by omega) (by omega)) (hne _ _ (by omega) le_rfl (by omega))
      (hne _ _ (by omega) le_rfl (by omega)) (by linarith) ⟨by linarith, le_rfl⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ _
      ⟨by simp [rightOwn, h₁], by simp [rightOwn, h₂], by simp [rightOwn, h₃]⟩, fun v hv => ?_⟩
    obtain ⟨⟨h, -⟩, -⟩ := hv
    rw [min_eq_left hle] at h
    linarith

/-- The arcs drawn over such strands. -/
theorem isArcs_drawing_arcs (hm : 2 ≤ m) {l r : Bool} (hl : FitsLeft l π) (hr : FitsRight r π)
    (hi : FixesInner π) : IsArcs (drawing S (leftArc l S) (rightArc r S)) := by
  obtain ⟨UA, hA, hA'⟩ := exists_isComponent_leftArc hS hm hl
  obtain ⟨UB, hB, hB'⟩ := exists_isComponent_rightArc hS hm hr
  exact isArcs_drawing hm hS hi hA hB
    (disjoint_left.2 fun v hv hv' => lt_asymm (hA' v hv) (hB' v hv'))

omit hS

lemma contDiff_wide {S : ℝ → Fin (m + 4) → ℝ → V} {A B : ℝ → ℝ → V}
    (hS : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => S q.1 j q.2)
    (hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => A q.1 q.2)
    (hB : ContDiff ℝ ∞ fun q : ℝ × ℝ => B q.1 q.2) (p : Fin m) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => drawing (S q.1) (A q.1) (B q.1) p q.2 := by
  refine (contDiff_narrow m).comp ?_
  simp only [wide]
  split_ifs
  exacts [hA, hB, hS _]

lemma contDiff_leftArc (l : Bool) {S : ℝ → Fin (m + 4) → ℝ → V}
    (hS : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => S q.1 j q.2) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => leftArc l (S q.1) q.2 := by
  cases l
  · simpa [leftArc] using hS _
  · simpa [leftArc] using
      contDiff_finger (Z := fun _ => height) hS (contDiff_height.comp contDiff_snd)

lemma contDiff_rightArc (r : Bool) {S : ℝ → Fin (m + 4) → ℝ → V}
    (hS : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => S q.1 j q.2) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => rightArc r (S q.1) q.2 := by
  cases r
  · simpa [rightArc] using hS _
  · simpa [rightArc] using
      contDiff_finger (Z := fun _ => height) hS (contDiff_height.comp contDiff_snd)

/-- Blocks in the middle third give wide strands. -/
theorem isWideStrands_blockStrands {a b c : List (Layer (m + 4))} (ha : IsSigned a)
    (hb : IsSigned b) (hc : IsSigned c) {I : Fin 6 → ℝ} (hI : IsLayout a b c I)
    (h₀ : I 0 ≤ 2 / 3) (h₅ : 1 / 3 ≤ I 5) :
    IsWideStrands (blockStrands a b c I) (bottom (a ++ b ++ c)) where
  height j z := blockStrands_two a b c I j z
  contDiff j := (contDiff_blockStrands (J := fun _ => I) (fun _ => contDiff_const)
    (fun _ => hI) j).comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  injective i j z := blockStrands_injective hI ha hb hc
  bounds j z := by
    obtain ⟨hx, hy⟩ := blockStrands_bounds hI ha hb hc j z
    exact ⟨by simpa using hx, hy.trans (by norm_num)⟩
  top j z hz := blockStrands_top hI j (by linarith)
  bottom j z hz := blockStrands_bottom hI j (by linarith)

/-- The layers drawn in the middle third of the height. -/
def slab (u : List (Layer (m + 4))) : Fin (m + 4) → ℝ → V :=
  blockStrands u [] [] (contiguous u [] [] (2 / 3) (1 / 3))

lemma contiguous_bounds {n : ℕ} (a b c : List (Layer n)) :
    contiguous a b c (2 / 3) (1 / 3) 0 ≤ (2 / 3 : ℝ) ∧
      (1 / 3 : ℝ) ≤ contiguous a b c (2 / 3) (1 / 3) 5 := by
  refine ⟨by simp [contiguous], ?_⟩
  simp [contiguous]
  rcases eq_or_ne ((a.length : ℝ) + b.length + c.length) 0 with h | h
  · simp [h]; norm_num
  · field_simp; norm_num

lemma slab_eq_blockStrands (a b c : List (Layer (m + 4))) :
    slab (a ++ b ++ c) = blockStrands a b c (contiguous a b c (2 / 3) (1 / 3)) := by
  funext p z
  rw [slab, blockStrands_contiguous a b c (by norm_num), blockStrands_contiguous _ _ _
    (by norm_num)]
  simp

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}
  {e : V → M} {L : ProperLink J M c a}

/-- The class of the link with the layers between the two arcs. -/
def fingerClass (h : SeesBraidIn e ([] : BraidWord m) L) (l r : Bool)
    (u : List (Layer (m + 4))) : ProperLinkType J M c a :=
  h.arcsClass (drawing (slab u) (leftArc l (slab u)) (rightArc r (slab u)))

/-- A family of arcs for every parameter joins the classes at `0` and `1`. -/
theorem arcsClass_move (h : SeesBraidIn e ([] : BraidWord m) L) {P : ℝ → Fin m → ℝ → V}
    (hP : ∀ p, ContDiff ℝ ∞ fun q : ℝ × ℝ => P q.1 p q.2) (hs : ∀ s, IsArcs (P s)) :
    h.arcsClass (P 0) = h.arcsClass (P 1) :=
  h.arcsClass_family hP (fun s _ => hs s) fun s => (hs s).straight

/-- Moving the intervals of blocks in the middle third does not change the class. -/
theorem arcsClass_layouts (h : SeesBraidIn e ([] : BraidWord m) L) (hm : 2 ≤ m) {l r : Bool}
    {a b c : List (Layer (m + 4))} (ha : IsSigned a) (hb : IsSigned b) (hc : IsSigned c)
    (hl : FitsLeft l (bottom (a ++ b ++ c))) (hr : FitsRight r (bottom (a ++ b ++ c)))
    (hi : FixesInner (bottom (a ++ b ++ c))) {I I' : Fin 6 → ℝ} (hI : IsLayout a b c I)
    (hI' : IsLayout a b c I') (h₀ : I 0 ≤ 2 / 3 ∧ I' 0 ≤ 2 / 3)
    (h₅ : 1 / 3 ≤ I 5 ∧ 1 / 3 ≤ I' 5) :
    h.arcsClass (drawing (blockStrands a b c I) (leftArc l (blockStrands a b c I))
        (rightArc r (blockStrands a b c I))) =
      h.arcsClass (drawing (blockStrands a b c I') (leftArc l (blockStrands a b c I'))
        (rightArc r (blockStrands a b c I'))) := by
  set σ := Real.smoothTransition
  set J : ℝ → Fin 6 → ℝ := fun s i => (1 - σ s) * I i + σ s * I' i
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have mix : ∀ s {x y x' y' : ℝ}, x ≤ y → x' ≤ y' →
      (1 - σ s) * x + σ s * x' ≤ (1 - σ s) * y + σ s * y' := fun s x y x' y' hxy hxy' =>
    add_le_add (mul_le_mul_of_nonneg_left hxy (by linarith [(hσ s).2]))
      (mul_le_mul_of_nonneg_left hxy' (hσ s).1)
  have mixlt : ∀ s {x y x' y' : ℝ}, x < y → x' < y' →
      (1 - σ s) * x + σ s * x' < (1 - σ s) * y + σ s * y' := fun s x y x' y' hxy hxy' => by
    rcases (hσ s).1.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxy.le (by linarith [(hσ s).2]))
        (mul_lt_mul_of_pos_left hxy' h0)
  have hJ : ∀ s, IsLayout a b c (J s) := fun s =>
    ⟨mix s hI.first hI'.first, mix s hI.above hI'.above, mix s hI.second hI'.second,
      mix s hI.below hI'.below, mix s hI.third hI'.third,
      fun hne => mixlt s (hI.pos₁ hne) (hI'.pos₁ hne),
      fun hne => mixlt s (hI.pos₂ hne) (hI'.pos₂ hne),
      fun hne => mixlt s (hI.pos₃ hne) (hI'.pos₃ hne)⟩
  have hS : ∀ s, IsWideStrands (blockStrands a b c (J s)) (bottom (a ++ b ++ c)) := fun s =>
    isWideStrands_blockStrands ha hb hc (hJ s)
      ((mix s h₀.1 h₀.2).trans_eq (by ring)) ((le_of_eq (by ring)).trans (mix s h₅.1 h₅.2))
  have hsm : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => blockStrands a b c (J q.1) j q.2 :=
    contDiff_blockStrands (fun i => by
      exact ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
        (Real.smoothTransition.contDiff.mul contDiff_const)) hJ
  set S : ℝ → Fin (m + 4) → ℝ → V := fun s => blockStrands a b c (J s) with hS'
  have hl' : ContDiff ℝ ∞ fun q : ℝ × ℝ => leftArc l (S q.1) q.2 := contDiff_leftArc l hsm
  have hr' : ContDiff ℝ ∞ fun q : ℝ × ℝ => rightArc r (S q.1) q.2 := contDiff_rightArc r hsm
  have hP : ∀ p, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (fun s => drawing (S s) (leftArc l (S s)) (rightArc r (S s))) q.1 p q.2 :=
    contDiff_wide (S := S) (A := fun s => leftArc l (S s)) (B := fun s => rightArc r (S s))
      hsm hl' hr'
  have key := arcsClass_move h (P := fun s => drawing (S s) (leftArc l (S s)) (rightArc r (S s))) hP
    fun s => isArcs_drawing_arcs (hS s) hm hl hr hi
  have e₀ : S 0 = blockStrands a b c I := by
    simp only [hS', show J 0 = I from funext fun i => by simp [J, σ]]
  have e₁ : S 1 = blockStrands a b c I' := by
    simp only [hS', show J 1 = I' from funext fun i => by simp [J, σ]]
  simp only [e₀, e₁] at key
  exact key

end Canon.BraidWord.Finger
