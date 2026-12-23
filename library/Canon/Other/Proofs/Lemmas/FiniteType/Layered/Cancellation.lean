import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.Relink
import Canon.Other.Proofs.Lemmas.FiniteType.Layered.Strands

/-!
# Cancelling a letter and its inverse among the layers

A layer, blank layers and the layer that undoes the first are joined to blank layers by strands
that never meet: the strand in front is first pulled forwards, then both are straightened.
-/

noncomputable section

open scoped ContDiff
open Set
open Real (smoothTransition)

namespace Canon.BraidWord

variable {m : ℕ}

/-- Smooth graphs over the height in the box, straight beyond its top and bottom. -/
structure IsGraphs (P : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  contDiff : ∀ p, ContDiff ℝ ∞ (P p)
  height : ∀ p z, P p z 2 = z
  straight : ∀ p, ∀ z ∉ Ioo (0 : ℝ) 1, P p z = strand ([] : BraidWord m) p z
  mem : ∀ p, ∀ z ∈ Icc (0 : ℝ) 1, P p z ∈ box m

/-- Strands that may take the place of straight ones in the box: graphs that never meet. -/
structure IsStrands (P : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop extends IsGraphs P where
  injective : ∀ p q, ∀ z ∈ Icc (0 : ℝ) 1, P p z = P q z → p = q

namespace Layer

/-- The strands with given coordinates at each depth, `L` units deep. -/
def graph (L : ℝ) (X Y : Fin m → ℝ → ℝ) (p : Fin m) (z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[X p (L * (1 - z)), Y p (L * (1 - z)), z]

/-- The strands of a list of layers. -/
def strands (w : List (Layer m)) : Fin m → ℝ → EuclideanSpace ℝ (Fin 3) :=
  graph w.length (x w) (y w)

lemma strand_eq_strands (w : BraidWord m) : strands (ofWord w) = strand w := by
  funext p z
  simp only [strands, graph, strand, x_ofWord, y_ofWord]
  simp [ofWord]

lemma graph_straight {L : ℝ} (hL : 0 ≤ L) {X Y : Fin m → ℝ → ℝ}
    (h : ∀ p, ∀ u ∉ Ioo 0 L, X p u = (p : ℝ) + 1 ∧ Y p u = 0) (p : Fin m) {z : ℝ}
    (hz : z ∉ Ioo (0 : ℝ) 1) : graph L X Y p z = strand ([] : BraidWord m) p z := by
  rw [strand_nil]
  obtain ⟨hx, hy⟩ := h p (L * (1 - z)) fun hu => hz ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1]⟩
  simp [graph, hx, hy]

lemma straight_of_bottom (w : List (Layer m)) (hw : bottom w = 1) (p : Fin m) {u : ℝ}
    (hu : u ∉ Ioo (0 : ℝ) w.length) : x w p u = (p : ℝ) + 1 ∧ y w p u = 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at hu
  rcases hu with h | h
  · exact ⟨x_above w p h, y_above w p h⟩
  · simp [x_below w p h, y_below w p h, hw]

/-- Bounded coordinates that are straight at both ends give graphs. -/
theorem isGraphs_graph {L : ℝ} (hL : 0 ≤ L) {X Y : Fin m → ℝ → ℝ}
    (hX : ∀ p, ContDiff ℝ ∞ (X p)) (hY : ∀ p, ContDiff ℝ ∞ (Y p))
    (h : ∀ p, ∀ u ∉ Ioo 0 L, X p u = (p : ℝ) + 1 ∧ Y p u = 0)
    (hb : ∀ p u, (1 ≤ X p u ∧ X p u ≤ m) ∧ |Y p u| ≤ 1) : IsGraphs (graph L X Y) where
  contDiff p := by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [graph]
    · exact (hX p).comp (by fun_prop)
    · exact (hY p).comp (by fun_prop)
    · exact contDiff_id
  height p z := by simp [graph]
  straight p z hz := graph_straight hL h p hz
  mem p z hz := by
    obtain ⟨⟨a, b⟩, c⟩ := hb p (L * (1 - z))
    rw [abs_le] at c
    simp [box, graph]
    exact ⟨⟨by linarith, by linarith⟩, c, hz⟩

/-- Bounded coordinates that separate the strands and are straight at both ends give strands. -/
theorem isStrands_graph {L : ℝ} (hL : 0 ≤ L) {X Y : Fin m → ℝ → ℝ}
    (hX : ∀ p, ContDiff ℝ ∞ (X p)) (hY : ∀ p, ContDiff ℝ ∞ (Y p))
    (h : ∀ p, ∀ u ∉ Ioo 0 L, X p u = (p : ℝ) + 1 ∧ Y p u = 0)
    (hb : ∀ p u, (1 ≤ X p u ∧ X p u ≤ m) ∧ |Y p u| ≤ 1)
    (hinj : ∀ p q u, X p u = X q u → Y p u = Y q u → p = q) : IsStrands (graph L X Y) :=
  { isGraphs_graph hL hX hY h hb with
    injective := fun p q z _ e => hinj p q _ (by simpa [graph] using congrArg (fun v => v 0) e)
      (by simpa [graph] using congrArg (fun v => v 1) e) }

/-- Layers that bring each strand back and have coefficients in `[-1, 1]` give graphs. -/
theorem isGraphs_strands (w : List (Layer m)) (hw : bottom w = 1)
    (hc : ∀ l ∈ w, |coeff l| ≤ 1) : IsGraphs (strands w) :=
  isGraphs_graph (Nat.cast_nonneg _) (contDiff_x w) (contDiff_y w)
    (fun p _ hu => straight_of_bottom w hw p hu)
    fun p u => ⟨(bounds w hc p u).1, (bounds w hc p u).2.trans (by norm_num)⟩

/-- Layers that bring each strand back and have coefficients `±1` give strands. -/
theorem isStrands_strands (w : List (Layer m)) (hw : bottom w = 1) (hc : ∀ l ∈ w, |coeff l| = 1) :
    IsStrands (strands w) :=
  isStrands_graph (Nat.cast_nonneg _) (contDiff_x w) (contDiff_y w) (straight_of_bottom w hw)
    (fun p u => ⟨(bounds w (fun l hl => (hc l hl).le) p u).1,
      (bounds w (fun l hl => (hc l hl).le) p u).2.trans (by norm_num)⟩)
    fun _ _ _ => injective_of_coeff_ne_zero w fun l hl h => by simpa [h] using hc l hl

/-! ### The slab between a letter and its inverse -/

variable (i : Fin (m - 1)) (c : ℝ) (k : ℕ)

/-- How far the two strands have changed places at depth `t` of the slab. -/
def exchanged (t : ℝ) : ℝ := smoothTransition t - smoothTransition (t - (k + 1))

/-- The two bumps of the slab. -/
def bumps (t : ℝ) : ℝ := layerBump t + layerBump (t - (k + 1))

/-- One long bump over the slab. -/
def longBump (t : ℝ) : ℝ := layerBump (t / (k + 2))

/-- The slab. -/
def cancelling : List (Layer m) := some (i, c) :: (List.replicate k none ++ [some (i, -c)])

lemma length_cancelling : (cancelling i c k).length = k + 2 := by simp [cancelling]

lemma bottom_cancelling : bottom (cancelling i c k) = 1 := by
  simp [cancelling, bottom, bottom_append, bottom_replicate, perm]

lemma x_cancelling (q : Fin m) (t : ℝ) : x (cancelling i c k) q t =
    (q : ℝ) + 1 + ((perm (some (i, c)) q : ℝ) - q) * exchanged k t := by
  have hinv : perm (some (i, -c)) (perm (some (i, c)) q) = q := by simp [perm]
  simp only [cancelling, x, x_append, x_replicate, bottom_replicate, Equiv.Perm.one_apply,
    List.length_replicate, hinv, exchanged]
  rw [show t - 1 - (k : ℝ) = t - (k + 1) by ring]
  ring

lemma y_cancelling (q : Fin m) (t : ℝ) :
    y (cancelling i c k) q t = push (some (i, c)) q * (bumps k t / 2) := by
  have hp : push (some (i, -c)) (perm (some (i, c)) q) = push (some (i, c)) q := by
    have hne : BraidGroup.right i ≠ BraidGroup.left i := fun h => by
      simpa [BraidGroup.left, BraidGroup.right] using congrArg Fin.val h
    simp only [push, perm]
    by_cases h₁ : q = BraidGroup.left i
    · simp [h₁, hne]
    by_cases h₂ : q = BraidGroup.right i
    · simp [h₂, hne]
    simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  simp only [cancelling, y, y_append, y_replicate, bottom_replicate, Equiv.Perm.one_apply,
    List.length_replicate, hp, bumps]
  rw [show t - 1 - (k : ℝ) = t - (k + 1) by ring]
  ring

lemma contDiff_slab {k : ℕ} :
    ContDiff ℝ ∞ (exchanged k) ∧ ContDiff ℝ ∞ (bumps k) ∧ ContDiff ℝ ∞ (longBump k) :=
  ⟨smoothTransition.contDiff.sub (smoothTransition.contDiff.comp (by fun_prop)),
    contDiff_layerBump.add (contDiff_layerBump.comp (by fun_prop)),
    contDiff_layerBump.comp (by fun_prop)⟩

lemma slab_values {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) (k + 2)) :
    exchanged k t = 0 ∧ bumps k t = 0 ∧ longBump k t = 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at ht
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases ht with h | h
  · simp [exchanged, bumps, longBump, smoothTransition.zero_of_nonpos h,
      smoothTransition.zero_of_nonpos (by linarith : t - (k + 1) ≤ 0),
      layerBump_outside (Or.inl h), layerBump_outside (Or.inl (by linarith : t - (k + 1) ≤ 0)),
      layerBump_outside (Or.inl (div_nonpos_of_nonpos_of_nonneg h (by linarith : (0:ℝ) ≤ k + 2)))]
  · simp [exchanged, bumps, longBump, smoothTransition.one_of_one_le (by linarith : 1 ≤ t),
      smoothTransition.one_of_one_le (by linarith : 1 ≤ t - (k + 1)),
      layerBump_outside (Or.inr (by linarith : 1 ≤ t)),
      layerBump_outside (Or.inr (by linarith : 1 ≤ t - (k + 1))),
      layerBump_outside (Or.inr ((one_le_div (by linarith : (0:ℝ) < k + 2)).2 h))]

lemma exchanged_mem (t : ℝ) : exchanged k t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨sub_nonneg.2 (smoothTransition.monotone ?_), ?_⟩
  · linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · linarith [smoothTransition.le_one t, smoothTransition.nonneg (t - (k + 1)),
      show exchanged k t = smoothTransition t - smoothTransition (t - (k + 1)) from rfl]

lemma bumps_mem (t : ℝ) : bumps k t ∈ Icc (0 : ℝ) 1 := by
  have h₁ := layerBump_mem t
  have h₂ := layerBump_mem (t - (k + 1))
  refine ⟨by unfold bumps; linarith [h₁.1, h₂.1], ?_⟩
  rcases le_or_gt t 1 with h | h
  · rw [bumps, layerBump_outside (u := t - (k + 1))
      (Or.inl (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))]
    linarith [h₁.2]
  · rw [bumps, layerBump_outside (u := t) (Or.inr h.le)]
    linarith [h₂.2]

/-- The strands of `pre`, a slab of strength `α`, `β`, `γ`, then `post`: horizontally. -/
def slabX (pre post : List (Layer m)) (a : ℝ × ℝ × ℝ) (p : Fin m) (u : ℝ) : ℝ :=
  let q := bottom pre p
  x pre p u + a.1 * (((perm (some (i, c)) q : ℝ) - q) * exchanged k (u - pre.length)) +
    (x post q (u - pre.length - (k + 2)) - ((q : ℝ) + 1))

/-- The strands of `pre`, a slab of strength `α`, `β`, `γ`, then `post`: in depth. -/
def slabY (pre post : List (Layer m)) (a : ℝ × ℝ × ℝ) (p : Fin m) (u : ℝ) : ℝ :=
  let q := bottom pre p
  y pre p u + push (some (i, c)) q *
      ((a.2.1 * bumps k (u - pre.length) + a.2.2 * longBump k (u - pre.length)) / 2) +
    y post q (u - pre.length - (k + 2))

lemma x_middle (pre post : List (Layer m)) (p : Fin m) (u : ℝ) :
    x (pre ++ cancelling i c k ++ post) p u = slabX i c k pre post (1, 1, 0) p u ∧
    y (pre ++ cancelling i c k ++ post) p u = slabY i c k pre post (1, 1, 0) p u := by
  constructor <;>
    simp only [List.append_assoc, x_append, y_append, x_cancelling, y_cancelling,
      bottom_cancelling, Equiv.Perm.one_apply, length_cancelling, slabX, slabY, Nat.cast_add,
      Nat.cast_ofNat] <;> ring

lemma x_blank (pre post : List (Layer m)) (p : Fin m) (u : ℝ) :
    x (pre ++ List.replicate (k + 2) none ++ post) p u = slabX i c k pre post (0, 0, 0) p u ∧
    y (pre ++ List.replicate (k + 2) none ++ post) p u = slabY i c k pre post (0, 0, 0) p u := by
  constructor <;>
    simp only [List.append_assoc, x_append, y_append, x_replicate, y_replicate,
      bottom_replicate, Equiv.Perm.one_apply, List.length_replicate, slabX, slabY, Nat.cast_add,
      Nat.cast_ofNat] <;> ring

/-- Above, inside and below the slab only one of the three parts moves. -/
lemma slab_cases (pre post : List (Layer m)) (a : ℝ × ℝ × ℝ) (u : ℝ) :
    (∀ p, slabX i c k pre post a p u = x pre p u ∧ slabY i c k pre post a p u = y pre p u) ∨
    (u - pre.length ∈ Ioo (0 : ℝ) (k + 2) ∧ ∀ p, slabX i c k pre post a p u =
        (bottom pre p : ℝ) + 1 + a.1 * (((perm (some (i, c)) (bottom pre p) : ℝ) - bottom pre p) *
          exchanged k (u - pre.length)) ∧
      slabY i c k pre post a p u = push (some (i, c)) (bottom pre p) *
        ((a.2.1 * bumps k (u - pre.length) + a.2.2 * longBump k (u - pre.length)) / 2)) ∨
    ∀ p, slabX i c k pre post a p u = x post (bottom pre p) (u - pre.length - (k + 2)) ∧
      slabY i c k pre post a p u = y post (bottom pre p) (u - pre.length - (k + 2)) := by
  set t := u - pre.length with ht
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases le_or_gt t 0 with h | h
  · left
    intro p
    obtain ⟨e, b, l⟩ := slab_values k (t := t) fun hh => absurd hh.1 (not_lt.2 h)
    simp [slabX, slabY, ← ht, e, b, l, x_above post _ (by linarith : t - (k + 2) ≤ 0),
      y_above post _ (by linarith : t - (k + 2) ≤ 0)]
  have hpre : (pre.length : ℝ) ≤ u := by linarith
  rcases lt_or_ge t (k + 2) with h' | h'
  · right; left
    refine ⟨⟨h, h'⟩, fun p => ?_⟩
    simp [slabX, slabY, ← ht, x_below pre p hpre, y_below pre p hpre,
      x_above post _ (by linarith : t - (k + 2) ≤ 0),
      y_above post _ (by linarith : t - (k + 2) ≤ 0)]
  · right; right
    intro p
    obtain ⟨e, b, l⟩ := slab_values k (t := t) fun hh => absurd hh.2 (not_lt.2 h')
    simp [slabX, slabY, ← ht, e, b, l, x_below pre p hpre, y_below pre p hpre]

variable {i c k}

/-- At both ends the slab strands are straight. -/
lemma slab_straight {pre post : List (Layer m)} (hperm : bottom post * bottom pre = 1)
    (a : ℝ × ℝ × ℝ) (p : Fin m) {u : ℝ}
    (hu : u ∉ Ioo (0 : ℝ) (pre.length + (k + 2) + post.length)) :
    slabX i c k pre post a p u = (p : ℝ) + 1 ∧ slabY i c k pre post a p u = 0 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  simp only [mem_Ioo, not_and_or, not_lt] at hu
  rcases hu with hu | hu
  · obtain ⟨e, b, l⟩ := slab_values k (t := u - pre.length) fun hh => by
      linarith [hh.1, (Nat.cast_nonneg pre.length : (0 : ℝ) ≤ _)]
    have : u - pre.length - (k + 2) ≤ 0 := by
      linarith [(Nat.cast_nonneg pre.length : (0 : ℝ) ≤ _)]
    simp [slabX, slabY, e, b, l, x_above pre p hu, y_above pre p hu, x_above post _ this,
      y_above post _ this]
  · obtain ⟨e, b, l⟩ := slab_values k (t := u - pre.length) fun hh => by
      linarith [hh.2, (Nat.cast_nonneg post.length : (0 : ℝ) ≤ _)]
    have h1 : (pre.length : ℝ) ≤ u := by
      linarith [(Nat.cast_nonneg post.length : (0 : ℝ) ≤ _)]
    have h2 : (post.length : ℝ) ≤ u - pre.length - (k + 2) := by linarith
    have hq : bottom post (bottom pre p) = p := by rw [← Equiv.Perm.mul_apply, hperm]; rfl
    simp [slabX, slabY, e, b, l, x_below pre p h1, y_below pre p h1, x_below post _ h2,
      y_below post _ h2, hq]
    ring

/-- The slab strands of an admissible strength are strands. -/
theorem isStrands_slab {pre post : List (Layer m)} (hc : |c| = 1)
    (hpre : ∀ l ∈ pre, |coeff l| = 1) (hpost : ∀ l ∈ post, |coeff l| = 1)
    (hperm : bottom post * bottom pre = 1) {a : ℝ × ℝ × ℝ} (h₁ : a.1 ∈ Icc (0 : ℝ) 1)
    (h₂ : a.2.1 ∈ Icc (0 : ℝ) 1) (h₃ : a.2.2 ∈ Icc (0 : ℝ) 1)
    (h : a.1 = 0 ∨ a.2.1 = 1 ∧ (a.1 = 1 ∨ a.2.2 = 1)) :
    IsStrands (graph (pre.length + (k + 2) + post.length) (slabX i c k pre post a)
      (slabY i c k pre post a)) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hne : BraidGroup.right i ≠ BraidGroup.left i := fun e => by
    simpa [BraidGroup.left, BraidGroup.right] using congrArg Fin.val e
  have hsm : ContDiff ℝ ∞ (exchanged k) ∧ ContDiff ℝ ∞ (bumps k) ∧ ContDiff ℝ ∞ (longBump k) :=
    ⟨contDiff_slab.1, contDiff_slab.2.1, contDiff_slab.2.2⟩
  refine isStrands_graph (by positivity) (fun p => ?_) (fun p => ?_) (fun p u hu => ?_)
    (fun p u => ?_) fun p q u hx hy => ?_
  · exact ((contDiff_x pre p).add (contDiff_const.mul (contDiff_const.mul
      (hsm.1.comp (by fun_prop))))).add (((contDiff_x post _).comp (by fun_prop)).sub
        contDiff_const)
  · exact ((contDiff_y pre p).add (contDiff_const.mul (((contDiff_const.mul
      (hsm.2.1.comp (by fun_prop))).add (contDiff_const.mul (hsm.2.2.comp (by fun_prop)))).div_const
        2))).add ((contDiff_y post _).comp (by fun_prop))
  · exact slab_straight hperm a p hu
  · rcases slab_cases i c k pre post a u with h' | ⟨-, h'⟩ | h'
    · rw [(h' p).1, (h' p).2]
      obtain ⟨A, B⟩ := bounds pre (fun l hl => (hpre l hl).le) p u
      exact ⟨A, B.trans (by norm_num)⟩
    · rw [(h' p).1, (h' p).2]
      set q := bottom pre p
      set t := u - (pre.length : ℝ)
      have hs := exchanged_mem k t
      have hb := bumps_mem k t
      have hl : longBump k t ∈ Icc (0 : ℝ) 1 := layerBump_mem _
      have hq : (q : ℝ) + 1 ≤ m := by exact_mod_cast q.isLt
      have hq' : (perm (some (i, c)) q : ℝ) + 1 ≤ m := by
        exact_mod_cast (perm (some (i, c)) q).isLt
      have hw : a.1 * exchanged k t ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg h₁.1 hs.1, mul_le_one₀ h₁.2 hs.1 hs.2⟩
      have hp : |push (some (i, c)) q| ≤ 1 := by
        simp only [push]; split_ifs <;> simp [hc]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · nlinarith [hw.1, hw.2, (Nat.cast_nonneg (q : ℕ) : (0 : ℝ) ≤ _),
          (Nat.cast_nonneg (perm (some (i, c)) q : ℕ) : (0 : ℝ) ≤ _)]
      · nlinarith [hw.1, hw.2]
      · have he : (a.2.1 * bumps k t + a.2.2 * longBump k t) / 2 ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith [mul_nonneg h₂.1 hb.1, mul_nonneg h₃.1 hl.1],
            by linarith [mul_le_one₀ h₂.2 hb.1 hb.2, mul_le_one₀ h₃.2 hl.1 hl.2]⟩
        rw [abs_mul, abs_of_nonneg he.1]
        exact mul_le_one₀ hp he.1 he.2
    · rw [(h' p).1, (h' p).2]
      obtain ⟨A, B⟩ := bounds post (fun l hl => (hpost l hl).le) (bottom pre p)
        (u - pre.length - (k + 2))
      exact ⟨A, B.trans (by norm_num)⟩
  · rcases slab_cases i c k pre post a u with h' | ⟨⟨ht₀, ht₁⟩, h'⟩ | h'
    · rw [(h' p).1, (h' q).1] at hx
      rw [(h' p).2, (h' q).2] at hy
      exact injective_of_coeff_ne_zero pre (fun l hl e => by simpa [e] using hpre l hl) hx hy
    · rw [(h' p).1, (h' q).1] at hx
      rw [(h' p).2, (h' q).2] at hy
      refine (bottom pre).injective ?_
      set A := BraidGroup.left i with hA
      set B := BraidGroup.right i with hB
      set p' := bottom pre p
      set q' := bottom pre q
      set t := u - (pre.length : ℝ)
      set s := exchanged k t
      set E := (a.2.1 * bumps k t + a.2.2 * longBump k t) / 2
      have hBA : (B : ℝ) = (A : ℝ) + 1 := by simp [hA, hB, BraidGroup.left, BraidGroup.right]
      have hs := exchanged_mem k t
      -- where the two strands cross, they are apart in depth
      have hE : a.1 * s = 1 / 2 → E ≠ 0 := by
        intro he
        rcases h with ha | ⟨hb1, ha | hg⟩
        · simp [ha] at he
        · rw [ha, one_mul] at he
          have : 0 < bumps k t := by
            by_contra hb
            have hb' := le_antisymm (not_lt.1 hb) (bumps_mem k t).1
            have h12 : t ∉ Ioo (0 : ℝ) 1 := fun ht' => by
              have := layerBump_pos ht'.1 ht'.2
              linarith [(layerBump_mem (t - (k + 1))).1, show bumps k t = layerBump t +
                layerBump (t - (k + 1)) from rfl]
            have h34 : t - (k + 1) ∉ Ioo (0 : ℝ) 1 := fun ht' => by
              have := layerBump_pos ht'.1 ht'.2
              linarith [(layerBump_mem t).1, show bumps k t = layerBump t +
                layerBump (t - (k + 1)) from rfl]
            simp only [mem_Ioo, not_and_or, not_lt] at h12 h34
            have e1 : 1 ≤ t := by rcases h12 with h | h <;> linarith
            have e2 : t - (k + 1) ≤ 0 := by rcases h34 with h | h <;> linarith
            simp [s, exchanged, smoothTransition.one_of_one_le e1,
              smoothTransition.zero_of_nonpos e2] at he
          have := mul_nonneg h₃.1 (layerBump_mem (t / (k + 2))).1
          simp only [E, longBump, hb1, one_mul]
          positivity
        · have := layerBump_pos (div_pos ht₀ (by linarith : (0 : ℝ) < k + 2))
            ((div_lt_one (by linarith : (0 : ℝ) < k + 2)).2 ht₁)
          have := (bumps_mem k t).1
          simp only [E, longBump, hb1, hg, one_mul]
          positivity
      have hc0 : c ≠ 0 := fun e => by simp [e] at hc
      have hw : 0 ≤ a.1 * s ∧ a.1 * s ≤ 1 := ⟨mul_nonneg h₁.1 hs.1, mul_le_one₀ h₁.2 hs.1 hs.2⟩
      simp only [perm, push, ← hA, ← hB] at hx hy
      have away : ∀ r : Fin m, r ≠ A → r ≠ B → (r : ℝ) + 1 ≤ A ∨ (A : ℝ) + 2 ≤ r := by
        intro r ra rb
        have hBA' : (B : ℕ) = (A : ℕ) + 1 := by exact_mod_cast hBA
        have ra' : (r : ℕ) ≠ A := fun e => ra (Fin.ext e)
        have rb' : (r : ℕ) ≠ B := fun e => rb (Fin.ext e)
        rcases Nat.lt_or_ge (r : ℕ) A with e | e
        · left; exact_mod_cast e
        · right; exact_mod_cast (by omega : (A : ℕ) + 2 ≤ r)
      have side : ∀ r : Fin m, r = A ∨ r = B ∨ r ≠ A ∧ r ≠ B := fun r => by tauto
      have nBA : B ≠ A := hne
      rcases side p' with hp | hp | ⟨hp, hp'⟩ <;> rcases side q' with hq | hq | ⟨hq, hq'⟩
      · exact hp.trans hq.symm
      · exfalso
        simp only [hp, hq, Equiv.swap_apply_left, Equiv.swap_apply_right, if_pos, if_neg nBA]
          at hx hy
        rw [hBA] at hx
        exact hE (by linarith) (by
          rcases mul_eq_zero.1 (by linarith : c * (2 * E) = 0) with e | e
          · exact absurd e hc0
          · linarith)
      · exfalso
        simp only [hp, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hq hq'] at hx
        rw [hBA] at hx
        rcases away q' hq hq' with e | e <;> linarith [hw.1, hw.2]
      · exfalso
        simp only [hp, hq, Equiv.swap_apply_left, Equiv.swap_apply_right, if_pos, if_neg nBA]
          at hx hy
        rw [hBA] at hx
        exact hE (by linarith) (by
          rcases mul_eq_zero.1 (by linarith : c * (2 * E) = 0) with e | e
          · exact absurd e hc0
          · linarith)
      · exact hp.trans hq.symm
      · exfalso
        simp only [hp, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hq hq'] at hx
        rw [hBA] at hx
        rcases away q' hq hq' with e | e <;> linarith [hw.1, hw.2]
      · exfalso
        simp only [hq, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp hp'] at hx
        rw [hBA] at hx
        rcases away p' hp hp' with e | e <;> linarith [hw.1, hw.2]
      · exfalso
        simp only [hq, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hp hp'] at hx
        rw [hBA] at hx
        rcases away p' hp hp' with e | e <;> linarith [hw.1, hw.2]
      · simpa [Equiv.swap_apply_of_ne_of_ne hp hp', Equiv.swap_apply_of_ne_of_ne hq hq',
          Fin.val_inj] using hx
    · rw [(h' p).1, (h' q).1] at hx
      rw [(h' p).2, (h' q).2] at hy
      exact (bottom pre).injective
        (injective_of_coeff_ne_zero post (fun l hl e => by simpa [e] using hpost l hl) hx hy)

/-- A function on strands that does not change along smooth families of strands takes the same
value on a letter and its inverse around blank layers as on blank layers. -/
theorem apply_cancelling {α : Type*} (F : (Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) → α)
    (hF : ∀ P : ℝ → Fin m → ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => P x.1 p x.2) → (∀ s ∈ Icc (0 : ℝ) 1, IsStrands (P s)) →
      (∀ s p, ∀ z ∉ Ioo (0 : ℝ) 1, P s p z = strand ([] : BraidWord m) p z) → F (P 0) = F (P 1))
    {pre post : List (Layer m)} (hc : |c| = 1) (hpre : ∀ l ∈ pre, |coeff l| = 1)
    (hpost : ∀ l ∈ post, |coeff l| = 1) (hperm : bottom post * bottom pre = 1) :
    F (strands (pre ++ cancelling i c k ++ post)) =
      F (strands (pre ++ List.replicate (k + 2) none ++ post)) := by
  set L : ℝ := pre.length + (k + 2) + post.length with hL
  set G := fun a => graph L (slabX i c k pre post a) (slabY i c k pre post a) with hG
  have h1 : strands (pre ++ cancelling i c k ++ post) = G (1, 1, 0) := by
    funext p z
    simp only [strands, hG, graph, (x_middle i c k pre post p _).1, (x_middle i c k pre post p _).2]
    simp [hL, length_cancelling, ← add_assoc]
  have h0 : strands (pre ++ List.replicate (k + 2) none ++ post) = G (0, 0, 0) := by
    funext p z
    simp only [strands, hG, graph, (x_blank i c k pre post p _).1, (x_blank i c k pre post p _).2]
    simp [hL, ← add_assoc]
  have step : ∀ γ : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ →
      (∀ s ∈ Icc (0 : ℝ) 1, (γ s).1 ∈ Icc (0 : ℝ) 1 ∧ (γ s).2.1 ∈ Icc (0 : ℝ) 1 ∧
        (γ s).2.2 ∈ Icc (0 : ℝ) 1 ∧ ((γ s).1 = 0 ∨ (γ s).2.1 = 1 ∧ ((γ s).1 = 1 ∨ (γ s).2.2 = 1))) →
      F (G (γ 0)) = F (G (γ 1)) := fun γ hγ hadm => by
    refine hF (fun s => G (γ s)) (fun p => ?_) (fun s hs => ?_) fun s p z hz => ?_
    · refine contDiff_euclidean.2 fun j => ?_
      have hd : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
          ContDiff ℝ ∞ fun x : ℝ × ℝ => f (L * (1 - x.2) - pre.length) :=
        fun f hf => hf.comp (by fun_prop)
      fin_cases j
      · simp only [hG, graph, slabX]
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        exact (((contDiff_x pre p).comp (by fun_prop)).add
          (((contDiff_fst.comp hγ).comp contDiff_fst).mul (contDiff_const.mul
            (hd _ contDiff_slab.1)))).add
          (((contDiff_x post _).comp (by fun_prop)).sub contDiff_const)
      · simp only [hG, graph, slabY]
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        have hbump := (contDiff_slab (k := k)).2
        exact (((contDiff_y pre p).comp (by fun_prop)).add (contDiff_const.mul
          (((((contDiff_fst.comp contDiff_snd).comp hγ).comp contDiff_fst).mul
            (hd _ hbump.1)).add ((((contDiff_snd.comp contDiff_snd).comp hγ).comp contDiff_fst).mul
            (hd _ hbump.2)) |>.div_const 2))).add ((contDiff_y post _).comp (by fun_prop))
      · simp only [hG, graph]
        simpa using contDiff_snd
    · obtain ⟨a, b, d, e⟩ := hadm s hs
      exact isStrands_slab hc hpre hpost hperm a b d e
    · exact graph_straight (by positivity) (fun p u hu => slab_straight hperm (γ s) p hu) p hz
  have s1 := step (fun s => (1, 1, s)) (by fun_prop) fun s hs =>
    ⟨by simp, by simp, hs, Or.inr ⟨rfl, Or.inl rfl⟩⟩
  have s2 := step (fun s => (1 - s, 1, 1)) (by fun_prop) fun s hs =>
    ⟨⟨by simp [hs.2], by simp [hs.1]⟩, by simp, by simp, Or.inr ⟨rfl, Or.inr rfl⟩⟩
  have s3 := step (fun s => (0, 1 - s, 1 - s)) (by fun_prop) fun s hs =>
    ⟨by simp, ⟨by simp [hs.2], by simp [hs.1]⟩, ⟨by simp [hs.2], by simp [hs.1]⟩, Or.inl rfl⟩
  simp only [sub_zero, sub_self] at s1 s2 s3
  rw [h1, h0, s1, s2, s3]

end Layer

end Canon.BraidWord
