import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.Arc
import Canon.Other.Proofs.Lemmas.Knot.Tangle.TracedArc
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.PictureArcs
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Strand
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Places

/-!
# The link of the picture of a four-dimensional state sum

Given arcs below the height `45/2` that rise upright to the bundles of a row, the strands of the
legs, the arches over the pairs and the meridians round the left bundles continue them to a link,
run in the directions of the strands.

## Main definitions

* `Canon.CraneYetter.IsPairedRow`: a row of the sides of the pairs and the order they are capped in;
* `Canon.CraneYetter.rowStrand`, `Canon.CraneYetter.rowArch`: the curves of a strand;
* `Canon.CraneYetter.RowArcs`: arcs below the legs that end on the strands of a row;
* `Canon.CraneYetter.RowArcs.IsRowLink`: a link of arcs, legs, arches and meridians.

## Main results

* `Canon.CraneYetter.RowArcs.exists_rowLink`: there is such a link;
* `Canon.CraneYetter.RowArcs.IsRowLink.exists_comp`: its components are the meridians and the
  classes of strands that arcs and arches join.
-/

open Set Real Filter
open scoped Topology ContDiff

noncomputable section

namespace Canon.CraneYetter

open ChainMail

attribute [local instance high] instBEqOfDecidableEq

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `L` is a row with both sides of every pair, and `L'` has each positive side at an even place
and the negative side of the same pair next. -/
structure IsPairedRow {σ : Type*} [DecidableEq σ] (L L' : List (σ × Bool)) : Prop where
  perm : L.Perm L'
  nodup : L'.Nodup
  mem : ∀ x, x ∈ L
  even : ∀ c, L'.idxOf (c, true) % 2 = 0
  next : ∀ c, L'.idxOf (c, false) = L'.idxOf (c, true) + 1

variable {β : Type*} [DecidableEq β] (L L' : List β)

/-- The part of the `m`-th strand at an entry along its leg, by the height. -/
def rowStrand (x : β) (m : Fin 4) (h : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  rowLeg L L' x h (strandPlace m).1 (strandPlace m).2

/-- The radius of the arch over the `m`-th strand at an entry. -/
def rowRadius (x : β) (m : Fin 4) : ℝ := archRadius (L'.idxOf x) (strandPlace m).1

/-- The heights at which a strand is a leg, from its block to the arch. -/
def rowInterval (x : β) (m : Fin 4) : Set ℝ := Ioo (45 / 2) (archHeight L' - rowRadius L' x m)

/-- The part of the `m`-th strand at an entry on the arch of its pair. -/
def rowArch (x : β) (m : Fin 4) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  archStrand strandPlace L' x m t

variable {L L'}

theorem abs_strandPlace_le_eighth (m : Fin 4) :
    |(strandPlace m).1| ≤ 1 / 8 ∧ |(strandPlace m).2| ≤ 1 / 8 :=
  ⟨(abs_strandPlace_le m).1.trans (by norm_num), (abs_strandPlace_le m).2.trans (by norm_num)⟩

theorem rowRadius_mem (x : β) (m : Fin 4) : rowRadius L' x m ∈ Icc (63 / 8 : ℝ) (65 / 8) :=
  archRadius_mem _ (abs_strandPlace_le_eighth m).1

theorem contDiff_rowStrand (x : β) (m : Fin 4) : ContDiff ℝ ∞ (rowStrand L L' x m) :=
  contDiff_rowLeg x _ _

theorem deriv_rowStrand_ne_zero (x : β) (m : Fin 4) (h : ℝ) :
    deriv (rowStrand L L' x m) h ≠ 0 :=
  deriv_rowLeg_ne_zero x h _ _

theorem rowStrand_apply_one (x : β) (m : Fin 4) (h : ℝ) : rowStrand L L' x m h 1 = h :=
  rowLeg_apply_one x h _ _

/-- Strands of legs meet only in one strand at one height. -/
theorem rowStrand_inj (hp : L.Perm L') (hn : L'.Nodup) {x y : β} (hx : x ∈ L) (hy : y ∈ L)
    {m m' : Fin 4} {h h' : ℝ} (e : rowStrand L L' x m h = rowStrand L L' y m' h') :
    x = y ∧ m = m' ∧ h = h' := by
  obtain ⟨rfl, rfl, eu, -⟩ := rowLeg_inj hp hn hx hy (abs_strandPlace_le_eighth m).1
    (abs_strandPlace_le_eighth m').1 (abs_strandPlace_le_eighth m).2
    (abs_strandPlace_le_eighth m').2 e
  exact ⟨rfl, strictMono_strandPlace_fst.injective eu, rfl⟩

theorem contDiff_rowArch (x : β) (m : Fin 4) : ContDiff ℝ ∞ (rowArch L' x m) :=
  contDiff_archPoint _ _ _ _

theorem deriv_rowArch_ne_zero (x : β) (m : Fin 4) (t : ℝ) : deriv (rowArch L' x m) t ≠ 0 :=
  deriv_archPoint_ne_zero _ _
    (by linarith [(archRadius_mem (L'.idxOf x) (abs_strandPlace_le_eighth m).1).1]) _ t

theorem rowArch_apply_one (x : β) (m : Fin 4) (t : ℝ) :
    rowArch L' x m t 1 = archHeight L' + rowRadius L' x m * archRise t := by
  simp [rowArch, archStrand, rowRadius, archPoint]

/-- The middle of an arch is high up. -/
theorem lt_rowArch_apply_one (x : β) (m : Fin 4) {t : ℝ} (ht : |t| ≤ 1) :
    stepStart L'.length + 7 < rowArch L' x m t 1 := by
  obtain ⟨r0, r1⟩ := rowRadius_mem (L' := L') x m
  have := neg_one_le_archRise ht
  rw [rowArch_apply_one, archHeight]
  nlinarith

/-- A leg strand meets no meridian. -/
theorem rowStrand_ne_pairMeridian (hp : L.Perm L') (hn : L'.Nodup) {x y : β} (hx : x ∈ L)
    (hy : y ∈ L) (m : Fin 4) (h θ : ℝ) :
    rowStrand L L' x m h ≠ pairMeridian L' (L'.idxOf y) θ := by
  intro e
  have h25 := twentyFive_le_stepStart L'.length
  have hJ : 25 ≤ joinHeight L' + 3 / 40 * sin θ / 4 := by
    simp only [joinHeight]
    linarith [neg_one_le_sin θ]
  rw [pairMeridian_eq_legPoint hp y θ, ← rowLeg_eq_legPoint y hJ] at e
  have hc : |3 / 40 * cos θ| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 40)]
    nlinarith [abs_cos_le_one θ]
  have hs : |3 / 40 * sin θ| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 40)]
    nlinarith [abs_sin_le_one θ]
  obtain ⟨-, -, eu, ev⟩ := rowLeg_inj hp hn hx hy (abs_strandPlace_le_eighth m).1 hc
    (abs_strandPlace_le_eighth m).2 hs e
  have := (strandPlace_circle m).2
  rw [eu, ev] at this
  nlinarith [sin_sq_add_cos_sq θ]

section Paired

variable {σ : Type*} [DecidableEq σ] {L L' : List (σ × Bool)} (h : IsPairedRow L L')
include h

theorem IsPairedRow.mem_cap (x : σ × Bool) : x ∈ L' :=
  h.perm.mem_iff.1 (h.mem x)

theorem IsPairedRow.odd (c : σ) : L'.idxOf (c, false) % 2 ≠ 0 := by
  have := h.even c
  have := h.next c
  omega

theorem IsPairedRow.rowRadius_rev (c : σ) (m : Fin 4) :
    rowRadius L' (c, false) m.rev = rowRadius L' (c, true) m := by
  simp [rowRadius, archRadius, h.even c, h.odd c, (strandPlace_rev m).1, sub_eq_add_neg]

/-- Up on its straight part a strand is a branch of the arch of its pair. -/
theorem IsPairedRow.rowStrand_eq_rowArch (c : σ) (m : Fin 4) {u : ℝ}
    (h₀ : stepStart L'.length ≤ u) (h₁ : u ≤ archHeight L' - rowRadius L' (c, true) m) :
    rowStrand L L' (c, true) m u =
        rowArch L' (c, true) m (-((archHeight L' - u) / rowRadius L' (c, true) m)) ∧
      rowStrand L L' (c, false) m.rev u =
        rowArch L' (c, true) m ((archHeight L' - u) / rowRadius L' (c, true) m) := by
  obtain ⟨r0, r1⟩ := rowRadius_mem (L' := L') ((c, true) : σ × Bool) m
  have hu := (abs_strandPlace_le_eighth m).1
  have hu' := (abs_strandPlace_le_eighth m.rev).1
  have h25 := (twentyFive_le_stepStart L'.length).trans h₀
  simp only [rowStrand, rowLeg_eq_legPoint _ h25]
  refine ⟨legPoint_eq_archPoint_left h.perm (h.even c) hu h₀ h₁, ?_⟩
  have er : archRadius (L'.idxOf (c, false)) (strandPlace m.rev).1 = rowRadius L' (c, true) m :=
    h.rowRadius_rev c m
  have ec : archCentre (L'.idxOf (c, false)) = archCentre (L'.idxOf (c, true)) := by
    have := h.even c
    simp only [archCentre, h.next c,
      show (L'.idxOf (c, true) + 1) / 2 = L'.idxOf (c, true) / 2 by omega]
  have e : archHeight L' - rowRadius L' (c, true) m *
      ((archHeight L' - u) / rowRadius L' (c, true) m) = u := by
    rw [mul_div_cancel₀ _ (by linarith), sub_sub_cancel]
  have key := legPoint_eq_archPoint_right (L := L) h.perm (x := (c, false)) (h.odd c)
    (u := (strandPlace m.rev).1) (v := (strandPlace m.rev).2)
    (t := (archHeight L' - u) / rowRadius L' (c, true) m)
    (by rw [one_le_div (by linarith)]; linarith) (by rw [er, e]; exact h₀)
  rw [er, e, ec] at key
  rw [key, (strandPlace_rev m).2]
  rfl

/-- Arches meet only in one arch at one parameter. -/
theorem IsPairedRow.rowArch_inj {c c' : σ} {m m' : Fin 4} {s t : ℝ}
    (e : rowArch L' (c, true) m s = rowArch L' (c', true) m' t) : c = c' ∧ m = m' ∧ s = t := by
  obtain ⟨hpq, hu, hst⟩ := archPoint_pair_inj (h.even c) (h.even c')
    (abs_strandPlace_le_eighth m).1 (abs_strandPlace_le_eighth m').1 e
  exact ⟨congrArg Prod.fst ((List.idxOf_inj (h.mem_cap _)).1 hpq),
    strictMono_strandPlace_fst.injective hu, hst⟩

/-- A leg strand meets no middle of an arch. -/
theorem IsPairedRow.rowStrand_ne_rowArch {x : σ × Bool} {m : Fin 4} {u : ℝ}
    (hu : u ∈ rowInterval L' x m) (c : σ) (m' : Fin 4) {t : ℝ} (ht : |t| ≤ 1) :
    rowStrand L L' x m u ≠ rowArch L' (c, true) m' t := by
  intro e
  have e1 := congrArg (fun p : E3 => p 1) e
  simp only [rowStrand_apply_one] at e1
  have hlow := lt_rowArch_apply_one (L' := L') ((c, true) : σ × Bool) m' ht
  obtain ⟨d, b⟩ := x
  obtain ⟨k, rfl⟩ : ∃ k, (if b then k else Fin.rev k) = m :=
    ⟨if b then m else m.rev, by cases b <;> simp⟩
  have htop : u < archHeight L' - rowRadius L' (d, true) k := by
    have := hu.2
    cases b
    · simpa [h.rowRadius_rev] using this
    · simpa using this
  have one_lt : 1 < (archHeight L' - u) / rowRadius L' (d, true) k := by
    rw [one_lt_div (by linarith [(rowRadius_mem (L' := L') ((d, true) : σ × Bool) k).1])]
    linarith
  obtain ⟨e₁, e₂⟩ := h.rowStrand_eq_rowArch d k (u := u) (by linarith) htop.le
  cases b
  · simp only [Bool.false_eq_true, if_false] at e
    obtain ⟨-, -, rfl⟩ := h.rowArch_inj (e₂.symm.trans e)
    linarith [le_abs_self ((archHeight L' - u) / rowRadius L' (d, true) k)]
  · simp only [if_true] at e
    obtain ⟨-, -, rfl⟩ := h.rowArch_inj (e₁.symm.trans e)
    linarith [abs_neg ((archHeight L' - u) / rowRadius L' (d, true) k),
      le_abs_self ((archHeight L' - u) / rowRadius L' (d, true) k)]

end Paired

variable {σ : Type*} [DecidableEq σ]

/-- The direction of the `m`-th strand at a side: that of the pattern on a positive side, and on a
negative one against that of the mirrored strand. -/
def sideForward (dir : Fin 4 → Bool) (x : σ × Bool) (m : Fin 4) : Bool :=
  if x.2 then dir m else !dir m.rev

/-- Arcs below the legs, each continued upright at both ends along a strand of a leg of the row:
between the parameters `0` and `1` they keep below the height `45/2` and apart from one another. -/
structure RowArcs (L L' : List (σ × Bool)) (dir : Fin 4 → Bool) (ι : Type*) where
  /-- The arc; before `0` and after `1` it runs along its strands. -/
  arc : ι → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The strand at the beginning of an arc. -/
  left : ι → (σ × Bool) × Fin 4
  /-- The strand at the end of an arc. -/
  right : ι → (σ × Bool) × Fin 4
  /-- Whether an arc is run from its beginning to its end. -/
  forward : ι → Bool
  contDiff : ∀ a, ContDiff ℝ ∞ (arc a)
  deriv_ne_zero : ∀ a t, deriv (arc a) t ≠ 0
  eq_left : ∀ a, ∀ t ∈ Ioo (-1 : ℝ) 0,
    arc a t = rowStrand L L' (left a).1 (left a).2 (45 / 2 - t)
  eq_right : ∀ a, ∀ t ∈ Ioo (1 : ℝ) 2,
    arc a t = rowStrand L L' (right a).1 (right a).2 (43 / 2 + t)
  forward_left : ∀ a, sideForward dir (left a).1 (left a).2 = !forward a
  forward_right : ∀ a, sideForward dir (right a).1 (right a).2 = forward a
  apply_one_le : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, arc a t 1 ≤ 45 / 2
  middle_inj : ∀ a b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    arc a s = arc b t → a = b ∧ s = t
  exists_end : ∀ z, ∃ a, left a = z ∨ right a = z

variable {L L' : List (σ × Bool)} {dir : Fin 4 → Bool} {ι : Type*}

namespace RowArcs

variable (B : RowArcs L L' dir ι)

/-- A link of the arcs, the legs, the arches and the meridians, run in their directions. -/
structure IsRowLink (K : Link) : Prop where
  image_eq : K.image =
    (⋃ z : (σ × Bool) × Fin 4, rowStrand L L' z.1 z.2 '' rowInterval L' z.1 z.2) ∪
      (⋃ z : σ × Fin 4, rowArch L' (z.1, true) z.2 '' Ioo (-(3 / 2)) (3 / 2)) ∪
      (⋃ c : σ, range (pairMeridian L' (L'.idxOf (c, true)))) ∪
      ⋃ a, B.arc a '' Ioo (-1) 2
  runsAlong_leg : ∀ x m,
    K.RunsAlong (rowStrand L L' x m) (rowInterval L' x m) (sideForward dir x m)
  runsAlong_arch : ∀ c m,
    K.RunsAlong (rowArch L' (c, true) m) (Ioo (-(3 / 2)) (3 / 2)) (dir m)
  runsAlong_meridian : ∀ c, K.RunsAlong (pairMeridian L' (L'.idxOf (c, true))) univ false
  runsAlong_arc : ∀ a, K.RunsAlong (B.arc a) (Ioo (-1) 2) (B.forward a)

/-- Two strands are joined by an arc or by an arch. -/
def Adjacent (z z' : (σ × Bool) × Fin 4) : Prop :=
  (∃ a, B.left a = z ∧ B.right a = z') ∨ ∃ c m, ((c, true), m) = z ∧ ((c, false), Fin.rev m) = z'

/-- Strands in one chain of arcs and arches. -/
def Linked : (σ × Bool) × Fin 4 → (σ × Bool) × Fin 4 → Prop :=
  Relation.EqvGen B.Adjacent

/-- The index of a piece: a leg, an arch, a meridian or an arc. -/
private abbrev Piece (σ ι : Type*) := ((σ × Bool) × Fin 4) ⊕ (σ × Fin 4) ⊕ σ ⊕ ι

private def curve : Piece σ ι → ℝ → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim (fun z => rowStrand L L' z.1 z.2)
    (Sum.elim (fun z => rowArch L' (z.1, true) z.2)
      (Sum.elim (fun c => pairMeridian L' (L'.idxOf (c, true))) B.arc))

private def domain : Piece σ ι → Set ℝ :=
  Sum.elim (fun z => rowInterval L' z.1 z.2)
    (Sum.elim (fun _ => Ioo (-(3 / 2)) (3 / 2)) (Sum.elim (fun _ => univ) fun _ => Ioo (-1) 2))

private def direction : Piece σ ι → Bool :=
  Sum.elim (fun z => sideForward dir z.1 z.2)
    (Sum.elim (fun z => dir z.2) (Sum.elim (fun _ => false) B.forward))

private def core : Piece σ ι → Set ℝ :=
  Sum.elim (fun z => Icc 23 (archHeight L' - rowRadius L' z.1 z.2 - 1))
    (Sum.elim (fun _ => Icc (-(5 / 4)) (5 / 4))
      (Sum.elim (fun _ => Icc 0 (2 * π)) fun _ => Icc (-(3 / 4)) (7 / 4)))

/-- The strand or the meridian to which a piece belongs. -/
private def owner : Piece σ ι → ((σ × Bool) × Fin 4) ⊕ σ :=
  Sum.elim .inl (Sum.elim (fun z => .inl ((z.1, true), z.2))
    (Sum.elim .inr fun a => .inl (B.left a)))

/-- The piece continues a leg in its direction. -/
private def OnLeg (a : Piece σ ι) (v : ℝ) : Prop :=
  ∃ (x : σ × Bool) (m : Fin 4) (u c : ℝ), u ∈ rowInterval L' x m ∧
    (∃ z, B.owner a = .inl z ∧ B.Linked z (x, m)) ∧
    0 < dirSign (sideForward dir x m) * c * dirSign (B.direction a) ∧
    ∀ᶠ w in 𝓝 v, B.curve a w = rowStrand L L' x m (u + c * (w - v))

/-- The places that no leg reaches. -/
private def IsMiddle : Piece σ ι → ℝ → Prop :=
  Sum.elim (fun _ _ => False)
    (Sum.elim (fun _ v => |v| ≤ 1)
      (Sum.elim (fun _ _ => True) fun _ v => v ∈ Icc (0 : ℝ) 1))

variable (h : IsPairedRow L L')
include h

private theorem onLeg_arch (c : σ) (m : Fin 4) {v : ℝ} (h1 : 1 < |v|) (h2 : |v| < 3 / 2) :
    B.OnLeg (.inr (.inl (c, m))) v := by
  set r := rowRadius L' (c, true) m with hr
  obtain ⟨r0, r1⟩ := rowRadius_mem (L' := L') ((c, true) : σ × Bool) m
  rw [← hr] at r0 r1
  have hev : ∀ᶠ w in 𝓝 v, |w| < 3 / 2 ∧ 1 < |w| :=
    (continuous_abs.continuousAt.eventually (eventually_lt_nhds h2)).and
      (continuous_abs.continuousAt.eventually (eventually_gt_nhds h1))
  have eH : archHeight L' = stepStart L'.length + 16 := rfl
  have h25 := twentyFive_le_stepStart L'.length
  have branch : ∀ w : ℝ, |w| < 3 / 2 → 1 < |w| →
      rowStrand L L' (c, true) m (archHeight L' - r * |w|) =
          rowArch L' (c, true) m (-|w|) ∧
        rowStrand L L' (c, false) m.rev (archHeight L' - r * |w|) =
          rowArch L' (c, true) m |w| := fun w hw hw' => by
    have := h.rowStrand_eq_rowArch c m (u := archHeight L' - r * |w|) (by nlinarith)
      (by rw [← hr]; nlinarith)
    rwa [← hr, sub_sub_cancel, mul_div_cancel_left₀ _ (by linarith)] at this
  have hmem : archHeight L' - r * |v| ∈ rowInterval L' (c, true) m :=
    ⟨by nlinarith, by rw [← hr]; nlinarith⟩
  rcases le_or_gt v 0 with hv | hv
  · refine ⟨(c, true), m, _, r, hmem, ⟨_, rfl, .refl _⟩, ?_, ?_⟩
    · show 0 < dirSign (dir m) * r * dirSign (dir m)
      rw [mul_comm (dirSign _) r, mul_assoc, dirSign_mul_self]
      linarith
    · filter_upwards [hev, eventually_lt_nhds (show v < 0 by
        rcases hv.eq_or_lt with rfl | hv
        · simp at h1; linarith
        · exact hv)] with w hw hw0
      show rowArch L' (c, true) m w = _
      have := (branch w hw.1 hw.2).1
      rw [abs_of_neg hw0, neg_neg] at this
      rw [← this, abs_of_nonpos hv]
      congr 1
      ring
  · refine ⟨(c, false), m.rev, archHeight L' - r * |v|, -r,
      ⟨hmem.1, by rw [h.rowRadius_rev]; exact hmem.2⟩,
      ⟨_, rfl, .rel _ _ (.inr ⟨c, m, rfl, rfl⟩)⟩, ?_, ?_⟩
    · show 0 < dirSign (sideForward dir (c, false) m.rev) * -r * dirSign (dir m)
      simp only [sideForward, Bool.false_eq_true, if_false, Fin.rev_rev, dirSign_not]
      nlinarith [dirSign_mul_self (dir m)]
    · filter_upwards [hev, eventually_gt_nhds hv] with w hw hw0
      show rowArch L' (c, true) m w = _
      have := (branch w hw.1 hw.2).2
      rw [abs_of_pos hw0] at this
      rw [← this, abs_of_pos hv]
      congr 1
      ring

omit h in
private theorem mem_rowInterval (x : σ × Bool) (m : Fin 4) {u : ℝ} (h₀ : 45 / 2 < u) (h₁ : u < 24) :
    u ∈ rowInterval L' x m := by
  refine ⟨h₀, h₁.trans ?_⟩
  have := (rowRadius_mem (L' := L') x m).2
  have := twentyFive_le_stepStart L'.length
  simp only [archHeight]
  linarith

omit h in
private theorem onLeg_arc (a : ι) {v : ℝ}
    (hv : v ∈ Ioo (-1 : ℝ) 0 ∨ v ∈ Ioo (1 : ℝ) 2) :
    B.OnLeg (.inr (.inr (.inr a))) v := by
  rcases hv with hv | hv
  · refine ⟨(B.left a).1, (B.left a).2, 45 / 2 - v, -1,
      mem_rowInterval _ _ (by linarith [hv.2]) (by linarith [hv.1]),
      ⟨_, rfl, .refl _⟩, ?_, ?_⟩
    · show 0 < dirSign _ * -1 * dirSign (B.forward a)
      rw [B.forward_left, dirSign_not]
      nlinarith [dirSign_mul_self (B.forward a)]
    · filter_upwards [Ioo_mem_nhds hv.1 hv.2] with w hw
      show B.arc a w = _
      rw [B.eq_left a w hw]
      congr 1
      ring
  · refine ⟨(B.right a).1, (B.right a).2, 43 / 2 + v, 1,
      mem_rowInterval _ _ (by linarith [hv.1]) (by linarith [hv.2]),
      ⟨_, rfl, .rel _ _ (.inl ⟨a, rfl, rfl⟩)⟩, ?_, ?_⟩
    · show 0 < dirSign _ * 1 * dirSign (B.forward a)
      rw [B.forward_right]
      nlinarith [dirSign_mul_self (B.forward a)]
    · filter_upwards [Ioo_mem_nhds hv.1 hv.2] with w hw
      show B.arc a w = _
      rw [B.eq_right a w hw]
      congr 1
      ring

private theorem onLeg_or_isMiddle {a : Piece σ ι} {v : ℝ} (hv : v ∈ domain (L' := L') a) :
    B.OnLeg a v ∨ IsMiddle a v := by
  obtain ⟨x, m⟩ | ⟨c, m⟩ | c | a := a
  · refine .inl ⟨x, m, v, 1, hv, ⟨_, rfl, .refl _⟩, ?_, .of_forall fun w => ?_⟩
    · show 0 < dirSign (sideForward dir x m) * 1 * dirSign (sideForward dir x m)
      rw [mul_one, dirSign_mul_self]
      exact one_pos
    · rw [one_mul, add_sub_cancel]
      rfl
  · rcases le_or_gt |v| 1 with h' | h'
    · exact .inr h'
    · exact .inl (onLeg_arch B h c m h' (abs_lt.2 hv))
  · exact .inr trivial
  · rcases lt_or_ge v 0 with h' | h'
    · exact .inl (B.onLeg_arc a (.inl ⟨hv.1, h'⟩))
    rcases le_or_gt v 1 with h'' | h''
    · exact .inr ⟨h', h''⟩
    · exact .inl (B.onLeg_arc a (.inr ⟨h'', hv.2⟩))

private theorem leg_ne_middle {x : σ × Bool} {m : Fin 4} {u : ℝ}
    (hu : u ∈ rowInterval L' x m) {a : Piece σ ι} {v : ℝ}
    (ha : IsMiddle a v) : rowStrand L L' x m u ≠ B.curve a v := by
  obtain ⟨y, k⟩ | ⟨c, k⟩ | c | a := a
  · exact ha.elim
  · exact h.rowStrand_ne_rowArch hu c k ha
  · exact rowStrand_ne_pairMeridian h.perm h.nodup (h.mem x) (h.mem _) m u v
  · intro e
    have e1 := congrArg (fun p : E3 => p 1) e
    simp only [rowStrand_apply_one] at e1
    have : B.arc a v 1 ≤ 45 / 2 := B.apply_one_le a v ha
    exact absurd (e1.trans_le this) (not_le.2 hu.1)

omit h in
private theorem overlap_self {a : Piece σ ι} (v : ℝ) :
    Link.Overlap (runCurve (B.curve a) (B.direction a)) (runCurve (B.curve a) (B.direction a))
      (dirSign (B.direction a) * v) (dirSign (B.direction a) * v) :=
  Link.Overlap.refl _ _

omit h in
/-- Middles of two kinds are at different heights. -/
private theorem ne_of_height {a b : Piece σ ι} {v w : ℝ} (ha : IsMiddle a v) (hb : IsMiddle b w)
    (e : B.curve a v = B.curve b w) : Sum.LiftRel (fun _ _ => False)
      (Sum.LiftRel (fun _ _ => True) (Sum.LiftRel (fun _ _ => True) fun _ _ => True)) a b := by
  have h25 := twentyFive_le_stepStart L'.length
  have high : ∀ p θ, stepStart L'.length + 3 / 4 ≤ pairMeridian L' p θ 1 ∧
      pairMeridian L' p θ 1 ≤ stepStart L'.length + 5 / 4 := fun p θ => by
    simp [pairMeridian, joinHeight]
    constructor <;> linarith [neg_one_le_sin θ, sin_le_one θ]
  have arch : ∀ c k t, IsMiddle (.inr (.inl (c, k)) : Piece σ ι) t →
      stepStart L'.length + 7 < rowArch L' (c, true) k t 1 := fun c k t ht =>
    lt_rowArch_apply_one (L' := L') ((c, true) : σ × Bool) k ht
  have arc : ∀ t u, IsMiddle (.inr (.inr (.inr t)) : Piece σ ι) u → B.arc t u 1 ≤ 45 / 2 :=
    fun t u hu => B.apply_one_le t u hu
  have e1 := congrArg (fun p : E3 => p 1) e
  simp only [curve] at e1
  obtain ⟨y, k⟩ | ⟨c, k⟩ | c | t := a
  · exact ha.elim
  all_goals obtain ⟨y', k'⟩ | ⟨c', k'⟩ | c' | t' := b
  all_goals first | exact hb.elim | simp only [Sum.elim_inl, Sum.elim_inr] at e1
  · exact .inr (.inl trivial)
  · linarith [arch c k v ha, (high (L'.idxOf (c', true)) w).2]
  · linarith [arch c k v ha, arc t' w hb]
  · linarith [arch c' k' w hb, (high (L'.idxOf (c, true)) v).2]
  · exact .inr (.inr (.inl trivial))
  · linarith [(high (L'.idxOf (c, true)) v).1, arc t' w hb]
  · linarith [arch c' k' w hb, arc t v ha]
  · linarith [(high (L'.idxOf (c', true)) w).1, arc t v ha]
  · exact .inr (.inr (.inr trivial))

private theorem overlap_middle {a b : Piece σ ι} {v w : ℝ} (ha : IsMiddle a v) (hb : IsMiddle b w)
    (e : B.curve a v = B.curve b w) :
    Link.Overlap (runCurve (B.curve a) (B.direction a)) (runCurve (B.curve b) (B.direction b))
      (dirSign (B.direction a) * v) (dirSign (B.direction b) * w) := by
  have hkind := ne_of_height B ha hb e
  obtain ⟨y, k⟩ | ⟨c, k⟩ | c | t := a
  · exact ha.elim
  all_goals obtain ⟨y', k'⟩ | ⟨c', k'⟩ | c' | t' := b
  all_goals first
    | exact hb.elim
    | (simp only [Sum.liftRel_inl_inl, Sum.liftRel_inr_inr, Sum.not_liftRel_inl_inr,
        Sum.not_liftRel_inr_inl] at hkind; done)
    | skip
  · obtain ⟨rfl, rfl, rfl⟩ := h.rowArch_inj e
    exact B.overlap_self _
  · obtain ⟨ec, k, hk⟩ := pairMeridian_inj e
    obtain rfl : c = c' := congrArg Prod.fst ((List.idxOf_inj (h.mem_cap _)).1 ec)
    refine overlap_runCurve (c := 1) (by rw [mul_one, dirSign_mul_self]; exact one_pos)
      (.of_forall fun u => ?_)
    show pairMeridian _ _ u = pairMeridian _ _ _
    rw [one_mul, hk, show u = v + (u - (v + k * (2 * π))) + k * (2 * π) by ring,
      (pairMeridian_periodic _).int_mul k]
    congr 1
    ring
  · obtain ⟨rfl, rfl⟩ := B.middle_inj t t' v ha w hb e
    exact B.overlap_self _

private theorem overlap {a b : Piece σ ι} {v w : ℝ} (hv : v ∈ domain (L' := L') a)
    (hw : w ∈ domain (L' := L') b) (e : B.curve a v = B.curve b w) :
    Link.Overlap (runCurve (B.curve a) (B.direction a)) (runCurve (B.curve b) (B.direction b))
      (dirSign (B.direction a) * v) (dirSign (B.direction b) * w) := by
  have leg : ∀ {a : Piece σ ι} {v : ℝ} {x m u c}, 0 < dirSign (sideForward dir x m) * c *
        dirSign (B.direction a) →
      (∀ᶠ w in 𝓝 v, B.curve a w = rowStrand L L' x m (u + c * (w - v))) →
      Link.Overlap (runCurve (rowStrand L L' x m) (sideForward dir x m))
        (runCurve (B.curve a) (B.direction a)) (dirSign (sideForward dir x m) * u)
        (dirSign (B.direction a) * v) := fun hc hev => overlap_runCurve hc hev
  rcases onLeg_or_isMiddle B h hv with ⟨x, m, u, c, hu, -, hc, hev⟩ | ha <;>
    rcases onLeg_or_isMiddle B h hw with ⟨x', m', u', c', hu', -, hc', hev'⟩ | hb
  · have e₁ := hev.self_of_nhds
    have e₂ := hev'.self_of_nhds
    simp only [sub_self, mul_zero, add_zero] at e₁ e₂
    obtain ⟨rfl, rfl, rfl⟩ := rowStrand_inj h.perm h.nodup (h.mem x) (h.mem x')
      (e₁.symm.trans (e.trans e₂))
    exact (leg hc hev).symm.trans (leg hc' hev')
  · have e₁ := hev.self_of_nhds
    simp only [sub_self, mul_zero, add_zero] at e₁
    exact absurd (e₁.symm.trans e) (leg_ne_middle B h hu hb)
  · have e₂ := hev'.self_of_nhds
    simp only [sub_self, mul_zero, add_zero] at e₂
    exact absurd (e₂.symm.trans e.symm) (leg_ne_middle B h hu' ha)
  · exact overlap_middle B h ha hb e

/-- Pieces that meet belong to linked strands, or to one meridian. -/
private theorem owner_of_meet {a b : Piece σ ι} {v w : ℝ} (hv : v ∈ domain (L' := L') a)
    (hw : w ∈ domain (L' := L') b) (e : B.curve a v = B.curve b w) :
    Sum.LiftRel B.Linked Eq (B.owner a) (B.owner b) := by
  have same : ∀ a, Sum.LiftRel B.Linked Eq (B.owner a) (B.owner a) := fun a => by
    cases B.owner a
    exacts [.inl (.refl _), .inr rfl]
  rcases onLeg_or_isMiddle B h hv with ⟨x, m, u, c, hu, ⟨z, hz, hl⟩, -, hev⟩ | ha <;>
    rcases onLeg_or_isMiddle B h hw with ⟨x', m', u', c', hu', ⟨z', hz', hl'⟩, -, hev'⟩ | hb
  · have e₁ := hev.self_of_nhds
    have e₂ := hev'.self_of_nhds
    simp only [sub_self, mul_zero, add_zero] at e₁ e₂
    obtain ⟨rfl, rfl, -⟩ := rowStrand_inj h.perm h.nodup (h.mem x) (h.mem x')
      (e₁.symm.trans (e.trans e₂))
    rw [hz, hz']
    exact .inl (hl.trans _ _ _ (hl'.symm _ _))
  · have e₁ := hev.self_of_nhds
    simp only [sub_self, mul_zero, add_zero] at e₁
    exact absurd (e₁.symm.trans e) (leg_ne_middle B h hu hb)
  · have e₂ := hev'.self_of_nhds
    simp only [sub_self, mul_zero, add_zero] at e₂
    exact absurd (e₂.symm.trans e.symm) (leg_ne_middle B h hu' ha)
  · obtain ⟨y, k⟩ | ⟨c, k⟩ | c | t := a
    · exact ha.elim
    all_goals obtain ⟨y', k'⟩ | ⟨c', k'⟩ | c' | t' := b
    all_goals first | exact hb.elim | skip
    · obtain ⟨rfl, rfl, rfl⟩ := h.rowArch_inj e
      exact same _
    all_goals first
      | (obtain ⟨ec, -⟩ := pairMeridian_inj e
         obtain rfl : c = c' := congrArg Prod.fst ((List.idxOf_inj (h.mem_cap _)).1 ec)
         exact same _)
      | (obtain ⟨rfl, -⟩ := B.middle_inj t t' v ha w hb e
         exact same _)
      | exact absurd (ne_of_height B ha hb e) (by simp)

omit h in
private theorem core_subset (a : Piece σ ι) : core (L' := L') a ⊆ domain (L' := L') a := by
  obtain ⟨x, m⟩ | ⟨c, m⟩ | c | a := a
  · exact Icc_subset_Ioo (by norm_num) (by linarith)
  · exact Icc_subset_Ioo (by norm_num) (by norm_num)
  · exact subset_univ _
  · exact Icc_subset_Ioo (by norm_num) (by norm_num)

private theorem subset_cores (a : Piece σ ι) :
    B.curve a '' domain (L' := L') a ⊆ ⋃ b, B.curve b '' core (L' := L') b := by
  have h25 := twentyFive_le_stepStart L'.length
  have eH : archHeight L' = stepStart L'.length + 16 := rfl
  have legCore : ∀ x m u, 23 ≤ u → u ≤ archHeight L' - rowRadius L' x m - 1 →
      rowStrand L L' x m u ∈ ⋃ b, B.curve b '' core (L' := L') b := fun x m u a b =>
    mem_iUnion.2 ⟨.inl (x, m), u, ⟨a, b⟩, rfl⟩
  have archCore : ∀ c m t, |t| ≤ 5 / 4 →
      rowArch L' (c, true) m t ∈ ⋃ b, B.curve b '' core (L' := L') b := fun c m t ht =>
    mem_iUnion.2 ⟨.inr (.inl (c, m)), t, abs_le.1 ht, rfl⟩
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨⟨c, b⟩, m⟩ | ⟨c, m⟩ | c | a := a
  · obtain ⟨hv0, hv1⟩ := hv
    obtain ⟨r0, r1⟩ := rowRadius_mem (L' := L') ((c, b) : σ × Bool) m
    show rowStrand L L' (c, b) m v ∈ _
    rcases lt_or_ge v 23 with hlo | hlo
    · obtain ⟨a, ha | ha⟩ := B.exists_end ((c, b), m)
      · refine mem_iUnion.2 ⟨.inr (.inr (.inr a)), 45 / 2 - v, ⟨?_, ?_⟩, ?_⟩
        · linarith
        · linarith
        show B.arc a _ = _
        rw [B.eq_left a _ ⟨by linarith, by linarith⟩, ha]
        congr 1
        ring
      · refine mem_iUnion.2 ⟨.inr (.inr (.inr a)), v - 43 / 2, ⟨?_, ?_⟩, ?_⟩
        · linarith
        · linarith
        show B.arc a _ = _
        rw [B.eq_right a _ ⟨by linarith, by linarith⟩, ha]
        congr 1
        ring
    rcases le_or_gt v (archHeight L' - rowRadius L' (c, b) m - 1) with hhi | hhi
    · exact legCore _ _ _ hlo hhi
    have ht : ∀ r, r = rowRadius L' (c, b) m → |(archHeight L' - v) / r| ≤ 5 / 4 := fun r er => by
      subst er
      rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
      linarith
    cases b
    · have hr : rowRadius L' (c, false) m = rowRadius L' (c, true) m.rev := by
        simpa using h.rowRadius_rev c m.rev
      have := (h.rowStrand_eq_rowArch c m.rev (u := v) (by linarith) (by linarith)).2
      rw [Fin.rev_rev] at this
      rw [this]
      exact archCore _ _ _ (ht _ hr.symm)
    · rw [(h.rowStrand_eq_rowArch c m (u := v) (by linarith) (by linarith)).1]
      exact archCore _ _ _ (by rw [abs_neg]; exact ht _ rfl)
  · show rowArch L' (c, true) m v ∈ _
    rcases le_or_gt |v| (5 / 4) with hv' | hv'
    · exact archCore _ _ _ hv'
    have hv2 : |v| < 3 / 2 := abs_lt.2 hv
    obtain ⟨r0, r1⟩ := rowRadius_mem (L' := L') ((c, true) : σ × Bool) m
    set r := rowRadius L' (c, true) m with hr
    have := h.rowStrand_eq_rowArch c m (u := archHeight L' - r * |v|) (by nlinarith)
      (by rw [← hr]; nlinarith)
    rw [← hr, sub_sub_cancel, mul_div_cancel_left₀ _ (by linarith)] at this
    rcases le_or_gt v 0 with hneg | hpos
    · rw [abs_of_nonpos hneg, neg_neg] at this
      rw [← this.1]
      exact legCore _ _ _ (by nlinarith [abs_of_nonpos hneg])
        (by rw [← hr]; nlinarith [abs_of_nonpos hneg])
    · rw [abs_of_pos hpos] at this
      rw [← this.2]
      exact legCore _ _ _ (by nlinarith [abs_of_pos hpos])
        (by rw [h.rowRadius_rev, ← hr]; nlinarith [abs_of_pos hpos])
  · obtain ⟨u, hu, e⟩ := (pairMeridian_periodic (L' := L')
      (L'.idxOf (c, true))).exists_mem_Ico₀ two_pi_pos v
    exact mem_iUnion.2 ⟨.inr (.inr (.inl c)), u, Ico_subset_Icc_self hu, e.symm⟩
  · obtain ⟨v0, v1⟩ := hv
    show B.arc a v ∈ _
    rcases lt_or_ge v (-(3 / 4)) with h' | h'
    · rw [B.eq_left a v ⟨v0, by linarith⟩]
      exact legCore _ _ _ (by linarith)
        (by linarith [(rowRadius_mem (L' := L') (B.left a).1 (B.left a).2).2])
    rcases le_or_gt v (7 / 4) with h'' | h''
    · exact mem_iUnion.2 ⟨.inr (.inr (.inr a)), v, ⟨h', h''⟩, rfl⟩
    · rw [B.eq_right a v ⟨by linarith, v1⟩]
      exact legCore _ _ _ (by linarith)
        (by linarith [(rowRadius_mem (L' := L') (B.right a).1 (B.right a).2).2])

/-- **The arcs, legs, arches and meridians make a link, run in their directions.** -/
theorem exists_rowLink [Finite σ] [Finite ι] : ∃ K, B.IsRowLink K := by
  have hcont : ∀ a, ContDiff ℝ ∞ (runCurve (B.curve a) (B.direction a)) := fun a => by
    refine ContDiff.comp ?_ (contDiff_const.mul contDiff_id)
    obtain ⟨x, m⟩ | ⟨c, m⟩ | c | a := a
    exacts [contDiff_rowStrand x m, contDiff_rowArch _ m, contDiff_pairMeridian _, B.contDiff a]
  have hne : ∀ a t, deriv (runCurve (B.curve a) (B.direction a)) t ≠ 0 := fun a t => by
    rw [deriv_runCurve]
    refine smul_ne_zero (dirSign_ne_zero _) ?_
    obtain ⟨x, m⟩ | ⟨c, m⟩ | c | a := a
    exacts [deriv_rowStrand_ne_zero x m _, deriv_rowArch_ne_zero _ m _,
      deriv_pairMeridian_ne_zero _ _, B.deriv_ne_zero a _]
  obtain ⟨K, hK, hrun⟩ := Link.exists_of_overlaps
    (γ := fun a => runCurve (B.curve a) (B.direction a))
    (I := fun a => (dirSign (B.direction a) * ·) ⁻¹' domain (L' := L') a)
    (K := fun a => (dirSign (B.direction a) * ·) ⁻¹' core (L' := L') a)
    (fun a => by
      refine IsOpen.preimage (continuous_const_mul _) ?_
      obtain ⟨x, m⟩ | ⟨c, m⟩ | c | a := a
      exacts [isOpen_Ioo, isOpen_Ioo, isOpen_univ, isOpen_Ioo])
    (fun a => (hcont a).contDiffOn) (fun a t _ => hne a t)
    (fun a => by
      refine (Homeomorph.mulLeft₀ _ (dirSign_ne_zero _)).isCompact_preimage.2 ?_
      obtain ⟨x, m⟩ | ⟨c, m⟩ | c | a := a
      exacts [isCompact_Icc, isCompact_Icc, isCompact_Icc, isCompact_Icc])
    (fun a => preimage_mono (core_subset a))
    (fun a => by simpa only [image_runCurve] using subset_cores B h a)
    (fun a b s hs t ht e => by
      simpa only [← mul_assoc, dirSign_mul_self, one_mul] using overlap B h hs ht e)
  refine ⟨K, ?_, fun x m => runsAlong_of_runCurve (hrun (.inl (x, m))),
    fun c m => runsAlong_of_runCurve (hrun (.inr (.inl (c, m)))),
    fun c => runsAlong_of_runCurve (hrun (.inr (.inr (.inl c)))),
    fun a => runsAlong_of_runCurve (hrun (.inr (.inr (.inr a))))⟩
  simp only [hK, image_runCurve, iUnion_sum, curve, domain, Sum.elim_inl, Sum.elim_inr,
    image_univ, union_assoc]

variable {B} {K : Link}

omit h in
/-- Every point of the link is on one of the pieces. -/
theorem IsRowLink.pieces (hK : B.IsRowLink K) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ K.image) :
    (∃ x m, ∃ u ∈ rowInterval L' x m, q = rowStrand L L' x m u) ∨
      (∃ c m, ∃ t ∈ Ioo (-(3 / 2) : ℝ) (3 / 2), q = rowArch L' (c, true) m t) ∨
      (∃ c θ, q = pairMeridian L' (L'.idxOf (c, true)) θ) ∨
      ∃ a, ∃ t ∈ Ioo (-1 : ℝ) 2, q = B.arc a t := by
  rw [hK.image_eq] at hq
  simp only [mem_union, mem_iUnion, mem_image, mem_range] at hq
  rcases hq with ((⟨z, u, hu, rfl⟩ | ⟨z, t, ht, rfl⟩) | ⟨c, θ, rfl⟩) | ⟨a, t, ht, rfl⟩
  exacts [.inl ⟨_, _, u, hu, rfl⟩, .inr (.inl ⟨_, _, t, ht, rfl⟩),
    .inr (.inr (.inl ⟨c, θ, rfl⟩)), .inr (.inr (.inr ⟨a, t, ht, rfl⟩))]

omit h in
theorem IsRowLink.follows_leg (hK : B.IsRowLink K) (x : σ × Bool) (m : Fin 4) :
    K.Follows (sideForward dir x m) (rowStrand L L' x m) (rowInterval L' x m) :=
  (hK.runsAlong_leg x m).follows ((contDiff_rowStrand x m).differentiable (by simp)) fun u hu => by
    rw [hK.image_eq]
    exact .inl (.inl (.inl (mem_iUnion.2 ⟨(x, m), mem_image_of_mem _ hu⟩)))

omit h in
theorem IsRowLink.follows_arch (hK : B.IsRowLink K) (c : σ) (m : Fin 4) :
    K.Follows (dir m) (rowArch L' (c, true) m) (Ioo (-(3 / 2)) (3 / 2)) :=
  (hK.runsAlong_arch c m).follows ((contDiff_rowArch _ m).differentiable (by simp)) fun u hu => by
    rw [hK.image_eq]
    exact .inl (.inl (.inr (mem_iUnion.2 ⟨(c, m), mem_image_of_mem _ hu⟩)))

omit h in
theorem IsRowLink.follows_meridian (hK : B.IsRowLink K) (c : σ) :
    K.Follows false (pairMeridian L' (L'.idxOf (c, true))) univ :=
  (hK.runsAlong_meridian c).follows ((contDiff_pairMeridian _).differentiable (by simp))
    fun u _ => by
      rw [hK.image_eq]
      exact .inl (.inr (mem_iUnion.2 ⟨c, u, rfl⟩))

omit h in
theorem IsRowLink.follows_arc (hK : B.IsRowLink K) (a : ι) :
    K.Follows (B.forward a) (B.arc a) (Ioo (-1) 2) :=
  (hK.runsAlong_arc a).follows ((B.contDiff a).differentiable (by simp)) fun u hu => by
    rw [hK.image_eq]
    exact .inr (mem_iUnion.2 ⟨a, mem_image_of_mem _ hu⟩)

omit h in
/-- Between the blocks and the last step a point of the link is on a leg. -/
theorem IsRowLink.exists_eq_rowStrand_of_mid (hK : B.IsRowLink K) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ K.image) (h₀ : 45 / 2 < q 1) (h₁ : q 1 ≤ stepStart L'.length) :
    ∃ x m, q = rowStrand L L' x m (q 1) := by
  have h25 := twentyFive_le_stepStart L'.length
  rcases hK.pieces hq with
    ⟨x, m, u, -, rfl⟩ | ⟨c, m, t, ht, rfl⟩ | ⟨c, θ, rfl⟩ | ⟨a, t, ht, rfl⟩
  · exact ⟨x, m, by rw [rowStrand_apply_one]⟩
  · rw [rowArch_apply_one] at h₁
    obtain ⟨r0, r1⟩ := rowRadius_mem (L' := L') ((c, true) : σ × Bool) m
    have := neg_three_halves_le_archRise (t := t) (abs_le.2 ⟨ht.1.le, ht.2.le⟩)
    simp only [archHeight] at h₁
    nlinarith
  · simp [pairMeridian, joinHeight] at h₁
    linarith [neg_one_le_sin θ]
  · rcases lt_or_ge t 0 with h' | h'
    · refine ⟨(B.left a).1, (B.left a).2, ?_⟩
      rw [B.eq_left a t ⟨ht.1, h'⟩, rowStrand_apply_one]
    rcases le_or_gt t 1 with h'' | h''
    · exact absurd (B.apply_one_le a t ⟨h', h''⟩) (not_le.2 h₀)
    · refine ⟨(B.right a).1, (B.right a).2, ?_⟩
      rw [B.eq_right a t ⟨h'', ht.2⟩, rowStrand_apply_one]

/-- Above the last step a point of the link is on an arch or a meridian of a pair. -/
theorem IsRowLink.exists_eq_of_high (hK : B.IsRowLink K) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ K.image) (h₁ : stepStart L'.length ≤ q 1) :
    (∃ c m t, q = rowArch L' (c, true) m t) ∨
      ∃ c θ, q = pairMeridian L' (L'.idxOf (c, true)) θ := by
  have h25 := twentyFive_le_stepStart L'.length
  rcases hK.pieces hq with
    ⟨⟨c, b⟩, m, u, hu, rfl⟩ | ⟨c, m, t, -, rfl⟩ | ⟨c, θ, rfl⟩ | ⟨a, t, ht, rfl⟩
  · rw [rowStrand_apply_one] at h₁
    cases b
    · have hu' := hu.2
      rw [← Fin.rev_rev m, h.rowRadius_rev] at hu'
      rw [← Fin.rev_rev m]
      exact .inl ⟨c, _, _, (h.rowStrand_eq_rowArch c m.rev h₁ hu'.le).2⟩
    · exact .inl ⟨c, m, _, (h.rowStrand_eq_rowArch c m h₁ hu.2.le).1⟩
  · exact .inl ⟨c, m, t, rfl⟩
  · exact .inr ⟨c, θ, rfl⟩
  · exfalso
    rcases lt_or_ge t 0 with h' | h'
    · rw [B.eq_left a t ⟨ht.1, h'⟩, rowStrand_apply_one] at h₁
      linarith [ht.1]
    rcases le_or_gt t 1 with h'' | h''
    · linarith [B.apply_one_le a t ⟨h', h''⟩]
    · rw [B.eq_right a t ⟨h'', ht.2⟩, rowStrand_apply_one] at h₁
      linarith [ht.2]

/-- **The components** are the meridians and the classes of linked strands: a label that tells the
classes apart numbers them, and each piece lies on the component of its label. -/
theorem IsRowLink.exists_comp {τ : Type*} (hK : B.IsRowLink K) (label : (σ × Bool) × Fin 4 → τ)
    (hsurj : Function.Surjective label) (hlabel : ∀ z z', label z = label z' ↔ B.Linked z z') :
    ∃ comp : τ ⊕ σ ≃ Fin K.numComponents,
      (∀ x m, rowStrand L L' x m '' rowInterval L' x m ⊆
          range (K.curve (comp (.inl (label (x, m)))))) ∧
        (∀ c m, rowArch L' (c, true) m '' Ioo (-(3 / 2)) (3 / 2) ⊆
          range (K.curve (comp (.inl (label ((c, true), m)))))) ∧
        (∀ a, B.arc a '' Ioo (-1) 2 ⊆ range (K.curve (comp (.inl (label (B.left a)))))) ∧
        ∀ c, range (pairMeridian L' (L'.idxOf (c, true))) = range (K.curve (comp (.inr c))) := by
  set tag : Piece σ ι → τ ⊕ σ := fun a => Sum.map label id (B.owner a) with htag
  set A : τ ⊕ σ → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun t => ⋃ a, ⋃ (_ : tag a = t), B.curve a '' domain (L' := L') a with hA
  have himage : K.image = ⋃ a, B.curve a '' domain (L' := L') a := by
    simp only [hK.image_eq, iUnion_sum, curve, domain, Sum.elim_inl, Sum.elim_inr, image_univ,
      union_assoc]
  have hsub : ∀ a, B.curve a '' domain (L' := L') a ⊆ K.image := fun a =>
    himage ▸ subset_iUnion (fun a => B.curve a '' domain (L' := L') a) a
  -- meeting pieces have one tag
  have meet : ∀ {a b v w}, v ∈ domain (L' := L') a → w ∈ domain (L' := L') b →
      B.curve a v = B.curve b w → tag a = tag b := fun {a b v w} hv hw e => by
    have := owner_of_meet B h hv hw e
    simp only [htag]
    generalize B.owner a = x, B.owner b = y at this
    cases this with
    | inl h' => exact congrArg Sum.inl ((hlabel _ _).2 h')
    | inr h' => exact congrArg Sum.inr h'
  have hdisj : ∀ {t t' p}, p ∈ A t → p ∈ A t' → t = t' := fun {t t' p} hp hp' => by
    simp only [hA, mem_iUnion] at hp hp'
    obtain ⟨a, rfl, v, hv, e⟩ := hp
    obtain ⟨b, rfl, w, hw, e'⟩ := hp'
    exact meet hv hw (e.trans e'.symm)
  -- each piece is in one component
  have hdiff : ∀ a, ContDiff ℝ ∞ (B.curve a) := fun a => by
    obtain ⟨x, m⟩ | ⟨c, m⟩ | c | a := a
    exacts [contDiff_rowStrand x m, contDiff_rowArch _ m, contDiff_pairMeridian _, B.contDiff a]
  have hreg : ∀ a t, deriv (B.curve a) t ≠ 0 := fun a t => by
    obtain ⟨x, m⟩ | ⟨c, m⟩ | c | a := a
    exacts [deriv_rowStrand_ne_zero x m t, deriv_rowArch_ne_zero _ m t,
      deriv_pairMeridian_ne_zero _ t, B.deriv_ne_zero a t]
  have hconv : ∀ a : Piece σ ι,
      IsPreconnected (domain (L' := L') a) ∧ (domain (L' := L') a).Nonempty :=
    fun a => by
    obtain ⟨x, m⟩ | ⟨c, m⟩ | c | a := a <;>
      simp only [domain, rowInterval, Sum.elim_inl, Sum.elim_inr]
    · exact ⟨isPreconnected_Ioo, nonempty_Ioo.2 (by
        linarith [(rowRadius_mem (L' := L') x m).2, twentyFive_le_stepStart L'.length,
          show archHeight L' = stepStart L'.length + 16 from rfl])⟩
    · exact ⟨isPreconnected_Ioo, nonempty_Ioo.2 (by norm_num)⟩
    · exact ⟨isPreconnected_univ, univ_nonempty⟩
    · exact ⟨isPreconnected_Ioo, nonempty_Ioo.2 (by norm_num)⟩
  choose g hg using fun a => K.exists_subset_range
    ((hconv a).1.image _ (hdiff a).continuous.continuousOn) ((hconv a).2.image _) (hsub a)
  have share : ∀ {a b v w}, v ∈ domain (L' := L') a → w ∈ domain (L' := L') b →
      B.curve a v = B.curve b w → g a = g b := fun {a b v w} hv hw e => by
    obtain ⟨s, hs⟩ := hg a (mem_image_of_mem _ hv)
    obtain ⟨s', hs'⟩ := hg b (mem_image_of_mem _ hw)
    exact (K.eq_imp _ _ s s' (hs.trans (e.trans hs'.symm))).1
  set g₀ : (σ × Bool) × Fin 4 → Fin K.numComponents := fun z => g (.inl z) with hg₀
  have inInt : ∀ z : (σ × Bool) × Fin 4, ∀ {u : ℝ}, 45 / 2 < u → u < 24 →
      u ∈ domain (L' := L') (.inl z : Piece σ ι) := fun z {u} a b => mem_rowInterval _ _ a b
  have arcLeft : ∀ a, g (.inr (.inr (.inr a))) = g₀ (B.left a) := fun a =>
    share (v := -(1 / 2)) (w := 23)
      (show (-(1 / 2) : ℝ) ∈ Ioo (-1 : ℝ) 2 from ⟨by norm_num, by norm_num⟩)
      (inInt _ (by norm_num) (by norm_num)) (by
        show B.arc a _ = rowStrand L L' _ _ _
        rw [B.eq_left a _ ⟨by norm_num, by norm_num⟩]
        norm_num)
  have arcRight : ∀ a, g (.inr (.inr (.inr a))) = g₀ (B.right a) := fun a =>
    share (v := 3 / 2) (w := 23)
      (show (3 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 2 from ⟨by norm_num, by norm_num⟩)
      (inInt _ (by norm_num) (by norm_num)) (by
        show B.arc a _ = rowStrand L L' _ _ _
        rw [B.eq_right a _ ⟨by norm_num, by norm_num⟩]
        norm_num)
  have archBoth : ∀ c m, g (.inr (.inl (c, m))) = g₀ ((c, true), m) ∧
      g (.inr (.inl (c, m))) = g₀ ((c, false), Fin.rev m) := fun c m => by
    obtain ⟨r0, r1⟩ := rowRadius_mem (L' := L') ((c, true) : σ × Bool) m
    have h25 := twentyFive_le_stepStart L'.length
    set r := rowRadius L' (c, true) m with hr
    have key := h.rowStrand_eq_rowArch c m (u := archHeight L' - r * (5 / 4))
      (by simp only [archHeight]; linarith) (by rw [← hr]; linarith)
    rw [← hr, sub_sub_cancel, mul_div_cancel_left₀ _ (by linarith)] at key
    have hu : 45 / 2 < archHeight L' - r * (5 / 4) := by simp only [archHeight]; linarith
    exact ⟨share (v := -(5 / 4)) (w := archHeight L' - r * (5 / 4))
        (show (-(5 / 4) : ℝ) ∈ Ioo (-(3 / 2) : ℝ) (3 / 2) from ⟨by norm_num, by norm_num⟩)
        (show _ ∈ rowInterval L' (c, true) m from ⟨hu, by rw [← hr]; linarith⟩) key.1.symm,
      share (v := 5 / 4) (w := archHeight L' - r * (5 / 4))
        (show (5 / 4 : ℝ) ∈ Ioo (-(3 / 2) : ℝ) (3 / 2) from ⟨by norm_num, by norm_num⟩)
        (show _ ∈ rowInterval L' (c, false) m.rev from
          ⟨hu, by rw [h.rowRadius_rev, ← hr]; linarith⟩) key.2.symm⟩
  have linked : ∀ z z', B.Linked z z' → g₀ z = g₀ z' := fun z z' hz => by
    induction hz with
    | rel x y hxy =>
      rcases hxy with ⟨a, rfl, rfl⟩ | ⟨c, m, rfl, rfl⟩
      exacts [(arcLeft a).symm.trans (arcRight a), (archBoth c m).1.symm.trans (archBoth c m).2]
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  set F : τ ⊕ σ → Fin K.numComponents :=
    Sum.elim (fun t => g₀ (Function.surjInv hsurj t)) fun c => g (.inr (.inr (.inl c))) with hF
  have hFtag : ∀ a, g a = F (tag a) := fun a => by
    have key : ∀ z, g₀ z = F (.inl (label z)) := fun z =>
      linked _ _ ((hlabel _ _).1 (Function.surjInv_eq hsurj (label z)).symm)
    obtain ⟨x, m⟩ | ⟨c, m⟩ | c | a := a
    exacts [key _, (archBoth c m).1.trans (key _), rfl, (arcLeft a).trans (key _)]
  have hAF : ∀ t, A t ⊆ range (K.curve (F t)) := fun t => by
    simp only [hA, iUnion_subset_iff]
    rintro a rfl
    exact hFtag a ▸ hg a
  have hAne : ∀ t, (A t).Nonempty := fun t => by
    obtain ⟨a, rfl⟩ : ∃ a, tag a = t := by
      rcases t with t | c
      · exact ⟨.inl (Function.surjInv hsurj t),
          congrArg Sum.inl (Function.surjInv_eq hsurj t)⟩
      · exact ⟨.inr (.inr (.inl c)), rfl⟩
    exact ((hconv a).2.image (B.curve a)).mono
      (subset_iUnion₂ (s := fun b (_ : tag b = tag a) => B.curve b '' domain (L' := L') b) a rfl)
  -- each component stays in one class
  have hG : ∀ i, ∃ t, range (K.curve i) ⊆ A t := fun i => by
    have hp : ∀ u, ∃ t, K.curve i u ∈ A t := fun u => by
      obtain ⟨a, ha⟩ := mem_iUnion.1 (himage.subset (mem_iUnion.2 ⟨i, u, rfl⟩))
      exact ⟨tag a, mem_iUnion₂.2 ⟨a, rfl, ha⟩⟩
    choose f hf using hp
    have hloc : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 fun u => by
      obtain ⟨a, ha, v, hv, e⟩ := mem_iUnion₂.1 (hf u)
      have hIopen : IsOpen (domain (L' := L') a) := by
        obtain ⟨x, m⟩ | ⟨c, m⟩ | c | a := a
        exacts [isOpen_Ioo, isOpen_Ioo, isOpen_univ, isOpen_Ioo]
      filter_upwards [K.eventually_mem_arc hIopen (hdiff a).contDiffOn (hsub a) hv (hreg a v)
        e.symm] with u' ⟨s, hs, es⟩
      exact (hdisj (hf u') (mem_iUnion₂.2 ⟨a, ha, s, hs, es.symm⟩))
    refine ⟨f 0, range_subset_iff.2 fun u => ?_⟩
    rw [← hloc.apply_eq_of_preconnectedSpace u 0]
    exact hf u
  choose G hG using hG
  have hFG : ∀ i, F (G i) = i := fun i => by
    obtain ⟨s, hs⟩ := hAF _ (hG i (mem_range_self 0))
    exact (K.eq_imp _ _ s 0 hs).1
  have hGF : ∀ t, G (F t) = t := fun t => by
    obtain ⟨p, hp⟩ := hAne t
    exact hdisj (hG _ (hAF t hp)) hp
  refine ⟨⟨F, G, hGF, hFG⟩, fun x m => ?_, fun c m => ?_, fun a => ?_, fun c => ?_⟩
  · exact (hg (.inl (x, m))).trans_eq (congrArg (fun i => range (K.curve i)) (hFtag _))
  · exact (hg (.inr (.inl (c, m)))).trans_eq (congrArg (fun i => range (K.curve i)) (hFtag _))
  · exact (hg (.inr (.inr (.inr a)))).trans_eq (congrArg (fun i => range (K.curve i)) (hFtag _))
  · refine subset_antisymm ?_ fun p hp => ?_
    · have := hg (.inr (.inr (.inl c)))
      rwa [show domain (L' := L') (.inr (.inr (.inl c)) : Piece σ ι) = univ from rfl,
        image_univ] at this
    · have hp' : p ∈ A (G (F (.inr c))) := hG _ hp
      rw [hGF] at hp'
      obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 hp'
      obtain ⟨x, m⟩ | ⟨d, m⟩ | d | a := a
      all_goals simp [htag, owner] at ha
      subst ha
      obtain ⟨v, -, e⟩ := hpa
      exact ⟨v, e⟩

end RowArcs

end Canon.CraneYetter

end
