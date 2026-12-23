import Canon.Other.Proofs.FiniteType.Kontsevich.Integral
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.MorseMoves.Curves
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.PairingDiagram
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.Reparam
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Fintype.Sigma

/-!
# The arcs between critical points and the integrand as a sum over words

The critical parameters of a Morse link, the first of each component being `0`, cut it into
monotone arcs. At a level that is not critical each arc has at most one point. A horizontal chord is
then a pair of arcs, a pairing is a word in such pairs, and the diagram of a pairing depends on
the word and on the directions of the arcs alone.

## Main definitions

* `Canon.Kontsevich.Mesh`, `Mesh.Arc`, `Mesh.Pair`: marked parameters, arcs, pairs of arcs.
* `Canon.Kontsevich.IsCriticalMesh`: the marked parameters are the critical ones.
* `Mesh.arcParam`, `Mesh.pairRate`: the parameter on an arc at a level, the rate of a pair.
* `Mesh.wordClass`: the signed class of the diagram of a word.

## Main results

* `IsCriticalMesh.integrand_eq`: the integrand is a sum over words.
* `exists_isCriticalMesh_reparam`: every Morse link has a critical mesh after rotating its circles.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.Kontsevich

open FiniteType

variable {n m : ℕ}

/-- Increasing parameters `0 = q₀ < ⋯ < q_N = 1` on every component. -/
structure Mesh (n : ℕ) where
  /-- The number of arcs of a component. -/
  num : Fin n → ℕ
  /-- The marked parameters of a component. -/
  point : ∀ i, Fin (num i + 1) → ℝ
  strictMono_point : ∀ i, StrictMono (point i)
  point_zero : ∀ i, point i 0 = 0
  point_last : ∀ i, point i (Fin.last _) = 1

namespace Mesh

variable (M : Mesh n)

/-- The arcs between neighbouring marked parameters. -/
abbrev Arc : Type := Σ i, Fin (M.num i)

/-- The first parameter of an arc. -/
def start (b : M.Arc) : ℝ := M.point b.1 b.2.castSucc

/-- The last parameter of an arc. -/
def stop (b : M.Arc) : ℝ := M.point b.1 b.2.succ

/-- An arc has positive length. -/
lemma start_lt_stop (b : M.Arc) : M.start b < M.stop b :=
  M.strictMono_point _ (Fin.castSucc_lt_succ (i := b.2))

/-- An arc starts at a non-negative parameter. -/
lemma zero_le_start (b : M.Arc) : 0 ≤ M.start b := by
  rw [← M.point_zero b.1]; exact (M.strictMono_point _).monotone (Fin.zero_le _)

/-- An arc ends at a parameter at most `1`. -/
lemma stop_le_one (b : M.Arc) : M.stop b ≤ 1 := by
  rw [← M.point_last b.1]; exact (M.strictMono_point _).monotone (Fin.le_last _)

/-- An earlier arc ends before a later one starts. -/
lemma stop_le_start {i : Fin n} {k l : Fin (M.num i)} (h : k < l) :
    M.stop ⟨i, k⟩ ≤ M.start ⟨i, l⟩ :=
  (M.strictMono_point i).monotone (by simpa [Fin.le_def] using h)

/-- Every parameter in `(0, 1)` that is not marked lies inside an arc. -/
lemma exists_mem_Ioo {i : Fin n} {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (hq : ∀ k, M.point i k ≠ s) :
    ∃ k : Fin (M.num i), s ∈ Ioo (M.start ⟨i, k⟩) (M.stop ⟨i, k⟩) := by
  classical
  have hne : (Finset.univ.filter fun k => M.point i k < s).Nonempty :=
    ⟨0, by simpa [M.point_zero] using lt_of_le_of_ne hs.1 (M.point_zero i ▸ hq 0)⟩
  set k := (Finset.univ.filter fun k => M.point i k < s).max' hne
  have hk : M.point i k < s := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
  have hlast : k ≠ Fin.last _ := fun h => by
    rw [h, M.point_last] at hk; linarith [hs.2]
  refine ⟨k.castPred hlast, by simpa [start] using hk, ?_⟩
  refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (hq _).symm
  have := Finset.le_max' (Finset.univ.filter fun j => M.point i j < s) (k.castPred hlast).succ
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  exact absurd this (not_le.2 (show k < (k.castPred hlast).succ by simp [Fin.lt_def]))

/-- The arc that follows an arc on its circle; its first parameter is the last of the arc. -/
def next (b : M.Arc) : M.Arc :=
  ⟨b.1, ⟨((b.2 : ℕ) + 1) % M.num b.1, Nat.mod_lt _ b.2.pos⟩⟩

/-- An arc of a component comes before another. -/
def Precedes (a b : M.Arc) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ (a.2 : ℕ) < b.2

/-- The pairs of arcs, the earlier first. -/
abbrev Pair : Type := {p : M.Arc × M.Arc // M.Precedes p.1 p.2}

/-- The pairs of arcs are finite in number. -/
instance : Fintype M.Pair := Fintype.ofFinite _

/-- The two arcs of a pair differ. -/
lemma Pair.fst_ne_snd (p : M.Pair) : p.1.1 ≠ p.1.2 := fun h => by
  rcases p.2 with h' | ⟨-, h'⟩ <;> (rw [h] at h'; exact lt_irrefl _ h')

/-- Of two different arcs one precedes the other. -/
lemma precedes_or {a b : M.Arc} (h : a ≠ b) : M.Precedes a b ∨ M.Precedes b a := by
  obtain ⟨i, k⟩ := a
  obtain ⟨j, l⟩ := b
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact .inl (.inl hij)
  · rcases lt_trichotomy (k : ℕ) l with hkl | hkl | hkl
    · exact .inl (.inr ⟨rfl, hkl⟩)
    · exact absurd (by simp [Fin.ext_iff, hkl] : (⟨i, k⟩ : M.Arc) = ⟨i, l⟩) h
    · exact .inr (.inr ⟨rfl, hkl⟩)
  · exact .inr (.inl hij)

variable (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3))

/-- The height rises along the arc. -/
def GoesUp (b : M.Arc) : Prop := height (γ b.1 (M.start b)) < height (γ b.1 (M.stop b))

/-- The lower end of the heights on an arc. -/
def bottom (b : M.Arc) : ℝ := min (height (γ b.1 (M.start b))) (height (γ b.1 (M.stop b)))

/-- The upper end of the heights on an arc. -/
def top (b : M.Arc) : ℝ := max (height (γ b.1 (M.start b))) (height (γ b.1 (M.stop b)))

/-- The parameter on an arc at a level. -/
def arcParam (b : M.Arc) (t : ℝ) : ℝ :=
  invFunOn (height ∘ γ b.1) (Icc (M.start b) (M.stop b)) t

/-- The point on an arc at a level. -/
def arcPoint (b : M.Arc) (t : ℝ) : Fin n × ℝ := (b.1, M.arcParam γ b t)

/-- The levels strictly inside the heights of both arcs of a pair. -/
def pairLevels (p : M.Pair) : Set ℝ :=
  Ioo (max (M.bottom γ p.1.1) (M.bottom γ p.1.2)) (min (M.top γ p.1.1) (M.top γ p.1.2))

/-- The horizontal chord between two arcs at a level. -/
def chordOf (p : M.Pair) (t : ℝ) : (Fin n × ℝ) × (Fin n × ℝ) :=
  (M.arcPoint γ p.1.1 t, M.arcPoint γ p.1.2 t)

/-- The rate of a pair of arcs: that of its chord at the levels it spans, zero elsewhere. -/
def pairRate (p : M.Pair) : ℝ → ℂ :=
  (M.pairLevels γ p).indicator fun t => chordRate γ (M.chordOf γ p t)

open scoped Classical in
/-- The sign of an arc, `1` where it rises. -/
def arcSign (up : M.Arc → Prop) (b : M.Arc) : ℂ := if up b then 1 else -1

open scoped Classical in
/-- A parameter inside an arc standing for an end at the `j`-th level from the top of `m`: later
along a rising arc the higher the level. -/
def wordPoint (up : M.Arc → Prop) (j : Fin m) (b : M.Arc) : Fin n × ℝ :=
  (b.1, M.start b +
    ((if up b then m - (j : ℕ) else (j : ℕ) + 1 : ℕ) : ℝ) / (m + 1) * (M.stop b - M.start b))

/-- The standard pairing drawn by a word in pairs of arcs. -/
def wordPairing (up : M.Arc → Prop) (c : Fin m → M.Pair) :
    Fin m → (Fin n × ℝ) × (Fin n × ℝ) :=
  fun j => (M.wordPoint up j (c j).1.1, M.wordPoint up j (c j).1.2)

/-- The class of the diagram of a word, with the signs of the ends. -/
def wordClass (up : M.Arc → Prop) (c : Fin m → M.Pair) : ChordSpace ℂ (Skeleton.circles n) m :=
  (∏ j, M.arcSign up (c j).1.1 * M.arcSign up (c j).1.2) •
    ChordSpace.ofDiagram ℂ (pairingDiagram (M.wordPairing up c))

/-- The arc of an end of a word. -/
def endArc (c : Fin m → M.Pair) (e : Fin m × Bool) : M.Arc :=
  if e.2 then (c e.1).1.2 else (c e.1).1.1

/-- The ends of the standard pairing of a word. -/
lemma endpoints_wordPairing (up : M.Arc → Prop) (c : Fin m → M.Pair) (e : Fin m × Bool) :
    endpoints (M.wordPairing up c) e = M.wordPoint up e.1 (M.endArc c e) := by
  obtain ⟨j, b⟩ := e
  cases b <;> rfl

/-- A word parameter is inside its arc. -/
lemma wordPoint_mem (up : M.Arc → Prop) (j : Fin m) (b : M.Arc) :
    (M.wordPoint up j b).2 ∈ Ioo (M.start b) (M.stop b) := by
  classical
  set k : ℕ := if up b then m - (j : ℕ) else (j : ℕ) + 1
  have hk : 0 < k ∧ k < m + 1 := by
    have := j.isLt
    simp only [k]; split_ifs <;> omega
  have h0 : 0 < (k : ℝ) / (m + 1) := by have := hk.1; positivity
  have h1 : (k : ℝ) / (m + 1) < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast hk.2
  have hl := sub_pos.2 (M.start_lt_stop b)
  show M.start b + (k : ℝ) / (m + 1) * (M.stop b - M.start b) ∈ _
  constructor <;> nlinarith

/-- Along a rising arc a higher level comes later, along a falling one earlier. -/
lemma wordPoint_lt_iff (up : M.Arc → Prop) (j j' : Fin m) (b : M.Arc) :
    (M.wordPoint up j b).2 < (M.wordPoint up j' b).2 ↔
      (up b ∧ j' < j) ∨ (¬up b ∧ j < j') := by
  classical
  have hl := sub_pos.2 (M.start_lt_stop b)
  simp only [wordPoint]
  rw [add_lt_add_iff_left, mul_lt_mul_iff_of_pos_right hl,
    div_lt_div_iff_of_pos_right (by positivity), Nat.cast_lt]
  have := j.isLt
  have := j'.isLt
  by_cases hb : up b
  · simp [hb]; omega
  · simp [hb]

/-- Two ends of a word on different arcs of one component are ordered as the arcs. -/
lemma lt_of_precedes {i : Fin n} {k l : Fin (M.num i)} (h : k < l) {x y : ℝ}
    (hx : x ∈ Ioo (M.start ⟨i, k⟩) (M.stop ⟨i, k⟩))
    (hy : y ∈ Ioo (M.start ⟨i, l⟩) (M.stop ⟨i, l⟩)) : x < y :=
  hx.2.trans_le ((M.stop_le_start h).trans hy.1.le)

/-- Different ends of a word are different points. -/
lemma wordPairing_injective (up : M.Arc → Prop) (c : Fin m → M.Pair) :
    Injective (endpoints (M.wordPairing up c)) := by
  rintro e e' h
  rw [endpoints_wordPairing, endpoints_wordPairing] at h
  obtain ⟨i, k⟩ := M.endArc c e
  generalize hb : M.endArc c e = b at h
  generalize hb' : M.endArc c e' = b' at h
  obtain ⟨i, k⟩ := b
  obtain ⟨i', l⟩ := b'
  obtain rfl : i = i' := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  rcases lt_trichotomy k l with hkl | rfl | hkl
  · exact absurd h2 (M.lt_of_precedes hkl (M.wordPoint_mem ..) (M.wordPoint_mem ..)).ne
  · have hj : e.1 = e'.1 := by
      rcases lt_trichotomy e.1 e'.1 with hj | hj | hj
      · by_cases hu : up ⟨i, k⟩
        · exact absurd h2 ((M.wordPoint_lt_iff up _ _ _).2 (.inl ⟨hu, hj⟩)).ne'
        · exact absurd h2 ((M.wordPoint_lt_iff up _ _ _).2 (.inr ⟨hu, hj⟩)).ne
      · exact hj
      · by_cases hu : up ⟨i, k⟩
        · exact absurd h2 ((M.wordPoint_lt_iff up _ _ _).2 (.inl ⟨hu, hj⟩)).ne
        · exact absurd h2 ((M.wordPoint_lt_iff up _ _ _).2 (.inr ⟨hu, hj⟩)).ne'
    obtain ⟨j, s⟩ := e
    obtain ⟨j', s'⟩ := e'
    obtain rfl : j = j' := hj
    refine Prod.ext rfl ?_
    by_contra hss
    have hne := (c j).fst_ne_snd
    cases s <;> cases s' <;> simp_all [endArc]
  · exact absurd h2 (M.lt_of_precedes hkl (M.wordPoint_mem ..) (M.wordPoint_mem ..)).ne'

end Mesh

/-- Two choices of chords whose ends lie on the same components in the same order give the same
diagram. -/
lemma pairingDiagram_congr {P P' : Fin m → (Fin n × ℝ) × (Fin n × ℝ)}
    (hP : Injective (endpoints P)) (hP' : Injective (endpoints P'))
    (hc : ∀ e, (endpoints P' e).1 = (endpoints P e).1)
    (ho : ∀ e e', (endpoints P e).1 = (endpoints P e').1 →
      (endpoints P e).2 < (endpoints P e').2 → (endpoints P' e).2 < (endpoints P' e').2) :
    pairingDiagram P' = pairingDiagram P := by
  refine congrArg ChordDiagram.mk (ChordWord.ext (funext fun x => ?_))
  rw [pairingWord_word, pairingWord_word]
  congr 1
  refine sortedEnds_eq hP' x (fun e => by rw [mem_sortedEnds, hc]) ?_
  refine (pairwise_sortedEnds hP x).imp_of_mem fun {a b} ha hb h => ho a b ?_ h
  exact Sum.inl_injective ((mem_sortedEnds.1 ha).trans (mem_sortedEnds.1 hb).symm)

/-- The curves of a Morse link whose critical parameters are the marked ones. -/
structure IsCriticalMesh (M : Mesh n) (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop
    extends IsMorseCurves γ where
  critical : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
    deriv (height ∘ γ i) s = 0 ↔ ∃ k, M.point i k = s

namespace IsCriticalMesh

variable {M : Mesh n} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsCriticalMesh M γ)

include h

/-- The height is smooth. -/
lemma contDiff_height (i : Fin n) : ContDiff ℝ ∞ (height ∘ γ i) :=
  contDiff_euclidean.1 (h.smooth i) 2

/-- Inside an arc the height has non-zero slope. -/
lemma deriv_ne {b : M.Arc} {s : ℝ} (hs : s ∈ Ioo (M.start b) (M.stop b)) :
    deriv (height ∘ γ b.1) s ≠ 0 := fun h0 => by
  obtain ⟨k, hk⟩ := (h.critical b.1 s ⟨(M.zero_le_start b).trans hs.1.le,
    hs.2.le.trans (M.stop_le_one b)⟩).1 h0
  have h1 := (M.strictMono_point b.1).lt_iff_lt.1 (hs.1.trans_eq hk.symm)
  have h2 := (M.strictMono_point b.1).lt_iff_lt.1 (hk.trans_lt hs.2)
  simp [Fin.lt_def] at h1 h2
  omega

/-- On an arc the height is strictly increasing or strictly decreasing. -/
lemma strictMonoOn_or_strictAntiOn (b : M.Arc) :
    (M.GoesUp γ b ∧ StrictMonoOn (height ∘ γ b.1) (Icc (M.start b) (M.stop b)) ∧
      ∀ s ∈ Ioo (M.start b) (M.stop b), 0 < deriv (height ∘ γ b.1) s) ∨
    (¬M.GoesUp γ b ∧ StrictAntiOn (height ∘ γ b.1) (Icc (M.start b) (M.stop b)) ∧
      ∀ s ∈ Ioo (M.start b) (M.stop b), deriv (height ∘ γ b.1) s < 0) := by
  set f := height ∘ γ b.1
  have hf : ContDiff ℝ ∞ f := h.contDiff_height b.1
  have hd : Continuous (deriv f) := (contDiff_infty_iff_deriv.1 hf).2.continuous
  have hl := M.start_lt_stop b
  set m₀ := (M.start b + M.stop b) / 2
  have hm₀ : m₀ ∈ Ioo (M.start b) (M.stop b) := ⟨by simp [m₀]; linarith, by simp [m₀]; linarith⟩
  have hsame : ∀ s ∈ Ioo (M.start b) (M.stop b), 0 < deriv f s * deriv f m₀ := by
    intro s hs
    by_contra hle
    have h0 : (0 : ℝ) ∈ uIcc (deriv f m₀) (deriv f s) := by
      rcases (h.deriv_ne hm₀).lt_or_gt with hm | hm <;>
        rcases (h.deriv_ne hs).lt_or_gt with hs' | hs' <;>
        first
        | exact absurd (by positivity) hle
        | exact absurd (mul_pos_of_neg_of_neg hs' hm) hle
        | exact mem_uIcc.2 (.inl ⟨hm.le, hs'.le⟩)
        | exact mem_uIcc.2 (.inr ⟨hs'.le, hm.le⟩)
    obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc hd.continuousOn h0
    exact h.deriv_ne (ordConnected_Ioo.uIcc_subset hm₀ hs hx) hx0
  rcases (h.deriv_ne hm₀).lt_or_gt with hm | hm
  · have hneg : ∀ s ∈ Ioo (M.start b) (M.stop b), deriv f s < 0 := fun s hs =>
      neg_of_mul_pos_left (hsame s hs) hm.le
    have hanti : StrictAntiOn f (Icc (M.start b) (M.stop b)) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) hf.continuous.continuousOn
        (by rwa [interior_Icc])
    exact .inr ⟨fun hu => lt_asymm hu
      (hanti (left_mem_Icc.2 hl.le) (right_mem_Icc.2 hl.le) hl), hanti, hneg⟩
  · have hpos : ∀ s ∈ Ioo (M.start b) (M.stop b), 0 < deriv f s := fun s hs =>
      pos_of_mul_pos_left (hsame s hs) hm.le
    have hmono : StrictMonoOn f (Icc (M.start b) (M.stop b)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hf.continuous.continuousOn
        (by rwa [interior_Icc])
    exact .inl ⟨hmono (left_mem_Icc.2 hl.le) (right_mem_Icc.2 hl.le) hl, hmono, hpos⟩

/-- On an arc the height takes each value once. -/
lemma injOn (b : M.Arc) : InjOn (height ∘ γ b.1) (Icc (M.start b) (M.stop b)) := by
  rcases h.strictMonoOn_or_strictAntiOn b with ⟨-, hm, -⟩ | ⟨-, hm, -⟩
  exacts [hm.injOn, hm.injOn]

/-- The heights on an arc fill the interval between those of its ends. -/
lemma image_Icc (b : M.Arc) :
    (height ∘ γ b.1) '' Icc (M.start b) (M.stop b) = Icc (M.bottom γ b) (M.top γ b) := by
  have hc := (h.contDiff_height b.1).continuous.continuousOn (s := Icc (M.start b) (M.stop b))
  have hl := (M.start_lt_stop b).le
  rcases h.strictMonoOn_or_strictAntiOn b with ⟨hu, hm, -⟩ | ⟨hu, hm, -⟩
  · rw [hc.image_Icc_of_monotoneOn hl hm.monotoneOn]
    simp [Mesh.bottom, Mesh.top, min_eq_left hu.le, max_eq_right hu.le]
  · rw [hc.image_Icc_of_antitoneOn hl hm.antitoneOn]
    have := not_lt.1 hu
    simp [Mesh.bottom, Mesh.top, min_eq_right this, max_eq_left this]

/-- At a level of the arc the parameter lies on it and has that height. -/
lemma arcParam_mem {b : M.Arc} {t : ℝ} (ht : t ∈ Icc (M.bottom γ b) (M.top γ b)) :
    M.arcParam γ b t ∈ Icc (M.start b) (M.stop b) ∧
      height (γ b.1 (M.arcParam γ b t)) = t := by
  rw [← h.image_Icc b] at ht
  exact invFunOn_pos ht

/-- The parameter at the height of a point of the arc is that of the point. -/
lemma arcParam_height {b : M.Arc} {s : ℝ} (hs : s ∈ Icc (M.start b) (M.stop b)) :
    M.arcParam γ b (height (γ b.1 s)) = s :=
  (h.injOn b).leftInvOn_invFunOn hs

/-- A point inside an arc has height strictly inside its interval. -/
lemma height_mem_Ioo {b : M.Arc} {s : ℝ} (hs : s ∈ Ioo (M.start b) (M.stop b)) :
    height (γ b.1 s) ∈ Ioo (M.bottom γ b) (M.top γ b) := by
  have hl := (M.start_lt_stop b).le
  have hI := Ioo_subset_Icc_self hs
  rcases h.strictMonoOn_or_strictAntiOn b with ⟨hu, hm, -⟩ | ⟨hu, hm, -⟩
  · simp only [Mesh.bottom, Mesh.top, min_eq_left hu.le, max_eq_right hu.le]
    exact ⟨hm (left_mem_Icc.2 hl) hI hs.1, hm hI (right_mem_Icc.2 hl) hs.2⟩
  · have := not_lt.1 hu
    simp only [Mesh.bottom, Mesh.top, min_eq_right this, max_eq_left this]
    exact ⟨hm hI (right_mem_Icc.2 hl) hs.2, hm (left_mem_Icc.2 hl) hI hs.1⟩

/-- Strictly inside the heights the parameter is inside the arc. -/
lemma arcParam_mem_Ioo {b : M.Arc} {t : ℝ} (ht : t ∈ Ioo (M.bottom γ b) (M.top γ b)) :
    M.arcParam γ b t ∈ Ioo (M.start b) (M.stop b) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h.arcParam_mem (Ioo_subset_Icc_self ht)
  refine ⟨lt_of_le_of_ne h1 fun e => ?_, lt_of_le_of_ne h2 fun e => ?_⟩ <;>
  · rw [← h3] at ht
    first | rw [← e] at ht | rw [e] at ht
    simp only [Mesh.bottom, Mesh.top, mem_Ioo, min_lt_iff, lt_max_iff, lt_self_iff_false,
      false_or, or_false] at ht
    linarith

/-- The sign of an arc is that of the descending ends on it. -/
lemma downSign_eq {b : M.Arc} {s : ℝ} (hs : s ∈ Ioo (M.start b) (M.stop b)) :
    downSign γ (b.1, s) = M.arcSign (M.GoesUp γ) b := by
  rcases h.strictMonoOn_or_strictAntiOn b with ⟨hu, -, hd⟩ | ⟨hu, -, hd⟩
  · simp [downSign, Mesh.arcSign, hu, heightSpeed, (hd s hs).not_gt]
  · simp [downSign, Mesh.arcSign, hu, heightSpeed, hd s hs]

/-- The parameter on an arc depends differentiably on the level. -/
lemma hasDerivAt_arcParam {b : M.Arc} {t : ℝ} (ht : t ∈ Ioo (M.bottom γ b) (M.top γ b)) :
    HasDerivAt (M.arcParam γ b) (deriv (height ∘ γ b.1) (M.arcParam γ b t))⁻¹ t := by
  have hcont : ContinuousAt (M.arcParam γ b) t := by
    have hc := (h.contDiff_height b.1).continuous.continuousOn (s := Icc (M.start b) (M.stop b))
    have hI := Ioo_subset_Icc_self ht
    rw [← h.image_Icc b] at hI
    have hcl : IsCompact (Icc (M.start b) (M.stop b)) := isCompact_Icc
    have : ContinuousOn (M.arcParam γ b) (Icc (M.bottom γ b) (M.top γ b)) := by
      rw [continuousOn_iff_isClosed]
      intro C hC
      refine ⟨(height ∘ γ b.1) '' (C ∩ Icc (M.start b) (M.stop b)),
        ((hcl.inter_left hC).image_of_continuousOn (hc.mono inter_subset_right)).isClosed, ?_⟩
      ext x
      constructor
      · rintro ⟨hxC, hx⟩
        exact ⟨⟨_, ⟨hxC, (h.arcParam_mem hx).1⟩, (h.arcParam_mem hx).2⟩, hx⟩
      · rintro ⟨⟨s, ⟨hsC, hs⟩, rfl⟩, hx⟩
        exact ⟨show M.arcParam γ b (height (γ b.1 s)) ∈ C by rwa [h.arcParam_height hs], hx⟩
    exact this.continuousAt (Icc_mem_nhds ht.1 ht.2)
  refine HasDerivAt.of_local_left_inverse hcont
    ((h.contDiff_height b.1).differentiable (by simp) _).hasDerivAt
    (h.deriv_ne (h.arcParam_mem_Ioo ht)) ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact (h.arcParam_mem (Ioo_subset_Icc_self hx)).2

/-- The rate of a pair is continuous on the levels it spans. -/
lemma continuousOn_pairRate (p : M.Pair) :
    ContinuousOn (M.pairRate γ p) (M.pairLevels γ p) := by
  refine ContinuousOn.congr ?_ fun t ht => indicator_of_mem ht _
  intro t ht
  obtain ⟨hb, hc⟩ : t ∈ Ioo (M.bottom γ p.1.1) (M.top γ p.1.1) ∧
      t ∈ Ioo (M.bottom γ p.1.2) (M.top γ p.1.2) := by
    simp only [Mesh.pairLevels, mem_Ioo, max_lt_iff, lt_min_iff] at ht
    exact ⟨⟨ht.1.1, ht.2.1⟩, ⟨ht.1.2, ht.2.2⟩⟩
  have hz : ∀ i, ContDiff ℝ ∞ (horizontal ∘ γ i) := fun i =>
    (funext fun s => horizontalCLM_apply (γ i s) :
      horizontalCLM ∘ γ i = horizontal ∘ γ i) ▸ horizontalCLM.contDiff.comp (h.smooth i)
  have hpos : ∀ b : M.Arc, t ∈ Ioo (M.bottom γ b) (M.top γ b) →
      ContinuousAt (fun x => positionAt γ (M.arcPoint γ b x)) t ∧
        ContinuousAt (fun x => branchDeriv γ (M.arcPoint γ b x)) t := fun b hb => by
    have hcp := (h.hasDerivAt_arcParam hb).continuousAt
    refine ⟨(hz b.1).continuous.continuousAt.comp hcp, ?_⟩
    refine ((contDiff_infty_iff_deriv.1 (hz b.1)).2.continuous.continuousAt.comp hcp).div
      (Complex.continuous_ofReal.continuousAt.comp
        ((contDiff_infty_iff_deriv.1 (h.contDiff_height b.1)).2.continuous.continuousAt.comp hcp))
      ?_
    exact_mod_cast h.deriv_ne (h.arcParam_mem_Ioo hb)
  refine (((hpos _ hb).2.sub (hpos _ hc).2).div ((hpos _ hb).1.sub (hpos _ hc).1)
    (sub_ne_zero.2 fun he => ?_)).continuousWithinAt
  obtain ⟨hsb, htb⟩ := h.arcParam_mem (Ioo_subset_Icc_self hb)
  obtain ⟨hsc, htc⟩ := h.arcParam_mem (Ioo_subset_Icc_self hc)
  have hγ : γ p.1.1.1 (M.arcParam γ p.1.1 t) = γ p.1.2.1 (M.arcParam γ p.1.2 t) := by
    ext j
    fin_cases j
    · exact congrArg Complex.re he
    · exact congrArg Complex.im he
    · exact htb.trans htc.symm
  obtain ⟨hi, k, hk⟩ := h.eq_imp _ _ _ _ hγ
  have hb' := h.arcParam_mem_Ioo hb
  have hc' := h.arcParam_mem_Ioo hc
  have hk0 : k = 0 := by
    have h1 := M.zero_le_start p.1.1
    have h2 := M.stop_le_one p.1.2
    have h3 := M.zero_le_start p.1.2
    have h4 := M.stop_le_one p.1.1
    have h5 : ((k : ℤ) : ℝ) < 1 := by linarith [hb'.1, hc'.2]
    have h6 : (-1 : ℝ) < k := by linarith [hb'.2, hc'.1]
    norm_cast at h5 h6; omega
  subst hk0
  obtain ⟨⟨⟨i, a⟩, ⟨i', b⟩⟩, hp⟩ := p
  obtain rfl : i = i' := hi
  rcases hp with hp | ⟨_, hp⟩
  · exact lt_irrefl i hp
  · have := M.lt_of_precedes (k := a) (l := b) (Fin.lt_def.2 hp) hb' hc'
    simp at hk
    linarith

omit h in
/-- The end arcs of a word whose letters span the levels contain the levels. -/
lemma mem_endArc {c : Fin m → M.Pair} {t : Fin m → ℝ}
    (hc : ∀ j, t j ∈ M.pairLevels γ (c j)) (e : Fin m × Bool) :
    t e.1 ∈ Ioo (M.bottom γ (M.endArc c e)) (M.top γ (M.endArc c e)) := by
  have := hc e.1
  simp only [Mesh.pairLevels, mem_Ioo, max_lt_iff, lt_min_iff] at this
  obtain ⟨j, s⟩ := e
  cases s
  exacts [⟨this.1.1, this.2.1⟩, ⟨this.1.2, this.2.2⟩]

/-- At decreasing levels spanned by a word, its chords draw the diagram of the word. -/
lemma pairingDiagram_chordOf {c : Fin m → M.Pair} {t : Fin m → ℝ} (ht : StrictAnti t)
    (hc : ∀ j, t j ∈ M.pairLevels γ (c j)) :
    pairingDiagram (fun j => M.chordOf γ (c j) (t j)) =
      pairingDiagram (M.wordPairing (M.GoesUp γ) c) := by
  have he : ∀ e, endpoints (fun j => M.chordOf γ (c j) (t j)) e =
      M.arcPoint γ (M.endArc c e) (t e.1) := fun e => by
    obtain ⟨j, s⟩ := e; cases s <;> rfl
  have hw := M.wordPairing_injective (M.GoesUp γ) c
  have key : ∀ e e', (endpoints (M.wordPairing (M.GoesUp γ) c) e).1 =
        (endpoints (M.wordPairing (M.GoesUp γ) c) e').1 →
      (endpoints (M.wordPairing (M.GoesUp γ) c) e).2 <
        (endpoints (M.wordPairing (M.GoesUp γ) c) e').2 →
      (endpoints (fun j => M.chordOf γ (c j) (t j)) e).2 <
        (endpoints (fun j => M.chordOf γ (c j) (t j)) e').2 := by
    intro e e' h1 h2
    rw [M.endpoints_wordPairing, M.endpoints_wordPairing] at h1 h2
    rw [he, he]
    have hm := mem_endArc hc e
    have hm' := mem_endArc hc e'
    generalize M.endArc c e = b at *
    generalize M.endArc c e' = b' at *
    obtain ⟨i, k⟩ := b
    obtain ⟨i', l⟩ := b'
    obtain rfl : i = i' := h1
    rcases lt_trichotomy k l with hkl | rfl | hkl
    · exact M.lt_of_precedes hkl (h.arcParam_mem_Ioo hm) (h.arcParam_mem_Ioo hm')
    · obtain ⟨hs, hts⟩ := h.arcParam_mem (Ioo_subset_Icc_self hm)
      obtain ⟨hs', hts'⟩ := h.arcParam_mem (Ioo_subset_Icc_self hm')
      show M.arcParam γ ⟨i, k⟩ (t e.1) < M.arcParam γ ⟨i, k⟩ (t e'.1)
      rcases h.strictMonoOn_or_strictAntiOn ⟨i, k⟩ with ⟨hu, hmo, -⟩ | ⟨hu, hmo, -⟩
      · refine (hmo.lt_iff_lt hs hs').1 ?_
        simp only [Function.comp_apply]
        rw [hts, hts']
        exact ht (by simpa [hu] using (M.wordPoint_lt_iff _ _ _ _).1 h2)
      · refine (hmo.lt_iff_gt hs' hs).1 ?_
        simp only [Function.comp_apply]
        rw [hts, hts']
        exact ht (by simpa [hu] using (M.wordPoint_lt_iff _ _ _ _).1 h2)
    · exact absurd h2 (M.lt_of_precedes hkl (M.wordPoint_mem ..) (M.wordPoint_mem ..)).not_gt
  refine pairingDiagram_congr hw ?_ (fun e => ?_) key
  · intro e e' hee
    by_contra hne
    have h1 : (endpoints (M.wordPairing (M.GoesUp γ) c) e).1 =
        (endpoints (M.wordPairing (M.GoesUp γ) c) e').1 := by
      rw [he, he] at hee
      rw [M.endpoints_wordPairing, M.endpoints_wordPairing]
      have h0 := congrArg Prod.fst hee
      exact h0
    rcases lt_trichotomy (endpoints (M.wordPairing (M.GoesUp γ) c) e).2
      (endpoints (M.wordPairing (M.GoesUp γ) c) e').2 with h2 | h2 | h2
    · exact (key e e' h1 h2).ne (congrArg Prod.snd hee)
    · exact hne (hw (Prod.ext h1 h2))
    · exact (key e' e h1.symm h2).ne' (congrArg Prod.snd hee)
  · rw [he, M.endpoints_wordPairing]; rfl

/-- A point of a level is inside exactly the arc over which it lies. -/
lemma exists_arcPoint {t : ℝ} (ht : t ∈ levels γ) {a : Fin n × ℝ}
    (ha : a.2 ∈ Ico (0 : ℝ) 1) (hat : heightAt γ a = t) :
    ∃ b : M.Arc, t ∈ Ioo (M.bottom γ b) (M.top γ b) ∧ M.arcPoint γ b t = a := by
  obtain ⟨k, hk⟩ := M.exists_mem_Ioo (i := a.1) ha fun k hk =>
    ht.2 a hat ((h.critical a.1 a.2 (Ico_subset_Icc_self ha)).2 ⟨k, hk⟩)
  have hat' : height (γ a.1 a.2) = t := hat
  refine ⟨⟨a.1, k⟩, hat' ▸ h.height_mem_Ioo hk, Prod.ext rfl ?_⟩
  show M.arcParam γ ⟨a.1, k⟩ t = a.2
  rw [← hat', h.arcParam_height (b := ⟨a.1, k⟩) (Ioo_subset_Icc_self hk)]

/-- The chords at a level are those of the pairs of arcs spanning it. -/
lemma bijOn_chordOf {t : ℝ} (ht : t ∈ levels γ) :
    BijOn (fun p => M.chordOf γ p t) {p | t ∈ M.pairLevels γ p} (chordsAt γ t) := by
  have hsplit : ∀ p : M.Pair, t ∈ M.pairLevels γ p →
      t ∈ Ioo (M.bottom γ p.1.1) (M.top γ p.1.1) ∧
        t ∈ Ioo (M.bottom γ p.1.2) (M.top γ p.1.2) := fun p hp => by
    simp only [Mesh.pairLevels, mem_Ioo, max_lt_iff, lt_min_iff] at hp
    exact ⟨⟨hp.1.1, hp.2.1⟩, hp.1.2, hp.2.2⟩
  have harc : ∀ b b' : M.Arc, t ∈ Ioo (M.bottom γ b) (M.top γ b) →
      t ∈ Ioo (M.bottom γ b') (M.top γ b') → M.arcPoint γ b t = M.arcPoint γ b' t → b = b' := by
    rintro ⟨i, k⟩ ⟨i', l⟩ hb hb' he
    obtain rfl : i = i' := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    rcases lt_trichotomy k l with hkl | rfl | hkl
    · exact absurd h2 (M.lt_of_precedes hkl (h.arcParam_mem_Ioo hb) (h.arcParam_mem_Ioo hb')).ne
    · rfl
    · exact absurd h2 (M.lt_of_precedes hkl (h.arcParam_mem_Ioo hb') (h.arcParam_mem_Ioo hb)).ne'
  refine ⟨fun p hp => ?_, fun p hp q hq he => ?_, fun c hc => ?_⟩
  · obtain ⟨hb, hc⟩ := hsplit p hp
    have hI : ∀ b : M.Arc, t ∈ Ioo (M.bottom γ b) (M.top γ b) →
        (M.arcPoint γ b t).2 ∈ Ico (0 : ℝ) 1 := fun b hb =>
      ⟨(M.zero_le_start b).trans (h.arcParam_mem_Ioo hb).1.le,
        (h.arcParam_mem_Ioo hb).2.trans_le (M.stop_le_one b)⟩
    refine ⟨hI _ hb, hI _ hc, (h.arcParam_mem (Ioo_subset_Icc_self hb)).2,
      (h.arcParam_mem (Ioo_subset_Icc_self hc)).2, ?_⟩
    clear hp
    obtain ⟨⟨⟨i, a⟩, ⟨i', b⟩⟩, hp'⟩ := p
    rcases hp' with hp' | ⟨hii, hp'⟩
    · exact .inl hp'
    · obtain rfl : i = i' := hii
      exact .inr ⟨rfl, M.lt_of_precedes (Fin.lt_def.2 hp') (h.arcParam_mem_Ioo hb)
        (h.arcParam_mem_Ioo hc)⟩
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
    exact Subtype.ext (Prod.ext (harc _ _ (hsplit p hp).1 (hsplit q hq).1 e1)
      (harc _ _ (hsplit p hp).2 (hsplit q hq).2 e2))
  · obtain ⟨h1, h2, e1, e2, ho⟩ := hc
    obtain ⟨a, ha, hca⟩ := h.exists_arcPoint ht h1 e1
    obtain ⟨b, hb, hcb⟩ := h.exists_arcPoint ht h2 e2
    have hp : M.Precedes a b := by
      have hne : a ≠ b := fun e => by
        have : c.1 = c.2 := by rw [← hca, ← hcb, e]
        rcases ho with ho | ⟨-, ho⟩ <;> simp [this] at ho
      refine (M.precedes_or hne).resolve_right fun hba => ?_
      rw [← hca, ← hcb] at ho
      obtain ⟨i, k⟩ := a
      obtain ⟨i', l⟩ := b
      rcases hba with hba | ⟨rfl, hba⟩
      · rcases ho with ho | ⟨ho, -⟩
        · exact lt_asymm hba ho
        · exact hba.ne ho.symm
      · rcases ho with ho | ⟨-, ho⟩
        · exact lt_irrefl _ ho
        · exact lt_asymm ho
            (M.lt_of_precedes (Fin.lt_def.2 hba) (h.arcParam_mem_Ioo hb) (h.arcParam_mem_Ioo ha))
    refine ⟨⟨(a, b), hp⟩, ?_, Prod.ext hca hcb⟩
    show t ∈ Ioo _ _
    exact ⟨max_lt ha.1 hb.1, lt_min ha.2 hb.2⟩

/-- On the simplex of levels the integrand is a sum over words in pairs of arcs. -/
theorem integrand_eq {t : Fin m → ℝ} (ht : t ∈ simplex γ m) :
    integrand γ m t = ∑ c : Fin m → M.Pair,
      (∏ j, M.pairRate γ (c j) (t j)) • M.wordClass (M.GoesUp γ) c := by
  classical
  obtain ⟨hanti, hlev⟩ := ht
  set C := Finset.univ.filter fun c : Fin m → M.Pair => ∀ j, t j ∈ M.pairLevels γ (c j)
  rw [← Finset.sum_subset (Finset.subset_univ C) fun c _ hc => ?_]
  swap
  · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hc
    obtain ⟨j, hj⟩ := hc
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj _), zero_smul]
  rw [integrand, ← finsum_mem_coe_finset]
  have hC : ∀ c ∈ (C : Set (Fin m → M.Pair)), ∀ j, t j ∈ M.pairLevels γ (c j) :=
    fun c hc => (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
  refine (finsum_mem_eq_of_bijOn (t := pairings γ t)
    (fun (c : Fin m → M.Pair) j => M.chordOf γ (c j) (t j))
    ⟨fun c hc j => (h.bijOn_chordOf (hlev j)).mapsTo (hC c hc j),
      fun c hc d hd he => funext fun j => (h.bijOn_chordOf (hlev j)).injOn
        (hC c hc j) (hC d hd j) (congrFun he j),
      fun P hP => ?_⟩ fun c hc => ?_).symm
  · choose c hc hcP using fun j => (h.bijOn_chordOf (hlev j)).surjOn (hP j)
    exact ⟨c, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩), funext hcP⟩
  · have hc' := (Finset.mem_filter.1 hc).2
    rw [h.pairingDiagram_chordOf hanti hc', Mesh.wordClass, smul_smul, pairingWeight,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj := hc' j
    rw [Mesh.pairRate, indicator_of_mem hj]
    simp only [Mesh.pairLevels, mem_Ioo, max_lt_iff, lt_min_iff] at hj
    simp only [Mesh.chordOf, Mesh.arcPoint]
    rw [h.downSign_eq (h.arcParam_mem_Ioo ⟨hj.1.1, hj.2.1⟩),
      h.downSign_eq (h.arcParam_mem_Ioo ⟨hj.1.2, hj.2.2⟩)]
    ring

end IsCriticalMesh

/-- The rotation of the parameter by `c`. -/
def shiftReparam (c : ℝ) : CircleReparam where
  toFun t := t + c
  smooth := contDiff_id.add contDiff_const
  deriv_pos t := by simp
  map_add_one t := by ring

/-- A component of a Morse link has a critical parameter. -/
lemma IsMorseCurves.exists_critical {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsMorseCurves γ) (i : Fin n) : ∃ c, deriv (height ∘ γ i) c = 0 := by
  have hc : Continuous (height ∘ γ i) := (contDiff_euclidean.1 (h.smooth i) 2).continuous
  have he : height (γ i 0) = height (γ i 1) := by rw [← h.periodic i 0, zero_add]
  obtain ⟨c, -, hc0⟩ := exists_deriv_eq_zero zero_lt_one hc.continuousOn he
  exact ⟨c, hc0⟩

/-- After rotating its circles a Morse link has a critical mesh. -/
theorem exists_isCriticalMesh_reparam {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsMorseCurves γ) :
    ∃ (φ : Fin n → CircleReparam) (M : Mesh n), IsCriticalMesh M (reparamCurves φ γ) := by
  classical
  choose c hc using h.exists_critical
  set φ : Fin n → CircleReparam := fun i => shiftReparam (c i)
  set η := reparamCurves φ γ
  have hη : ∀ i, η i = fun t => γ i (t + c i) := fun i => rfl
  have hd : ∀ i, deriv (height ∘ η i) = fun t => deriv (height ∘ γ i) (t + c i) := fun i => by
    funext t
    exact deriv_comp_add_const (f := height ∘ γ i) (c i) t
  have hη' : IsMorseCurves η := by
    refine ⟨⟨fun i => (h.smooth i).comp (φ i).smooth, fun i t => ?_, fun i t => ?_,
      fun i j s t he => ?_⟩, fun i t => ?_⟩
    · show γ i (t + 1 + c i) = γ i (t + c i)
      rw [add_right_comm]; exact h.periodic i _
    · rw [hη, deriv_comp_add_const]; exact h.deriv_ne_zero i _
    · obtain ⟨rfl, k, hk⟩ := h.eq_imp i j _ _ he
      refine ⟨rfl, k, ?_⟩
      simp only [φ, shiftReparam] at hk
      linarith
    · rw [hd, deriv_comp_add_const (f := deriv (height ∘ γ i))]
      exact h.morse i _
  have hfin : ∀ i, {s ∈ Icc (0 : ℝ) 1 | deriv (height ∘ η i) s = 0}.Finite := fun i =>
    ((Link.IsMorse.finite_criticalPoints hη'.isMorse_toLink i).insert 1).subset fun s hs => by
      rcases hs.1.2.lt_or_eq with hlt | rfl
      · exact .inr ⟨⟨hs.1.1, hlt⟩, hs.2⟩
      · exact .inl rfl
  set S := fun i => (hfin i).toFinset
  have h0 : ∀ i, (0 : ℝ) ∈ S i := fun i => (hfin i).mem_toFinset.2
    ⟨left_mem_Icc.2 zero_le_one, by rw [hd]; simpa using hc i⟩
  have h1 : ∀ i, (1 : ℝ) ∈ S i := fun i => (hfin i).mem_toFinset.2
    ⟨right_mem_Icc.2 zero_le_one, by
      rw [hd]
      show deriv (height ∘ γ i) (1 + c i) = 0
      rw [add_comm, periodic_deriv ((h.periodic i).comp height)]
      exact hc i⟩
  have hcard : ∀ i, (S i).card - 1 + 1 = (S i).card := fun i =>
    Nat.sub_add_cancel (Finset.card_pos.2 ⟨0, h0 i⟩)
  set e := fun i => (S i).orderEmbOfFin (hcard i).symm
  refine ⟨φ, ⟨fun i => (S i).card - 1, fun i k => e i k, fun i => (e i).strictMono,
    fun i => ?_, fun i => ?_⟩, hη', fun i s hs => ?_⟩
  · simp only [e]
    rw [show (0 : Fin ((S i).card - 1 + 1)) = ⟨0, Nat.succ_pos _⟩ from rfl,
      Finset.orderEmbOfFin_zero _ (Nat.succ_pos _)]
    exact le_antisymm (Finset.min'_le _ _ (h0 i))
      (Finset.le_min' _ _ _ fun y hy => ((hfin i).mem_toFinset.1 hy).1.1)
  · simp only [e]
    rw [show Fin.last ((S i).card - 1) = ⟨(S i).card - 1 + 1 - 1, by omega⟩ from
      Fin.ext (by simp), Finset.orderEmbOfFin_last _ (Nat.succ_pos _)]
    exact le_antisymm (Finset.max'_le _ _ _ fun y hy => ((hfin i).mem_toFinset.1 hy).1.2)
      (Finset.le_max' _ _ (h1 i))
  · have hr : Set.range (e i) = S i := Finset.range_orderEmbOfFin _ _
    rw [show (∃ k, e i k = s) ↔ s ∈ S i by rw [← Finset.mem_coe, ← hr]; rfl]
    exact ⟨fun h' => (hfin i).mem_toFinset.2 ⟨hs, h'⟩, fun h' => ((hfin i).mem_toFinset.1 h').2⟩

end Canon.Kontsevich
