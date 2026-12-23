/-
Weight paths of U_q(sp_4) and their local reductions by webs.
-/
import Canon.Lemmas.Skein.Spider.B2.Model
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Ring.Int

/-!
# Weight paths and their reductions

A list of labels is a weight path when its partial weights are dominant and a zero weight label
only follows a weight with positive first coordinate.  A path to zero has two neighbouring labels,
the first highest and the second not, which a small web produces from a smaller path.

* `Skein.B2.wt`, `Skein.B2.Fits`: weights and paths.
* `Skein.B2.InCone`, `Skein.B2.Below`, `Skein.B2.potential`: the dominance order.
* `Skein.B2.rules`: the reductions with their webs; `Skein.B2.exists_rule`.
-/

namespace Skein.B2

open PlanarWebSignature

/-- The weight of a label in fundamental weights. -/
def wt (a : Label) : ℤ × ℤ :=
  (labelWeight a 0, labelWeight a 1)

/-- The total weight of a list of labels. -/
def wsum (π : List Label) : ℤ × ℤ :=
  (π.map wt).sum

/-- The total weight of a concatenation. -/
@[simp] theorem wsum_append (a b : List Label) : wsum (a ++ b) = wsum a + wsum b := by
  simp [wsum]

/-- Different labels have different weights. -/
theorem wt_injective : Function.Injective wt := by decide

/-- The strand of a label. -/
def strandOf (a : Label) : Strand :=
  if a.val < 4 then .single else .double

/-- A label is allowed exactly on its strand. -/
theorem allowed_iff {c : Strand} {a : Label} : Allowed c a ↔ strandOf a = c := by
  revert a
  cases c <;> decide

/-- The word of a list of labels. -/
abbrev strands (π : List Label) : List Strand := π.map strandOf

/-- A list of labels is a state exactly of its word. -/
theorem forall₂_allowed_iff {x : List Strand} {π : List Label} :
    List.Forall₂ Allowed x π ↔ strands π = x := by
  induction π generalizing x with
  | nil => cases x <;> simp
  | cons a π ih => cases x <;> simp [allowed_iff, ih]

/-- The path from `w` with steps `π` stays dominant and ends at `t`; the zero weight step needs a
positive first coordinate. -/
def Fits : ℤ × ℤ → List Label → ℤ × ℤ → Prop
  | w, [], t => w = t
  | w, e :: π, t => 0 ≤ w + wt e ∧ (e = 6 → 0 < w.1) ∧ Fits (w + wt e) π t

/-- A path is cut into two paths. -/
theorem fits_append {w t : ℤ × ℤ} {a b : List Label} :
    Fits w (a ++ b) t ↔ ∃ m, Fits w a m ∧ Fits m b t := by
  induction a generalizing w with
  | nil => simp [Fits]
  | cons e a ih => simp [Fits, ih, and_assoc]

/-- A path ends in the chamber. -/
theorem Fits.nonneg {w t : ℤ × ℤ} {a : List Label} (h : Fits w a t) (hw : 0 ≤ w) : 0 ≤ t := by
  induction a generalizing w with
  | nil => exact h ▸ hw
  | cons e a ih => exact ih h.2.2 h.1

/-- The cone spanned by the positive roots, in fundamental weights. -/
def InCone (d : ℤ × ℤ) : Prop :=
  0 ≤ d.1 + d.2 ∧ 0 ≤ d.1 + 2 * d.2

instance : DecidablePred InCone := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The cone is closed under sums. -/
theorem InCone.add {d d' : ℤ × ℤ} (h : InCone d) (h' : InCone d') : InCone (d + d') := by
  simp only [InCone, Prod.fst_add, Prod.snd_add] at *
  omega

/-- A height that is positive on the cone away from the origin. -/
def height (d : ℤ × ℤ) : ℤ :=
  2 * d.1 + 3 * d.2

/-- The height is additive. -/
theorem height_add (d d' : ℤ × ℤ) : height (d + d') = height d + height d' := by
  simp only [height, Prod.fst_add, Prod.snd_add]
  ring

/-- The cone is where the height is not negative, zero only at the origin. -/
theorem InCone.height_pos {d : ℤ × ℤ} (h : InCone d) :
    0 ≤ height d ∧ (height d = 0 → d = 0) := by
  obtain ⟨a, b⟩ := d
  simp only [InCone, height, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at *
  omega

/-- From the difference `d` on, the second path stays below the first. -/
def Below : ℤ × ℤ → List Label → List Label → Prop
  | d, [], [] => InCone d
  | d, e :: π, f :: τ => InCone d ∧ Below (d + wt e - wt f) π τ
  | _, _, _ => False

/-- A path below starts below. -/
theorem Below.inCone {d : ℤ × ℤ} {π τ : List Label} (h : Below d π τ) : InCone d := by
  cases π <;> cases τ <;> first | exact h | exact h.1 | exact h.elim

/-- A path below has the same length. -/
theorem Below.length_eq {d : ℤ × ℤ} {π τ : List Label} (h : Below d π τ) :
    π.length = τ.length := by
  induction π generalizing d τ with
  | nil => cases τ <;> first | rfl | exact h.elim
  | cons e π ih => cases τ <;> first | exact h.elim | exact congrArg (· + 1) (ih h.2)

/-- The order on paths is read in two stages. -/
theorem below_append {d : ℤ × ℤ} {a a' : List Label} (b b' : List Label)
    (hl : a.length = a'.length) :
    Below d (a ++ b) (a' ++ b') ↔ Below d a a' ∧ Below (d + wsum a - wsum a') b b' := by
  induction a generalizing d a' with
  | nil =>
    obtain rfl : a' = [] := List.eq_nil_of_length_eq_zero hl.symm
    simpa [wsum, Below] using fun h : Below d b b' => h.inCone
  | cons e a ih =>
    obtain _ | ⟨f, a'⟩ := a'
    · simp at hl
    · have hl' : a.length = a'.length := by simpa using hl
      have hd : d + wt e - wt f + wsum a - wsum a' = d + wsum (e :: a) - wsum (f :: a') := by
        simp only [wsum, List.map_cons, List.sum_cons]
        abel
      simp [Below, ih hl', and_assoc, hd]

/-- The sum of the heights along a path. -/
def potential : ℤ × ℤ → List Label → ℤ
  | _, [] => 0
  | w, e :: π => height (w + wt e) + potential (w + wt e) π

/-- The potential of a composite path. -/
theorem potential_append (w : ℤ × ℤ) (a b : List Label) :
    potential w (a ++ b) = potential w a + potential (w + wsum a) b := by
  induction a generalizing w with
  | nil => simp [potential, wsum]
  | cons e a ih =>
    simp only [List.cons_append, potential, ih, wsum, List.map_cons, List.sum_cons, add_assoc]

/-- The potential of a path in the chamber is not negative. -/
theorem Fits.potential_nonneg {w t : ℤ × ℤ} {a : List Label} (h : Fits w a t) :
    0 ≤ potential w a := by
  induction a generalizing w with
  | nil => exact le_rfl
  | cons e a ih =>
    have h₁ := Prod.le_def.1 h.1
    have h₂ := ih h.2.2
    simp only [potential, height, Prod.fst_zero, Prod.snd_zero] at *
    omega

/-- A path strictly below has smaller potential. -/
theorem Below.potential_lt {π τ : List Label} {d w : ℤ × ℤ} (h : Below d π τ) :
    potential w τ ≤ potential (w + d) π ∧
      (potential w τ = potential (w + d) π → π ≠ [] → d = 0 → π = τ) := by
  induction π generalizing d w τ with
  | nil => cases τ <;> first | exact h.elim | simp [potential]
  | cons e π ih =>
    obtain _ | ⟨f, τ⟩ := τ
    · exact h.elim
    obtain ⟨hd, hb⟩ := h
    have h₁ := hb.inCone.height_pos
    have h₂ := ih (w := w + wt f) hb
    have he : w + wt f + (d + wt e - wt f) = w + d + wt e := by abel
    rw [he] at h₂
    have hh : height (w + d + wt e) = height (w + wt f) + height (d + wt e - wt f) := by
      rw [← height_add, he]
    simp only [potential]
    refine ⟨by omega, fun hp _ hd0 => ?_⟩
    have hef : d + wt e - wt f = 0 := h₁.2 (by omega)
    have hef' : e = f := wt_injective (by simpa [hd0, sub_eq_zero] using hef)
    subst hef'
    rcases eq_or_ne π [] with rfl | hπ
    · cases τ with
      | nil => rfl
      | cons _ _ => exact hb.elim
    · exact congrArg (e :: ·) (h₂.2 (by omega) hπ hef)

/-- The fork of a double strand. -/
def forkDouble : List signature.Layer :=
  [([], .vertex 0, [.double]), ([.single, .single], .cap .double, [])]

/-- The fork of a single strand with the double strand on the right. -/
def forkRightLayers : List signature.Layer :=
  [([], .vertex 1, [.single]), ([.single, .double], .cap .single, [])]

/-- The fork of a single strand with the double strand on the left. -/
def forkLeftLayers : List signature.Layer :=
  [([], .vertex 2, [.single]), ([.double, .single], .cap .single, [])]

/-- The merge of two single strands. -/
def merge : List signature.Layer :=
  [([], .vertex 2, [.single, .single]), ([.double, .single], .cap .single, [.single]),
    ([.double], .cap .single, [])]

/-- A local reduction: the smaller states, the larger states, and the web between their words. -/
abbrev Rule := List Label × List Label × List signature.Layer

/-- The local reductions. -/
def rules : List Rule :=
  [([], [0, 3], [([], .cup .single, [])]), ([], [4, 8], [([], .cup .double, [])]),
    ([4], [0, 1], forkDouble), ([5], [0, 2], forkDouble), ([0], [0, 6], forkRightLayers),
    ([1], [0, 7], forkRightLayers), ([2], [0, 8], forkRightLayers), ([0], [4, 2], forkLeftLayers),
    ([1], [4, 3], forkLeftLayers),
    ([5, 0], [0, 5],
      whiskLayers [] [Strand.single] forkDouble ++ whiskLayers [Strand.single] [] merge),
    ([1, 4], [4, 1],
      whiskLayers [Strand.single] [] forkDouble ++ whiskLayers [] [Strand.single] merge),
    ([0, 0], [4, 5],
      whiskLayers [] [Strand.single] forkLeftLayers ++ whiskLayers [Strand.double] [] merge),
    ([1, 0], [4, 6],
      whiskLayers [] [Strand.single] forkLeftLayers ++ whiskLayers [Strand.double] [] merge),
    ([1, 1], [4, 7],
      whiskLayers [] [Strand.single] forkLeftLayers ++ whiskLayers [Strand.double] [] merge)]

/-- The word reached by a list of layers, if the layers fit. -/
def runWord : List Strand → List signature.Layer → Option (List Strand)
  | s, [] => some s
  | s, x :: d =>
      if x.1 ++ Piece.dom (S := signature) x.2.1 ++ x.2.2 = s then
        runWord (x.1 ++ Piece.cod (S := signature) x.2.1 ++ x.2.2) d
      else none

/-- Layers that fit make a web. -/
theorem isWeb_of_runWord : ∀ {s t : List Strand} {d : List signature.Layer},
    runWord s d = some t → signature.IsWeb s t d
  | s, t, [], h => by
    obtain rfl := Option.some.inj h
    exact PresentedBicategory.isDiag_nil_iff.2 rfl
  | s, t, x :: d, h => by
    simp only [runWord] at h
    split at h
    · next he => exact ⟨rfl, rfl, he.symm, isWeb_of_runWord h⟩
    · simp at h

/-- The web of a reduction joins the words of its states. -/
theorem runWord_rules : ∀ r ∈ rules, runWord (strands r.1) r.2.2 = some (strands r.2.1) := by
  decide +kernel

/-- The states produced by the web of a reduction keep the total weight and begin below the
larger state; the larger state only comes from the smaller one or from states that are not below
it. -/
theorem rules_support : ∀ r ∈ rules, ∀ τ ∈ stateList (strands r.1), ∀ o ∈ evalMono r.2.2 τ,
    wsum o.2 = wsum τ ∧ InCone (wt (r.2.1.headD 0) - wt (o.2.headD 0)) ∧ o.2.length = 2 ∧
      (o.2 = r.2.1 → τ = r.1 ∨ ¬ InCone (wt (r.1.headD 0) - wt (τ.headD 0))) := by
  decide +kernel

/-- The web of a reduction produces the larger state from the smaller one with a unit weight. -/
theorem rules_coeff : ∀ r ∈ rules, ∃ m : Mono,
    ((evalMono r.2.2 r.1).filter fun o => o.2 = r.2.1).map Prod.fst = [m] ∧
      (m.c = 1 ∨ m.c = -1) := by
  have h : ∀ r ∈ rules,
      let l := ((evalMono r.2.2 r.1).filter fun o => o.2 = r.2.1).map Prod.fst
      l.length = 1 ∧ ∀ m ∈ l, m.c = 1 ∨ m.c = -1 := by decide +kernel
  intro r hr
  obtain ⟨h₁, h₂⟩ := h r hr
  obtain ⟨m, hm⟩ := List.length_eq_one_iff.1 h₁
  exact ⟨m, hm, h₂ m (hm ▸ List.mem_singleton_self m)⟩

/-- The larger states of a reduction are two and keep the weight. -/
theorem rules_out : ∀ r ∈ rules, r.2.1.length = 2 ∧ wsum r.1 = wsum r.2.1 ∧ r.1.length ≤ 2 := by
  decide +kernel

/-- The smaller path of a reduction is a path. -/
theorem rules_fits {r : Rule} (hr : r ∈ rules) {w t : ℤ × ℤ} (hw : 0 ≤ w)
    (hf : Fits w r.2.1 t) : Fits w r.1 t := by
  obtain ⟨w₁, w₂⟩ := w
  obtain ⟨t₁, t₂⟩ := t
  fin_cases hr <;>
    simp [Fits, wt, labelWeight, Prod.le_def, Prod.ext_iff] at hw hf ⊢ <;> omega

/-- The smaller path is shorter, or has fewer double strands, or a smaller potential. -/
theorem rules_smaller {r : Rule} (hr : r ∈ rules) (w : ℤ × ℤ) :
    r.1.length < r.2.1.length ∨ r.1.length = r.2.1.length ∧
      ((strands r.1).count .double < (strands r.2.1).count .double ∨
        (strands r.1).count .double = (strands r.2.1).count .double ∧
          potential w r.1 < potential w r.2.1) := by
  obtain ⟨w₁, w₂⟩ := w
  fin_cases hr <;>
    (simp [strands, strandOf, potential, height, wt, labelWeight]; try omega)

/-- A highest label followed by a lower one ends a reduction. -/
theorem exists_rule_pair : ∀ e ∈ [(0 : Label), 4], ∀ f : Label, f ≠ 0 → f ≠ 4 →
    ∃ r ∈ rules, r.2.1 = [e, f] := by
  decide +kernel

/-- A highest label followed by a path to zero has a reduction after it. -/
theorem exists_rule_cons {π : List Label} {w : ℤ × ℤ} {e : Label} (he : e ∈ [(0 : Label), 4])
    (hw : 0 ≤ w) (hf : Fits w (e :: π) 0) :
    ∃ u v, ∃ r ∈ rules, e :: π = u ++ r.2.1 ++ v := by
  induction π generalizing w e with
  | nil =>
    obtain ⟨w₁, w₂⟩ := w
    fin_cases he <;>
      simp [Fits, wt, labelWeight, Prod.le_def, Prod.ext_iff] at hf hw <;> omega
  | cons f π ih =>
    by_cases hb : f ∈ [(0 : Label), 4]
    · obtain ⟨u, v, r, hr, h⟩ := ih hb hf.1 hf.2.2
      exact ⟨e :: u, v, r, hr, by simp [h]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
      obtain ⟨r, hr, h⟩ := exists_rule_pair e he f hb.1 hb.2
      exact ⟨[], π, r, hr, by simp [h]⟩

/-- A path to zero with steps has a reduction. -/
theorem exists_rule {π : List Label} (hπ : π ≠ []) (hf : Fits 0 π 0) :
    ∃ u v, ∃ r ∈ rules, π = u ++ r.2.1 ++ v := by
  obtain _ | ⟨e, π⟩ := π
  · exact absurd rfl hπ
  · refine exists_rule_cons ?_ le_rfl hf
    have h := hf.1
    have h' := hf.2.1
    fin_cases e <;> simp_all [wt, labelWeight, Prod.le_def]

end Skein.B2
