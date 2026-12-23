/-
The state sums of non-elliptic A2 webs are independent.
-/
import Canon.Lemmas.Skein.Spider.A2.Bridge
import Canon.Lemmas.Skein.Spider.A2.QWeights
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Linarith

/-!
# Independence of the non-elliptic webs

The state sum of a non-elliptic web has a nonzero coefficient at its path and otherwise only
states below it. The sum of the heights along a path grows with this order, so the state sums are
triangular.

## Main definitions

* `Skein.A2Layers.webState`: the state sum of a class of webs.
* `Skein.A2Layers.pathOf`: the path of a non-elliptic class.
* `Skein.A2Layers.score`: the signed sum of the heights along a path.

## Main results

* `Skein.A2Layers.pathOf_bijective`: non-elliptic classes correspond to returning paths.
* `Skein.A2Layers.linearIndependent_webState`: their state sums are independent.
-/

noncomputable section

namespace Skein.A2Layers

open Finsupp PlanarWebSignature

/-- The height of a weight. -/
def height (w : ℤ × ℤ) : ℤ :=
  w.1 + w.2

/-- The signed sum of the heights along a path, up to the first one. -/
def score : List End → ℤ
  | [] => 0
  | e :: π => (π.length + 1) * height (weight e) + score π

/-- Going down in the order lowers the score, unless nothing moves. -/
theorem Below.score_le {d : ℤ × ℤ} {π τ : List End} (h : Below d π τ)
    (hl : letters π = letters τ) :
    0 ≤ (π.length + 1) * height d + score π - score τ ∧
      ((π.length + 1) * height d + score π - score τ = 0 → d = 0 ∧ π = τ) := by
  induction π generalizing d τ with
  | nil =>
    obtain rfl : τ = [] := List.map_eq_nil_iff.1 hl.symm
    obtain ⟨a, b⟩ := d
    obtain ⟨h₁, h₂⟩ : InCone (a, b) := h
    simp only [List.length_nil, height, score, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
      and_true] at h₁ h₂ ⊢
    omega
  | cons e π ih =>
    obtain _ | ⟨f, τ⟩ := τ
    · simp at hl
    obtain ⟨hd, h'⟩ := h
    simp only [List.map_cons, List.cons.injEq] at hl
    obtain ⟨ih₁, ih₂⟩ := ih h' hl.2
    have hlen : (τ.length : ℤ) = π.length := by
      have := congrArg List.length hl.2
      simp only [List.length_map] at this
      exact_mod_cast this.symm
    have hsplit : ((e :: π).length + 1 : ℤ) * height d + score (e :: π) - score (f :: τ) =
        height d + ((π.length + 1) * height (d + weight e - weight f) + score π - score τ) := by
      simp only [score, height, List.length_cons, Nat.cast_add, Nat.cast_one, hlen, Prod.fst_add,
        Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      ring
    obtain ⟨a, b⟩ := d
    obtain ⟨h₁, h₂⟩ := hd
    have hnn : 0 ≤ height (a, b) := by
      simp only [height] at h₁ h₂ ⊢
      omega
    rw [hsplit]
    refine ⟨add_nonneg hnn ih₁, fun h0 => ?_⟩
    obtain ⟨h0', rfl⟩ := ih₂ (by linarith)
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by
      have : height (a, b) = 0 := by linarith
      simp only [height] at h₁ h₂ this
      omega
    obtain ⟨x, i⟩ := e
    obtain ⟨y, j⟩ := f
    obtain rfl : x = y := hl.1
    refine ⟨rfl, ?_⟩
    rw [Prod.mk_zero_zero, zero_add, sub_eq_zero] at h0'
    cases x <;> fin_cases i <;> fin_cases j <;> first | rfl | simp [weight] at h0'

variable {K : Type*} [CommRing K] (q : Kˣ) {s : List A2.signature.Colour}

/-- The state sum of a class of webs from the empty word. -/
def webState (c : A2.signature.WebClass [] s) : List End →₀ K :=
  Quot.lift (fun d : A2.signature.Web [] s => amp (qWeights q) (strip d.1) (single [] 1))
    (fun _ _ h => (iso_of_isotopic (.rel _ _ h)).amp_eq _ rfl) c

/-- The state sum of the class of a web. -/
theorem webState_mk (d : A2.signature.Web [] s) :
    webState q (Quot.mk _ d) = amp (qWeights q) (strip d.1) (single [] 1) :=
  rfl

/-- The returning paths with the letters of a word. -/
abbrev WordPath (s : List A2.signature.Colour) : Type :=
  {π : List End // letters π = ups s ∧ Fits 0 π 0}

/-- A non-elliptic class has a path with a grown web in it. -/
theorem exists_path_of_class (c : {c : A2.signature.WebClass [] s // A2.IsNonElliptic c}) :
    ∃ π : WordPath s, ∃ d g, Quot.mk _ d = c.1 ∧ Grow π.1 g ∧ Iso [] (strip d.1) g := by
  obtain ⟨c, hc⟩ := c
  induction c using Quot.ind with
  | mk d =>
    obtain ⟨π, g, hg, hi⟩ := (isNonElliptic_iff d).1 hc
    have h : exec [] (strip d.1) = some (ups s) := exec_strip d.2
    rw [hi.exec_eq, hg.exec_eq] at h
    exact ⟨⟨π, Option.some.inj h, hg.fits⟩, d, g, rfl, hg, hi⟩

/-- The path of a non-elliptic class. -/
def pathOf (c : {c : A2.signature.WebClass [] s // A2.IsNonElliptic c}) : WordPath s :=
  (exists_path_of_class c).choose

/-- Non-elliptic classes correspond to returning paths. -/
theorem pathOf_bijective : Function.Bijective (pathOf (s := s)) := by
  refine ⟨fun c c' h => ?_, fun π => ?_⟩
  · obtain ⟨d, g, hd, hg, hi⟩ := (exists_path_of_class c).choose_spec
    obtain ⟨d', g', hd', hg', hi'⟩ := (exists_path_of_class c').choose_spec
    rw [show (exists_path_of_class c).choose = (exists_path_of_class c').choose from h] at hg
    refine Subtype.ext ?_
    rw [← hd, ← hd']
    exact Quot.eqvGen_sound (isotopic_iff_iso.2 (hi.trans ((hg.iso hg').trans hi'.symm)))
  · obtain ⟨g, hg⟩ := exists_grow π.1 π.2.2
    have hgs : exec (ups ([] : List A2.signature.Colour)) g = some (ups s) := by
      rw [← π.2.1]; exact hg.exec_eq
    have hi : Iso [] (strip (webOf g hgs).1) g := by
      rw [show (webOf g hgs).1 = dress [] g from rfl, strip_dress hg.exec_eq]
      exact .refl _ _
    let c : {c : A2.signature.WebClass [] s // A2.IsNonElliptic c} :=
      ⟨Quot.mk _ (webOf g hgs), (isNonElliptic_iff _).2 ⟨π.1, g, hg, hi⟩⟩
    obtain ⟨d, g', hd, hg', hi'⟩ := (exists_path_of_class c).choose_spec
    have he : Iso [] (strip d.1) (strip (webOf g hgs).1) :=
      iso_of_isotopic (Quot.eqvGen_exact hd)
    exact ⟨c, Subtype.ext (hg'.path_unique hg (hi'.symm.trans (he.trans hi)))⟩

/-- The coefficient at the path is a unit. -/
theorem isUnit_webState_pathOf (c : {c : A2.signature.WebClass [] s // A2.IsNonElliptic c}) :
    IsUnit (webState q c.1 (pathOf c).1) := by
  obtain ⟨d, g, hd, hg, hi⟩ := (exists_path_of_class c).choose_spec
  rw [← hd, webState_mk, hi.amp_eq _ rfl]
  exact hg.isUnit_coeff _

/-- The other states have a lower score. -/
theorem score_lt_of_webState_ne_zero
    (c : {c : A2.signature.WebClass [] s // A2.IsNonElliptic c}) (π : WordPath s)
    (h : webState q c.1 π.1 ≠ 0) (hne : π ≠ pathOf c) : score π.1 < score (pathOf c).1 := by
  obtain ⟨d, g, hd, hg, hi⟩ := (exists_path_of_class c).choose_spec
  rw [← hd, webState_mk, hi.amp_eq _ rfl] at h
  have hb := hg.below_path _ (mem_support_iff.2 h)
  obtain ⟨h₁, h₂⟩ := hb.score_le ((exists_path_of_class c).choose.2.1.trans π.2.1.symm)
  simp only [height, Prod.fst_zero, Prod.snd_zero, add_zero, mul_zero, zero_add] at h₁ h₂
  refine lt_of_le_of_ne (by simpa [pathOf] using sub_nonneg.1 h₁) fun he => hne (Subtype.ext ?_)
  exact ((h₂ (by simpa [pathOf, sub_eq_zero] using he.symm)).2).symm

/-- The state sums of the non-elliptic classes are independent. -/
theorem linearIndependent_webState :
    LinearIndependent K
      fun c : {c : A2.signature.WebClass [] s // A2.IsNonElliptic c} => webState q c.1 := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  by_contra hne
  obtain ⟨c, hc, hmax⟩ := l.support.exists_max_image (fun c => score (pathOf c).1)
    (support_nonempty_iff.2 hne)
  have h := congrArg (fun f : List End →₀ K => f (pathOf c).1) hl
  simp only [linearCombination_apply, Finsupp.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.coe_zero, Pi.zero_apply] at h
  rw [Finsupp.sum, Finset.sum_eq_single c] at h
  · exact mem_support_iff.1 hc ((isUnit_webState_pathOf q c).mul_left_eq_zero.1 h)
  · intro c' hc' hne'
    by_contra h0
    exact (hmax c' hc').not_gt (score_lt_of_webState_ne_zero q c' (pathOf c)
      (right_ne_zero_of_mul h0) fun e => hne' (pathOf_bijective.1 e).symm)
  · exact fun hn => absurd hc hn

end Skein.A2Layers
