/-
The value of a quantum trace on a fan of corner arcs of a triangle whose heights vary along the
arcs.
-/
import Canon.Lemmas.QuantumTrace.Unique.FanTrace
import Canon.Lemmas.QuantumTrace.Unique.ArcIsotopy

/-!
# Fans with varying heights

`Skein.IsQuantumTrace.apply_mk_arcSystemTangle_fan` computes a quantum trace on a fan of corner
arcs of a triangle whose arcs run at constant heights.  When a fan is glued to other tangles
along two sides of its triangle, the heights of its ends on both sides are prescribed, so the
heights have to vary along the arcs.  The value is the same as long as the ends of the arcs on
each of the two far sides are ordered as their starts are: the stated tangle of an arc system
depends only on the orders of the ends on the sides.  Heights that are affine along each arc,
with any prescribed values at the two ends that separate the ends of every side, are
admissible.

## Main results

* `Skein.IsQuantumTrace.endOn_fan_false_iff`, `Skein.IsQuantumTrace.endOn_fan_true_iff`: the
  sides on which the ends of a fan lie.
* `Skein.IsQuantumTrace.exists_isArcParam_fan_affine`: admissible affine heights of a fan with
  prescribed values at the ends.
* `Skein.IsQuantumTrace.apply_mk_arcSystemTangle_fan_of_heights`: the value of a quantum trace
  on a fan with varying heights.
-/

open scoped Manifold ContDiff
open MulOpposite Set

universe u v t

noncomputable section

namespace Skein

namespace IsQuantumTrace

section Ends

variable {T : Type*} [TopologicalSpace T] {F₂ E₂ : Type*}
  {lam₂ : Surface.IdealTriangulation T F₂ E₂} {f₂ : F₂} {l : Fin 3} {n : ℕ}
  {y : Fin n → ℝ → Fin 3 → ℝ}

/-- The start of an arc of a fan that leaves the side `l` lies on the edge of the side `l`
only. -/
theorem endOn_fan_false_iff (hy : IsArcSystem lam₂ (fun _ => f₂) y) {i : Fin n}
    (h0 : y i 0 (l + 2) = 0) {e : E₂} :
    EndOn lam₂ (fun _ => f₂) y (i, false) e ↔ e = lam₂.side f₂ l := by
  have hmem : y i 0 ∈ Surface.idealTriangle := by
    simpa [endParam] using hy.end_mem (i, false)
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk' : y i 0 (k + 2) = 0 := by simpa [endParam] using hk
    rw [Surface.side_unique hmem hk' h0]
  · rintro rfl
    exact ⟨l, by simpa [endParam] using h0, rfl⟩

/-- The end of an arc of a fan that arrives on the side `k` lies on the edge of the side `k`
only. -/
theorem endOn_fan_true_iff (hy : IsArcSystem lam₂ (fun _ => f₂) y) {i : Fin n} {k : Fin 3}
    (h1 : y i 1 (k + 2) = 0) {e : E₂} :
    EndOn lam₂ (fun _ => f₂) y (i, true) e ↔ e = lam₂.side f₂ k := by
  have hmem : y i 1 ∈ Surface.idealTriangle := by
    simpa [endParam] using hy.end_mem (i, true)
  constructor
  · rintro ⟨k', hk, rfl⟩
    have hk' : y i 1 (k' + 2) = 0 := by simpa [endParam] using hk
    rw [Surface.side_unique hmem hk' h1]
  · rintro rfl
    exact ⟨k, by simpa [endParam] using h1, rfl⟩

end Ends

variable {R : Type*} [CommRing R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}
  {T : Type u} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [IsManifold (𝓡∂ 2) ∞ T] {o₂ : Manifold.Orientation (𝓡∂ 2) T} {F₂ : Type v} {E₂ : Type t}
  [Subsingleton F₂] {lam₂ : Surface.IdealTriangulation T F₂ E₂}

/-- In a triangle with three different sides, smooth heights of a fan are admissible as soon as
they separate the starts of the arcs, and the ends of the arcs that arrive on the same side, by
more than twice the half-width. -/
theorem isArcParam_fan (h₂ : lam₂.IsSmooth (𝓡∂ 2) o₂) (f₂ : F₂)
    (hinj : Function.Injective (lam₂.side f₂)) (l : Fin 3) {n : ℕ}
    {y : Fin n → ℝ → Fin 3 → ℝ} (hy : IsArcSystem lam₂ (fun _ => f₂) y) (κ : Fin n → Bool)
    (h0 : ∀ i, y i 0 (l + 2) = 0)
    (h1 : ∀ i, y i 1 ((if κ i then l + 1 else l + 2) + 2) = 0) {η : Fin n → ℝ → ℝ} {r : ℝ}
    (hη : ∀ i, ContDiff ℝ ∞ (η i)) (hr : 0 < r)
    (hstart : ∀ i i', i ≠ i' → 2 * r < |η i 0 - η i' 0|)
    (hend : ∀ i i', i ≠ i' → κ i = κ i' → 2 * r < |η i 1 - η i' 1|) :
    IsArcParam lam₂ (fun _ => f₂) y η r := by
  have hside : Function.Injective fun p : F₂ × Fin 3 => lam₂.side p.1 p.2 := by
    rintro ⟨f, k⟩ ⟨f', k'⟩ h
    obtain rfl := Subsingleton.elim f f₂
    obtain rfl := Subsingleton.elim f' f
    exact Prod.ext rfl (hinj h)
  have hl1 : ∀ b : Bool, (if b then l + 1 else l + 2) ≠ l :=
    (by decide : ∀ (l : Fin 3) (b : Bool), (if b then l + 1 else l + 2) ≠ l) l
  refine hy.isArcParam h₂ hside hη hr ?_
  rintro ⟨i, b⟩ ⟨i', b'⟩ e hpq hp hq
  cases b <;> cases b'
  · have hii : i ≠ i' := fun h => hpq (by rw [h])
    simpa [arcEndHeight, endParam] using hstart i i' hii
  · rw [endOn_fan_false_iff hy (h0 i)] at hp
    rw [endOn_fan_true_iff hy (h1 i')] at hq
    exact absurd (hinj (hq.symm.trans hp)) (hl1 (κ i'))
  · rw [endOn_fan_true_iff hy (h1 i)] at hp
    rw [endOn_fan_false_iff hy (h0 i')] at hq
    exact absurd (hinj (hp.symm.trans hq)) (hl1 (κ i))
  · have hii : i ≠ i' := fun h => hpq (by rw [h])
    rw [endOn_fan_true_iff hy (h1 i)] at hp
    rw [endOn_fan_true_iff hy (h1 i')] at hq
    have hκ : κ i = κ i' := by
      have h3 := hinj (hp.symm.trans hq)
      cases hb : κ i <;> cases hb' : κ i' <;> simp_all
    simpa [arcEndHeight, endParam] using hend i i' hii hκ

/-- **Admissible affine heights of a fan.**  In a triangle with three different sides, let the
heights `c i` be pairwise different, and let the heights `d i` and `d i'` be different for any
two arcs of a fan that arrive on the same side.  Then the heights that run affinely from `c i`
at the start of the arc `i` to `d i` at its end are admissible, for some half-width. -/
theorem exists_isArcParam_fan_affine (h₂ : lam₂.IsSmooth (𝓡∂ 2) o₂) (f₂ : F₂)
    (hinj : Function.Injective (lam₂.side f₂)) (l : Fin 3) {n : ℕ}
    {y : Fin n → ℝ → Fin 3 → ℝ} (hy : IsArcSystem lam₂ (fun _ => f₂) y) (κ : Fin n → Bool)
    (h0 : ∀ i, y i 0 (l + 2) = 0)
    (h1 : ∀ i, y i 1 ((if κ i then l + 1 else l + 2) + 2) = 0) {c d : Fin n → ℝ}
    (hc : Function.Injective c) (hd : ∀ i i', i ≠ i' → κ i = κ i' → d i ≠ d i') :
    ∃ r : ℝ, IsArcParam lam₂ (fun _ => f₂) y (fun i τ => c i + (d i - c i) * τ) r := by
  -- a half-width smaller than all the distances in sight
  have key : ∀ {ι : Type} [Finite ι] (a : ι → ℝ), (∀ i, 0 < a i) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε < a i := by
    intro ι _ a ha
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨j, hj⟩ := Finite.exists_min a
      exact ⟨a j / 2, half_pos (ha j), fun i => (half_lt_self (ha j)).trans_le (hj i)⟩
  obtain ⟨ε₁, hε₁, hlt₁⟩ := key
    (fun u : Fin n × Fin n => if u.1 = u.2 then (1 : ℝ) else |c u.1 - c u.2|) fun u => by
      split_ifs with h
      · exact one_pos
      · exact abs_pos.2 (sub_ne_zero.2 fun h' => h (hc h'))
  obtain ⟨ε₂, hε₂, hlt₂⟩ := key
    (fun u : Fin n × Fin n => if u.1 ≠ u.2 ∧ κ u.1 = κ u.2 then |d u.1 - d u.2| else (1 : ℝ))
    fun u => by
      split_ifs with h
      · exact abs_pos.2 (sub_ne_zero.2 (hd _ _ h.1 h.2))
      · exact one_pos
  refine ⟨min ε₁ ε₂ / 2, isArcParam_fan h₂ f₂ hinj l hy κ h0 h1 (fun i => ?_)
    (half_pos (lt_min hε₁ hε₂)) (fun i i' hii => ?_) fun i i' hii hκ => ?_⟩
  · exact contDiff_const.add (contDiff_const.mul contDiff_id)
  · have h3 := hlt₁ (i, i')
    rw [if_neg hii] at h3
    have h4 : min ε₁ ε₂ ≤ ε₁ := min_le_left _ _
    simp only [mul_zero, add_zero]
    linarith
  · have h3 := hlt₂ (i, i')
    rw [if_pos ⟨hii, hκ⟩] at h3
    have h4 : min ε₁ ε₂ ≤ ε₂ := min_le_right _ _
    have e : ∀ j, c j + (d j - c j) * 1 = d j := fun j => by ring
    rw [e, e]
    linarith

variable [Fintype F₂]

/-- **The value of a fan with varying heights.**  In a triangle, let an arc system consist of
corner arcs that start on the side `l` and end on the side `l + 2` (`κ i = false`) or `l + 1`
(`κ i = true`), with admissible heights `η` such that two arcs which arrive on the same side
have their ends in the order of their starts, and let `ord` list the arcs by increasing height
of their starts.  A quantum trace sends its stated tangle, with the states `t i` at the starts
and `s i` at the ends, to `fanValue w lam₂.side f₂ l κ ord t s`. -/
theorem apply_mk_arcSystemTangle_fan_of_heights (hTr : IsQuantumTrace w Tr)
    (h₂ : lam₂.IsSmooth (𝓡∂ 2) o₂) (f₂ : F₂) (hinj : Function.Injective (lam₂.side f₂))
    (l : Fin 3) {n : ℕ} {y : Fin n → ℝ → Fin 3 → ℝ} (hy : IsArcSystem lam₂ (fun _ => f₂) y)
    (κ : Fin n → Bool) (h0 : ∀ i, y i 0 (l + 2) = 0)
    (h1 : ∀ i, y i 1 ((if κ i then l + 1 else l + 2) + 2) = 0) {η : Fin n → ℝ → ℝ} {r : ℝ}
    (hη : IsArcParam lam₂ (fun _ => f₂) y η r)
    (hmono : ∀ i i', κ i = κ i' → (η i 0 < η i' 0 ↔ η i 1 < η i' 1))
    {ord : List (Fin n)} (hperm : ord.Perm (List.finRange n))
    (hsorted : ord.Pairwise fun i i' => η i 0 < η i' 0) (t s : Fin n → ℤˣ) :
    (Tr T o₂ F₂ E₂ lam₂ h₂ (op (CoarseStatedSkein.mk o₂ R _
      (arcSystemTangle hη fun i b => if b then s i else t i))) : ChekhovFock R w lam₂.side) =
      fanValue (R := R) w lam₂.side f₂ l κ ord t s := by
  have hside : Function.Injective fun p : F₂ × Fin 3 => lam₂.side p.1 p.2 := by
    rintro ⟨f, k⟩ ⟨f', k'⟩ h
    obtain rfl := Subsingleton.elim f f₂
    obtain rfl := Subsingleton.elim f' f
    exact Prod.ext rfl (hinj h)
  have hl1 : ∀ b : Bool, (if b then l + 1 else l + 2) ≠ l :=
    (by decide : ∀ (l : Fin 3) (b : Bool), (if b then l + 1 else l + 2) ≠ l) l
  -- the starts have different heights
  have hne : Function.Injective fun i => η i 0 := by
    intro i i' hii
    by_contra hcon
    refine hη.arcEndHeight_ne hside hy (p := (i, false)) (q := (i', false))
      (fun h => hcon (congrArg Prod.fst h)) ((endOn_fan_false_iff hy (h0 i)).2 rfl)
      ((endOn_fan_false_iff hy (h0 i')).2 rfl) ?_
    simpa [arcEndHeight, endParam] using hii
  -- the fan at the constant heights of its starts
  obtain ⟨r', hc⟩ := exists_isArcParam_fan_affine h₂ f₂ hinj l hy κ h0 h1
    (c := fun i => η i 0) (d := fun i => η i 0) hne fun i i' hii _ h => hii (hne h)
  have hc' : IsArcParam lam₂ (fun _ => f₂) y (fun i _ => η i 0) r' := by
    have e : (fun (i : Fin n) (τ : ℝ) => η i 0 + (η i 0 - η i 0) * τ) = fun i _ => η i 0 := by
      funext i τ
      ring
    rwa [e] at hc
  -- the two systems of heights order the ends in the same way
  have hord : ∀ (p q : Fin n × Bool) (e : E₂), EndOn lam₂ (fun _ => f₂) y p e →
      EndOn lam₂ (fun _ => f₂) y q e →
      (arcEndHeight η p < arcEndHeight η q ↔
        arcEndHeight (fun i _ => η i 0) p < arcEndHeight (fun i _ => η i 0) q) := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ e hp hq
    cases b <;> cases b'
    · simp [arcEndHeight, endParam]
    · rw [endOn_fan_false_iff hy (h0 i)] at hp
      rw [endOn_fan_true_iff hy (h1 i')] at hq
      exact absurd (hinj (hq.symm.trans hp)) (hl1 (κ i'))
    · rw [endOn_fan_true_iff hy (h1 i)] at hp
      rw [endOn_fan_false_iff hy (h0 i')] at hq
      exact absurd (hinj (hp.symm.trans hq)) (hl1 (κ i))
    · rw [endOn_fan_true_iff hy (h1 i)] at hp
      rw [endOn_fan_true_iff hy (h1 i')] at hq
      have hκ : κ i = κ i' := by
        have h3 := hinj (hp.symm.trans hq)
        cases hb : κ i <;> cases hb' : κ i' <;> simp_all
      simpa [arcEndHeight, endParam] using (hmono i i' hκ).symm
  have hiso := TangleSkein.mk_eq_of_isotopicB o₂ ((𝓡∂ 2).boundary T) ℤˣ R (w⁻¹ ^ 2)
    (isotopicB_arcSystemTangle h₂ hside hy hη hc' hord fun i b => if b then s i else t i)
  rw [show CoarseStatedSkein.mk o₂ R (w⁻¹ ^ 2)
      (arcSystemTangle hη fun i b => if b then s i else t i) =
    CoarseStatedSkein.mk o₂ R (w⁻¹ ^ 2)
      (arcSystemTangle hc' fun i b => if b then s i else t i) from hiso]
  exact apply_mk_arcSystemTangle_fan hTr h₂ f₂ hinj l hy κ h0 h1 hc' hperm hsorted t s

end IsQuantumTrace

end Skein
