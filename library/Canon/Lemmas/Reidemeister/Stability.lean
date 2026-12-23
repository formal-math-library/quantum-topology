/-
Stability of the double points of a generic family of closed plane curves under perturbations
that are small in the Lipschitz sense.
-/
import Canon.Lemmas.Reidemeister.CrossingBox
import Canon.Lemmas.Reidemeister.Periodic

/-!
# Stability of the double points of generic plane curves

A finite family of closed plane curves `p i : ℝ → ℝ²`, all of period `T`, is in general position
(`Reidemeister.IsGeneric`) when the curves are immersed, meet themselves and each other only in
transversal double points, and have no triple points.  This file shows that the double points of
such a family persist, with their position and the sense of the crossing, under every
perturbation `P` that is small in the Lipschitz sense; this covers the polygons inscribed in the
curves on a fine grid.

## Main definitions

* `Reidemeister.SameParam`, `Reidemeister.FarApart`: two parameter points are the same point of
  the circles, or at a definite distance from each other.
* `Reidemeister.IsCrossing`: two parameter points form a double point of a family of curves.
* `Reidemeister.IsGeneric`: general position.
* `Reidemeister.IsPerturbation`: a perturbation of given size and Lipschitz constant.
* `Reidemeister.SameCrossings`: the double points of two families correspond.

## Main results

* `Reidemeister.IsGeneric.exists_sameCrossings`: the stability theorem.
* `Reidemeister.IsGeneric.exists_farApart`, `Reidemeister.IsGeneric.exists_separation`: the two
  parameter points of a double point, and the parameters of different double points on one
  curve, are at a definite distance from each other.
* `Reidemeister.exists_height_margin`: a continuous height function that separates the two
  branches at every double point orders the branches in the same way after a small change of the
  parameters and of the heights.
-/

open Set Metric
open Diagram (planeDet)

namespace Reidemeister


variable {ι : Type*}

/-- The parameter points `(i, s)` and `(j, t)` of a family of circles `ℝ / T ℤ` are the same
point: they lie on the same circle and the parameters differ by a multiple of `T`. -/
def SameParam (T : ℝ) (i j : ι) (s t : ℝ) : Prop :=
  i = j ∧ ∃ k : ℤ, s - t = k * T

/-- The parameter points `(i, s)` and `(j, t)` of a family of circles `ℝ / T ℤ` are at distance
at least `r` from each other: they lie on different circles, or on the same circle with all
translates of `t` at distance at least `r` from `s`. -/
def FarApart (T r : ℝ) (i j : ι) (s t : ℝ) : Prop :=
  i ≠ j ∨ ∀ k : ℤ, r ≤ |s - t - k * T|

/-- The parameter points `(i, s)` and `(j, t)` are a double point of the family of closed curves
`p`: they are different points of the circles with the same image. -/
def IsCrossing {E : Type*} (T : ℝ) (p : ι → ℝ → E) (i j : ι) (s t : ℝ) : Prop :=
  p i s = p j t ∧ ¬ SameParam T i j s t

/-- Being the same point of the circles is symmetric. -/
theorem SameParam.symm {T : ℝ} {i j : ι} {s t : ℝ} (h : SameParam T i j s t) :
    SameParam T j i t s := by
  obtain ⟨rfl, k, hk⟩ := h
  exact ⟨rfl, -k, by push_cast; linarith⟩

/-- Parameter points at a positive distance from each other are not the same point of the
circles. -/
theorem FarApart.not_sameParam {T r : ℝ} (hr : 0 < r) {i j : ι} {s t : ℝ}
    (h : FarApart T r i j s t) : ¬ SameParam T i j s t := by
  rintro ⟨hij, k, hk⟩
  rcases h with h | h
  · exact h hij
  · have := h k
    rw [hk, sub_self, abs_zero] at this
    linarith

/-- Parameter points at distance at least `r` are at distance at least `r'` for every
`r' ≤ r`. -/
theorem FarApart.mono {T r r' : ℝ} (hr : r' ≤ r) {i j : ι} {s t : ℝ}
    (h : FarApart T r i j s t) : FarApart T r' i j s t :=
  h.imp id fun h k => hr.trans (h k)

/-- Being at distance at least `r` is symmetric. -/
theorem FarApart.symm {T r : ℝ} {i j : ι} {s t : ℝ} (h : FarApart T r i j s t) :
    FarApart T r j i t s := by
  refine h.imp (fun h => h.symm) fun h k => ?_
  have := h (-k)
  rw [← abs_neg] at this
  have e : -(s - t - ((-k : ℤ) : ℝ) * T) = t - s - k * T := by push_cast; ring
  rwa [e] at this

/-- The distance of two parameter points does not change when the parameters are translated by
multiples of the period. -/
theorem FarApart.sub_int_mul {T r : ℝ} {i j : ι} {s t : ℝ} (h : FarApart T r i j s t)
    (k l : ℤ) : FarApart T r i j (s - k * T) (t - l * T) := by
  refine h.imp id fun h z => ?_
  have := h (z + k - l)
  have e : s - k * T - (t - l * T) - z * T = s - t - ((z + k - l : ℤ) : ℝ) * T := by
    push_cast; ring
  rwa [e]

/-- The pairs of parameters at distance at least `r` on the circles form a closed set. -/
theorem isClosed_setOf_farApart (T r : ℝ) (i j : ι) :
    IsClosed {x : ℝ × ℝ | FarApart T r i j x.1 x.2} := by
  have e : {x : ℝ × ℝ | ∀ k : ℤ, r ≤ |x.1 - x.2 - k * T|} =
      ⋂ k : ℤ, {x : ℝ × ℝ | r ≤ |x.1 - x.2 - k * T|} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
  have h : IsClosed {x : ℝ × ℝ | ∀ k : ℤ, r ≤ |x.1 - x.2 - k * T|} := by
    rw [e]
    exact isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop)
  exact isClosed_const.union h

/-- The two parameter points of a double point may be exchanged. -/
theorem IsCrossing.symm {E : Type*} {T : ℝ} {p : ι → ℝ → E} {i j : ι} {s t : ℝ}
    (h : IsCrossing T p i j s t) : IsCrossing T p j i t s :=
  ⟨h.1.symm, fun h' => h.2 h'.symm⟩

/-- The parameters of a double point of periodic curves may be translated by multiples of the
period. -/
theorem IsCrossing.sub_int_mul {E : Type*} {T : ℝ} {p : ι → ℝ → E}
    (hper : ∀ i, Function.Periodic (p i) T) {i j : ι} {s t : ℝ} (h : IsCrossing T p i j s t)
    (k l : ℤ) : IsCrossing T p i j (s - k * T) (t - l * T) := by
  refine ⟨by rw [(hper i).sub_int_mul_eq, (hper j).sub_int_mul_eq]; exact h.1, ?_⟩
  rintro ⟨hij, z, hz⟩
  exact h.2 ⟨hij, z + k - l, by push_cast; linarith⟩

/-- A double point of a family of periodic curves that are injective on intervals of length `r`
consists of two parameter points at distance at least `r`. -/
theorem IsCrossing.farApart {E : Type*} {T r : ℝ} {P : ι → ℝ → E}
    (hper : ∀ i, Function.Periodic (P i) T)
    (hinj : ∀ i x y, |x - y| ≤ r → P i x = P i y → x = y) {i j : ι} {s t : ℝ}
    (h : IsCrossing T P i j s t) : FarApart T r i j s t := by
  by_cases hij : i = j
  · subst hij
    right
    intro k
    by_contra hlt
    rw [not_le] at hlt
    have h1 : P i s = P i (t + k * T) := by
      rw [(hper i).int_mul k t]
      exact h.1
    have h2 := hinj i s (t + k * T) (by
      have : s - (t + k * T) = s - t - k * T := by ring
      rw [this]
      exact hlt.le) h1
    exact h.2 ⟨rfl, k, by rw [h2]; ring⟩
  · exact Or.inl hij

variable {F : Type*} [NormedAddCommGroup F]

/-- A finite family of continuous periodic functions is uniformly equicontinuous. -/
theorem exists_modulus_of_periodic_family [Finite ι] {T : ℝ} (hT : 0 < T) {g : ι → ℝ → F}
    (hg : ∀ i, Continuous (g i)) (hper : ∀ i, Function.Periodic (g i) T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ i x y, |x - y| ≤ δ → ‖g i x - g i y‖ ≤ ε :=
  exists_pos_forall_of_finite (Q := fun i δ => ∀ x y, |x - y| ≤ δ → ‖g i x - g i y‖ ≤ ε)
    fun i => by
      obtain ⟨δ, hδ, h⟩ := exists_modulus_of_periodic hT (hg i) (hper i) hε
      exact ⟨δ, hδ, fun δ' _ hle x y hxy => h x y (hxy.trans hle)⟩

/-- A function of two parameter points that is continuous, periodic and positive at the double
points of a finite family of closed curves is bounded below by a positive constant at the double
points, if the two parameter points of a double point are never close to each other. -/
theorem exists_pos_forall_le_of_isCrossing [Finite ι] {E : Type*} [TopologicalSpace E]
    [T2Space E] {T : ℝ} (hT : 0 < T) {p : ι → ℝ → E} (hcont : ∀ i, Continuous (p i))
    (hper : ∀ i, Function.Periodic (p i) T) {δ : ℝ} (hδ : 0 < δ)
    (hfar : ∀ i j s t, IsCrossing T p i j s t → FarApart T δ i j s t) {g : ι → ι → ℝ → ℝ → ℝ}
    (hg : ∀ i j, Continuous fun x : ℝ × ℝ => g i j x.1 x.2)
    (hgper : ∀ i j s t (k l : ℤ), g i j (s - k * T) (t - l * T) = g i j s t)
    (hpos : ∀ i j s t, IsCrossing T p i j s t → 0 < g i j s t) :
    ∃ c > 0, ∀ i j s t, IsCrossing T p i j s t → c ≤ g i j s t := by
  have key : ∀ ij : ι × ι, ∃ c > 0, ∀ s t, IsCrossing T p ij.1 ij.2 s t → c ≤ g ij.1 ij.2 s t := by
    rintro ⟨i, j⟩
    have hS : IsClosed {x : ℝ × ℝ | p i x.1 = p j x.2 ∧ FarApart T δ i j x.1 x.2} :=
      (isClosed_eq ((hcont i).comp continuous_fst) ((hcont j).comp continuous_snd)).inter
        (isClosed_setOf_farApart T δ i j)
    have hmem : ∀ s t, IsCrossing T p i j s t ↔
        (s, t) ∈ {x : ℝ × ℝ | p i x.1 = p j x.2 ∧ FarApart T δ i j x.1 x.2} := fun s t =>
      ⟨fun h => ⟨h.1, hfar i j s t h⟩, fun h => ⟨h.1, h.2.not_sameParam hδ⟩⟩
    obtain ⟨c, hc, h⟩ := exists_pos_forall_le_of_periodic₂ hT hS (hg i j)
      (fun x hx => hpos i j x.1 x.2 ((hmem x.1 x.2).2 hx)) (fun x hx k l =>
        ⟨(hmem _ _).1 (((hmem x.1 x.2).2 hx).sub_int_mul hper k l), hgper i j x.1 x.2 k l⟩)
    exact ⟨c, hc, fun s t hst => h (s, t) ((hmem s t).1 hst)⟩
  obtain ⟨c, hc, h⟩ := exists_pos_forall_of_finite
    (Q := fun (ij : ι × ι) c => ∀ s t, IsCrossing T p ij.1 ij.2 s t → c ≤ g ij.1 ij.2 s t)
    fun ij => by
      obtain ⟨c, hc, h⟩ := key ij
      exact ⟨c, hc, fun c' _ hle s t hst => hle.trans (h s t hst)⟩
  exact ⟨c, hc, fun i j s t hst => h (i, j) s t hst⟩

/-- Away from the double points and from the diagonal, two parameter points of a finite family
of closed curves have images at a definite distance: there is `ρ > 0` such that the images of two
parameter points at distance at least `r` are at distance at least `ρ`, unless the pair of
parameters is within `r` of a double point. -/
theorem exists_le_norm_sub_of_farApart [Finite ι] {T : ℝ} (hT : 0 < T) {p : ι → ℝ → F}
    (hcont : ∀ i, Continuous (p i)) (hper : ∀ i, Function.Periodic (p i) T) {r : ℝ}
    (hr : 0 < r) :
    ∃ ρ > 0, ∀ i j u w, FarApart T r i j u w →
      (∀ s t, IsCrossing T p i j s t → r ≤ |u - s| ∨ r ≤ |w - t|) → ρ ≤ ‖p i u - p j w‖ := by
  have key : ∀ ij : ι × ι, ∃ ρ > 0, ∀ u w, FarApart T r ij.1 ij.2 u w →
      (∀ s t, IsCrossing T p ij.1 ij.2 s t → r ≤ |u - s| ∨ r ≤ |w - t|) →
        ρ ≤ ‖p ij.1 u - p ij.2 w‖ := by
    rintro ⟨i, j⟩
    have hS : IsClosed {x : ℝ × ℝ | FarApart T r i j x.1 x.2 ∧
        ∀ s t, IsCrossing T p i j s t → r ≤ |x.1 - s| ∨ r ≤ |x.2 - t|} := by
      have e : {x : ℝ × ℝ | FarApart T r i j x.1 x.2 ∧
          ∀ s t, IsCrossing T p i j s t → r ≤ |x.1 - s| ∨ r ≤ |x.2 - t|} =
          {x : ℝ × ℝ | FarApart T r i j x.1 x.2} ∩
            ⋂ (s : ℝ) (t : ℝ) (_ : IsCrossing T p i j s t),
              ({x : ℝ × ℝ | r ≤ |x.1 - s|} ∪ {x : ℝ × ℝ | r ≤ |x.2 - t|}) := by
        ext x
        simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_inter_iff]
      rw [e]
      refine (isClosed_setOf_farApart T r i j).inter ?_
      refine isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ => ?_
      exact (isClosed_le continuous_const (by fun_prop)).union
        (isClosed_le continuous_const (by fun_prop))
    obtain ⟨ρ, hρ, h⟩ := exists_pos_forall_le_of_periodic₂ hT hS
      (g := fun x => ‖p i x.1 - p j x.2‖) (by fun_prop)
      (fun x hx => by
        refine norm_pos_iff.2 fun h0 => ?_
        have hc : IsCrossing T p i j x.1 x.2 := ⟨sub_eq_zero.1 h0, hx.1.not_sameParam hr⟩
        rcases hx.2 x.1 x.2 hc with h | h <;> · rw [sub_self, abs_zero] at h; linarith)
      (fun x hx k l => by
        refine ⟨⟨hx.1.sub_int_mul k l, fun s t hst => ?_⟩, ?_⟩
        · have := hx.2 (s + k * T) (t + l * T) (by
            have := hst.sub_int_mul hper (-k) (-l)
            push_cast at this
            simpa [sub_eq_add_neg] using this)
          have e1 : x.1 - (s + k * T) = x.1 - k * T - s := by ring
          have e2 : x.2 - (t + l * T) = x.2 - l * T - t := by ring
          rwa [e1, e2] at this
        · show ‖p i (x.1 - k * T) - p j (x.2 - l * T)‖ = ‖p i x.1 - p j x.2‖
          rw [(hper i).sub_int_mul_eq, (hper j).sub_int_mul_eq])
    exact ⟨ρ, hρ, fun u w h1 h2 => h (u, w) ⟨h1, h2⟩⟩
  obtain ⟨ρ, hρ, h⟩ := exists_pos_forall_of_finite
    (Q := fun (ij : ι × ι) ρ => ∀ u w, FarApart T r ij.1 ij.2 u w →
      (∀ s t, IsCrossing T p ij.1 ij.2 s t → r ≤ |u - s| ∨ r ≤ |w - t|) →
        ρ ≤ ‖p ij.1 u - p ij.2 w‖)
    fun ij => by
      obtain ⟨ρ, hρ, h⟩ := key ij
      exact ⟨ρ, hρ, fun ρ' _ hle u w h1 h2 => hle.trans (h u w h1 h2)⟩
  exact ⟨ρ, hρ, fun i j u w h1 h2 => h (i, j) u w h1 h2⟩

/-- Three parameter points of a finite family of closed curves without triple points that are
pairwise at distance at least `r` do not have nearly the same image. -/
theorem exists_le_norm_add_norm_of_farApart [Finite ι] {T : ℝ} (hT : 0 < T) {p : ι → ℝ → F}
    (hcont : ∀ i, Continuous (p i)) (hper : ∀ i, Function.Periodic (p i) T)
    (hno : ∀ i j k s t u, p i s = p j t → p j t = p k u →
      SameParam T i j s t ∨ SameParam T j k t u ∨ SameParam T i k s u) {r : ℝ} (hr : 0 < r) :
    ∃ τ > 0, ∀ i j k u w q, FarApart T r i j u w → FarApart T r j k w q → FarApart T r i k u q →
      τ ≤ ‖p i u - p j w‖ + ‖p j w - p k q‖ := by
  have key : ∀ ijk : ι × ι × ι, ∃ τ > 0, ∀ u w q, FarApart T r ijk.1 ijk.2.1 u w →
      FarApart T r ijk.2.1 ijk.2.2 w q → FarApart T r ijk.1 ijk.2.2 u q →
        τ ≤ ‖p ijk.1 u - p ijk.2.1 w‖ + ‖p ijk.2.1 w - p ijk.2.2 q‖ := by
    rintro ⟨i, j, k⟩
    have hS : IsClosed {x : ℝ × ℝ × ℝ | FarApart T r i j x.1 x.2.1 ∧
        FarApart T r j k x.2.1 x.2.2 ∧ FarApart T r i k x.1 x.2.2} := by
      have h1 := (isClosed_setOf_farApart T r i j).preimage
        (f := fun x : ℝ × ℝ × ℝ => (x.1, x.2.1)) (by fun_prop)
      have h2 := (isClosed_setOf_farApart T r j k).preimage
        (f := fun x : ℝ × ℝ × ℝ => (x.2.1, x.2.2)) (by fun_prop)
      have h3 := (isClosed_setOf_farApart T r i k).preimage
        (f := fun x : ℝ × ℝ × ℝ => (x.1, x.2.2)) (by fun_prop)
      exact h1.inter (h2.inter h3)
    obtain ⟨τ, hτ, h⟩ := exists_pos_forall_le_of_periodic₃ hT hS
      (g := fun x => ‖p i x.1 - p j x.2.1‖ + ‖p j x.2.1 - p k x.2.2‖) (by fun_prop)
      (fun x hx => by
        by_contra hle
        rw [not_lt] at hle
        have h1 : ‖p i x.1 - p j x.2.1‖ = 0 :=
          le_antisymm (by linarith [norm_nonneg (p j x.2.1 - p k x.2.2)]) (norm_nonneg _)
        have h2 : ‖p j x.2.1 - p k x.2.2‖ = 0 :=
          le_antisymm (by linarith [norm_nonneg (p i x.1 - p j x.2.1)]) (norm_nonneg _)
        rcases hno i j k x.1 x.2.1 x.2.2 (sub_eq_zero.1 (norm_eq_zero.1 h1))
          (sub_eq_zero.1 (norm_eq_zero.1 h2)) with h | h | h
        · exact hx.1.not_sameParam hr h
        · exact hx.2.1.not_sameParam hr h
        · exact hx.2.2.not_sameParam hr h)
      (fun x hx a b c => by
        refine ⟨⟨hx.1.sub_int_mul a b, hx.2.1.sub_int_mul b c, hx.2.2.sub_int_mul a c⟩, ?_⟩
        show ‖p i (x.1 - a * T) - p j (x.2.1 - b * T)‖ +
          ‖p j (x.2.1 - b * T) - p k (x.2.2 - c * T)‖ = _
        rw [(hper i).sub_int_mul_eq, (hper j).sub_int_mul_eq, (hper k).sub_int_mul_eq])
    exact ⟨τ, hτ, fun u w q h1 h2 h3 => h (u, w, q) ⟨h1, h2, h3⟩⟩
  obtain ⟨τ, hτ, h⟩ := exists_pos_forall_of_finite
    (Q := fun (ijk : ι × ι × ι) τ => ∀ u w q, FarApart T r ijk.1 ijk.2.1 u w →
      FarApart T r ijk.2.1 ijk.2.2 w q → FarApart T r ijk.1 ijk.2.2 u q →
        τ ≤ ‖p ijk.1 u - p ijk.2.1 w‖ + ‖p ijk.2.1 w - p ijk.2.2 q‖)
    fun ijk => by
      obtain ⟨τ, hτ, h⟩ := key ijk
      exact ⟨τ, hτ, fun τ' _ hle u w q h1 h2 h3 => hle.trans (h u w q h1 h2 h3)⟩
  exact ⟨τ, hτ, fun i j k u w q h1 h2 h3 => h (i, j, k) u w q h1 h2 h3⟩


/-- A family of closed plane curves in general position: the curves are of class `C¹` and
periodic with period `T > 0`, their derivative vanishes nowhere, their double points are
transversal and they have no triple points. -/
structure IsGeneric (T : ℝ) (p : ι → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop where
  /-- The period is positive. -/
  period_pos : 0 < T
  /-- Each curve is of class `C¹`. -/
  contDiff : ∀ i, ContDiff ℝ 1 (p i)
  /-- Each curve is periodic. -/
  periodic : ∀ i, Function.Periodic (p i) T
  /-- The tangent vector vanishes nowhere. -/
  deriv_ne_zero : ∀ i t, deriv (p i) t ≠ 0
  /-- Double points are transversal. -/
  transversal : ∀ i j s t, IsCrossing T p i j s t →
    planeDet (deriv (p i) s) (deriv (p j) t) ≠ 0
  /-- There are no triple points. -/
  no_triple : ∀ i j k s t u, p i s = p j t → p j t = p k u →
    SameParam T i j s t ∨ SameParam T j k t u ∨ SameParam T i k s u

/-- The family `P` of periodic curves is a perturbation of the family `p`: the difference
`P i - p i` is bounded by `η` and has Lipschitz constant `ε`. -/
structure IsPerturbation (T : ℝ) (p P : ι → ℝ → F) (ε η : ℝ) : Prop where
  /-- The perturbed curves are periodic. -/
  periodic : ∀ i, Function.Periodic (P i) T
  /-- The perturbation is bounded by `η`. -/
  norm_sub_le : ∀ i u, ‖P i u - p i u‖ ≤ η
  /-- The perturbation has Lipschitz constant `ε`. -/
  lipschitz : ∀ i u v, ‖(P i u - p i u) - (P i v - p i v)‖ ≤ ε * |u - v|

/-- The family `P` of closed plane curves has the same double points as the family `p`, up to a
displacement of the parameters by at most `ρ`: each `P i` is injective on intervals of length
`r`, every double point of `P` lies within `ρ` of a double point of `p` and conversely, two
double points of `P` within `r` of each other coincide, the chords of `P` near a double point
of `p` cross in the same sense as the tangents of `p`, and `P` has no triple points. -/
structure SameCrossings (T : ℝ) (p P : ι → ℝ → EuclideanSpace ℝ (Fin 2)) (r ρ : ℝ) : Prop where
  /-- Each perturbed curve is injective on short intervals. -/
  injective : ∀ i x y, |x - y| ≤ r → P i x = P i y → x = y
  /-- Every double point of `P` is close to a double point of `p`. -/
  exists_crossing : ∀ i j u w, IsCrossing T P i j u w →
    ∃ s t, IsCrossing T p i j s t ∧ |u - s| ≤ ρ ∧ |w - t| ≤ ρ
  /-- Every double point of `p` is close to a double point of `P`. -/
  exists_near : ∀ i j s t, IsCrossing T p i j s t →
    ∃ u w, IsCrossing T P i j u w ∧ |u - s| ≤ ρ ∧ |w - t| ≤ ρ
  /-- Double points of `P` are isolated, uniformly. -/
  unique : ∀ i j u w u' w', IsCrossing T P i j u w → P i u' = P j w' → |u - u'| ≤ r →
    |w - w'| ≤ r → u = u' ∧ w = w'
  /-- Near a double point of `p` the chords of `P` cross in the same sense as the tangents of
  `p`. -/
  planeDet_pos : ∀ i j s t, IsCrossing T p i j s t → ∀ x y x' y', x < y → x' < y' →
    |x - s| ≤ r → |y - s| ≤ r → |x' - t| ≤ r → |y' - t| ≤ r →
      0 < planeDet (deriv (p i) s) (deriv (p j) t) * planeDet (P i y - P i x) (P j y' - P j x')
  /-- The perturbed family has no triple points. -/
  no_triple : ∀ i j k u w q, P i u = P j w → P j w = P k q →
    SameParam T i j u w ∨ SameParam T j k w q ∨ SameParam T i k u q

/-- **Stability of the double points of a generic family of closed plane curves.**  There are
`ε₀ > 0`, `r > 0` and `C > 0` such that every periodic family `P` whose difference from `p` is
bounded by `η ≤ ε₀` and has Lipschitz constant `ε₀` has the same double points as `p` up to a
displacement of the parameters by at most `C * η`, in the sense of `SameCrossings`. -/
theorem IsGeneric.exists_sameCrossings [Finite ι] {T : ℝ}
    {p : ι → ℝ → EuclideanSpace ℝ (Fin 2)} (hp : IsGeneric T p) :
    ∃ ε₀ > 0, ∃ r > 0, ∃ C > 0, ∀ (P : ι → ℝ → EuclideanSpace ℝ (Fin 2)) (η : ℝ), η ≤ ε₀ →
      IsPerturbation T p P ε₀ η → SameCrossings T p P r (C * η) := by
  have hT := hp.period_pos
  have hdiff : ∀ i, Differentiable ℝ (p i) := fun i => (hp.contDiff i).differentiable one_ne_zero
  have hcont : ∀ i, Continuous (p i) := fun i => (hp.contDiff i).continuous
  have hcd : ∀ i, Continuous (deriv (p i)) := fun i => (hp.contDiff i).continuous_deriv_one
  have hpd : ∀ i, Function.Periodic (deriv (p i)) T := fun i => periodic_deriv (hp.periodic i)
  -- bounds for the speed
  obtain ⟨μ, hμ, hμle⟩ := exists_pos_forall_of_finite
    (Q := fun i μ => ∀ t, μ ≤ ‖deriv (p i) t‖) (fun i => by
      obtain ⟨μ, hμ, h⟩ := exists_le_norm_deriv hT (hp.contDiff i) (hp.periodic i)
        (hp.deriv_ne_zero i)
      exact ⟨μ, hμ, fun μ' _ hle t => hle.trans (h t)⟩)
  obtain ⟨m, hm, hmle⟩ := exists_pos_forall_of_finite
    (Q := fun i δ => ∀ t, ‖deriv (p i) t‖ ≤ δ⁻¹) (fun i => by
      obtain ⟨M, hM, h⟩ := exists_norm_deriv_le hT (hp.contDiff i) (hp.periodic i)
      exact ⟨M⁻¹, inv_pos.2 hM, fun δ' hδ' hle t => (h t).trans ((le_inv_comm₀ hM hδ').2 hle)⟩)
  obtain ⟨M, hM, hMdef⟩ : ∃ M > 0, M = m⁻¹ := ⟨m⁻¹, inv_pos.2 hm, rfl⟩
  rw [← hMdef] at hmle
  -- the curves of `p` are injective on short intervals
  obtain ⟨δa, hδa, hmoda⟩ := exists_modulus_of_periodic_family hT hcd hpd (ε := μ / 4)
    (by positivity)
  have hinjp : ∀ i x y, |x - y| ≤ δa → p i x = p i y → x = y := by
    intro i x y hxy hpxy
    have h := le_norm_sub_of_lipschitz (P := p i) (ε₁ := 0) (hdiff i) (hmoda i)
      (fun u v => by simp) (hμle i) hxy
    rw [hpxy, sub_self, norm_zero] at h
    have hpos : 0 < μ - μ / 4 - 0 := by linarith
    have h0 : |x - y| ≤ 0 := by
      by_contra hc
      rw [not_le] at hc
      have := mul_pos hpos hc
      linarith
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _)))
  have hfar : ∀ i j s t, IsCrossing T p i j s t → FarApart T δa i j s t := fun i j s t h =>
    h.farApart hp.periodic hinjp
  -- the transversality margin
  obtain ⟨κ, hκ, hκle⟩ := exists_pos_forall_le_of_isCrossing hT hcont hp.periodic hδa hfar
    (g := fun i j s t => |planeDet (deriv (p i) s) (deriv (p j) t)|)
    (fun i j => by
      have h1 : Continuous fun x : ℝ × ℝ => deriv (p i) x.1 := (hcd i).comp continuous_fst
      have h2 : Continuous fun x : ℝ × ℝ => deriv (p j) x.2 := (hcd j).comp continuous_snd
      unfold planeDet
      fun_prop)
    (fun i j s t k l => by simp only [(hpd i).sub_int_mul_eq, (hpd j).sub_int_mul_eq])
    (fun i j s t h => abs_pos.2 (hp.transversal i j s t h))
  -- the radius on which the curves are close to their tangents
  obtain ⟨R, hR, hmodR⟩ := exists_modulus_of_periodic_family hT hcd hpd (ε := κ / (8 * M))
    (by positivity)
  obtain ⟨r, hr, hrdef⟩ : ∃ r > 0, r = min (R / 2) δa := ⟨_, lt_min (by positivity) hδa, rfl⟩
  have hrR : r ≤ R / 2 := hrdef ▸ min_le_left _ _
  have hrδ : r ≤ δa := hrdef ▸ min_le_right _ _
  obtain ⟨ρ, hρ, hρle⟩ := exists_le_norm_sub_of_farApart hT hcont hp.periodic hr
  obtain ⟨τ, hτ, hτle⟩ := exists_le_norm_add_norm_of_farApart hT hcont hp.periodic hp.no_triple hr
  obtain ⟨C, hC, hCdef⟩ : ∃ C > 0, C = 4 * M / κ := ⟨_, by positivity, rfl⟩
  obtain ⟨ε₀, hε₀, h1, h2, h3, h4, h5, h6⟩ : ∃ ε₀ > 0, ε₀ ≤ κ / (8 * M) ∧ ε₀ ≤ μ / 4 ∧
      ε₀ ≤ ρ / 3 ∧ ε₀ ≤ τ / 5 ∧ ε₀ ≤ R / (2 * C) ∧ ε₀ ≤ δa / (4 * C) := by
    refine ⟨min (min (κ / (8 * M)) (μ / 4))
      (min (min (ρ / 3) (τ / 5)) (min (R / (2 * C)) (δa / (4 * C)))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (by positivity) (by positivity))
        (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε₀, hε₀, r, hr, C, hC, fun P η hη hP => ?_⟩
  have hCη : C * η ≤ R / 2 := by
    calc C * η ≤ C * ε₀ := mul_le_mul_of_nonneg_left hη hC.le
      _ ≤ C * (R / (2 * C)) := mul_le_mul_of_nonneg_left h5 hC.le
      _ = R / 2 := by field_simp
  have hCη2 : C * η ≤ δa / 4 := by
    calc C * η ≤ C * ε₀ := mul_le_mul_of_nonneg_left hη hC.le
      _ ≤ C * (δa / (4 * C)) := mul_le_mul_of_nonneg_left h6 hC.le
      _ = δa / 4 := by field_simp
  -- the chords of `P` are close to the tangents of `p`
  have hslope : ∀ i s x y, |x - s| ≤ R → |y - s| ≤ R →
      ‖P i x - P i y - (x - y) • deriv (p i) s‖ ≤ (κ / (8 * M) + ε₀) * |x - y| :=
    fun i s x y hx hy =>
      norm_sub_sub_smul_deriv_le_of_lipschitz (hdiff i) (hmodR i) (hP.lipschitz i) hx hy
  have he0 : 0 ≤ κ / (8 * M) + ε₀ := by positivity
  have he : κ / (8 * M) + ε₀ ≤ κ / (4 * M) := by
    have : κ / (4 * M) = κ / (8 * M) + κ / (8 * M) := by
      field_simp
      ring
    linarith
  -- the curves of `P` are injective on short intervals
  have hinjP : ∀ i x y, |x - y| ≤ r → P i x = P i y → x = y := by
    intro i x y hxy hPxy
    have h := le_norm_sub_of_lipschitz (hdiff i) (hmoda i) (hP.lipschitz i) (hμle i)
      (hxy.trans hrδ)
    rw [hPxy, sub_self, norm_zero] at h
    have hpos : 0 < μ - μ / 4 - ε₀ := by linarith
    have h0 : |x - y| ≤ 0 := by
      by_contra hc
      rw [not_le] at hc
      have := mul_pos hpos hc
      linarith
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _)))
  have hfarP : ∀ i j u w, IsCrossing T P i j u w → FarApart T r i j u w := fun i j u w h =>
    h.farApart hP.periodic hinjP
  -- the basic estimate in the box of radius `R` around a double point of `p`
  have hmargin : ∀ i j s t, IsCrossing T p i j s t → κ / (2 * M) ≤
      |planeDet (deriv (p i) s) (deriv (p j) t)| / M - 2 * (κ / (8 * M) + ε₀) := by
    intro i j s t hst
    have h7 : κ / M ≤ |planeDet (deriv (p i) s) (deriv (p j) t)| / M :=
      div_le_div_of_nonneg_right (hκle i j s t hst) hM.le
    have h8 : κ / M = κ / (2 * M) + 2 * (κ / (4 * M)) := by
      field_simp
      ring
    linarith
  have hbox : ∀ i j s t, IsCrossing T p i j s t → ∀ u u' x x', |u - s| ≤ R → |u' - s| ≤ R →
      |x - t| ≤ R → |x' - t| ≤ R →
        κ / (2 * M) * max |u - u'| |x - x'| ≤ ‖(P i u - P j x) - (P i u' - P j x')‖ :=
    fun i j s t hst u u' x x' hu hu' hx hx' =>
      (mul_le_mul_of_nonneg_right (hmargin i j s t hst)
        (le_max_of_le_left (abs_nonneg _))).trans
        (crossingBox_lower (hslope i s u u' hu hu') (hslope j t x x' hx hx') (hmle i s)
          (hmle j t) hM)
  have hpq : ∀ i j u w, P i u = P j w → ‖p i u - p j w‖ ≤ 2 * η := by
    intro i j u w huw
    have e : p i u - p j w = (P j w - p j w) - (P i u - p i u) := by
      rw [huw]
      abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith [hP.norm_sub_le i u, hP.norm_sub_le j w])
  have hPst : ∀ i j s t, IsCrossing T p i j s t → ‖P i s - P j t‖ ≤ 2 * η := by
    intro i j s t hst
    have e : P i s - P j t = (P i s - p i s) - (P j t - p j t) := by
      rw [hst.1]
      abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith [hP.norm_sub_le i s, hP.norm_sub_le j t])
  -- a double point of `P` in the box of a double point of `p` is close to it
  have hclose : ∀ i j s t, IsCrossing T p i j s t → ∀ u x, |u - s| ≤ R → |x - t| ≤ R →
      P i u = P j x → |u - s| ≤ C * η ∧ |x - t| ≤ C * η := by
    intro i j s t hst u x hu hx hux
    have h := hbox i j s t hst u s x t hu (by simpa using hR.le) hx (by simpa using hR.le)
    rw [hux, sub_self, zero_sub, norm_neg] at h
    have h' : κ / (2 * M) * max |u - s| |x - t| ≤ 2 * η := h.trans (hPst i j s t hst)
    have hmax : max |u - s| |x - t| ≤ C * η := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h'
      rw [hCdef, div_mul_eq_mul_div, le_div_iff₀ hκ]
      linarith
    exact ⟨(le_max_left _ _).trans hmax, (le_max_right _ _).trans hmax⟩
  have hexc : ∀ i j u w, IsCrossing T P i j u w →
      ∃ s t, IsCrossing T p i j s t ∧ |u - s| ≤ C * η ∧ |w - t| ≤ C * η := by
    intro i j u w huw
    by_contra hcon
    have hfar' : ∀ s t, IsCrossing T p i j s t → r ≤ |u - s| ∨ r ≤ |w - t| := by
      intro s t hst
      by_contra hnot
      rw [not_or, not_le, not_le] at hnot
      exact hcon ⟨s, t, hst, hclose i j s t hst u w (by linarith) (by linarith) huw.1⟩
    have h := hρle i j u w (hfarP i j u w huw) hfar'
    have := hpq i j u w huw.1
    linarith
  refine ⟨hinjP, hexc, ?_, ?_, ?_, ?_⟩
  · intro i j s t hst
    have hη0 : 0 ≤ η := (norm_nonneg _).trans (hP.norm_sub_le i s)
    have hwin : ∀ c x : ℝ, x ∈ Icc (c - C * η) (c + C * η) → |x - c| ≤ R := fun c x hx =>
      abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨u, hu', x, hx', hux⟩ := crossingBox_exists (r := C * η) (by positivity) he0
      (fun x hx y hy => hslope i s x y (hwin s x hx) (hwin s y hy))
      (fun x hx y hy => hslope j t x y (hwin t x hx) (hwin t y hy)) (hmle i s) (hmle j t)
      (hp.transversal i j s t hst) (by
        have h9 : κ / (2 * M) * (C * η) = 2 * η := by
          rw [hCdef]
          field_simp
          ring
        calc ‖P i s - P j t‖ ≤ 2 * η := hPst i j s t hst
          _ = κ / (2 * M) * (C * η) := h9.symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (hmargin i j s t hst) (by positivity))
    have hu : |u - s| ≤ C * η := abs_le.2 ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    have hx : |x - t| ≤ C * η := abs_le.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    refine ⟨u, x, ⟨hux, ?_⟩, hu, hx⟩
    rintro ⟨hij, k, hk⟩
    rcases hfar i j s t hst with h | h
    · exact h hij
    · have h7 := h k
      have e : s - t - k * T = (x - t) - (u - s) := by linarith
      rw [e] at h7
      have h8 := abs_sub (x - t) (u - s)
      linarith
  · intro i j u w u' w' huw hu'w' huu' hww'
    obtain ⟨s, t, hst, hus, hwt⟩ := hexc i j u w huw
    have hu's : |u' - s| ≤ R := by
      have : u' - s = (u - s) - (u - u') := by ring
      rw [this]
      exact (abs_sub _ _).trans (by linarith)
    have hw't : |w' - t| ≤ R := by
      have : w' - t = (w - t) - (w - w') := by ring
      rw [this]
      exact (abs_sub _ _).trans (by linarith)
    have h := hbox i j s t hst u u' w w' (by linarith) hu's (by linarith) hw't
    rw [huw.1, hu'w', sub_self, sub_self, sub_self, norm_zero] at h
    have hmax : max |u - u'| |w - w'| ≤ 0 := by
      by_contra hc
      rw [not_le] at hc
      have : 0 < κ / (2 * M) * max |u - u'| |w - w'| := mul_pos (by positivity) hc
      linarith
    have hu0 : |u - u'| ≤ 0 := (le_max_left _ _).trans hmax
    have hw0 : |w - w'| ≤ 0 := (le_max_right _ _).trans hmax
    exact ⟨sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hu0 (abs_nonneg _))),
      sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hw0 (abs_nonneg _)))⟩
  · intro i j s t hst x y x' y' hxy hxy' hx hy hx' hy'
    have hD := hκle i j s t hst
    have hDM : |planeDet (deriv (p i) s) (deriv (p j) t)| ≤ M * M :=
      (abs_planeDet_le _ _).trans (mul_le_mul (hmle i s) (hmle j t) (norm_nonneg _) hM.le)
    have h7 : (κ / (8 * M) + ε₀) * (4 * M) ≤ κ := (le_div_iff₀ (by positivity)).1 he
    have h8 : (κ / (8 * M) + ε₀) * 4 ≤ M := by
      by_contra hcon
      rw [not_le] at hcon
      nlinarith
    have h9 : (κ / (8 * M) + ε₀) * (κ / (8 * M) + ε₀) ≤ (κ / (8 * M) + ε₀) * (M / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) he0
    have hsmall : 2 * (κ / (8 * M) + ε₀) * M + (κ / (8 * M) + ε₀) ^ 2 <
        |planeDet (deriv (p i) s) (deriv (p j) t)| := by
      nlinarith
    have h := planeDet_chord_mul_pos (hslope i s y x (by linarith) (by linarith))
      (hslope j t y' x' (by linarith) (by linarith)) (hmle i s) (hmle j t) hsmall hxy hxy'
    rwa [mul_comm] at h
  · intro i j k u w q h12 h23
    by_contra hcon
    rw [not_or, not_or] at hcon
    have h := hτle i j k u w q (hfarP i j u w ⟨h12, hcon.1⟩) (hfarP j k w q ⟨h23, hcon.2.1⟩)
      (hfarP i k u q ⟨h12.trans h23, hcon.2.2⟩)
    have := hpq i j u w h12
    have := hpq j k w q h23
    linarith


/-- A generic family is a perturbation of itself of size zero. -/
theorem IsGeneric.isPerturbation_self {T : ℝ} {p : ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hp : IsGeneric T p) {ε : ℝ} (hε : 0 ≤ ε) : IsPerturbation T p p ε 0 where
  periodic := hp.periodic
  norm_sub_le i u := by simp
  lipschitz i u v := by
    rw [sub_self, sub_self, sub_self, norm_zero]
    positivity

/-- The stability statement for the family itself: the curves are injective on intervals of a
definite length and their double points are uniformly isolated. -/
theorem IsGeneric.exists_sameCrossings_self [Finite ι] {T : ℝ}
    {p : ι → ℝ → EuclideanSpace ℝ (Fin 2)} (hp : IsGeneric T p) :
    ∃ r > 0, SameCrossings T p p r 0 := by
  obtain ⟨ε₀, hε₀, r, hr, C, -, h⟩ := hp.exists_sameCrossings
  refine ⟨r, hr, ?_⟩
  have := h p 0 hε₀.le (hp.isPerturbation_self hε₀.le)
  rwa [mul_zero] at this

/-- The two parameter points of a double point of a generic family are at a definite distance
from each other. -/
theorem IsGeneric.exists_farApart [Finite ι] {T : ℝ} {p : ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hp : IsGeneric T p) : ∃ δ > 0, ∀ i j s t, IsCrossing T p i j s t → FarApart T δ i j s t := by
  obtain ⟨r, hr, hself⟩ := hp.exists_sameCrossings_self
  exact ⟨r, hr, fun i j s t hst => hst.farApart hp.periodic hself.injective⟩

/-- The parameters of the double points of a generic family are separated along each curve:
there is `σ > 0` such that two double points whose parameters on one and the same curve are less
than `σ` apart have the same parameter on that curve. -/
theorem IsGeneric.exists_separation [Finite ι] {T : ℝ} {p : ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hp : IsGeneric T p) :
    ∃ σ > 0, ∀ i j k s t s' t', IsCrossing T p i j s t → IsCrossing T p i k s' t' →
      |s - s'| < σ → s = s' := by
  obtain ⟨r, hr, hself⟩ := hp.exists_sameCrossings_self
  have hfar : ∀ i j s t, IsCrossing T p i j s t → FarApart T r i j s t := fun i j s t h =>
    h.farApart hp.periodic hself.injective
  obtain ⟨τ, hτ, hτle⟩ := exists_le_norm_add_norm_of_farApart hp.period_pos
    (fun i => (hp.contDiff i).continuous) hp.periodic hp.no_triple (r := r / 2) (by positivity)
  obtain ⟨m, hm, hmle⟩ := exists_pos_forall_of_finite
    (Q := fun i δ => ∀ t, ‖deriv (p i) t‖ ≤ δ⁻¹) (fun i => by
      obtain ⟨M, hM, h⟩ := exists_norm_deriv_le hp.period_pos (hp.contDiff i) (hp.periodic i)
      exact ⟨M⁻¹, inv_pos.2 hM, fun δ' hδ' hle t => (h t).trans ((le_inv_comm₀ hM hδ').2 hle)⟩)
  have hlip : ∀ i x y, ‖p i x - p i y‖ ≤ m⁻¹ * |x - y| := by
    intro i x y
    have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := p i)
      (fun x _ => ((hp.contDiff i).differentiable one_ne_zero) x) (fun x _ => hmle i x)
      (mem_univ y) (mem_univ x)
    rwa [Real.norm_eq_abs] at this
  refine ⟨min (r / 2) (τ * m), lt_min (by positivity) (by positivity), ?_⟩
  intro i j k s t s' t' h1 h2 hss
  have hs1 : |s - s'| < r / 2 := hss.trans_le (min_le_left _ _)
  have hs2 : |s - s'| < τ * m := hss.trans_le (min_le_right _ _)
  by_cases hjk : FarApart T r j k t t'
  · exfalso
    have f1 : FarApart T (r / 2) j i t s := (hfar i j s t h1).symm.mono (by linarith)
    have f2 : FarApart T (r / 2) i k s t' := by
      rcases hfar i k s' t' h2 with h | h
      · exact Or.inl h
      · right
        intro z
        have h3 := h z
        have e : s' - t' - z * T = (s - t' - z * T) - (s - s') := by ring
        rw [e] at h3
        have h4 := abs_sub (s - t' - z * T) (s - s')
        linarith
    have f3 : FarApart T (r / 2) j k t t' := hjk.mono (by linarith)
    have h5 := hτle j i k t s t' f1 f2 f3
    rw [← h1.1, sub_self, norm_zero, zero_add, ← h2.1] at h5
    have h6 := hlip i s s'
    have h7 : m⁻¹ * |s - s'| < τ := by
      calc m⁻¹ * |s - s'| < m⁻¹ * (τ * m) := mul_lt_mul_of_pos_left hs2 (inv_pos.2 hm)
        _ = τ := by field_simp
    linarith
  · have hjk' : j = k ∧ ∃ z : ℤ, |t - t' - z * T| < r := by
      by_contra hcon
      apply hjk
      by_cases hj : j = k
      · right
        intro z
        by_contra hlt
        exact hcon ⟨hj, z, not_le.1 hlt⟩
      · exact Or.inl hj
    obtain ⟨rfl, z, hz⟩ := hjk'
    have h2' : IsCrossing T p i j s' (t' + z * T) := by
      have h8 := h2.sub_int_mul hp.periodic 0 (-z)
      have e1 : s' - ((0 : ℤ) : ℝ) * T = s' := by simp
      have e2 : t' - ((-z : ℤ) : ℝ) * T = t' + z * T := by push_cast; ring
      rwa [e1, e2] at h8
    have h9 := hself.unique i j s t s' (t' + z * T) h1 h2'.1 (by linarith) (by
      have e : t - (t' + z * T) = t - t' - z * T := by ring
      rw [e]
      exact hz.le)
    exact h9.1

/-- A continuous periodic height function that separates the two branches at every double point
of a generic family orders the branches robustly: there are `θ > 0` and `δ > 0` such that at
parameters within `δ` of a double point, heights within `θ` of the true heights are ordered as
the heights at the double point. -/
theorem IsGeneric.exists_height_margin [Finite ι] {T : ℝ}
    {p : ι → ℝ → EuclideanSpace ℝ (Fin 2)} (hp : IsGeneric T p) {z : ι → ℝ → ℝ}
    (hz : ∀ i, Continuous (z i)) (hzper : ∀ i, Function.Periodic (z i) T)
    (hne : ∀ i j s t, IsCrossing T p i j s t → z i s ≠ z j t) :
    ∃ θ > 0, ∃ δ > 0, ∀ i j s t, IsCrossing T p i j s t → ∀ u w a b : ℝ, |u - s| ≤ δ →
      |w - t| ≤ δ → |a - z i u| ≤ θ → |b - z j w| ≤ θ → (a < b ↔ z i s < z j t) := by
  obtain ⟨δ₀, hδ₀, hfar⟩ := hp.exists_farApart
  obtain ⟨θ₀, hθ₀, hθ⟩ := exists_pos_forall_le_of_isCrossing hp.period_pos
    (fun i => (hp.contDiff i).continuous) hp.periodic hδ₀ hfar
    (g := fun i j s t => |z i s - z j t|)
    (fun i j => by
      have h1 : Continuous fun x : ℝ × ℝ => z i x.1 := (hz i).comp continuous_fst
      have h2 : Continuous fun x : ℝ × ℝ => z j x.2 := (hz j).comp continuous_snd
      exact (h1.sub h2).abs)
    (fun i j s t k l => by simp only [(hzper i).sub_int_mul_eq, (hzper j).sub_int_mul_eq])
    (fun i j s t h => abs_pos.2 (sub_ne_zero.2 (hne i j s t h)))
  obtain ⟨δ, hδ, hmod⟩ := exists_modulus_of_periodic_family hp.period_pos hz hzper
    (ε := θ₀ / 8) (by positivity)
  refine ⟨θ₀ / 8, by positivity, δ, hδ, fun i j s t hst u w a b hu hw ha hb => ?_⟩
  have h1 := hθ i j s t hst
  have h2 := hmod i u s hu
  have h3 := hmod j w t hw
  rw [Real.norm_eq_abs] at h2 h3
  have ha' := abs_le.1 ha
  have hb' := abs_le.1 hb
  have h2' := abs_le.1 h2
  have h3' := abs_le.1 h3
  constructor
  · intro hab
    by_contra hcon
    rw [not_lt] at hcon
    rw [abs_of_nonneg (by linarith)] at h1
    linarith
  · intro hzz
    rw [abs_of_neg (by linarith)] at h1
    linarith

end Reidemeister
