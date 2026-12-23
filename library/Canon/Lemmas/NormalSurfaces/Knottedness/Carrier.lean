/-
The curves of a blown-up carrier.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CarrierBlow

/-!
# The curves of a blown-up carrier

The curves of the pattern of a carrier with a weight are the copies of its curves, so its Euler
characteristic and crossings are linear in the weight.

## Main results

* `Carrier.numCircles_blow`, `Carrier.eulerChar_blow_add`, `Carrier.crossings_blow_add`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

namespace Carrier

variable {R : C.Carrier} {w : Point R.count → ℕ}

/-- A weight is constant on a curve of the carrier. -/
theorem IsWeight.apply_eq_of_curve (h : R.IsWeight w) {p q : Point R.count}
    (hpq : circleSetoid R.arc R.flipPoint p q) : w p = w q :=
  circleSetoid_le (r := Setoid.ker w) (fun x => (h.arc x).symm) (fun x => (h.flip x).symm) hpq

/-- Copies on one curve come from one curve. -/
theorem curve_of_sameCurve_copyPoint (h : R.SolvesMatching w)
    {x y : Σ p : Point R.count, Fin (w p)}
    (hxy : (blow h).SameCurve (R.copyPoint w x) (R.copyPoint w y)) :
    circleSetoid R.arc R.flipPoint x.1 y.1 := by
  have hle : circleSetoid (blow h).arc (blow h).flipPoint ≤
      Setoid.comap (fun z => ((R.copyPoint w).symm z).1) (circleSetoid R.arc R.flipPoint) := by
    refine circleSetoid_le (fun z => ?_) fun z => ?_
    · obtain ⟨⟨p, c⟩, rfl⟩ := (R.copyPoint w).surjective z
      show circleSetoid _ _ _ ((R.copyPoint w).symm ((blow h).arc (R.copyPoint w ⟨p, c⟩))).1
      simp only [blow_arc_copyPoint, Equiv.symm_apply_apply]
      exact circleSetoid_left _ _ p
    · obtain ⟨⟨p, c⟩, rfl⟩ := (R.copyPoint w).surjective z
      show circleSetoid _ _ _ ((R.copyPoint w).symm ((blow h).flipPoint (R.copyPoint w ⟨p, c⟩))).1
      simp only [flipPoint_blow_copyPoint, Equiv.symm_apply_apply]
      exact circleSetoid_right _ _ p
  simpa [Setoid.comap_rel] using hle hxy

/-- A curve lifts from every copy of each of its points. -/
theorem exists_sameCurve_copyPoint (h : R.SolvesMatching w) {p q : Point R.count}
    (hpq : circleSetoid R.arc R.flipPoint p q) (c : Fin (w p)) :
    ∃ c', (blow h).SameCurve (R.copyPoint w ⟨p, c⟩) (R.copyPoint w ⟨q, c'⟩) := by
  suffices h' : (∀ c : Fin (w p),
        ∃ c', (blow h).SameCurve (R.copyPoint w ⟨p, c⟩) (R.copyPoint w ⟨q, c'⟩)) ∧
      ∀ c : Fin (w q),
        ∃ c', (blow h).SameCurve (R.copyPoint w ⟨q, c⟩) (R.copyPoint w ⟨p, c'⟩) from h'.1 c
  clear c
  have key : ∀ {y z : Point R.count}, y = z → ∀ c : Fin (w y),
      ∃ c', (blow h).SameCurve (R.copyPoint w ⟨y, c⟩) (R.copyPoint w ⟨z, c'⟩) := by
    rintro y z rfl c
    exact ⟨c, .refl _⟩
  induction hpq with
  | rel x y hxy =>
    refine ⟨fun c => ?_, fun c => ?_⟩ <;> rcases hxy with rfl | rfl
    · exact ⟨_, blow_arc_copyPoint h x c ▸ (blow h).sameCurve_arc _⟩
    · exact ⟨_, flipPoint_blow_copyPoint h x c ▸ (blow h).sameCurve_flipPoint _⟩
    · have := blow_arc_copyPoint h (R.arc x) c ▸ (blow h).sameCurve_arc _
      obtain ⟨c', hc'⟩ := key (R.isArcSystem.arc_arc x) _
      exact ⟨c', this.trans hc'⟩
    · have := flipPoint_blow_copyPoint h (R.flipPoint x) c ▸ (blow h).sameCurve_flipPoint _
      obtain ⟨c', hc'⟩ := key (R.flipPoint_flipPoint_self x) _
      exact ⟨c', this.trans hc'⟩
  | refl x => exact ⟨fun c => ⟨c, .refl _⟩, fun c => ⟨c, .refl _⟩⟩
  | symm x y _ ih => exact ⟨ih.2, ih.1⟩
  | trans x y z _ _ ih ih' =>
    refine ⟨fun c => ?_, fun c => ?_⟩
    · obtain ⟨b, hb⟩ := ih.1 c
      obtain ⟨a, ha⟩ := ih'.1 b
      exact ⟨a, hb.trans ha⟩
    · obtain ⟨b, hb⟩ := ih'.2 c
      obtain ⟨a, ha⟩ := ih.2 b
      exact ⟨a, hb.trans ha⟩

variable (R) in
open Classical in
/-- One point for each curve. -/
noncomputable def curveReps : Finset (Point R.count) :=
  Finset.univ.image fun p => (Quotient.mk (circleSetoid R.arc R.flipPoint) p).out

/-- **The curves of the copies**: as many as the weights of the curves add up to. -/
theorem numCircles_blow (h : R.SolvesMatching w) :
    numCircles (blow h).arc (blow h).flipPoint = ∑ p ∈ R.curveReps, w p := by
  classical
  obtain ⟨ε, hεf, hεa⟩ := exists_alternating R.flipPoint_flipPoint_self R.flipPoint_ne_self
    R.isArcSystem.arc_arc
  let idx : (Σ p : Point R.count, Fin (w p)) → ℕ := fun x =>
    if ε x.1 = true then x.2.1 else w x.1 - 1 - x.2.1
  have hidx : ∀ x y, (blow h).SameCurve (R.copyPoint w x) (R.copyPoint w y) → idx x = idx y := by
    intro x y hxy
    have hle : circleSetoid (blow h).arc (blow h).flipPoint ≤
        Setoid.ker fun z => idx ((R.copyPoint w).symm z) := by
      refine circleSetoid_le (fun z => ?_) fun z => ?_
      · obtain ⟨⟨p, c⟩, rfl⟩ := (R.copyPoint w).surjective z
        show idx _ = idx _
        simp only [blow_arc_copyPoint, Equiv.symm_apply_apply]
        have := c.2
        simp only [idx, hεa p (R.arc_ne p), h.arc, Fin.val_cast, Fin.val_rev]
        cases ε p <;> simp
        all_goals omega
      · obtain ⟨⟨p, c⟩, rfl⟩ := (R.copyPoint w).surjective z
        show idx _ = idx _
        simp only [flipPoint_blow_copyPoint, Equiv.symm_apply_apply]
        have := c.2
        simp only [idx, hεf, h.flip, Fin.val_cast, Fin.val_rev]
        cases ε p <;> simp
        all_goals omega
    simpa [Setoid.ker_def] using hle hxy
  let rep : Point R.count → {p // p ∈ R.curveReps} := fun p =>
    ⟨_, Finset.mem_image.2 ⟨p, Finset.mem_univ _, rfl⟩⟩
  have hrep : ∀ p, circleSetoid R.arc R.flipPoint (rep p).1 p := fun p =>
    Quotient.exact (Quotient.out_eq (Quotient.mk (circleSetoid R.arc R.flipPoint) p))
  have hlt : ∀ x, idx x < w (rep x.1).1 := fun x => by
    have := x.2.2
    rw [h.toIsWeight.apply_eq_of_curve (hrep x.1)]
    simp only [idx]
    split <;> omega
  let g : (Σ p : Point R.count, Fin (w p)) → Σ p : {p // p ∈ R.curveReps}, Fin (w p.1) :=
    fun x => ⟨rep x.1, ⟨idx x, hlt x⟩⟩
  let f : Quotient (circleSetoid (blow h).arc (blow h).flipPoint) →
      Σ p : {p // p ∈ R.curveReps}, Fin (w p.1) :=
    Quotient.lift (fun z => g ((R.copyPoint w).symm z)) (by
      intro z z' hzz'
      obtain ⟨x, rfl⟩ := (R.copyPoint w).surjective z
      obtain ⟨y, rfl⟩ := (R.copyPoint w).surjective z'
      simp only [Equiv.symm_apply_apply]
      have hr : rep x.1 = rep y.1 := Subtype.ext
        (congrArg Quotient.out (Quotient.sound (curve_of_sameCurve_copyPoint h hzz')))
      exact Sigma.ext hr ((Fin.heq_ext_iff (congrArg (fun p => w p.1) hr)).2 (hidx x y hzz')))
  have hf : Function.Bijective f := by
    constructor
    · intro u v
      induction u using Quotient.inductionOn with | _ z => ?_
      induction v using Quotient.inductionOn with | _ z' => ?_
      obtain ⟨⟨p, c⟩, rfl⟩ := (R.copyPoint w).surjective z
      obtain ⟨⟨q, c''⟩, rfl⟩ := (R.copyPoint w).surjective z'
      intro e
      replace e : g ((R.copyPoint w).symm (R.copyPoint w ⟨p, c⟩)) =
          g ((R.copyPoint w).symm (R.copyPoint w ⟨q, c''⟩)) := e
      simp only [Equiv.symm_apply_apply] at e
      have h1 : (rep p).1 = (rep q).1 := congrArg (fun x => (Sigma.fst x).1) e
      have h2 : idx ⟨p, c⟩ = idx ⟨q, c''⟩ := congrArg (fun x => (Sigma.snd x).1) e
      obtain ⟨c', hc'⟩ := exists_sameCurve_copyPoint h
        (Setoid.trans' _ (Setoid.symm' _ (hrep p)) (h1 ▸ hrep q)) c
      obtain rfl : c' = c'' := by
        have := hidx _ _ hc'
        rw [h2] at this
        have := c'.2
        have := c''.2
        simp only [idx] at *
        refine Fin.ext ?_
        cases hq : ε q <;> simp [hq] at * <;> omega
      exact Quotient.sound hc'
    · rintro ⟨⟨p, hp⟩, i⟩
      have hi : i.1 < w p := i.2
      let c : Fin (w p) := if ε p = true then i else ⟨w p - 1 - i.1, by omega⟩
      refine ⟨Quotient.mk _ (R.copyPoint w ⟨p, c⟩), ?_⟩
      obtain ⟨e, -, he⟩ := Finset.mem_image.1 hp
      have hr : rep p = ⟨p, hp⟩ := Subtype.ext (by
        show (Quotient.mk _ p).out = p
        rw [← he, Quotient.out_eq])
      show g ((R.copyPoint w).symm _) = _
      rw [Equiv.symm_apply_apply]
      refine Sigma.ext hr ((Fin.heq_ext_iff (congrArg (fun x => w x.1) hr)).2 ?_)
      show idx ⟨p, c⟩ = i.1
      cases hε : ε p <;> simp [idx, c, hε]
      all_goals omega
  rw [numCircles, Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact Finset.sum_coe_sort _ _

/-- The numbers of copies are linear in the weight. -/
theorem blownCount_add (w₁ w₂ : Point R.count → ℕ) (d : Fin C.size) :
    R.blownCount (w₁ + w₂) d = R.blownCount w₁ d + R.blownCount w₂ d :=
  Finset.sum_add_distrib

variable {w₁ w₂ : Point R.count → ℕ}

/-- **The Euler characteristic is linear in the weight.** -/
theorem eulerChar_blow_add (h₁ : R.SolvesMatching w₁) (h₂ : R.SolvesMatching w₂)
    (h : R.SolvesMatching (w₁ + w₂)) :
    (blow h).eulerChar = (blow h₁).eulerChar + (blow h₂).eulerChar := by
  have e := (blow h).four_mul_eulerChar
  have e₁ := (blow h₁).four_mul_eulerChar
  have e₂ := (blow h₂).four_mul_eulerChar
  rw [numCircles_blow h] at e
  rw [numCircles_blow h₁] at e₁
  rw [numCircles_blow h₂] at e₂
  simp only [blow_count, blownCount_add, Pi.add_apply, Nat.cast_add, Nat.cast_sum,
    Finset.sum_add_distrib] at e e₁ e₂
  linarith

/-- **The crossings are linear in the weight.** -/
theorem crossings_blow_add (h₁ : R.SolvesMatching w₁) (h₂ : R.SolvesMatching w₂)
    (h : R.SolvesMatching (w₁ + w₂)) :
    (blow h).crossings = (blow h₁).crossings + (blow h₂).crossings := by
  have e := (blow h).two_mul_crossings
  have e₁ := (blow h₁).two_mul_crossings
  have e₂ := (blow h₂).two_mul_crossings
  simp only [blow_count, blownCount_add, Finset.sum_add_distrib] at e e₁ e₂
  omega

end Carrier

end NormalSurfaces.Knottedness.PatternedComplex
