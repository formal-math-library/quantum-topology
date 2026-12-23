/-
Coherent orientations of all normal forms, invariant under turns of all coordinates.
-/
import Canon.Lemmas.Links5.ModelRotation
import Canon.Lemmas.Links5.SignCoboundary

/-!
# Sign systems invariant under all turns

A coherent system of orientations of the normal forms is changed by half-turns of the coordinates
by signs, which are multiplicative.  So it can be corrected by a sign for each end such that no turn
of any coordinate changes it.

## Main definitions

* `Links5.IsTurnInvariant`: turns of all coordinates keep the orientations.

## Main results

* `Links5.exists_isSignSystem_turn`: such a system exists.
-/

open scoped ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace Links5

variable {d : ℕ}

/-- The speeds of the half-turns `m`. -/
def halfSpeed (m : Fin d → ℤ) : Fin d → ℝ := fun k => m k * Real.pi

/-- The speeds of half-turns are multiples of `π`. -/
theorem halfSpeed_half (m : Fin d → ℤ) (k : Fin d) : ∃ n : ℤ, halfSpeed m k = n * Real.pi :=
  ⟨m k, rfl⟩

/-- The speeds of half-turns add. -/
theorem halfSpeed_add (m n : Fin d → ℤ) : halfSpeed (m + n) = halfSpeed m + halfSpeed n :=
  funext fun k => by
    simp only [halfSpeed, Pi.add_apply]
    push_cast
    ring

/-- The turns of the first coordinate are rotations by half-turns. -/
theorem exists_halfSpeed_eq_turn (k : ℤ) : ∃ m : Fin d → ℤ,
    (∀ a : Fin d → ℝ, shiftEnd k a = a + halfSpeed (m + m)) ∧
    (∀ S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      turnPotential k S = rotatePotential (halfSpeed (m + m)) S) ∧
    (turnSection k : (ℝ × ℝ → Fin d → ℂ) → _) = rotateSection (halfSpeed (m + m)) ∧
    (turnSection (-k) : (ℝ × ℝ → Fin d → ℂ) → _) = rotateSection (-halfSpeed (m + m)) := by
  let m : Fin d → ℤ := fun i => if (i : ℕ) = 0 then k else 0
  have hm : shiftEnd k (0 : Fin d → ℝ) = halfSpeed (m + m) := funext fun i => by
    simp only [shiftEnd, halfSpeed, m, Pi.add_apply]
    split_ifs <;> push_cast [Pi.zero_apply] <;> ring
  have hm' : shiftEnd (-k) (0 : Fin d → ℝ) = -halfSpeed (m + m) := funext fun i => by
    simp only [shiftEnd, halfSpeed, m, Pi.add_apply, Pi.neg_apply]
    split_ifs <;> push_cast [Pi.zero_apply] <;> ring
  refine ⟨m, fun a => ?_, fun S => funext fun q => ?_, funext fun u => funext fun q => ?_,
    funext fun u => funext fun q => ?_⟩
  · rw [← hm]
    exact funext fun i => by
      simp only [shiftEnd, Pi.add_apply, Pi.zero_apply]
      split_ifs <;> simp
  · rw [turnPotential, rotatePotential, hm, hm']
  · show TR.endRotation _ q.1 (u q) = TR.endRotation _ q.1 (u q)
    rw [hm']
  · show TR.endRotation _ q.1 (u q) = TR.endRotation _ q.1 (u q)
    rw [neg_neg, neg_neg, hm]

/-- Turns of all coordinates keep the orientations `sgn` of the normal forms. -/
def IsTurnInvariant (sgn : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ) : Prop :=
  ∀ a b, IsGeneric a → IsGeneric b → ∀ (S) (f : StripBorder d) (m : Fin d → ℤ),
    IsPotential a b S → IsModelFraming f S →
      sgn (a + halfSpeed (m + m)) (b + halfSpeed (m + m)) (rotatePotential (halfSpeed (m + m)) S)
        (f.transport (rotateSection (halfSpeed (m + m))) (rotateSection (-halfSpeed (m + m)))) =
          sgn a b S f

/-- **Sign systems invariant under all turns exist.** -/
theorem exists_isSignSystem_turn (d : ℕ) :
    ∃ sgn, IsSignSystem (d := d) sgn ∧ IsTurnInvariant sgn := by
  obtain ⟨s, hs⟩ := exists_isSignSystem d
  have hM := stripModel d
  have hgen : ∀ {a : Fin d → ℝ}, IsGeneric a → ∀ m : Fin d → ℤ, IsGeneric (a + halfSpeed m) :=
    fun ha m => isGeneric_add ha (halfSpeed_half m)
  -- the signs of half-turns
  have key : ∀ (m : Fin d → ℤ) (a b : {a : Fin d → ℝ // IsGeneric a}), ∃ η : ℤˣ,
      ∀ (S) (f : StripBorder d), IsPotential a.1 b.1 S → IsModelFraming f S →
        s (a.1 + halfSpeed m) (b.1 + halfSpeed m) (rotatePotential (halfSpeed m) S)
          (f.transport (rotateSection (halfSpeed m)) (rotateSection (-halfSpeed m))) =
            η * s a.1 b.1 S f := fun m a b => by
    obtain ⟨η, hη, h⟩ := (hs.isModelSign _ _ a.2 b.2).exists_eq_mul hM a.2 b.2
      (isModelSign_pullback_rotate a.2 b.2 (halfSpeed_half m)
        (hs.isModelSign _ _ (hgen a.2 m) (hgen b.2 m)))
    obtain ⟨u, rfl⟩ := Int.isUnit_iff.2 hη
    exact ⟨u, h⟩
  choose η hη using key
  have hfr : ∀ {a b : Fin d → ℝ} {S}, IsGeneric a → IsGeneric b → IsPotential a b S →
      ∃ f : StripBorder d, IsModelFraming f S := fun ha hb hS =>
    (realisation d).exists_framing (hM.realises _ _ _ ha hb hS) (hM.isFredholm _ _ _ ha hb hS)
  have hmul : ∀ m x y z, η m x z = η m x y * η m y z := by
    intro m x y z
    obtain ⟨S, hS, hR⟩ := exists_static_potential x.1 y.1
    obtain ⟨S', hS', hR'⟩ := exists_static_potential y.1 z.1
    obtain ⟨f, hf⟩ := hfr x.2 y.2 hS
    obtain ⟨f', hf'⟩ := hfr y.2 z.2 hS'
    obtain ⟨A, hA⟩ := hs.glue _ _ _ x.2 y.2 z.2 1 S S' f f' hS hR hS' hR' hf hf'
    obtain ⟨B, hB⟩ := hs.glue _ _ _ (hgen x.2 m) (hgen y.2 m) (hgen z.2 m) 1 _ _ _ _
      (isPotential_rotate hS _) (isStatic_rotate hR _) (isPotential_rotate hS' _)
      (isStatic_rotate hR' _) (isModelFraming_rotate x.2 y.2 hS hf (halfSpeed_half m))
      (isModelFraming_rotate y.2 z.2 hS' hf' (halfSpeed_half m))
    set T := max (max A B) 2
    obtain ⟨hg, e⟩ := hA T ((le_max_left _ _).trans (le_max_left _ _))
    have e' := (hB T ((le_max_right _ _).trans (le_max_left _ _))).2
    have hlev : ∀ g : StripBorder d,
        (g.transport (rotateSection (halfSpeed m)) (rotateSection (-halfSpeed m))).m = g.m ∧
        (g.transport (rotateSection (halfSpeed m)) (rotateSection (-halfSpeed m))).n = g.n :=
      fun ⟨_, _, _, _, _⟩ => ⟨rfl, rfl⟩
    rw [← rotatePotential_glueField, ← gluedBorder_rotate, (hlev f).1, (hlev f').1, (hlev f').2,
      hη m x z _ _ (hS.glue hR hS' hR'
        (by rw [abs_one]; exact lt_of_lt_of_le one_lt_two (le_max_right _ _))) hg,
      hη m x y S f hS hf, hη m y z S' f' hS' hf', e] at e'
    refine Units.ext (mul_right_cancel₀ (b := (-1) ^ (f.m * (f'.m + f'.n)) *
      (s x.1 y.1 S f * s y.1 z.1 S' f')) ?_ (by push_cast; linear_combination e'))
    rcases (hs.isModelSign _ _ x.2 y.2).eq_one_or S f hS hf with h | h <;>
      rcases (hs.isModelSign _ _ y.2 z.2).eq_one_or S' f' hS' hf' with h' | h' <;> simp [h, h']
  let act : AddAction (Fin d → ℤ) {a : Fin d → ℝ // IsGeneric a} :=
    { vadd := fun m a => ⟨a.1 + halfSpeed m, hgen a.2 m⟩
      zero_vadd := fun a => Subtype.ext (funext fun k => by
        show a.1 k + (0 : ℤ) * Real.pi = a.1 k
        simp)
      add_vadd := fun m n a => Subtype.ext (by
        show a.1 + halfSpeed (m + n) = a.1 + halfSpeed n + halfSpeed m
        rw [halfSpeed_add, add_comm (halfSpeed m), add_assoc]) }
  have hadd : ∀ m n x y, η (m + n) x y = η n (m +ᵥ x) (m +ᵥ y) * η m x y := by
    intro m n x y
    obtain ⟨S, hS, -⟩ := exists_static_potential x.1 y.1
    obtain ⟨f, hf⟩ := hfr x.2 y.2 hS
    have h := hη n (m +ᵥ x) (m +ᵥ y) _ _ (isPotential_rotate hS (halfSpeed m))
      (isModelFraming_rotate x.2 y.2 hS hf (halfSpeed_half m))
    rw [rotatePotential_add, transport_rotate, add_comm (halfSpeed n), ← halfSpeed_add,
      show (m +ᵥ x).1 = x.1 + halfSpeed m from rfl, show (m +ᵥ y).1 = y.1 + halfSpeed m from rfl,
      add_assoc, add_assoc, ← halfSpeed_add, hη (m + n) x y S f hS hf, hη m x y S f hS hf,
      ← mul_assoc] at h
    refine Units.ext (mul_right_cancel₀ ?_ (h.trans (by push_cast; rfl)))
    rcases (hs.isModelSign _ _ x.2 y.2).eq_one_or S f hS hf with h | h <;> simp [h]
  obtain ⟨τ, hτ⟩ := exists_sign_of_double
    (fun (a : {a : Fin d → ℝ // IsGeneric a}) k => ⌊a.1 k / Real.pi⌋) (fun m x => funext fun k => by
      show ⌊(x.1 k + m k * Real.pi) / Real.pi⌋ = m k + ⌊x.1 k / Real.pi⌋
      rw [add_div, mul_div_cancel_right₀ _ Real.pi_ne_zero, Int.floor_add_intCast, add_comm])
    hmul hadd
  classical
  let t : (Fin d → ℝ) → ℤ := fun a => if h : IsGeneric a then τ ⟨a, h⟩ else 1
  have ht : ∀ x : {a : Fin d → ℝ // IsGeneric a}, t x.1 = τ x := fun x => dif_pos x.2
  have ht1 : ∀ a, t a = 1 ∨ t a = -1 := fun a => Int.isUnit_iff.1 (by
    by_cases h : IsGeneric a
    · rw [ht ⟨a, h⟩]
      exact Units.isUnit _
    · simp [t, h])
  set sgn := fun a b S f => t a * t b * s a b S f with hsgn
  have hall : IsTurnInvariant sgn := fun a b ha hb S f m hS hf => by
    have h : t (a + halfSpeed (m + m)) * t (b + halfSpeed (m + m)) =
        η (m + m) ⟨a, ha⟩ ⟨b, hb⟩ * (t a * t b) := by
      have h := congrArg Units.val (hτ m ⟨a, ha⟩ ⟨b, hb⟩)
      push_cast at h
      rwa [← ht, ← ht, ← ht, ← ht] at h
    have h' := hη (m + m) ⟨a, ha⟩ ⟨b, hb⟩ S f hS hf
    have hu := congrArg Units.val (Int.units_mul_self (η (m + m) ⟨a, ha⟩ ⟨b, hb⟩))
    push_cast at hu
    show t _ * t _ * s _ _ _ _ = t a * t b * s a b S f
    linear_combination s (a + halfSpeed (m + m)) (b + halfSpeed (m + m))
      (rotatePotential (halfSpeed (m + m)) S) (f.transport (rotateSection (halfSpeed (m + m)))
        (rotateSection (-halfSpeed (m + m)))) * h +
      η (m + m) ⟨a, ha⟩ ⟨b, hb⟩ * (t a * t b) * h' + t a * t b * s a b S f * hu
  have hsgn₁ : ∀ a b, IsGeneric a → IsGeneric b → IsModelSign a b (sgn a b) := fun a b ha hb =>
    (hs.isModelSign a b ha hb).const_mul
      (by rcases ht1 a with h | h <;> rcases ht1 b with h' | h' <;> simp [h, h'])
  refine ⟨sgn, ⟨hsgn₁, fun a b ha hb S f c hS hf => (hsgn₁ a b ha hb).translate hM ha hb c f hS hf,
    fun a b ha hb S f k hS hf => ?_, fun a b c ha hb hc R S S' f f' hS hR hS' hR' hf hf' => ?_⟩,
    hall⟩
  · obtain ⟨m, e₁, e₂, e₃, e₄⟩ := exists_halfSpeed_eq_turn (d := d) k
    rw [e₁, e₁, e₂, e₃, e₄]
    exact hall a b ha hb S f m hS hf
  · obtain ⟨T₀, hT⟩ := hs.glue a b c ha hb hc R S S' f f' hS hR hS' hR' hf hf'
    refine ⟨T₀, fun T hT' => ⟨(hT T hT').1, ?_⟩⟩
    show t a * t c * s a c _ _ = _ * (t a * t b * _ * (t b * t c * _))
    have h := mul_self_of_eq_one_or (ht1 b)
    linear_combination t a * t c * (hT T hT').2 -
      t a * t c * (-1 : ℤ) ^ (f.m * (f'.m + f'.n)) * (s a b S f * s b c S' f') * h

end Links5
