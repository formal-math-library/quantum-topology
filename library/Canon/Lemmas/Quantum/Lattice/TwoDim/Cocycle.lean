/-
The 3-cocycle obstructing a family of conjugations to be an action.
-/
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.Group

/-!
# The obstruction cocycle of twisted conjugations

In a group let `R` be a subgroup, `W g` elements normalising it and `u g h` elements of `R` such
that conjugation by `W h * W k` differs on `R` from that by `W (h * k)` by conjugation with
`u h k`.  If the two ways to bracket three conjugations differ by central elements `c g h k`,
then `c` is a 3-cocycle, and a change of the elements changes it by a coboundary.

## Main results

* `TwistedConjugation.IsTwisting.mul_eq`: the cocycle identity.
* `TwistedConjugation.IsObstruction.of_change`: the change of the data.
-/

namespace TwistedConjugation

variable {G 𝔾 Z : Type*} [Group G] [Group 𝔾] [CommGroup Z]

/-- The conjugation `x ↦ w⁻¹ * x * w`. -/
def conjBy (w x : 𝔾) : 𝔾 := w⁻¹ * x * w

theorem conjBy_mul (w x y : 𝔾) : conjBy w (x * y) = conjBy w x * conjBy w y := by
  simp only [conjBy]; group

theorem conjBy_inv (w x : 𝔾) : conjBy w x⁻¹ = (conjBy w x)⁻¹ := by
  simp only [conjBy]; group

theorem conjBy_of_mem_center {z : 𝔾} (hz : z ∈ Subgroup.center 𝔾) (w : 𝔾) : conjBy w z = z := by
  rw [conjBy, mul_assoc, ← Subgroup.mem_center_iff.1 hz w, inv_mul_cancel_left]

/-- The elements `W` twist `R` by `u`: they normalise it and compose on it up to conjugation by
`u`. -/
structure IsTwisting (R : Subgroup 𝔾) (W : G → 𝔾) (u : G → G → 𝔾) : Prop where
  /-- The twist lies in `R`. -/
  mem : ∀ g h, u g h ∈ R
  /-- The elements normalise `R`. -/
  conjBy_mem : ∀ k, ∀ x ∈ R, conjBy (W k) x ∈ R
  /-- The conjugations compose up to the twist. -/
  conjBy_comp : ∀ h k, ∀ x ∈ R,
    conjBy (W k) (conjBy (W h) x) = u h k * conjBy (W (h * k)) x * (u h k)⁻¹

/-- The function `c` is the obstruction of the twisting, through the central embedding `σ`. -/
def IsObstruction (σ : Z →* 𝔾) (W : G → 𝔾) (u : G → G → 𝔾) (c : G → G → G → Z) : Prop :=
  ∀ g h k, conjBy (W k) (u g h) * u (g * h) k = σ (c g h k) * (u h k * u g (h * k))

variable {σ : Z →* 𝔾} {R : Subgroup 𝔾} {W W' : G → 𝔾} {u u' : G → G → 𝔾} {c c' : G → G → G → Z}

/-- The obstruction is unique. -/
theorem IsObstruction.unique (hσ : Function.Injective σ) (hc : IsObstruction σ W u c)
    (hc' : IsObstruction σ W u c') : c = c' :=
  funext fun g => funext fun h => funext fun k =>
    hσ (mul_right_cancel ((hc g h k).symm.trans (hc' g h k)))

/-- **The obstruction is a 3-cocycle.** -/
theorem IsTwisting.mul_eq (hσ : Function.Injective σ) (hσc : ∀ z, σ z ∈ Subgroup.center 𝔾)
    (hu : IsTwisting R W u) (hc : IsObstruction σ W u c) (g h k f : G) :
    c (g * h) k f * c g h (k * f) = c g h k * c g (h * k) f * c h k f := by
  have hcomm : ∀ z x, x * σ z = σ z * x := fun z x => Subgroup.mem_center_iff.1 (hσc z) x
  have hX : conjBy (W f) (conjBy (W k) (u g h)) * (conjBy (W f) (u (g * h) k) * u (g * h * k) f) =
      conjBy (W f) (conjBy (W k) (u g h) * u (g * h) k) * u (g * h * k) f := by
    rw [conjBy_mul]; group
  have h1 : conjBy (W f) (conjBy (W k) (u g h)) * (conjBy (W f) (u (g * h) k) * u (g * h * k) f) =
      σ (c (g * h) k f * c g h (k * f)) * (u k f * (u h (k * f) * u g (h * (k * f)))) := by
    rw [hc (g * h) k f, hu.conjBy_comp k f _ (hu.mem g h), map_mul]
    calc u k f * conjBy (W (k * f)) (u g h) * (u k f)⁻¹ *
          (σ (c (g * h) k f) * (u k f * u (g * h) (k * f)))
        = σ (c (g * h) k f) * (u k f * (conjBy (W (k * f)) (u g h) * u (g * h) (k * f))) := by
          rw [← mul_assoc _ (σ _), hcomm]; group
      _ = _ := by
          rw [hc g h (k * f), ← mul_assoc (u k f) (σ _), hcomm]; group
  have h2 : conjBy (W f) (conjBy (W k) (u g h) * u (g * h) k) * u (g * h * k) f =
      σ (c g h k * c g (h * k) f * c h k f) * (u k f * (u h (k * f) * u g (h * (k * f)))) := by
    have e1 := hc g (h * k) f
    rw [← mul_assoc g h k] at e1
    rw [hc g h k, conjBy_mul, conjBy_mul, conjBy_of_mem_center (hσc _), map_mul, map_mul]
    calc σ (c g h k) * (conjBy (W f) (u h k) * conjBy (W f) (u g (h * k))) * u (g * h * k) f
        = σ (c g h k) * (conjBy (W f) (u h k) *
            (σ (c g (h * k) f) * (u (h * k) f * u g (h * k * f)))) := by
          rw [← e1]; group
      _ = σ (c g h k) * σ (c g (h * k) f) *
            ((conjBy (W f) (u h k) * u (h * k) f) * u g (h * k * f)) := by
          rw [← mul_assoc (conjBy (W f) (u h k)) (σ _), hcomm]; group
      _ = _ := by
          rw [hc h k f, mul_assoc h k f]; group
  exact hσ (mul_right_cancel (h1.symm.trans (hX.trans h2)))

/-- **Changing the data.** If new elements conjugate `R` as the old ones followed by conjugation
with `V g` and the new twist is the induced one up to central factors `a`, then the new data twist
`R` and their obstruction is the old one times the coboundary of `a`. -/
theorem IsTwisting.change (hσc : ∀ z, σ z ∈ Subgroup.center 𝔾) (hu : IsTwisting R W u)
    {V : G → 𝔾} {a : G → G → Z} (hV : ∀ g, V g ∈ R) (hσR : ∀ z, σ z ∈ R)
    (hW' : ∀ g, ∀ x ∈ R, conjBy (W' g) x = V g * conjBy (W g) x * (V g)⁻¹)
    (hu' : ∀ h k, u' h k = σ (a h k) * (V k * conjBy (W k) (V h) * u h k * (V (h * k))⁻¹)) :
    IsTwisting R W' u' := by
  refine ⟨fun g h => ?_, fun k x hx => ?_, fun h k x hx => ?_⟩
  · rw [hu']
    exact mul_mem (hσR _) (mul_mem (mul_mem (mul_mem (hV h) (hu.conjBy_mem h _ (hV g)))
      (hu.mem g h)) (inv_mem (hV _)))
  · rw [hW' k x hx]
    exact mul_mem (mul_mem (hV k) (hu.conjBy_mem k x hx)) (inv_mem (hV k))
  · have hm : V h * conjBy (W h) x * (V h)⁻¹ ∈ R :=
      mul_mem (mul_mem (hV h) (hu.conjBy_mem h x hx)) (inv_mem (hV h))
    rw [hW' h x hx, hW' k _ hm, hW' (h * k) x hx, conjBy_mul, conjBy_mul, conjBy_inv,
      hu.conjBy_comp h k x hx, hu', mul_inv_rev (σ _)]
    calc _ = V k * conjBy (W k) (V h) * u h k * (V (h * k))⁻¹ *
          (V (h * k) * conjBy (W (h * k)) x * (V (h * k))⁻¹) *
          (V k * conjBy (W k) (V h) * u h k * (V (h * k))⁻¹)⁻¹ := by group
      _ = _ := by
          rw [mul_assoc (σ (a h k)), mul_assoc (σ (a h k)), ← mul_assoc _ _ (σ (a h k))⁻¹,
            ← Subgroup.mem_center_iff.1 (hσc (a h k))]
          group

/-- The obstruction of changed data. -/
theorem IsObstruction.of_change (hσc : ∀ z, σ z ∈ Subgroup.center 𝔾) (hu : IsTwisting R W u)
    (hc : IsObstruction σ W u c) {V : G → 𝔾} {a : G → G → Z} (hV : ∀ g, V g ∈ R)
    (hσR : ∀ z, σ z ∈ R)
    (hW' : ∀ g, ∀ x ∈ R, conjBy (W' g) x = V g * conjBy (W g) x * (V g)⁻¹)
    (hu' : ∀ h k, u' h k = σ (a h k) * (V k * conjBy (W k) (V h) * u h k * (V (h * k))⁻¹)) :
    IsObstruction σ W' u'
      (fun g h k => c g h k * (a g h * a (g * h) k) / (a h k * a g (h * k))) := by
  intro g h k
  have hcomm : ∀ z x, x * σ z = σ z * x := fun z x => Subgroup.mem_center_iff.1 (hσc z) x
  have hm : V h * conjBy (W h) (V g) * u g h * (V (g * h))⁻¹ ∈ R :=
    mul_mem (mul_mem (mul_mem (hV h) (hu.conjBy_mem h _ (hV g))) (hu.mem g h)) (inv_mem (hV _))
  have key : conjBy (W' k) (V h * conjBy (W h) (V g) * u g h * (V (g * h))⁻¹) *
      (V k * conjBy (W k) (V (g * h)) * u (g * h) k * (V (g * h * k))⁻¹) =
      σ (c g h k) * ((V k * conjBy (W k) (V h) * u h k * (V (h * k))⁻¹) *
        (V (h * k) * conjBy (W (h * k)) (V g) * u g (h * k) * (V (g * h * k))⁻¹)) := by
    rw [hW' k _ hm, conjBy_mul, conjBy_mul, conjBy_mul, conjBy_inv,
      hu.conjBy_comp h k _ (hV g)]
    calc _ = V k * conjBy (W k) (V h) * u h k * conjBy (W (h * k)) (V g) * (u h k)⁻¹ *
          (conjBy (W k) (u g h) * u (g * h) k) * (V (g * h * k))⁻¹ := by group
      _ = _ := by
          rw [hc g h k, ← mul_assoc _ (σ (c g h k)), hcomm]
          group
  have hdiv : c g h k * (a g h * a (g * h) k) / (a h k * a g (h * k)) * (a h k * a g (h * k)) =
      a g h * a (g * h) k * c g h k := by
    rw [div_mul_cancel, mul_comm]
  rw [hu' g h, hu' (g * h) k, hu' h k, hu' g (h * k), hW' k _ (mul_mem (hσR _) hm), conjBy_mul,
    conjBy_of_mem_center (hσc _), ← mul_assoc g h k]
  rw [hW' k _ hm] at key
  calc _ = σ (a g h) * σ (a (g * h) k) * (V k * conjBy (W k)
        (V h * conjBy (W h) (V g) * u g h * (V (g * h))⁻¹) * (V k)⁻¹ *
        (V k * conjBy (W k) (V (g * h)) * u (g * h) k * (V (g * h * k))⁻¹)) := by
        rw [← mul_assoc (V k) (σ (a g h)), hcomm, ← mul_assoc _ (σ (a (g * h) k)), hcomm]
        group
        rw [← hcomm (a (g * h) k) (σ (a g h))]
    _ = σ (a g h * a (g * h) k * c g h k) * ((V k * conjBy (W k) (V h) * u h k * (V (h * k))⁻¹) *
        (V (h * k) * conjBy (W (h * k)) (V g) * u g (h * k) * (V (g * h * k))⁻¹)) := by
        rw [key, map_mul, map_mul]; group
    _ = _ := by
        rw [← hdiv, map_mul, map_mul]
        simp only [mul_assoc]
        rw [← mul_assoc (σ (a g (h * k))) (V k), ← hcomm (a g (h * k)) (V k)]
        simp only [mul_assoc]
        rw [← mul_assoc (σ (a g (h * k))) (conjBy (W k) (V h)), ← hcomm (a g (h * k))]
        simp only [mul_assoc]
        rw [← mul_assoc (σ (a g (h * k))) (u h k), ← hcomm (a g (h * k))]
        simp only [mul_assoc]
        rw [← mul_assoc (σ (a g (h * k))) (V (h * k))⁻¹, ← hcomm (a g (h * k))]
        simp only [mul_assoc]

end TwistedConjugation
