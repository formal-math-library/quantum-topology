/-
The linking functional of the skein module of `ℝ³` at twelfth roots of unity.
-/
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Skein.Framing
import Canon.Lemmas.Skein.TwistedBand

/-!
# The linking functional of the skein module of `ℝ³` at twelfth roots of unity

Let `A` be a unit of a commutative ring with `A ^ 12 = 1`, let `δ = -A² - A⁻²` and, for a sign
`e = ±1`, let `κ = -A ^ (3e)`, a fourth root of unity with `κ ^ e = -A³`.  For a framed link `L`
of Euclidean 3-space with `c` components and total self-linking number `σ` modulo `4`, put
`f L = δ ^ c * κ ^ σ`.  This file shows that `f` satisfies the Kauffman bracket skein relation
`f L₊ = A f L₀ + A⁻¹ f L∞` whenever the numbers of components and the total self-linking numbers
of the three links are related as in one of the three rows of the following table,

* `c₀ + 1 = c₊`, `c∞ + 1 = c₊`, `σ₀ = σ₊ - e`, `σ∞ = σ₊ + e` (a crossing of two components);
* `c₀ = c₊ + 1`, `c∞ = c₊`, `σ₀ = σ∞ = σ₊ - e`;
* `c₀ = c₊`, `c∞ = c₊ + 1`, `σ₀ = σ∞ = σ₊ + e` (the two kinds of self-crossing),

and that `f (L ⊔ O) = δ f L` when a component is added without changing the total self-linking
number.  Consequently, for an orientation of `ℝ³` all of whose skein triples obey the table and
whose unions with a trivial framed knot keep the total self-linking number, `f` induces a linear
functional on the Kauffman bracket skein module (`Skein.linkingFunctionalOfTable`).

At a primitive twelfth root of unity `δ = -1` and `κ = ∓i`, so that the functional reads off the
total self-linking number modulo `4`.

## Main definitions and results

* `Skein.linkingUnit R A e`: the unit `κ = -A ^ (3e)`.
* `Skein.linkingValue R A e L`: the element `δ ^ c * κ ^ σ`.
* `Skein.linkingValue_skein`, `Skein.linkingValue_trivialUnion`: the two skein relations.
* `Skein.linkingValue_empty`: the value on the empty link.
* `Skein.linkingFunctionalOfTable`, `Skein.linkingFunctionalOfTable_mk`: the induced functional
  and its values.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable (o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The unit `κ = -A ^ (3e)` of the ring of coefficients. -/
def linkingUnit (e : ℤ) : Rˣ :=
  -A ^ (3 * e)

variable {R A}

/-- If `A ^ 12 = 1`, then `κ = -A ^ (3e)` is a fourth root of unity. -/
theorem linkingUnit_pow_four (hA : A ^ 12 = 1) (e : ℤ) : linkingUnit R A e ^ 4 = 1 := by
  have h : (A ^ (3 * e)) ^ 4 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, show 3 * e * ((4 : ℕ) : ℤ) = ((12 : ℕ) : ℤ) * e by
      push_cast; ring, zpow_mul, zpow_natCast, hA, one_zpow]
  rw [linkingUnit, neg_pow, h]
  norm_num

/-- For a sign `e = ±1`, the unit `κ = -A ^ (3e)` satisfies `κ ^ e = -A³`. -/
theorem linkingUnit_zpow_sign {e : ℤ} (he : e = 1 ∨ e = -1) :
    linkingUnit R A e ^ e = -A ^ 3 := by
  rcases he with rfl | rfl
  · rw [linkingUnit, zpow_one, mul_one]
    rfl
  · rw [linkingUnit, zpow_neg_one, inv_neg, ← zpow_neg]
    rfl

/-- Integer powers of a fourth root of unity depend only on the exponent modulo `4`. -/
theorem zpow_eq_zpow_of_intCast_eq {G : Type*} [Group G] {g : G} (hg : g ^ 4 = 1) {a b : ℤ}
    (h : (a : ZMod 4) = b) : g ^ a = g ^ b := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b 4).1 h
  have hb : b = a + ((4 : ℕ) : ℤ) * c := by
    rw [← hc]
    ring
  rw [hb, zpow_add, zpow_mul, zpow_natCast, hg, one_zpow, mul_one]

/-- Powers of `κ` indexed by residues modulo `4`: if `τ = σ + z`, then `κ ^ τ = κ ^ σ * κ ^ z`. -/
theorem linkingUnit_pow_val (hA : A ^ 12 = 1) (e : ℤ) {σ τ : ZMod 4} {z : ℤ} (h : τ = σ + z) :
    ((linkingUnit R A e : Rˣ) : R) ^ τ.val =
      ((linkingUnit R A e : Rˣ) : R) ^ σ.val * ((linkingUnit R A e ^ z : Rˣ) : R) := by
  have key : linkingUnit R A e ^ (τ.val : ℤ) = linkingUnit R A e ^ ((σ.val : ℤ) + z) := by
    refine zpow_eq_zpow_of_intCast_eq (linkingUnit_pow_four hA e) ?_
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
  rw [zpow_add, zpow_natCast, zpow_natCast] at key
  have := congrArg (fun u : Rˣ => (u : R)) key
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using this

variable (R A)

/-- The value of the linking functional on a framed link of Euclidean 3-space with `c` components
and total self-linking number `σ` modulo `4`: the element `δ ^ c * κ ^ σ`, with `δ = -A² - A⁻²`
and `κ = -A ^ (3e)`. -/
def linkingValue (e : ℤ)
    (L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) : R :=
  (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ L.numComponentsB *
    ((linkingUnit R A e : Rˣ) : R) ^ L.selfLinking.val

variable {R A}

/-- **The skein relation for the linking values.**  If `A ^ 12 = 1` and the numbers of components
and the total self-linking numbers modulo `4` of three framed links `L₊`, `L₀`, `L∞` are related
as in one of the three rows of the table of the sign `e = ±1`, then
`f L₊ = A f L₀ + A⁻¹ f L∞`. -/
theorem linkingValue_skein (hA : A ^ 12 = 1) {e : ℤ} (he : e = 1 ∨ e = -1)
    {Lp L0 Li : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : (L0.numComponentsB + 1 = Lp.numComponentsB ∧ Li.numComponentsB + 1 = Lp.numComponentsB ∧
        L0.selfLinking = Lp.selfLinking - e ∧ Li.selfLinking = Lp.selfLinking + e) ∨
      (L0.numComponentsB = Lp.numComponentsB + 1 ∧ Li.numComponentsB = Lp.numComponentsB ∧
        L0.selfLinking = Lp.selfLinking - e ∧ Li.selfLinking = Lp.selfLinking - e) ∨
      (L0.numComponentsB = Lp.numComponentsB ∧ Li.numComponentsB = Lp.numComponentsB + 1 ∧
        L0.selfLinking = Lp.selfLinking + e ∧ Li.selfLinking = Lp.selfLinking + e)) :
    linkingValue R A e Lp =
      (A : R) * linkingValue R A e L0 + ((A⁻¹ : Rˣ) : R) * linkingValue R A e Li := by
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hk : ((linkingUnit R A e ^ e : Rˣ) : R) = -(A : R) ^ 3 := by
    rw [linkingUnit_zpow_sign he]
    simp
  have hk' : ((linkingUnit R A e ^ (-e) : Rˣ) : R) = -((A⁻¹ : Rˣ) : R) ^ 3 := by
    rw [zpow_neg, linkingUnit_zpow_sign he, inv_neg]
    simp
  have hplus : ∀ {σ τ : ZMod 4}, τ = σ + e → ((linkingUnit R A e : Rˣ) : R) ^ τ.val =
      ((linkingUnit R A e : Rˣ) : R) ^ σ.val * -(A : R) ^ 3 := fun hτ => by
    rw [linkingUnit_pow_val hA e hτ, hk]
  have hminus : ∀ {σ τ : ZMod 4}, τ = σ - e → ((linkingUnit R A e : Rˣ) : R) ^ τ.val =
      ((linkingUnit R A e : Rˣ) : R) ^ σ.val * -((A⁻¹ : Rˣ) : R) ^ 3 := fun hτ => by
    rw [linkingUnit_pow_val hA e (z := -e) (by rw [hτ]; push_cast; ring), hk']
  unfold linkingValue
  rcases h with ⟨h0, hi, s0, si⟩ | ⟨h0, hi, s0, si⟩ | ⟨h0, hi, s0, si⟩
  · rw [← h0, show Li.numComponentsB = L0.numComponentsB by omega, hminus s0, hplus si]
    linear_combination
      ((-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ L0.numComponentsB *
        ((linkingUnit R A e : Rˣ) : R) ^ Lp.selfLinking.val *
          ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) * hab
  · rw [h0, hi, hminus s0, hminus si]
    linear_combination
      ((-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ Lp.numComponentsB *
        ((linkingUnit R A e : Rˣ) : R) ^ Lp.selfLinking.val *
          (-((A : R) ^ 2 * ((A⁻¹ : Rˣ) : R) ^ 2) - (A : R) * ((A⁻¹ : Rˣ) : R) - 1 -
            ((A⁻¹ : Rˣ) : R) ^ 4)) * hab
  · rw [h0, hi, hplus s0, hplus si]
    linear_combination
      ((-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ Lp.numComponentsB *
        ((linkingUnit R A e : Rˣ) : R) ^ Lp.selfLinking.val *
          (-((A : R) ^ 2 * ((A⁻¹ : Rˣ) : R) ^ 2) - (A : R) * ((A⁻¹ : Rˣ) : R) - 1 -
            (A : R) ^ 4)) * hab

/-- **The trivial component relation for the linking values.**  If a framed link `L'` has one
component more than `L` and the same total self-linking number modulo `4`, then
`f L' = -(A² + A⁻²) f L`. -/
theorem linkingValue_trivialUnion (e : ℤ)
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hc : L'.numComponentsB = L.numComponentsB + 1) (hs : L'.selfLinking = L.selfLinking) :
    linkingValue R A e L' =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) * linkingValue R A e L) := by
  unfold linkingValue
  rw [hc, hs]
  ring

variable (R A)

/-- The linking value of the empty link is `1`. -/
theorem linkingValue_empty (e : ℤ) : linkingValue R A e ∅ = 1 := by
  rw [linkingValue, FramedLink.numComponents_empty, FramedLink.selfLinking_empty, ZMod.val_zero,
    pow_zero, pow_zero, one_mul]

/-- **The linking functional.**  Let `A ^ 12 = 1` and `e = ±1`, and let `o` be an orientation of
Euclidean 3-space all of whose skein triples obey the table of the sign `e`, and for which adding
a trivial framed knot does not change the total self-linking number modulo `4`.  Then the
function `L ↦ δ ^ c(L) * κ ^ σ(L)` induces a linear functional on the Kauffman bracket skein
module of `ℝ³`. -/
def linkingFunctionalOfTable (hA : A ^ 12 = 1) {e : ℤ} (he : e = 1 ∨ e = -1)
    (htable : ∀ Lp L0 Li : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      IsSkeinTriple o Lp L0 Li →
        (L0.numComponentsB + 1 = Lp.numComponentsB ∧ Li.numComponentsB + 1 = Lp.numComponentsB ∧
          L0.selfLinking = Lp.selfLinking - e ∧ Li.selfLinking = Lp.selfLinking + e) ∨
        (L0.numComponentsB = Lp.numComponentsB + 1 ∧ Li.numComponentsB = Lp.numComponentsB ∧
          L0.selfLinking = Lp.selfLinking - e ∧ Li.selfLinking = Lp.selfLinking - e) ∨
        (L0.numComponentsB = Lp.numComponentsB ∧ Li.numComponentsB = Lp.numComponentsB + 1 ∧
          L0.selfLinking = Lp.selfLinking + e ∧ Li.selfLinking = Lp.selfLinking + e))
    (htriv : ∀ L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      IsTrivialUnion o L L' → L'.selfLinking = L.selfLinking) :
    SkeinModule o R A →ₗ[R] R :=
  SkeinModule.lift o R A (linkingValue R A e)
    (fun L L' h => by unfold linkingValue; rw [h.numComponents_eq, h.selfLinking_eq])
    (fun Lp L0 Li h => linkingValue_skein hA he (htable Lp L0 Li h))
    (fun L L' h => linkingValue_trivialUnion e h.numComponentsB (htriv L L' h))

/-- The linking functional sends the class of a framed link with `c` components and total
self-linking number `σ` modulo `4` to `δ ^ c * κ ^ σ`. -/
theorem linkingFunctionalOfTable_mk (hA : A ^ 12 = 1) {e : ℤ} (he : e = 1 ∨ e = -1)
    (htable : ∀ Lp L0 Li : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      IsSkeinTriple o Lp L0 Li →
        (L0.numComponentsB + 1 = Lp.numComponentsB ∧ Li.numComponentsB + 1 = Lp.numComponentsB ∧
          L0.selfLinking = Lp.selfLinking - e ∧ Li.selfLinking = Lp.selfLinking + e) ∨
        (L0.numComponentsB = Lp.numComponentsB + 1 ∧ Li.numComponentsB = Lp.numComponentsB ∧
          L0.selfLinking = Lp.selfLinking - e ∧ Li.selfLinking = Lp.selfLinking - e) ∨
        (L0.numComponentsB = Lp.numComponentsB ∧ Li.numComponentsB = Lp.numComponentsB + 1 ∧
          L0.selfLinking = Lp.selfLinking + e ∧ Li.selfLinking = Lp.selfLinking + e))
    (htriv : ∀ L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      IsTrivialUnion o L L' → L'.selfLinking = L.selfLinking)
    (L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    linkingFunctionalOfTable o R A hA he htable htriv (SkeinModule.mk o R A L) =
      linkingValue R A e L :=
  SkeinModule.lift_mk o R A _ _ _ _ L

end Skein
