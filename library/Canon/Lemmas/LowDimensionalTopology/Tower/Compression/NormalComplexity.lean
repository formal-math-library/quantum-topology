/-
The complexity of a surface under the moves of the normalisation.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.ComplexityBound
import Canon.Lemmas.NormalSurfaces.Knottedness.Band
import Canon.Lemmas.NormalSurfaces.Knottedness.Components

/-!
# Complexity and normalisation

Twice the complexity of a connected surface with boundary is the defect of the double, and two
less without boundary. So a band along one curve that does not raise this defect does not raise
the complexity either, also where it cuts a component into two; nor does leaving out components.

## Main results

* `PatternedComplex.Pattern.complexity_eq_add`.
* `PatternedComplex.Pattern.complexity_band_le`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles FlagSurface FlagMove

variable {C : PatternedComplex} {P : C.Pattern}

/-- The complexity of a connected surface. -/
theorem complexity_eq_of_isConnected (hc : P.IsConnected) (hne : Nonempty (Point P.count)) :
    P.complexity = (1 - P.eulerChar).toNat := by
  obtain ⟨p⟩ := hne
  let S := flagSetoid P.arc P.flipPoint P.gluePoint
  have : Subsingleton (Quotient S) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound (hc.flags x y)⟩
  have := Fintype.ofFinite (Quotient S)
  have hsum := eulerChar_eq_sum_classEuler (r₀ := P.arc) (r₁ := P.flipPoint) (r₂ := P.gluePoint)
  rw [Fintype.sum_subsingleton _ (Quotient.mk S p)] at hsum
  rw [complexity, flagComplexity, finsum_eq_single _ (Quotient.mk S p)
    fun q hq => absurd (Subsingleton.elim _ _) hq]
  exact congrArg (fun z : ℤ => (1 - z).toNat) hsum.symm

/-- Complexities add up over unions of components. -/
theorem complexity_eq_add {keep : Point P.count → Prop} (h : P.IsPartition keep) :
    P.complexity = (part h).complexity + (part h.compl).complexity := by
  rw [complexity, flagComplexity_eq_add (K := {p | keep p}) h.arc h.flip h.glue]
  exact congrArg₂ (· + ·)
    (Eq.symm (flagComplexity_congr (partEquiv keep) (fun u => Subtype.ext (oldPoint_partArc h u))
      (fun u => Subtype.ext (oldPoint_flipPoint h u))
      fun u => Subtype.ext (oldPoint_gluePoint h u)))
    (Eq.symm (flagComplexity_congr (partEquiv fun p => ¬ keep p)
      (fun u => Subtype.ext (oldPoint_partArc h.compl u))
      (fun u => Subtype.ext (oldPoint_flipPoint h.compl u))
      fun u => Subtype.ext (oldPoint_gluePoint h.compl u)))

/-- For a connected surface, twice the complexity is at most the defect of the double, and two less
without boundary. -/
theorem two_mul_complexity_le_doubleDefect_of_isConnected (hc : P.IsConnected)
    (hne : Nonempty (Point P.count)) :
    2 * (P.complexity : ℤ) ≤ P.doubleDefect ∧
      ((∀ p, P.gluePoint p ≠ p) → P.complexity ≠ 0 →
        2 * (P.complexity : ℤ) + 2 ≤ P.doubleDefect) := by
  have h₀ := P.doubleDefect_nonneg
  rw [complexity_eq_of_isConnected hc hne]
  by_cases hfix : ∀ p, P.gluePoint p ≠ p
  · have := crossings_add_eight_le_cost hfix hne
    unfold cost at this
    exact ⟨by omega, fun _ _ => by omega⟩
  · obtain ⟨p, hp⟩ := not_forall_not.1 hfix
    have := cost_eq_of_isConnected hc fun e => gluePoint_ne e hp
    unfold cost at this
    exact ⟨by omega, fun h => absurd h hfix⟩

/-- Twice the complexity is at most the defect of the double, and two less without boundary. -/
theorem two_mul_complexity_le_doubleDefect (P : C.Pattern) :
    2 * (P.complexity : ℤ) ≤ P.doubleDefect ∧
      ((∀ p, P.gluePoint p ≠ p) → P.complexity ≠ 0 →
        2 * (P.complexity : ℤ) + 2 ≤ P.doubleDefect) := by
  classical
  generalize hn : Fintype.card (Point P.count) = n
  induction n using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hne : Nonempty (Point P.count)
    swap
    · rw [not_nonempty_iff] at hne
      have h₀ : P.complexity = 0 := finsum_of_isEmpty _
      rw [h₀]
      exact ⟨by have := P.doubleDefect_nonneg; omega, fun _ h => absurd rfl h⟩
    obtain ⟨p⟩ := hne
    have hk := P.isPartition_component p
    set keep := fun q =>
      Relation.EqvGen (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) p q
    obtain ⟨u, -⟩ := exists_oldPoint keep (p := p) (.refl p)
    have h₁ := two_mul_complexity_le_doubleDefect_of_isConnected (P.isConnected_component p) ⟨u⟩
    have hlt : Fintype.card (Point (part hk.compl).count) < n := by
      rw [← hn, show Fintype.card (Point (part hk.compl).count) =
          Fintype.card {q : Point P.count // ¬ keep q} from
        Fintype.card_congr (partEquiv fun q => ¬ keep q)]
      exact Fintype.card_subtype_lt (p := fun q => ¬ keep q) (x := p) (not_not.2 (.refl p))
    have h₂ := ih _ hlt (part hk.compl) rfl
    have hc := complexity_eq_add hk
    have hd := doubleDefect_eq_add hk
    refine ⟨by omega, fun hfix hne' => ?_⟩
    have := h₁.2 fun q e => hfix _ ((oldPoint_gluePoint hk q).symm.trans (congrArg _ e))
    have := h₂.2 fun q e => hfix _ ((oldPoint_gluePoint hk.compl q).symm.trans (congrArg _ e))
    omega

/-- A band along one curve that does not raise the defect of the double does not raise the
complexity. -/
theorem complexity_band_le {p q : Point P.count} (h : P.IsBandable p q)
    (hsame : P.SameCurve p q) (hd : (band h).doubleDefect ≤ P.doubleDefect) :
    (band h).complexity ≤ P.complexity := by
  classical
  have hk := P.isPartition_component p
  set keep := fun x =>
    Relation.EqvGen (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) p x
  have hp : keep p := .refl p
  have hq : keep q := Relation.EqvGen.mono
    (fun x y e => e.elim Or.inl fun e' => Or.inr (Or.inl e')) _ _ hsame
  have key : ∀ (τ : Perm (Point P.count)) (a b : Point P.count), (∀ y, τ (τ y) = y) →
      (∀ y, τ y ≠ y) → (∀ y, keep (τ y) ↔ keep y) → a ≠ b → keep a → keep b →
      (∀ y, ¬ keep y → repair τ a b y = τ y) ∧ ∀ y, keep (repair τ a b y) ↔ keep y := by
    intro τ a b hτ hne hkτ hab ha hb
    have hout : ∀ y, ¬ keep y → repair τ a b y = τ y := fun y hy =>
      repair_of_ne hτ (fun e => hy (e ▸ ha)) (fun e => hy (e ▸ (hkτ a).2 ha))
        (fun e => hy (e ▸ hb)) fun e => hy (e ▸ (hkτ b).2 hb)
    refine ⟨hout, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
    · by_contra hy'
      exact hy' ((hkτ y).1 (hout y hy' ▸ hy))
    · by_contra hy'
      have := hout _ hy'
      rw [repair_repair hτ] at this
      exact hy' ((hkτ _).1 (this ▸ hy))
  obtain ⟨hout₁, hkeep₁⟩ := key P.arc p q P.arc_arc P.arc_ne hk.arc h.facing.ne hp hq
  obtain ⟨hout₂, hkeep₂⟩ := key (repair P.arc p q) (P.gluePoint p) (P.gluePoint q)
    (repair_repair P.arc_arc) (repair_ne P.arc_ne) hkeep₁
    (P.gluePoint.injective.ne h.facing.ne) ((hk.glue p).2 hp) ((hk.glue q).2 hq)
  have hk' : (band h).IsPartition keep := ⟨hkeep₂, hk.flip, hk.glue⟩
  have harc : ∀ u, (part hk'.compl).arc u = (part hk.compl).arc u := fun u => by
    refine oldPoint_injective _ (((oldPoint_partArc hk'.compl u).trans ?_).trans
      (oldPoint_partArc hk.compl u).symm)
    have hu := keep_oldPoint (fun x => ¬ keep x) u
    exact (hout₂ _ hu).trans (hout₁ _ hu)
  have hrest : (part hk'.compl).complexity = (part hk.compl).complexity :=
    flagComplexity_congr (Equiv.refl _) harc (fun _ => rfl) fun _ => rfl
  have hrestd : (part hk'.compl).doubleDefect = (part hk.compl).doubleDefect :=
    FlagMove.defect_congr (Equiv.refl _) (fun u => Prod.ext (harc u.1) rfl) (fun _ => rfl)
      fun _ => rfl
  have e₁ := complexity_eq_add hk
  have e₂ := complexity_eq_add hk'
  have e₃ := doubleDefect_eq_add hk
  have e₄ := doubleDefect_eq_add hk'
  suffices (part hk').complexity ≤ (part hk).complexity by omega
  obtain ⟨u, -⟩ := exists_oldPoint keep hp
  have hconn := P.isConnected_component p
  obtain ⟨b₁, b₂⟩ := two_mul_complexity_le_doubleDefect (part hk')
  rw [complexity_eq_of_isConnected hconn ⟨u⟩]
  by_cases hfix : ∀ x, (part hk).gluePoint x ≠ x
  · have := b₂ hfix
    have hcost := (part hk).cost_eq
    have hle := (part hk).isBorderedSurface.card_double_classes_add_le
    have hone : Nat.card (Quotient (flagSetoid (part hk).arc (part hk).flipPoint
        (part hk).gluePoint)) ≤ 1 :=
      have : Subsingleton (Quotient (flagSetoid (part hk).arc (part hk).flipPoint
          (part hk).gluePoint)) :=
        ⟨fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound (hconn.flags x y)⟩
      Finite.card_le_one_iff_subsingleton.2 this
    unfold cost at hcost
    omega
  · obtain ⟨x, hx⟩ := not_forall_not.1 hfix
    have := cost_eq_of_isConnected hconn fun e => gluePoint_ne e hx
    unfold cost at this
    omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
