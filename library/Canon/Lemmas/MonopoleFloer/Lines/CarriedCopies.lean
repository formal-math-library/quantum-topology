/-
The entries of one leg in two copies, from ends which are carried along.
-/
import Canon.Lemmas.MonopoleFloer.Levels.PathLimits
import Canon.Lemmas.MonopoleFloer.Lines.SignedCopies
import Canon.Lemmas.MonopoleFloer.Signs.OfficialRatios
import Canon.Lemmas.MonopoleFloer.Signs.TurnedEnds

/-!
# Ends which are carried along a leg

Two families of data, the copies, have ways with a resting part. The limits of the monopoles stand
beside limits on two strips, and they move along this leg as partners. So the entries of both copies
are known from the numbers of these partners at the two ends of the leg.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.AreCarriedEnds`: partners which are carried along a leg.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.AreSignsOver.exists_hasEntry_of_areCarriedEnds`: **the
  entries of one leg in both copies**.
-/

open ContinuousLinearMap (adjoint)
open Manifold MonopoleFloer UniformSpace
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot SliceDatum

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {Λ : Type*}
  {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Ends of both copies which are carried along the leg `ℓ`**: the paths `p v` and `p' v` of
limits are partners, and they begin at the limits `x v` and `x' v`, seen from the references `t` and
`t'`, beside the limits `b` and `b'` on the strips. -/
structure AreCarriedEnds {Q Q' : DataPath Y W} {S : Set W} (R : PathOperator H)
    (t : ∀ z : S, (Q.datum z).Limit) (t' : ∀ z : S, (Q'.datum z).Limit)
    (J C : ∀ z : S, CopiesAt H Q Q' z →L[ℝ] CopiesAt H Q Q' z) (ℓ : unitInterval → S)
    (b b' : H →L[ℝ] H) (x : ∀ v, (Q.datum (ℓ v)).Limit) (x' : ∀ v, (Q'.datum (ℓ v)).Limit)
    (p : ∀ v, unitInterval → WithLp 2 (H × Completion (SmoothSection (Q.datum (ℓ v)).pairs)) →L[ℝ]
      WithLp 2 (H × Completion (SmoothSection (Q.datum (ℓ v)).pairs)))
    (p' : ∀ v, unitInterval → WithLp 2 (H × Completion (SmoothSection (Q'.datum (ℓ v)).pairs)) →L[ℝ]
      WithLp 2 (H × Completion (SmoothSection (Q'.datum (ℓ v)).pairs))) : Prop where
  apply_zero (v : unitInterval) : p v 0 = termSum b (adjoint ((t (ℓ v)).term - (x v).term))
  apply_zero' (v : unitInterval) : p' v 0 = termSum b' (adjoint ((t' (ℓ v)).term - (x' v).term))
  continuous : Continuous fun y : unitInterval × unitInterval =>
    (pairEquiv (.refl ℝ H) (Q.sliceChange (ℓ y.1) 0)).arrowCongr
      (pairEquiv (.refl ℝ H) (Q.sliceChange (ℓ y.1) 0)) (p y.1 y.2)
  continuous' : Continuous fun y : unitInterval × unitInterval =>
    (pairEquiv (.refl ℝ H) (Q'.sliceChange (ℓ y.1) 0)).arrowCongr
      (pairEquiv (.refl ℝ H) (Q'.sliceChange (ℓ y.1) 0)) (p' y.1 y.2)
  arePartnerPaths (v : unitInterval) :
    ArePartnerPaths (greenSum R (-(Q.datum (ℓ v)).green (t (ℓ v)).term))
      (greenSum R (-(Q'.datum (ℓ v)).green (t' (ℓ v)).term)) (J (ℓ v)) (C (ℓ v)) (p v) (p' v)

/-- The limits at monopoles which move continuously. -/
private theorem IsMonopolePath.isMovingLimit {X : DataPath Y V} {τ : ℝ → V}
    {B : Set (MonopoleFloer.Field Y)} {z : ℝ → MonopoleFloer.Field Y} (hz : X.IsMonopolePath τ B z)
    (hτ : ContDiff ℝ ∞ τ) {Q : DataPath Y W} {γ : ℝ → W} (hγ : ContDiff ℝ ∞ γ)
    (hf : ∀ t, X.frame (τ t) = Q.frame (γ t)) (hd : X.direction = Q.direction)
    {x : ∀ v : unitInterval, (Q.datum (γ v)).Limit}
    (hx : ∀ v : unitInterval, (Q.datum (γ v)).IsLimitAt (X.form (τ v)) (z v) (x v)) :
    Q.IsMovingLimit (fun v : unitInterval => γ v) x := by
  obtain ⟨y, hy, h⟩ := hz.exists_isMovingLimit hτ hγ hf hd
  obtain rfl : x = y := funext fun v => (hx v).eq (hy v)
  exact h

section Numbers

omit [CompleteSpace H] in
private theorem arePartnerPaths_of_eq {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    {R S : PathOperator H} {R' S' : PathOperator H'}
    {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')} {p q} (h : ArePartnerPaths R R' J C p q)
    (hS : S = R) (hS' : S' = R') : ArePartnerPaths S S' J C p q := by
  subst hS hS'
  exact h

variable {D D' : SliceDatum} {𝓛 : Type*} {O : OfficialLines} {R : PathOperator H}
  {b : 𝓛 → H →L[ℝ] H} {υ : Option 𝓛 → Option 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {t : D.Limit} {t' : D'.Limit} {e n : ℤ} {J C : StripCopies D D' H →L[ℝ] StripCopies D D' H}
  {f : (unitInterval → StripCopies D D' H →L[ℝ] StripCopies D D' H) →
    BorderFunction (SquarePaths (StripCopies D D' H)) (SquarePaths (StripCopies D D' H))}

omit [CompleteSpace H] in
/-- The number of a pair of partners. -/
private theorem isOfficialRatio_of_areOfficialRatios {E}
    (h : AreOfficialRatios O R b υ t t' e J C f E) (ht : t.term.toLinearMap.IsSymmetric)
    (ht' : t'.term.toLinearMap.IsSymmetric) {q q'}
    (hq : ArePartnerPaths (greenSum R (-D.green t.term)) (greenSum R (-D'.green t'.term)) J C q.1.2
      q'.1.2) (hn : E q q' = n) :
    IsOfficialRatio O R (b q.1.1.1) (b q'.1.1.1) (υ none (some q.1.1.1)) (υ none (some q'.1.1.1)) t
      q.1.1.2 t' q'.1.1.2 (f (besidePath J C q.1.2 q'.1.2)) (e * n) := by
  subst hn
  have h1 := arePartnerPaths_of_eq hq
    (congrArg (greenSum R) (D.adjoint_oppositeOperator_green ht t.isInvertible_line))
    (congrArg (greenSum R) (D'.adjoint_oppositeOperator_green ht' t'.isInvertible_line))
  exact fun σ σ' hσ hσ' => h q q' h1 σ σ' hσ hσ'

end Numbers

set_option maxHeartbeats 400000 in -- the types of both copies are compared
/-- **The entries of one leg in both copies.** The ends of the leg are carried along, and `n₀` and
`n₁` are the numbers of these partners at its beginning and at its end. -/
theorem AreSignsOver.exists_hasEntry_of_areCarriedEnds {X X' : DataPath Y V} {Q Q' : DataPath Y W}
    {S : Set W} {R : PathOperator H} {t t' u u' J C f}
    (h : Q.AreSignsOver Q' S R t t' u u' J C f) {c : ℝ} (hc : c ≠ 0) (hR : IsStatic c R)
    {C₀ C₀' : Set V} {i i' : ℝ} {l l' : Λ} {O : OfficialLines} {τ : ℝ → V} {γ : ℝ → W}
    (hX : X.HasLegEntry C₀ i lab a l O τ) (hX' : X'.HasLegEntry C₀' i' lab a l' O τ)
    (hτ : ContDiff ℝ ∞ τ) (hγ : ContDiff ℝ ∞ γ) {ℓ : unitInterval → S} (hℓ : ∀ v, (ℓ v : W) = γ v)
    (hfr : ∀ t, X.frame (τ t) = Q.frame (γ t)) (hfr' : ∀ t, X'.frame (τ t) = Q'.frame (γ t))
    (hd : X.direction = Q.direction) (hd' : X'.direction = Q'.direction)
    -- the monopoles and their limits
    {z z' : ℝ → MonopoleFloer.Field Y} (hz : X.IsMonopolePath τ (⋃ d, lab ⟨l, d⟩) z)
    (hz' : X'.IsMonopolePath τ (⋃ d, lab ⟨l', d⟩) z') {x : ∀ v, (Q.datum (ℓ v)).Limit}
    {x' : ∀ v, (Q'.datum (ℓ v)).Limit}
    (hxz : ∀ v, (Q.datum (ℓ v)).IsLimitAt (X.form (τ v)) (z v) (x v))
    (hxz' : ∀ v, (Q'.datum (ℓ v)).IsLimitAt (X'.form (τ v)) (z' v) (x' v))
    -- the partners and their numbers
    {𝓛 : Type*} {b : 𝓛 → H →L[ℝ] H} {υ : Option 𝓛 → Option 𝓛 → _}
    (hυ : IsGreenLine (one_mul (1 : ℝ)) R (fun l : Option 𝓛 => l.elim 0 b) υ) {k k' : 𝓛} {p p'}
    (hp : AreCarriedEnds R t t' J C ℓ (b k) (b k') x x' p p') {E₀ E₁} {n₀ n₁ : ℤ}
    (h₀ : AreOfficialRatios O R b υ (t (ℓ 0)) (t' (ℓ 0))
      (u (ℓ 0) (O.line _) * O.path _ (.const (t (ℓ 0))) *
        (u' (ℓ 0) (O.line _) * O.path _ (.const (t' (ℓ 0))))) (J (ℓ 0)) (C (ℓ 0)) (f (ℓ 0)) E₀)
    (h₁ : AreOfficialRatios O R b υ (t (ℓ 1)) (t' (ℓ 1))
      (u (ℓ 1) (O.line _) * O.path _ (.const (t (ℓ 1))) *
        (u' (ℓ 1) (O.line _) * O.path _ (.const (t' (ℓ 1))))) (J (ℓ 1)) (C (ℓ 1)) (f (ℓ 1)) E₁)
    (hn₀ : ∀ q q', q.1 = ((k, x 0), p 0) → q'.1 = ((k', x' 0), p' 0) → E₀ q q' = n₀)
    (hn₁ : ∀ q q', q.1 = ((k, x 1), p 1) → q'.1 = ((k', x' 1), p' 1) → E₁ q q' = n₁) :
    ∃ r₁ > 0, ∃ c c' : ℤˣ, X.HasEntry C₀ i lab l (O.signs r₁ A a) (τ 0) (τ 1) c ∧
      X'.HasEntry C₀' i' lab l' (O.signs r₁ A a) (τ 0) (τ 1) c' ∧ (c * c' : ℤ) = n₀ * n₁ := by
  have hS (v : unitInterval) : γ v ∈ S := hℓ v ▸ (ℓ v).2
  obtain rfl : ℓ = fun v => ⟨γ v, hS v⟩ := funext fun v => Subtype.ext (hℓ v)
  have hℓ' : Continuous fun v : unitInterval => (⟨γ v, hS v⟩ : S) :=
    (hγ.continuous.comp continuous_subtype_val).subtype_mk _
  have hC (w : S) : IsComplexFor (copiesGreen R (-(Q.datum w).green (t w).term) R
      (-(Q'.datum w).green (t' w).term)) (J w) (C w) :=
    (h.areCopiesStructures.isCopiesStructure w).isComplexFor hc (by norm_num : (-1 : ℝ) ≠ 0) hR
      ((Q.datum w).isStatic_green (h.isSymmetric w) (t w).isInvertible_line).neg hR
      ((Q'.datum w).isStatic_green (h.isSymmetric' w) (t' w).isInvertible_line).neg
  have h2 := h.areCopiesSigns.agreeAlong_besidePath h.areCopiesStructures hC hℓ' hp.continuous
    hp.continuous' hp.arePartnerPaths
  simp only [hp.apply_zero, hp.apply_zero'] at h2
  exact h.exists_hasEntry_mul_eq hR.isGreen hX hX' hτ hγ hℓ hfr hfr' hd hd' hz hz' hxz hxz'
    (hz.isMovingLimit hτ hγ hfr hd hxz) (hz'.isMovingLimit hτ hγ hfr' hd' hxz')
    (hυ.isInvertible (some k)) (hυ.isInvertible (some k'))
    (hυ.isSignedLine.orients none (some k)) (hυ.isSignedLine.orients none (some k')) h2
    (isOfficialRatio_of_areOfficialRatios (q := ⟨((k, x 0), p 0), hp.apply_zero 0⟩)
      (q' := ⟨((k', x' 0), p' 0), hp.apply_zero' 0⟩) h₀ (h.isSymmetric _) (h.isSymmetric' _)
        (hp.arePartnerPaths 0) (hn₀ _ _ rfl rfl))
    (isOfficialRatio_of_areOfficialRatios (q := ⟨((k, x 1), p 1), hp.apply_zero 1⟩)
      (q' := ⟨((k', x' 1), p' 1), hp.apply_zero' 1⟩) h₁ (h.isSymmetric _) (h.isSymmetric' _)
        (hp.arePartnerPaths 1) (hn₁ _ _ rfl rfl))

end FurtherProofs.MonopoleKnot.DataPath
