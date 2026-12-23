import Canon.Bridge.Proofs.Export.Invariant.SO3Components
import Canon.Bridge.Proofs.Export.Invariant.SO3KirbyMelvin
import Canon.Bridge.Proofs.WRT.AlgebraicallySplitting
import Canon.Lemmas.Links3.Proofs.WRT.SO3

/-!
# The `SO(3)` invariant: several components, and the surgery ratio

For odd `r ≥ 3` the multiplicative version of the `SO(3)` invariant that a proof in the library uses
for manifolds with several components is the official one at the root `exp (πi/r)`.  At every
primitive `2r`-th root of unity it is the official value normalised to be `1` on the 3-sphere, times
one factor `η'_r` for each component.  The surgery ratio in the colours of odd dimension is the
official invariant up to a power of `η = 2 sin (2π/r) / √r`, whose exponent is one more than the
nullity of the linking matrix.

## Main results

In the namespace `Published3.Links.SO3`:

* `isSO3ValueOfComponents_iff`: manifolds with several components, at `exp (πi/r)`.
* `isMultiplicativeSO3RTInvariant_iff`: the same at every root of unity.
* `isSO3Value_iff_eq_mul_oddColourValue`: the surgery ratio.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon Canon.LinkDiagram WRT

namespace Published3.Links.SO3

variable {M : BordismB.ClosedOrientedManifold 3} {r : ℕ} {t : ℂ}

/-- **Several components.** For odd `r ≥ 3` the official values of the `SO(3)` invariant of a closed
oriented 3-manifold with any number of components are the multiplicative values of the proof at
`A = exp (πi/r)`. For other `r` neither has a value. -/
theorem isSO3ValueOfComponents_iff :
    IsSO3ValueOfComponents r M.carrier M.orientation t ↔
      M.toOther.IsMultiplicativeSO3RTInvariant r (IsSO3Value.root r) t := by
  refine ⟨fun h => h.isMultiplicativeSO3RTInvariant (.refl _), fun h => ?_⟩
  obtain ⟨h3, hr, hprim⟩ := h.1
  obtain ⟨k, U, hU, hcover, hclosed⟩ := Export.SO3Colours.exists_components (M := M.carrier)
  have hex : ∀ i, ∃ w, IsSO3Value r (U i) (M.orientation.restrictOpens (U i)) w := fun i => by
    have : CompactSpace (U i) := isCompact_iff_compactSpace.1 (hclosed i).isCompact
    have : ConnectedSpace (U i) := isConnected_iff_connectedSpace.1 (hU i)
    obtain ⟨P, o, f, hP⟩ :=
      Export.SO3Colours.exists_isSurgeryDiagram (M.orientation.restrictOpens (U i))
    exact ⟨_, hr, h3, P, o, f, hP, rfl⟩
  choose w hw using hex
  have hv : IsSO3ValueOfComponents r M.carrier M.orientation (∏ i, w i) :=
    ⟨hr, h3, k, U, w, hU, hcover, hw, rfl⟩
  rwa [(M.toOther.existsUnique_isMultiplicativeSO3RTInvariant h3 hr hprim).unique h
    (hv.isMultiplicativeSO3RTInvariant (.refl _))]

/-- **Several components, at every root of unity.** At a unit `a` the multiplicative values of the
proof exist exactly when `a` is a primitive `2r`-th root of unity for an odd `r ≥ 3`, and they are
the official values normalised to be `1` on the 3-sphere, times one factor `η'_r` for each connected
component. -/
theorem isMultiplicativeSO3RTInvariant_iff {a : ℂˣ} :
    M.toOther.IsMultiplicativeSO3RTInvariant r a t ↔ IsPrimitiveRoot (a : ℂ) (2 * r) ∧
      ∃ w, Export.IsSO3KirbyMelvinValue r a M.carrier M.orientation w ∧
        t = WRT.eta r a ^ Nat.card (ConnectedComponents M.carrier) * w := by
  have key : ∀ {w}, IsPrimitiveRoot (a : ℂ) (2 * r) →
      Export.IsSO3KirbyMelvinValue r a M.carrier M.orientation w →
      M.toOther.IsMultiplicativeSO3RTInvariant r a
        (WRT.eta r a ^ Nat.card (ConnectedComponents M.carrier) * w) := fun {w} ha h => by
    obtain ⟨⟨h3, hr, -⟩, k, U, v, hU, hc, hv, rfl⟩ := h
    have hm := Export.SO3Colours.isMultiplicativeSO3RTInvariant_of_components hr h3 ha
      (oM := M.orientation) hc (w := fun i => so3Eta r a * v i) (fun i T hT => by
        obtain ⟨D, o, f, hD, hi⟩ := hv i
        rw [hi]
        exact Export.SO3Colours.eta_mul_diagramValue_isSO3RTInvariant hr h3 ha hD hT)
      (X := M.toOther) (.refl _)
    rw [← Export.SO3Colours.card_eq_of_components hU hc, WRT.eta_eq_so3Eta]
    rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hm
  refine ⟨fun h => ?_, fun ⟨ha, w, hw, ht⟩ => ht ▸ key ha hw⟩
  obtain ⟨h3, hr, ha⟩ := h.1
  obtain ⟨w, hw, -⟩ := Export.SO3Colours.existsUnique_kirbyMelvinValue M r h3 hr a ha
  exact ⟨ha, w, hw, (M.toOther.existsUnique_isMultiplicativeSO3RTInvariant h3 hr ha).unique h
    (key ha hw)⟩

/-- For odd `r` and a primitive `2r`-th root of unity, the symmetric `SO(3)` value of a diagram is
the surgery ratio in the colours of odd dimension times a power of `η`.  The exponent is one more
than the nullity of the linking matrix. -/
theorem so3RTValue_eq_zpow_mul_oddColourValue (D : LinkDiagram) {a : ℂˣ} (h3 : 3 ≤ r) (hr : Odd r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) :
    D.so3RTValue r a =
      so3Eta r a ^ (1 + (D.numComponents : ℤ) - (D.positiveIndex + D.negativeIndex)) *
        D.oddColourValue r a := by
  have h := so3Eta_sq_mul_curls h3 hr ha
  have hη := left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one h)
  have hb := right_ne_zero_of_mul (left_ne_zero_of_mul_eq_one h)
  have hb' := right_ne_zero_of_mul (right_ne_zero_of_mul_eq_one h)
  rw [so3RTValue, oddColourValue, neg_sub, zpow_sub₀ (mul_ne_zero hη hb), zpow_natCast,
    zpow_natCast, zpow_sub₀ hη]
  set b := bracketEval a (curl.evenKirbyBracket r)
  set b' := bracketEval a (curl.mirror.evenKirbyBracket r)
  have hq : (so3Eta r a * b) ^ D.negativeIndex * (so3Eta r a) ^ D.negativeIndex *
      b' ^ D.negativeIndex = 1 := by
    rw [← mul_pow, ← mul_pow, mul_assoc, h, one_pow]
  have e1 : so3Eta r a ^ (1 + (D.numComponents : ℤ)) = so3Eta r a ^ (1 + D.numComponents) := by
    exact_mod_cast zpow_natCast (so3Eta r a) (1 + D.numComponents)
  have e2 : so3Eta r a ^ ((D.positiveIndex : ℤ) + D.negativeIndex) =
      so3Eta r a ^ D.positiveIndex * so3Eta r a ^ D.negativeIndex := by
    rw [← pow_add]
    exact_mod_cast zpow_natCast (so3Eta r a) (D.positiveIndex + D.negativeIndex)
  rw [e1, e2]
  field_simp
  rw [mul_pow _ b D.positiveIndex]
  linear_combination so3Eta r a ^ D.positiveIndex * b ^ D.positiveIndex *
    bracketEval a (D.evenKirbyBracket r) * hq

/-- **The surgery ratio.** Let surgery on a framed link give a closed oriented 3-manifold. For odd
`r ≥ 3` the official value of the `SO(3)` invariant is, at `A = exp (πi/r)`, the surgery ratio of
any diagram of the framed link times a power of `η = 2 sin (2π/r) / √r`. The exponent is one more
than the nullity of the linking matrix. -/
theorem isSO3Value_iff_eq_mul_oddColourValue (hr : Odd r) (h3 : 3 ≤ r) {F : SpatialFramedLink}
    (hM : M.toOther.IsPresentedBy F) {D : LinkDiagram} (hD : D.RepresentsFramed F) :
    IsSO3Value r M.carrier M.orientation t ↔
      t = ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) ^
          (1 + (D.numComponents : ℤ) - (D.positiveIndex + D.negativeIndex)) *
        D.oddColourValue r (IsSO3Value.root r) := by
  rw [isSO3Value_iff_eq_so3RTValue hr h3 hM hD, so3RTValue_eq_zpow_mul_oddColourValue D h3 hr
    (IsSO3Value.isPrimitiveRoot_root h3), so3Eta_of_eq_exp (r := r) (a := IsSO3Value.root r) rfl]

end Published3.Links.SO3
