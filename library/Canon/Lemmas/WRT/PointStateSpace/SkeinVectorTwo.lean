/-
Skeins in a handlebody where there are no colours, and vectors of another weight.
-/
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.WRT.NonemptyLinkVanishing
import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.WRT.IntegralLattice

/-!
# Skein vectors without colours, and the weight

Where there are no colours and a circle has the value zero, as at `p = 2` and `A ^ 4 = -1`, every
filling has a map sending its skeins to vectors: the empty link goes to the vector of the filling
and every other link to zero, as all their values vanish.  That vector is not zero as soon as one
gluing of the filling has a value other than zero.  Raising the weight of a filling by `k`
multiplies the vector by `κ ^ k` where the values on gluings are unique.

## Main results

* `WRT.PointStateSpace.exists_isSkeinVectorMap_of_levelColours`: the map without colours.
* `WRT.PointStateSpace.mk_ne_zero_of_isGluedValue`: a value other than zero detects a vector.
* `WRT.PointStateSpace.exists_isSkeinVectorMap_apply_empty_ne_zero`: the map is then not zero.
* `WRT.PointStateSpace.mk_weight_add`: the vector of another weight.
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace WRT.PointStateSpace

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface}

/-- A filling of a surface without banded points with a value other than zero on one gluing has a
vector other than zero. -/
theorem mk_ne_zero_of_isGluedValue (G : PointFilling (BandedPoints.empty S))
    {E' : {E' : ExtendedSurface // IsEmpty E'.surface.carrier}} {N : ExtendedBordismB S E'.1}
    {K : Set N.toBordismB.carrier} (hK : (BandedPoints.empty S).IsTangle N.toBordismB.inCollar K)
    {v : ℂ} (hv : G.IsGluedValue p A N K v) (hv0 : v ≠ 0) : mk p A G ≠ 0 := by
  classical
  intro h0
  let z : PointFilling (BandedPoints.empty S) → ℂ := fun F =>
    if F = G then v else if h : ∃ w, F.IsGluedValue p A N K w then h.choose else 0
  have hz : ∀ F, F.IsGluedValue p A N K (z F) ∨
      ((¬ ∃ w, F.IsGluedValue p A N K w) ∧ z F = 0) := fun F => by
    by_cases hF : F = G
    · subst hF
      exact Or.inl (by simpa [z] using hv)
    · by_cases h : ∃ w, F.IsGluedValue p A N K w
      · left
        simp only [z, if_neg hF, dif_pos h]
        exact h.choose_spec
      · exact Or.inr ⟨h, by simp only [z, if_neg hF, dif_neg h]⟩
  have hle : pointKernel p A (BandedPoints.empty S) ⊔ turnbackSpan (BandedPoints.empty S) ≤
      LinearMap.ker (Finsupp.linearCombination ℂ z) := by
    refine sup_le (fun a ha => ?_) ?_
    · simp only [pointKernel, Submodule.mem_iInf] at ha
      exact ha E' N ⟨K, hK⟩ ⟨z, hz⟩
    · rw [turnbackSpan, Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨F, ⟨i, -⟩, rfl⟩
      exact Fin.elim0 i
  have := hle ((Submodule.Quotient.mk_eq_zero _).1 h0)
  rw [LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul] at this
  exact hv0 (by simpa [z] using this)

/-- Where there are no colours and a circle has the value zero, every filling has a skein vector
map: it sends the empty link to the vector of the filling and every other link to zero. -/
theorem exists_isSkeinVectorMap_of_levelColours (hp : levelColours p = ∅) (hA : (A : ℂ) ^ 4 = -1)
    {E : ExtendedSurface} [IsEmpty E.surface.carrier] (H : ExtendedBordismB E S) :
    ∃ Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
        PointStateSpace p A (BandedPoints.empty S),
      IsSkeinVectorMap H Φ ∧
      (∀ h : (BandedPoints.empty S).IsTangle H.toBordismB.outCollar
          (∅ : Set H.toBordismB.carrier),
        Φ (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A ∅) =
          mk p A ⟨⟨E, inferInstance⟩, H, ∅, h⟩) ∧
      ∀ L : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier,
        (L : Set H.toBordismB.carrier).Nonempty →
          Φ (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A L) = 0 := by
  obtain ⟨e, he⟩ := exists_linearEquiv_stateSpace (S := S) p A
  let w : PointStateSpace p A (BandedPoints.empty S) := e (StateSpace.mk p A H ∅)
  let Φ := (Skein.SkeinModule.emptyIndicator H.toBordismB.orientation ℂ A hA).smulRight w
  have hne : ∀ L : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier,
      (L : Set H.toBordismB.carrier).Nonempty →
        Φ (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A L) = 0 := fun L hL => by
    simp [Φ, Skein.SkeinModule.emptyIndicator_mk, hL.ne_empty]
  have hem : Φ (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A ∅) = w := by
    simp [Φ, Skein.SkeinModule.emptyIndicator_mk_empty]
  refine ⟨Φ, ⟨rfl, fun L hL => ?_⟩, fun h => (hem.trans (he E ‹_› H ∅)).trans (congrArg (mk p A)
    (Sigma.ext rfl (heq_of_eq (Sigma.ext rfl
      (heq_of_eq (Subtype.ext Skein.FramedLink.coe_empty)))))), hne⟩
  rcases (L : Set H.toBordismB.carrier).eq_empty_or_nonempty with hL0 | hL0
  · obtain rfl : L = ∅ := (Skein.FramedLink.eq_empty_iff _).2 hL0
    exact hem.trans (he E ‹_› H ∅)
  · rw [hne L hL0, ← he E ‹_› H L, StateSpace.mk_eq_zero_of_nonempty H L hp hA hL0, map_zero]

/-- Where there are no colours and a circle has the value zero, a filling with a gluing to a
closed manifold whose value without a link is not zero has a skein vector map that is not zero on
the empty link and is zero on every other link. -/
theorem exists_isSkeinVectorMap_apply_empty_ne_zero (hp : levelColours p = ∅)
    (hA : (A : ℂ) ^ 4 = -1) {E : ExtendedSurface} [IsEmpty E.surface.carrier]
    (H : ExtendedBordismB E S) {E' : ExtendedSurface} [IsEmpty E'.surface.carrier]
    {N : ExtendedBordismB S E'} {X : ExtendedBordismB E E'}
    {j₁ : H.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : N.toBordismB.carrier → X.toBordismB.carrier} (hG : H.IsGluing N X j₁ j₂)
    {v : ℂ} (hv : IsExtendedValue p A X ∅ v) (hv0 : v ≠ 0) :
    ∃ Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
        PointStateSpace p A (BandedPoints.empty S),
      IsSkeinVectorMap H Φ ∧ Φ (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A ∅) ≠ 0 ∧
      ∀ L : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier,
        (L : Set H.toBordismB.carrier).Nonempty →
          Φ (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A L) = 0 := by
  obtain ⟨Φ, hΦ, hempty, hne⟩ := exists_isSkeinVectorMap_of_levelColours hp hA H
  have hH : (BandedPoints.empty S).IsTangle H.toBordismB.outCollar
      (∅ : Set H.toBordismB.carrier) :=
    (isTangle_empty_outCollar_iff H _).2 ⟨∅, Skein.FramedLink.coe_empty⟩
  have hN : (BandedPoints.empty S).IsTangle N.toBordismB.inCollar
      (∅ : Set N.toBordismB.carrier) :=
    (isTangle_empty_outCollar_iff N.reverse _).2 ⟨∅, Skein.FramedLink.coe_empty⟩
  refine ⟨Φ, hΦ, hempty hH ▸ mk_ne_zero_of_isGluedValue _ (E' := ⟨E', inferInstance⟩) hN
    ⟨X, ∅, j₁, j₂, hG, ?_, hv⟩ hv0, hne⟩
  simp [Skein.FramedLink.coe_empty]

/-- A gluing of a filling of weight `m` with its weight changed to `n` has `κ ^ (n - m)` times
the value. -/
theorem isGluedValue_weight {P : BandedPoints S} (n : ℤ) (hκ : kappa p A ≠ 0)
    {E : {E : ExtendedSurface // IsEmpty E.surface.carrier}} (M : ExtendedBordismB E.1 S)
    {L : Set M.toBordismB.carrier} (hL : P.IsTangle M.toBordismB.outCollar L)
    {E' : ExtendedSurface} {N : ExtendedBordismB S E'} {K : Set N.toBordismB.carrier} {v : ℂ}
    (h : PointFilling.IsGluedValue (P := P) ⟨E, M, L, hL⟩ p A N K v) :
    PointFilling.IsGluedValue (P := P) ⟨E, { M with weight := n }, L, hL⟩ p A N K
      (kappa p A ^ (n - M.weight) * v) := by
  obtain ⟨X, LX, j₁, j₂, ⟨hX, β, hβ, hw⟩, hLX, he, he', l, U, w, hc, hd, hu, hv, rfl⟩ := h
  refine ⟨{ X with weight := X.weight + (n - M.weight) }, LX, j₁, j₂, ⟨hX, β, hβ, ?_⟩, hLX, he,
    he', l, U, w, hc, hd, hu, hv, ?_⟩
  · show X.weight + (n - M.weight) = n + N.weight - _
    rw [hw]
    ring
  · rw [zpow_add₀ hκ]
    ring

/-- Raising the weight of a filling by `k` multiplies its vector by `κ ^ k`, where `κ` is not
zero and the values on gluings are unique. -/
theorem mk_weight_add {P : BandedPoints S} (k : ℤ) (hκ : kappa p A ≠ 0)
    (huniq : ∀ (F : PointFilling P) (E' : {E' : ExtendedSurface // IsEmpty E'.surface.carrier})
      (N : ExtendedBordismB S E'.1) (K : Set N.toBordismB.carrier) (z z' : ℂ),
      F.IsGluedValue p A N K z → F.IsGluedValue p A N K z' → z = z')
    {E : {E : ExtendedSurface // IsEmpty E.surface.carrier}} (M : ExtendedBordismB E.1 S)
    {L : Set M.toBordismB.carrier} (hL : P.IsTangle M.toBordismB.outCollar L) :
    mk p A (⟨E, { M with weight := M.weight + k }, L, hL⟩ : PointFilling P) =
      kappa p A ^ k • mk p A ⟨E, M, L, hL⟩ := by
  let F : PointFilling P := ⟨E, M, L, hL⟩
  let F' : PointFilling P := ⟨E, { M with weight := M.weight + k }, L, hL⟩
  have hback : ∀ {E' : ExtendedSurface} {N : ExtendedBordismB S E'}
      {K : Set N.toBordismB.carrier} {v : ℂ},
      F'.IsGluedValue p A N K v → ∃ w, F.IsGluedValue p A N K w := fun {E' N K v} h => by
    exact ⟨_, isGluedValue_weight M.weight hκ { M with weight := M.weight + k } hL h⟩
  refine (Submodule.Quotient.eq (pointKernel p A P ⊔ turnbackSpan P) (x := Finsupp.single F' 1)
    (y := kappa p A ^ k • Finsupp.single F 1)).2 (Submodule.mem_sup_left ?_)
  simp only [pointKernel, Submodule.mem_iInf, LinearMap.mem_ker, map_sub, map_smul,
    Finsupp.linearCombination_single, sub_eq_zero, smul_eq_mul, one_mul]
  intro E' N K z
  rcases z.2 F with hF | ⟨hF, hF0⟩
  · have hF' := isGluedValue_weight (M.weight + k) hκ M hL hF
    rw [add_sub_cancel_left] at hF'
    rcases z.2 F' with h | ⟨h, -⟩
    · exact huniq F' E' N K.1 _ _ h hF'
    · exact absurd ⟨_, hF'⟩ h
  · rcases z.2 F' with h | ⟨-, h0⟩
    · exact absurd (hback h) hF
    · simp [hF0, h0]

end WRT.PointStateSpace

end
