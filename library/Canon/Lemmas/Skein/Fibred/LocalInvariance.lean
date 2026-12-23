/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.EventCusp
import Canon.Lemmas.Skein.Fibred.LocalGeneric
import Canon.Lemmas.Skein.Fibred.ShadowIsotopy
import Canon.Lemmas.Skein.Fibred.TangencyMove
import Canon.Lemmas.Skein.Fibred.TripleEvent
import Canon.Lemmas.Skein.Fibred.TwistAcrossCusp
import Canon.Lemmas.Skein.Fibred.TwistInvariance

/-!
# Invariance of the value of a band germ in one fibre chart

A smooth family of band germs in the total space of an oriented circle bundle over a surface
which moves only over the unit disc of the base chart of a fibre chart has the same value at
its two ends, if these are regular.  The family is made generic; then the shadows of the cores
are regular except at finitely many times, at which they have one cusp, one tangency or one
triple point.  Between these times the shadow diagrams are isotopic; a tangency is a second
Reidemeister move, a triple point a third one, and a cusp is a first Reidemeister move, whose
factor is paid by the half-twist number.

The invariance is proved as a local relation between the shadow diagrams of the two ends, in the
domain of the chart (`Skein.SurfaceDiagram.LocalEq`): every step of the family is an isotopy
supported in this domain or a Reidemeister move in a window of it.  So it also holds for the
diagrams, with ends on the boundary of the surface, of links with boundary which look like the
closed germs over the domain of the chart.

## Main results

* `Skein.Fibred.IsGermFamily.localEq_of_local`: the shadow diagrams of the two ends are locally
  equal up to the power of `-A³` given by half the difference of the half-twist numbers.
* `Skein.Fibred.IsGermFamily.isValue_eq_of_local`: invariance in one fibre chart.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

variable {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}

/-! ### Invariance in one fibre chart -/

/-- **Invariance in one fibre chart, as a local relation.**  Let a smooth family of band germs
move only over the unit disc of the base chart of a fibre chart, with regular ends.  Then the
half-twist numbers of the two ends differ by an even number `2 m`, and shadow diagrams of the
cores of the two ends are locally equal in the domain of the chart up to the factor
`(-A³) ^ m`, for the diagrams of every marked surface `(F, B)`: the relation holds between any
two diagrams with ends on the boundary which look like the two shadow diagrams over the domain
of the chart and agree elsewhere. -/
theorem IsGermFamily.localEq_of_local [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsSmoothlyFibred o p)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C) {B : Set F} (hB : B ⊆ (𝓡∂ 2).boundary F)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e 1 G)
    (h0 : IsRegularGerm o p (G 0)) (h1 : IsRegularGerm o p (G 1))
    {D₀ D₁ : SurfaceDiagram (∅ : Set F)}
    (hD₀ : IsShadowDiagram o p (fun i s => G 0 i (s, 0)) D₀)
    (hD₁ : IsShadowDiagram o p (fun i s => G 1 i (s, 0)) D₁) {k₀ k₁ : ℤ}
    (hk₀ : IsHalfTwistNumber o p (G 0) k₀) (hk₁ : IsHalfTwistNumber o p (G 1) k₁) :
    ∃ m : ℤ, k₁ = k₀ + 2 * m ∧ LocalEq T R A B e.source m D₀ D₁ := by
  obtain ⟨G', m, τ, hG', hloc', hG0, hG1, hτ0, hτm, hτlt, hτreg, hsteps⟩ :=
    hloc.exists_generic hp.1 hψ hG h0 h1
  -- the times are increasing
  have hmono : ∀ k, ∀ j ≤ k, k ≤ m → τ j ≤ τ k := by
    intro k
    induction k with
    | zero =>
      intro j hj _
      rw [Nat.le_zero.1 hj]
    | succ k ih =>
      intro j hj hk
      rcases Nat.lt_or_ge j (k + 1) with hlt | hge
      · exact (ih j (Nat.lt_succ_iff.1 hlt) (Nat.le_of_succ_le hk)).trans (hτlt k hk).le
      · rw [le_antisymm hj hge]
  have hge0 : ∀ j ≤ m, 0 ≤ τ j := fun j hj => hτ0 ▸ hmono j 0 (Nat.zero_le j) hj
  have hle1 : ∀ j ≤ m, τ j ≤ 1 := fun j hj => hτm ▸ hmono m j hj le_rfl
  have hC' := hG'.isCoreFamily
  have hlocC' := hloc'.isLocalCoreFamily
  have hΩ := e.open_source
  -- the shadow diagrams and the half-twist numbers at the times `τ j`
  have hchain : ∀ j ≤ m, ∀ (D : SurfaceDiagram (∅ : Set F)) (k : ℤ),
      IsShadowDiagram o p (fun i s => G' (τ j) i (s, 0)) D →
      IsHalfTwistNumber o p (G' (τ j)) k →
      ∃ l : ℤ, k = k₀ + 2 * l ∧ LocalEq T R A B e.source l D₀ D := by
    intro j
    induction j with
    | zero =>
      intro _ D k hD hk
      rw [hτ0, hG0] at hD hk
      refine ⟨0, ?_, ?_⟩
      · rw [IsHalfTwistNumber.unique hp.1 h0 hk hk₀]
        ring
      · rw [hD.unique hp h0.1.isCoreSystem h0.2.1 hD₀]
        exact LocalEq.refl _ D₀
    | succ j ih =>
      intro hj D k hD hk
      have hj' : j < m := hj
      have hrj := hτreg j hj'.le
      have hrj1 := hτreg (j + 1) hj
      obtain ⟨Dj, hDj⟩ := exists_isShadowDiagram hp hrj.1.isCoreSystem hrj.2.1
      obtain ⟨kj, hkj⟩ := hrj.exists_isHalfTwistNumber hp
      obtain ⟨l, hl, hlD⟩ := ih hj'.le Dj kj hDj hkj
      have ha := hge0 j hj'.le
      have hb := hle1 (j + 1) hj
      have hab := hτlt j hj'
      rcases hsteps j hj' with hreg | ⟨c, hc, hreg, hcusp | htan | htri⟩
      · have hkk : kj = k := hkj.eq_of_immersed hp hψ hG' hloc' ha hab.le hb
          (fun u hu e' ψ' he' i s hs => (hreg u hu).1 e' ψ' he' i s (Set.mem_univ _) hs)
          hrj hrj1 hk
        exact ⟨l, hkk ▸ hl, (hlD.trans hΩ (localEq_of_forall_isRegularOver hp hB hψ hC' hlocC' ha
          hab.le hb hreg hDj hD)).congr (add_zero l)⟩
      · obtain ⟨i, s₀, hev, htw⟩ := hcusp
        have h1 := localEq_of_isCuspEvent (T := T) (R := R) (A := A) hp hT hB hψ hG' hloc' ha
          hc.1 hc.2 hb hreg hev hDj hD
        have h2 := hkj.eq_sub_of_isCuspEvent hp hψ hG' hloc' ha hc.1 hc.2 hb hreg hev htw hrj
          hrj1 hk
        exact ⟨l - cuspSign p e ψ (fun u i s => G' u i (s, 0)) c i s₀, by rw [h2, hl]; ring,
          (hlD.trans hΩ h1.symm).congr (by ring)⟩
      · obtain ⟨i, i', s₁, s₂, hev⟩ := htan
        have hkk : kj = k := by
          refine hkj.eq_of_immersed hp hψ hG' hloc' ha hab.le hb
            (fun u hu e' ψ' he' l s hs => ?_) hrj hrj1 hk
          by_cases huc : u = c
          · subst huc
            exact hev.immersed e' ψ' he' l s hs
          · exact (hreg u hu huc).1 e' ψ' he' l s (Set.mem_univ _) hs
        exact ⟨l, hkk ▸ hl, (hlD.trans hΩ (localEq_of_isTangencyEvent hp hT hB hψ hG' hloc' ha
          hc.1 hc.2 hb hreg hev hDj hD)).congr (add_zero l)⟩
      · obtain ⟨i, i', i'', s₁, s₂, s₃, hev⟩ := htri
        have hkk : kj = k := by
          refine hkj.eq_of_immersed hp hψ hG' hloc' ha hab.le hb
            (fun u hu e' ψ' he' l s hs => ?_) hrj hrj1 hk
          by_cases huc : u = c
          · subst huc
            exact hev.immersed e' ψ' he' l s hs
          · exact (hreg u hu huc).1 e' ψ' he' l s (Set.mem_univ _) hs
        exact ⟨l, hkk ▸ hl, (hlD.trans hΩ (localEq_of_isTripleEvent hp hT hB hψ hG' hloc' ha
          hc.1 hc.2 hb hreg hev hDj hD)).congr (add_zero l)⟩
  refine hchain m le_rfl D₁ k₁ ?_ ?_
  · rw [hτm, hG1]
    exact hD₁
  · rw [hτm, hG1]
    exact hk₁

/-- **Invariance in one fibre chart.**  Let a smooth family of band germs move
only over the unit disc of the base chart of a fibre chart.  If the two ends are regular, the
value is the same at both ends. -/
theorem IsGermFamily.isValue_eq_of_local [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsSmoothlyFibred o p)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e 1 G)
    (h0 : IsRegularGerm o p (G 0)) (h1 : IsRegularGerm o p (G 1))
    {x₀ x₁ : LoopSkein T R A (∅ : Set F)}
    (hx₀ : IsValue R A T o p (G 0) x₀) (hx₁ : IsValue R A T o p (G 1) x₁) : x₀ = x₁ := by
  obtain ⟨D₀, k₀, hD₀, hk₀, rfl⟩ := hx₀
  obtain ⟨D₁, k₁, hD₁, hk₁, rfl⟩ := hx₁
  obtain ⟨m, hm, h⟩ := hG.localEq_of_local (T := T) (R := R) (A := A) hp hT (Set.empty_subset _)
    hψ hloc h0 h1 hD₀ hD₁ hk₀ hk₁
  rw [h.mk_eq, hm, smul_smul, ← Units.val_mul, ← zpow_add]
  congr 4
  omega

end Skein.Fibred
