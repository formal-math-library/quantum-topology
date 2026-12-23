/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.GeneralPosition
import Canon.Lemmas.SkeinStructure.Spanning.Switch

/-!
# Induction on the number of double points

Over an oriented surface `F`, with an invertible framing parameter, a submodule of the framed
HOMFLYPT skein of `F × ℝ` is everything as soon as it contains, for every diagram, one lift,
provided that it contains the lifts of the diagrams with fewer double points: by the skein
relation the order at the double points does not matter, and every link is moved to a lift of a
diagram by general position.

## Main results

* `SkeinStructure.Spanning.mem_iff_of_spansLower`: the order at the double points does not matter.
* `SkeinStructure.Spanning.induction_diagrams`: the induction principle.
-/

open Set Filter Topology Function Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.Spanning

open Goldman Skein Skein.Fibred Homfly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold J ∞ F]
  {o : Manifold.Orientation J F} {R : Type*} [CommRing R] {a' z δ : R}
  {n : ℕ} {γ : Fin n → ℝ → F}

/-- A diagram has finitely many double points. -/
theorem finite_crossingSet_diagram (o : Manifold.Orientation J F) (hE : finrank ℝ E = 2)
    (h : IsDiagram J γ) {g : Fin n → ℝ → ℝ} (hg : IsHeights γ g) :
    (crossingSet id γ).Finite := by
  obtain ⟨r, hr⟩ := hg.exists_isGap h
  have hc := isCoreSystem_of_isBandFamily (isBandFamily_liftBands h hg.contDiff hg.periodic hr)
  have hd : (fun i s => (liftBands γ g r i (s, 0)).1) = γ := by
    funext i s; simp [liftBands_apply]
  have hreg := isRegularOver_of_isDiagram (o := o) hc (by rw [hd]; exact h)
  have hfin := hreg.finite_crossingSet (isFibred_fst hE o) hc
  have heq : crossingSet (Prod.fst : F × ℝ → F) (fun i s => liftBands γ g r i (s, 0)) =
      crossingSet id γ := by
    simp only [crossingSet, liftBands_apply, id_eq]
  rwa [heq] at hfin

/-- The double points at which two systems of heights disagree. -/
def disagreements (γ : Fin n → ℝ → F) (g g' : Fin n → ℝ → ℝ) : Set F :=
  {y | ∃ i t j t', γ i t = y ∧ γ j t' = y ∧ ¬ SameParam i t j t' ∧ g i t < g j t' ∧
    g' j t' < g' i t}

variable (S : Submodule R (FramedSkein (thickenedOrientation o) a' z δ))

/-- **The order does not matter.**  A submodule which contains the lifts of the diagrams with
fewer double points contains all lifts of a diagram or none. -/
theorem mem_iff_of_spansLower (hE : finrank ℝ E = 2) (ha : IsUnit a') (h : IsDiagram J γ)
    (hS : SpansLower S γ) {g g' : Fin n → ℝ → ℝ} (hg : IsHeights γ g) (hg' : IsHeights γ g')
    {r r' : ℝ} (hr : IsGap γ g r) (hr' : IsGap γ g' r') :
    FramedSkein.mk (thickenedOrientation o) a' z δ _
        (isBandFamily_liftBands h hg.contDiff hg.periodic hr) ∈ S ↔
      FramedSkein.mk (thickenedOrientation o) a' z δ _
        (isBandFamily_liftBands h hg'.contDiff hg'.periodic hr') ∈ S := by
  have hfin := finite_crossingSet_diagram o hE h hg
  have hsub : ∀ u, disagreements γ u g' ⊆ crossingSet id γ :=
    fun u y ⟨i, t, j, t', h1, h2, hne, _⟩ => ⟨i, j, t, t', h1, h2, hne⟩
  suffices key : ∀ (k : ℕ) (u : Fin n → ℝ → ℝ) (ρ : ℝ) (hu : IsHeights γ u) (hρ : IsGap γ u ρ),
      (disagreements γ u g').ncard = k →
      (FramedSkein.mk (thickenedOrientation o) a' z δ _
          (isBandFamily_liftBands h hu.contDiff hu.periodic hρ) ∈ S ↔
        FramedSkein.mk (thickenedOrientation o) a' z δ _
          (isBandFamily_liftBands h hg'.contDiff hg'.periodic hr') ∈ S) from key _ g r hg hr rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro u ρ hu hρ hk
  rcases (disagreements γ u g').eq_empty_or_nonempty with h0 | ⟨y, hy⟩
  · refine mem_iff_of_sameOrder S h hu hg' (fun i t j t' heq hne hlt => ?_) hρ hr'
    rcases lt_or_gt_of_ne (hg'.ne i t j t' heq hne) with hc | hc
    · exact hc
    · have hy : γ i t ∈ disagreements γ u g' := ⟨i, t, j, t', rfl, heq.symm, hne, hlt, hc⟩
      rw [h0] at hy
      exact hy.elim
  obtain ⟨i₁, t₁, i₂, t₂, hy1, hy2, hne, hσ, hdis⟩ : ∃ i₁ t₁ i₂ t₂, γ i₁ t₁ = y ∧ γ i₂ t₂ = y ∧
      ¬ SameParam i₁ t₁ i₂ t₂ ∧
      crossSign o (γ i₁ t₁) (pathVelocity J (γ i₁) t₁) (pathVelocity J (γ i₂) t₂) = 1 ∧
      ((u i₁ t₁ < u i₂ t₂ ∧ g' i₂ t₂ < g' i₁ t₁) ∨
        (u i₂ t₂ < u i₁ t₁ ∧ g' i₁ t₁ < g' i₂ t₂)) := by
    obtain ⟨i, t, j, t', h1, h2, hne, hlt, hlt'⟩ := hy
    rcases (abs_eq zero_le_one).1 (abs_crossSign o (γ i t) (pathVelocity J (γ i) t)
      (pathVelocity J (γ j) t')) with hσ | hσ
    · exact ⟨i, t, j, t', h1, h2, hne, hσ, Or.inl ⟨hlt, hlt'⟩⟩
    · refine ⟨j, t', i, t, h2, h1, fun hs => hne hs.symm, ?_, Or.inr ⟨hlt, hlt'⟩⟩
      rw [h2.trans h1.symm,
        crossSign_swap (γ i t) hE (h.transverse i t j t' (h1.trans h2.symm) hne),
        hσ, neg_neg]
  have heq : γ i₁ t₁ = γ i₂ t₂ := hy1.trans hy2.symm
  obtain ⟨a₀, ha₀, hchart⟩ := h.exists_crossingChart o hE heq hne
  rw [hσ] at hchart
  obtain ⟨Γ, hΓ⟩ := hchart (2 * (a₀ / 2)) (by linarith) (by linarith)
  obtain ⟨Γ', hΓ'⟩ := hchart (a₀ / 2) (by linarith) (by linarith)
  set G := switchHeights i₁ t₁ i₂ t₂ (a₀ / 2) u with hG
  have hp : IsHeights γ (G 1) := isHeights_switch hΓ hΓ' h hu one_ne_zero
  have hm : IsHeights γ (G (-1)) := isHeights_switch hΓ hΓ' h hu (neg_ne_zero.2 one_ne_zero)
  obtain ⟨rp, hrp⟩ := hp.exists_isGap h
  obtain ⟨rm, hrm⟩ := hm.exists_isGap h
  have hsw := switch_mem_iff S hΓ hΓ' h hu hE ha hS hrp hrm
  have hval : ∀ (v : Fin n → ℝ → ℝ), IsHeights γ v → ∀ {i j : Fin n} {t t' : ℝ},
      SameParam i t j t' → v j t' = v i t := by
    rintro v hv i j t t' ⟨rfl, m, rfl⟩
    simpa using (hv.periodic i).int_mul m t
  have hkeep : ∀ ε : ℝ, 0 < ε * (u i₁ t₁ - u i₂ t₂) → SameOrder γ u (G ε) := by
    intro ε hε i t j t' heq' hne' hlt
    rcases switchHeights_meeting hΓ hΓ' h ε heq' hne' with ⟨h1, h2, -⟩ | ⟨hi, hj, h1, h2⟩ |
      ⟨hi, hj, h1, h2⟩
    · rwa [hG, h1, h2]
    · rw [hG, h1, h2]
      rw [hval u hu hi, hval u hu hj] at hlt
      nlinarith
    · rw [hG, h1, h2]
      rw [hval u hu hi, hval u hu hj] at hlt
      nlinarith
  have hless : ∀ ε : ℝ, 0 < ε * (g' i₁ t₁ - g' i₂ t₂) →
      (disagreements γ (G ε) g').ncard < k := by
    intro ε hε
    rw [← hk]
    refine (ncard_lt_ncard (t := disagreements γ u g') ?_ (hfin.subset (hsub u)))
    have hstep : disagreements γ (G ε) g' ⊆ disagreements γ u g' \ {y} := by
      rintro x ⟨i, t, j, t', h1, h2, hne', hlt, hlt'⟩
      rcases switchHeights_meeting hΓ hΓ' h ε (h1.trans h2.symm) hne' with
        ⟨e1, e2, n1, n2⟩ | ⟨hi, hj, e1, e2⟩ | ⟨hi, hj, e1, e2⟩
      · rw [hG, e1, e2] at hlt
        refine ⟨⟨i, t, j, t', h1, h2, hne', hlt, hlt'⟩, fun hxy => ?_⟩
        exact (h.eq_or_eq i₁ t₁ i₂ t₂ i t heq (hy1.trans (h1.trans hxy).symm) hne).elim n1 n2
      · rw [hG, e1, e2] at hlt
        rw [hval g' hg' hi, hval g' hg' hj] at hlt'
        exfalso; nlinarith
      · rw [hG, e1, e2] at hlt
        rw [hval g' hg' hi, hval g' hg' hj] at hlt'
        exfalso; nlinarith
    exact ⟨fun x hx => (hstep hx).1, fun hh => (hstep (hh hy)).2 rfl⟩
  rcases hdis with ⟨hu12, hg12⟩ | ⟨hu12, hg12⟩
  · exact ((mem_iff_of_sameOrder S h hu hm (hkeep (-1) (by linarith)) hρ hrm).trans hsw.symm).trans
      (ih _ (hless 1 (by linarith)) (G 1) rp hp hrp rfl)
  · exact ((mem_iff_of_sameOrder S h hu hp (hkeep 1 (by linarith)) hρ hrp).trans hsw).trans
      (ih _ (hless (-1) (by linarith)) (G (-1)) rm hm hrm rfl)

/-- **Induction on diagrams.**  Let the framing parameter be a unit.  A submodule which contains
for every diagram some lift, provided that it contains all lifts of the diagrams with fewer
double points, is the whole skein. -/
theorem induction_diagrams (hE : finrank ℝ E = 2) (ha : IsUnit a')
    (hS : ∀ (n : ℕ) (γ : Fin n → ℝ → F) (h : IsDiagram J γ), SpansLower S γ →
      ∃ (g : Fin n → ℝ → ℝ) (r : ℝ) (hg : IsHeights γ g) (hr : IsGap γ g r),
        FramedSkein.mk (thickenedOrientation o) a' z δ _
          (isBandFamily_liftBands h hg.contDiff hg.periodic hr) ∈ S) :
    S = ⊤ := by
  have hE3 : finrank ℝ (E × ℝ) = 3 := by rw [finrank_prod, hE, finrank_self]
  have hlift : ∀ (k m : ℕ) (γ : Fin m → ℝ → F) (g : Fin m → ℝ → ℝ) (r : ℝ) (h : IsDiagram J γ)
      (hg : IsHeights γ g) (hr : IsGap γ g r), (crossingSet id γ).ncard = k →
      FramedSkein.mk (thickenedOrientation o) a' z δ _
        (isBandFamily_liftBands h hg.contDiff hg.periodic hr) ∈ S := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro m γ g r h hg hr hk
    have hlow : SpansLower S γ := fun m' γ' g' r' h' hg' hr' hlt =>
      ih _ (hk ▸ hlt) m' γ' g' r' h' hg' hr' rfl
    obtain ⟨g₀, r₀, hg₀, hr₀, hmem⟩ := hS m γ h hlow
    exact (mem_iff_of_spansLower S hE ha h hlow hg hg₀ hr hr₀).2 hmem
  have hall : ∀ (m : ℕ) (b : Fin m → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) b),
      FramedSkein.mk (thickenedOrientation o) a' z δ b hb ∈ S := by
    intro m b hb
    obtain ⟨C, hC, hC0, hreg⟩ :=
      exists_isCoreFamily_isRegularOver (isFibred_fst hE o) (isCoreSystem_of_isBandFamily hb)
    have hc := hC.2 1 (right_mem_Icc.2 zero_le_one)
    have hd := isDiagram_shadow hE hc hreg
    have hg : IsHeights (fun i s => (C 1 i s).1) fun i s => (C 1 i s).2 := by
      refine ⟨fun i => contMDiff_iff_contDiff.1 (contMDiff_snd.comp (hc.1 i)),
        fun i t => congrArg Prod.snd (hc.2.1 i t), fun i t j t' heq hne hh => ?_⟩
      exact hne (hc.2.2.2.1 i j t t' (Prod.ext heq hh))
    obtain ⟨r, hr⟩ := hg.exists_isGap hd
    refine (mk_mem_iff_of_isCoreFamily S hE3 ha hC hb
      (isBandFamily_liftBands hd hg.contDiff hg.periodic hr) (fun i s => ?_) fun i s => ?_).2
      (hlift _ m _ _ r hd hg hr rfl)
    · rw [hC0]
    · simp [liftBands_apply]
  have h0 : S.mkQ = 0 := FramedSkein.hom_ext fun m b hb => by
    rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hall m b hb
  rw [← S.ker_mkQ, h0, LinearMap.ker_zero]

end SkeinStructure.Spanning
