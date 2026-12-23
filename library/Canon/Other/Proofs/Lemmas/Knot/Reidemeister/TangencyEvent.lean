import Canon.Other.Proofs.Lemmas.Analysis.TangencyUnfolding
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Events
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Steps

/-!
# A tangency of a moving link

Near the time of a tangency the codes on one side in time have two more crossings, of opposite
signs, at both of which the same strand is upper, and on both strands their visits follow each
other directly. They are related to the codes on the other side by one second Reidemeister move.
-/

noncomputable section

open Set Filter Topology

namespace Canon

namespace LinkDiagram

/-- If the visits of one code are those of another and two more crossings of opposite signs, which
follow each other directly on both strands, each strand keeping its height, then those crossings
bound a bigon whose erasure gives the other code. -/
theorem exists_isBigon_of_adjacent {C I I' : Type*} {D D' : LinkDiagram}
    {Q : (C ⊕ Bool) × Bool → I × ℝ} {P : C × Bool → I' × ℝ}
    {e : Fin D.numCrossings ≃ C ⊕ Bool} {e' : Fin D'.numCrossings ≃ C}
    (he : D.FollowsOrder (Q ∘ Prod.map e id)) (he' : D'.FollowsOrder (P ∘ Prod.map e' id))
    (hcomp : ∀ x y, (P x).1 = (P y).1 ↔
      (Q (Prod.map Sum.inl id x)).1 = (Q (Prod.map Sum.inl id y)).1)
    (hfloor : ∀ x y, (P x).1 = (P y).1 → x ≠ y → ⌊(P y).2 - (P x).2⌋ =
      ⌊(Q (Prod.map Sum.inl id y)).2 - (Q (Prod.map Sum.inl id x)).2⌋)
    (hpos : ∀ c, D'.isPositive c = D.isPositive (e.symm (.inl (e' c))))
    (hn : D'.numComponents = D.numComponents)
    (hopp : D.isPositive (e.symm (.inr false)) ≠ D.isPositive (e.symm (.inr true))) {β k : Bool}
    (hA : (Q (.inr true, β)).1 = (Q (.inr false, β)).1)
    (hAgap : ∀ y, (Q y).1 = (Q (.inr false, β)).1 → y ≠ (.inr true, β) →
      circleGap (Q (.inr false, β)).2 (Q (.inr true, β)).2 <
        circleGap (Q (.inr false, β)).2 (Q y).2)
    (hB : (Q (.inr (!k), !β)).1 = (Q (.inr k, !β)).1)
    (hBgap : ∀ y, (Q y).1 = (Q (.inr k, !β)).1 → y ≠ (.inr (!k), !β) →
      circleGap (Q (.inr k, !β)).2 (Q (.inr (!k), !β)).2 <
        circleGap (Q (.inr k, !β)).2 (Q y).2) :
    ∃ s t, D.IsBigon (e.symm (.inr false)) (e.symm (.inr true)) s t ∧
      D.IsErasure {e.symm (.inr false), e.symm (.inr true)} D'.toUnorientedDiagram
        fun c => e.symm (.inl (e' c)) := by
  let ι : Fin D'.numCrossings → Fin D.numCrossings := fun c => e.symm (.inl (e' c))
  have hι : Function.Injective ι := fun c d hcd =>
    e'.injective (Sum.inl.inj (e.symm.injective hcd))
  have hιr : ∀ d, d ∈ Set.range ι ↔
      d ∉ ({e.symm (.inr false), e.symm (.inr true)} : Finset _) := fun d => by
    rw [Finset.mem_insert, Finset.mem_singleton, e.eq_symm_apply, e.eq_symm_apply]
    refine ⟨fun ⟨c, hc⟩ => by simp [← hc, ι], fun hd => ?_⟩
    cases hd' : e d with
    | inl c => exact ⟨e'.symm c, by simp [ι, ← hd']⟩
    | inr j => cases j <;> simp [hd'] at hd
  have hkeep : KeepsOrder (P ∘ Prod.map e' id) (Q ∘ Prod.map e id) (Prod.map ι id) := by
    refine keepsOrder_of_floor he' he (hι.prodMap Function.injective_id) (fun x y => ?_)
      fun x y hxy hne => ?_
    · simpa [ι, Prod.map] using hcomp (Prod.map e' id x) (Prod.map e' id y)
    · simpa [ι, Prod.map] using hfloor (Prod.map e' id x) (Prod.map e' id y) hxy
        fun h => hne ((e'.injective.prodMap Function.injective_id) h)
  have hedge : ∀ x y, (Q y).1 = (Q x).1 →
      (∀ z, (Q z).1 = (Q x).1 → z ≠ y → circleGap (Q x).2 (Q y).2 < circleGap (Q x).2 (Q z).2) →
      D.edge (e.symm x.1, D.outSlot (e.symm x.1) x.2) =
        (e.symm y.1, D.inSlot (e.symm y.1) y.2) := fun x y hy h =>
    he.edge_eq (x := (e.symm x.1, x.2)) (y := (e.symm y.1, y.2)) (by simpa using hy)
      fun z hz hzy => by
        simpa [Prod.map] using h (e z.1, z.2) (by simpa [Prod.map] using hz) fun h' => hzy (by
          simp [← h'])
  obtain ⟨s, t, hst⟩ := D.exists_isBigon (c := e.symm (.inr false)) (d := e.symm (.inr true))
    (b := β) (by simp) hopp (hedge (.inr false, β) (.inr true, β) hA hAgap) (by
      cases k
      · exact Or.inl (hedge (.inr false, !β) (.inr true, !β) hB hBgap)
      · exact Or.inr (hedge (.inr true, !β) (.inr false, !β) hB hBgap))
  exact ⟨s, t, hst, isErasure_of_keepsOrder he he' hι hιr hpos hkeep hn⟩

end LinkDiagram

namespace MarkedCode

open LinkDiagram

variable {C κ : Type*} {free : κ}

/-- If the crossings of one link are those of another and two more of opposite signs, whose visits
follow each other directly on both strands, each strand keeping its height, then their codes
differ by a second Reidemeister move. -/
theorem isMoveTwo_of_adjacent_pair {L L' : Link} {X Y : MarkedCode κ}
    {μ : Fin L.numComponents × ℝ → κ} {μ' : Fin L'.numComponents × ℝ → κ}
    (hX : X.IsProjectionOf L μ) (hY : Y.IsProjectionOf L' μ')
    (hμ : ∀ p q, SameParam p q → μ p = μ q) (hμ' : ∀ p q, SameParam p q → μ' p = μ' q)
    (hm : L'.numComponents = L.numComponents)
    {Q : (C ⊕ Bool) × Bool → Fin L.numComponents × ℝ}
    {P : C × Bool → Fin L'.numComponents × ℝ}
    (hQ : L.IsCrossingList Q) (hP : L'.IsCrossingList P)
    (hcomp : ∀ x y, (P x).1 = (P y).1 ↔
      (Q (Prod.map Sum.inl id x)).1 = (Q (Prod.map Sum.inl id y)).1)
    (hfloor : ∀ x y, (P x).1 = (P y).1 → x ≠ y → ⌊(P y).2 - (P x).2⌋ =
      ⌊(Q (Prod.map Sum.inl id y)).2 - (Q (Prod.map Sum.inl id x)).2⌋)
    (hsign : ∀ c, 0 < Link.planeCross (deriv (L'.shadow (P (c, true)).1) (P (c, true)).2)
        (deriv (L'.shadow (P (c, false)).1) (P (c, false)).2) ↔
      0 < Link.planeCross (deriv (L.shadow (Q (.inl c, true)).1) (Q (.inl c, true)).2)
        (deriv (L.shadow (Q (.inl c, false)).1) (Q (.inl c, false)).2))
    (hopp : ¬ (0 < Link.planeCross
          (deriv (L.shadow (Q (.inr false, true)).1) (Q (.inr false, true)).2)
          (deriv (L.shadow (Q (.inr false, false)).1) (Q (.inr false, false)).2) ↔
        0 < Link.planeCross
          (deriv (L.shadow (Q (.inr true, true)).1) (Q (.inr true, true)).2)
          (deriv (L.shadow (Q (.inr true, false)).1) (Q (.inr true, false)).2)))
    (hmark : ∀ c, μ' (P (c, false)) = μ (Q (.inl c, false)))
    (hfree : ∀ j, μ (Q (.inr j, false)) = free)
    {β k : Bool}
    (hA : (Q (.inr true, β)).1 = (Q (.inr false, β)).1)
    (hAgap : ∀ y, (Q y).1 = (Q (.inr false, β)).1 → y ≠ (.inr true, β) →
      circleGap (Q (.inr false, β)).2 (Q (.inr true, β)).2 <
        circleGap (Q (.inr false, β)).2 (Q y).2)
    (hB : (Q (.inr (!k), !β)).1 = (Q (.inr k, !β)).1)
    (hBgap : ∀ y, (Q y).1 = (Q (.inr k, !β)).1 → y ≠ (.inr (!k), !β) →
      circleGap (Q (.inr k, !β)).2 (Q (.inr (!k), !β)).2 <
        circleGap (Q (.inr k, !β)).2 (Q y).2) :
    X.IsMoveTwo Y free := by
  obtain ⟨D, m⟩ := X
  obtain ⟨D', m'⟩ := Y
  obtain ⟨e, he, -, hes, hem⟩ := hX.exists_equiv hμ hQ
  obtain ⟨e', he', -, hes', hem'⟩ := hY.exists_equiv hμ' hP
  dsimp only at e e' he he' hes hes' hem hem' ⊢
  have hpos : ∀ c, D'.isPositive c = D.isPositive (e.symm (.inl (e' c))) := fun c => by
    rw [Bool.eq_iff_iff, hes', hes]
    simpa using hsign (e' c)
  obtain ⟨s, t, hst, herase⟩ := exists_isBigon_of_adjacent he he' hcomp hfloor hpos
    (by rw [hX.1.numComponents_eq, hY.1.numComponents_eq, hm]) (fun h => hopp (by
      have h₁ := hes (e.symm (.inr false))
      have h₂ := hes (e.symm (.inr true))
      simp only [Equiv.apply_symm_apply, h] at h₁ h₂
      exact h₁.symm.trans h₂)) hA hAgap hB hBgap
  refine ⟨_, _, s, t, _, hst, herase, hpos, fun c => ?_, ?_, ?_⟩
  · dsimp only
    rw [hem', hem, hmark]
    simp
  · dsimp only
    rw [hem, Equiv.apply_symm_apply]
    exact hfree false
  · dsimp only
    rw [hem, Equiv.apply_symm_apply]
    exact hfree true

end MarkedCode

namespace CurveFamily

variable {F : CurveFamily} {τ₀ : ℝ}

/-- Listed crossings and two crossings in a pair of windows that they avoid, one strand upper at
both, make a list. -/
theorem exists_isCrossingList_sum {C : Type*} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    {P : C × Bool → Fin F.numComponents × ℝ}
    (hmeet : ∀ c, F.plane (P (c, true)).1 (τ, (P (c, true)).2) =
      F.plane (P (c, false)).1 (τ, (P (c, false)).2))
    (hlt : ∀ c, F.height (P (c, false)).1 (τ, (P (c, false)).2) <
      F.height (P (c, true)).1 (τ, (P (c, true)).2))
    (hinj : ∀ x y, SameParam (P x) (P y) → x = y) {i j : Fin F.numComponents} {β : Bool}
    {l r l' r' : ℝ} (hlr : r < l + 1) (hlr' : r' < l' + 1) {u v u' v' : ℝ}
    (hu : u ∈ Icc l r) (hv : v ∈ Icc l r) (hu' : u' ∈ Icc l' r') (hv' : v' ∈ Icc l' r')
    (huv : u < v) (heq : F.plane i (τ, u) = F.plane j (τ, u'))
    (heq' : F.plane i (τ, v) = F.plane j (τ, v'))
    (huniq : ∀ s ∈ Icc l r, ∀ t ∈ Icc l' r', F.plane i (τ, s) = F.plane j (τ, t) →
      s = u ∧ t = u' ∨ s = v ∧ t = v')
    (hz : ∀ s ∈ Icc l r, ∀ t ∈ Icc l' r',
      cond β (F.height j (τ, t) < F.height i (τ, s)) (F.height i (τ, s) < F.height j (τ, t)))
    (hdisj : ∀ s ∈ Icc l r, ∀ t ∈ Icc l' r', ¬ SameParam (i, s) (j, t))
    (hwin : ∀ y, ∀ s ∈ Icc l r, ¬ SameParam (i, s) (P y))
    (hwin' : ∀ y, ∀ t ∈ Icc l' r', ¬ SameParam (j, t) (P y))
    (hcov : ∀ p q, F.IsMeeting τ p q → F.height q.1 (τ, q.2) < F.height p.1 (τ, p.2) →
      (∃ c, SameParam (P (c, true)) p ∧ SameParam (P (c, false)) q) ∨
        ∃ s ∈ Icc l r, ∃ t ∈ Icc l' r', SameParam (i, s) p ∧ SameParam (j, t) q ∨
          SameParam (j, t) p ∧ SameParam (i, s) q) :
    u' ≠ v' ∧ ∃ Q : (C ⊕ Bool) × Bool → Fin F.numComponents × ℝ,
      (∀ c β', Q (.inl c, β') = P (c, β')) ∧ (F.link hτ).IsCrossingList Q ∧
        ∀ k, Q (.inr k, β) = (i, cond k v u) ∧ Q (.inr k, !β) = (j, cond k v' u') := by
  have hne : u' ≠ v' := fun e => by
    have hm : F.IsMeeting τ (i, u) (i, v) :=
      ⟨heq.trans ((congrArg (fun t => F.plane j (τ, t)) e).trans heq'.symm),
        fun h => huv.ne (eq_of_sameParam_of_mem_window hu hv hlr h)⟩
    have key : ∀ a b, a ∈ Icc l r → b ∈ Icc l r → F.IsMeeting τ (i, a) (i, b) →
        ¬ F.height i (τ, b) < F.height i (τ, a) := fun a b ha hb hm hlt' => by
      rcases hcov _ _ hm hlt' with ⟨c, hc, -⟩ | ⟨s, -, t, ht, ⟨-, h⟩ | ⟨h, -⟩⟩
      · exact hwin _ a ha hc.symm
      · exact hdisj b hb t ht h.symm
      · exact hdisj a ha t ht h.symm
    exact height_ne_of_isMeeting hτ hm
      (le_antisymm (not_lt.1 (key u v hu hv hm)) (not_lt.1 (key v u hv hu hm.symm)))
  let Q : (C ⊕ Bool) × Bool → Fin F.numComponents × ℝ := fun y =>
    y.1.elim (fun c => P (c, y.2)) fun k =>
      cond (y.2 == β) (i, cond k v u) (j, cond k v' u')
  have hpar : ∀ k, cond k v u ∈ Icc l r ∧ cond k v' u' ∈ Icc l' r' ∧
      F.plane i (τ, cond k v u) = F.plane j (τ, cond k v' u') := fun k => by
    cases k
    exacts [⟨hu, hu', heq⟩, ⟨hv, hv', heq'⟩]
  have hval : ∀ k, Q (.inr k, β) = (i, cond k v u) ∧ Q (.inr k, !β) = (j, cond k v' u') := fun k =>
    ⟨by simp [Q], by cases β <;> rfl⟩
  have hnew : ∀ k β', (∃ s ∈ Icc l r, Q (.inr k, β') = (i, s)) ∨
      ∃ t ∈ Icc l' r', Q (.inr k, β') = (j, t) := fun k β' => by
    rcases Bool.eq_or_eq_not β' β with rfl | rfl
    exacts [Or.inl ⟨_, (hpar k).1, (hval k).1⟩, Or.inr ⟨_, (hpar k).2.1, (hval k).2⟩]
  refine ⟨hne, Q, fun c β' => rfl, isCrossingList hτ ?_ ?_ ?_ (fun p q hm hlt' => ?_), hval⟩
  · rintro (c | k)
    · exact hmeet c
    · cases β
      exacts [(hpar k).2.2.symm, (hpar k).2.2]
  · rintro (c | k)
    · exact hlt c
    · have := hz _ (hpar k).1 _ (hpar k).2.1
      cases β <;> exact this
  · rintro ⟨c | k, β₁⟩ ⟨c' | k', β₂⟩ hs
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hinj (c, β₁) (c', β₂) hs)
      rfl
    · rcases hnew k' β₂ with ⟨s, hs', e⟩ | ⟨s, hs', e⟩ <;> rw [e] at hs
      exacts [absurd hs.symm (hwin _ s hs'), absurd hs.symm (hwin' _ s hs')]
    · rcases hnew k β₁ with ⟨s, hs', e⟩ | ⟨s, hs', e⟩ <;> rw [e] at hs
      exacts [absurd hs (hwin _ s hs'), absurd hs (hwin' _ s hs')]
    · rcases Bool.eq_or_eq_not β₁ β with e₁ | e₁ <;>
        rcases Bool.eq_or_eq_not β₂ β with e₂ | e₂ <;> rw [e₁, e₂] at hs ⊢
      · rw [(hval k).1, (hval k').1] at hs
        have h' := eq_of_sameParam_of_mem_window (hpar k).1 (hpar k').1 hlr hs
        cases k <;> cases k' <;> first | rfl | exact absurd h' huv.ne | exact absurd h'.symm huv.ne
      · rw [(hval k).1, (hval k').2] at hs
        exact absurd hs (hdisj _ (hpar k).1 _ (hpar k').2.1)
      · rw [(hval k).2, (hval k').1] at hs
        exact absurd hs.symm (hdisj _ (hpar k').1 _ (hpar k).2.1)
      · rw [(hval k).2, (hval k').2] at hs
        have h' := eq_of_sameParam_of_mem_window (hpar k).2.1 (hpar k').2.1 hlr' hs
        cases k <;> cases k' <;> first | rfl | exact absurd h' hne | exact absurd h'.symm hne
  · rcases hcov p q hm hlt' with ⟨c, h₁, h₂⟩ | ⟨s, hs, t, ht, h⟩
    · exact ⟨.inl c, h₁, h₂⟩
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have hst := hz s hs t ht
      have hlt₀ : F.height j (τ, t) < F.height i (τ, s) := by
        rwa [height_eq_of_sameParam h₁ τ, height_eq_of_sameParam h₂ τ] at hlt'
      cases β
      · exact absurd hst hlt₀.not_gt
      rcases huniq s hs t ht (hm.congr h₁.symm h₂.symm).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨.inr false, h₁, h₂⟩, ⟨.inr true, h₁, h₂⟩]
    · have hst := hz s hs t ht
      have hlt₀ : F.height i (τ, s) < F.height j (τ, t) := by
        rwa [height_eq_of_sameParam h₁ τ, height_eq_of_sameParam h₂ τ] at hlt'
      cases β
      · rcases huniq s hs t ht (hm.congr h₁.symm h₂.symm).1.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨.inr false, h₁, h₂⟩, ⟨.inr true, h₁, h₂⟩]
      · exact absurd hst hlt₀.not_gt

/-- At a tangency the two velocities are parallel. -/
lemma IsTangencyAt.exists_eq_smul {a b : Fin F.numComponents × ℝ} (h : F.IsTangencyAt τ₀ a b) :
    ∃ c : ℝ, partialParam (F.plane a.1) (τ₀, a.2) = c • partialParam (F.plane b.1) (τ₀, b.2) := by
  obtain ⟨i₀, s₀⟩ := a
  obtain ⟨j₀, t₀⟩ := b
  have hv0 : partialParam (F.plane j₀) (τ₀, t₀) ≠ 0 := h.immersed j₀ t₀
  have hx := h.cross_eq_zero
  simp only [cross, Link.planeCross] at hx
  set f' := partialParam (F.plane i₀) (τ₀, s₀)
  set g' := partialParam (F.plane j₀) (τ₀, t₀)
  by_cases hg : g'.1 = 0
  · have hg₂ : g'.2 ≠ 0 := fun e => hv0 (Prod.ext hg e)
    refine ⟨f'.2 / g'.2, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul, hg, mul_zero]
      have : f'.1 * g'.2 = 0 := by rw [hg] at hx; linarith
      exact (mul_eq_zero.1 this).resolve_right hg₂
    · simp [div_mul_cancel₀ _ hg₂]
  · refine ⟨f'.1 / g'.1, Prod.ext (by simp [div_mul_cancel₀ _ hg]) ?_⟩
    simp only [Prod.smul_snd, smul_eq_mul]
    field_simp
    linarith

/-- The unfolding of a tangency of a moving link. -/
theorem IsTangencyAt.exists_unfolding {a b : Fin F.numComponents × ℝ}
    (h : F.IsTangencyAt τ₀ a b) : ∀ ε > 0, ∃ δ ρ κ : ℝ, 0 < δ ∧ δ ≤ ε ∧ 0 < ρ ∧ ρ ≤ ε ∧ κ ≠ 0 ∧
      ∀ᶠ τ in 𝓝 τ₀,
      (0 < κ * (τ - τ₀) → ∀ s ∈ Icc (a.2 - δ) (a.2 + δ), ∀ t ∈ Icc (b.2 - ρ) (b.2 + ρ),
        F.plane a.1 (τ, s) ≠ F.plane b.1 (τ, t)) ∧
      (τ = τ₀ → ∀ s ∈ Icc (a.2 - δ) (a.2 + δ), ∀ t ∈ Icc (b.2 - ρ) (b.2 + ρ),
        F.plane a.1 (τ, s) = F.plane b.1 (τ, t) → s = a.2 ∧ t = b.2) ∧
      (κ * (τ - τ₀) < 0 → ∃ u v u' v', u ∈ Icc (a.2 - δ) (a.2 + δ) ∧
        v ∈ Icc (a.2 - δ) (a.2 + δ) ∧ u' ∈ Icc (b.2 - ρ) (b.2 + ρ) ∧
        v' ∈ Icc (b.2 - ρ) (b.2 + ρ) ∧ u < v ∧
        F.plane a.1 (τ, u) = F.plane b.1 (τ, u') ∧ F.plane a.1 (τ, v) = F.plane b.1 (τ, v') ∧
        F.cross τ (a.1, u) (b.1, u') * F.cross τ (a.1, v) (b.1, v') < 0 ∧
        ∀ s ∈ Icc (a.2 - δ) (a.2 + δ), ∀ t ∈ Icc (b.2 - ρ) (b.2 + ρ),
          F.plane a.1 (τ, s) = F.plane b.1 (τ, t) → s = u ∧ t = u' ∨ s = v ∧ t = v') := by
  obtain ⟨c, hc⟩ := h.exists_eq_smul
  exact exists_tangency_unfolding (F.contDiff_plane a.1) (F.contDiff_plane b.1)
    h.isMeeting.1 rfl (h.immersed b.1 b.2) hc
    (by simpa [Link.planeCross] using h.curvature_ne c hc)
    (by simpa [Link.planeCross] using h.speed_ne)

/-- Near a pair of parameters at a tangency there are no other meetings with nonzero cross
product. -/
lemma IsTangencyAt.eventually_cross_eq_zero {a b : Fin F.numComponents × ℝ}
    (h : F.IsTangencyAt τ₀ a b) {i j : Fin F.numComponents} {s t : ℝ}
    (heq : F.plane i (τ₀, s) = F.plane j (τ₀, t)) (hst : ¬ SameParam (i, s) (j, t))
    (hx : F.cross τ₀ (i, s) (j, t) = 0) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (s, t), F.IsMeeting τ₀ (i, w.1) (j, w.2) →
      F.cross τ₀ (i, w.1) (j, w.2) = 0 := by
  have hunf := h.exists_unfolding
  obtain ⟨i₀, s₀⟩ := a
  obtain ⟨j₀, t₀⟩ := b
  obtain ⟨δ, ρ, κ, hδ, -, hρ, -, -, hev⟩ := hunf 1 one_pos
  have huniq := hev.self_of_nhds.2.1 rfl
  rcases h.sameParam _ _ ⟨heq, hst⟩ hx with ⟨⟨hi, k, hk⟩, hj, m, hm⟩ | ⟨⟨hi, k, hk⟩, hj, m, hm⟩
  · simp only at hi hk hj hm
    filter_upwards [prod_mem_nhds
      (Ioo_mem_nhds (by linarith : s₀ - δ + k < s) (by linarith : s < s₀ + δ + k))
      (Ioo_mem_nhds (by linarith : t₀ - ρ + m < t) (by linarith : t < t₀ + ρ + m))]
      with w hw hmw
    have e₁ : SameParam (i₀, w.1 - k) (i, w.1) := ⟨hi, k, by simp⟩
    have e₂ : SameParam (j₀, w.2 - m) (j, w.2) := ⟨hj, m, by simp⟩
    obtain ⟨h₁, h₂⟩ := huniq (w.1 - k) ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
      (w.2 - m) ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
      (hmw.congr e₁.symm e₂.symm).1
    rw [cross_eq_of_sameParam e₁ e₂, h₁, h₂]
    exact h.cross_eq_zero
  · simp only at hi hk hj hm
    filter_upwards [prod_mem_nhds
      (Ioo_mem_nhds (by linarith : t₀ - ρ + k < s) (by linarith : s < t₀ + ρ + k))
      (Ioo_mem_nhds (by linarith : s₀ - δ + m < t) (by linarith : t < s₀ + δ + m))]
      with w hw hmw
    have e₁ : SameParam (j₀, w.1 - k) (i, w.1) := ⟨hi, k, by simp⟩
    have e₂ : SameParam (i₀, w.2 - m) (j, w.2) := ⟨hj, m, by simp⟩
    obtain ⟨h₁, h₂⟩ := huniq (w.2 - m) ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
      (w.1 - k) ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
      (hmw.congr e₁.symm e₂.symm).1.symm
    rw [cross_eq_of_sameParam e₁ e₂, cross_swap, h₁, h₂]
    exact neg_eq_zero.2 h.cross_eq_zero

/-- Near a tangency the links at other times are in general position; on one side in time their
crossings are the followed ones, and on the other two more, of opposite signs, on both strands of
which the visits near the tangency follow each other directly, each strand keeping its height. -/
theorem IsTangencyAt.exists_lists (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1) {a b : Fin F.numComponents × ℝ}
    (h : F.IsTangencyAt τ₀ a b) {r : ℝ} (hr : 0 < r) :
    ∃ (C : Type) (_ : Fintype C) (P : ℝ → C × Bool → Fin F.numComponents × ℝ) (κ : ℝ) (β : Bool),
      F.IsTracking τ₀ P ∧ κ ≠ 0 ∧ (∀ x y, SameParam (P τ₀ x) (P τ₀ y) → x = y) ∧
      (∀ y, ¬ SameParam a (P τ₀ y) ∧ ¬ SameParam b (P τ₀ y)) ∧
      (∀ p q, F.IsMeeting τ₀ p q → F.cross τ₀ p q ≠ 0 → ∃ y, SameParam (P τ₀ y) p) ∧
      ∀ᶠ τ in 𝓝 τ₀, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (τ ≠ τ₀ → (F.link hτ).IsGeneric) ∧
        (0 < κ * (τ - τ₀) → (F.link hτ).IsCrossingList (P τ)) ∧
        (κ * (τ - τ₀) < 0 → ∃ Q : (C ⊕ Bool) × Bool → Fin F.numComponents × ℝ,
          (∀ c β', Q (.inl c, β') = P τ (c, β')) ∧ (F.link hτ).IsCrossingList Q ∧
          (∀ k β', (Q (.inr k, β')).1 = (cond (β' == β) a b).1 ∧
            |(Q (.inr k, β')).2 - (cond (β' == β) a b).2| ≤ r) ∧
          (Q (.inr false, β)).2 < (Q (.inr true, β)).2 ∧
          (Q (.inr false, !β)).2 ≠ (Q (.inr true, !β)).2 ∧
          ¬ (0 < F.cross τ (Q (.inr false, true)) (Q (.inr false, false)) ↔
            0 < F.cross τ (Q (.inr true, true)) (Q (.inr true, false))) ∧
          ∀ k β', (Q (.inr k, β')).2 < (Q (.inr (!k), β')).2 → ∀ y,
            (Q y).1 = (Q (.inr k, β')).1 → y ≠ (.inr (!k), β') →
              circleGap (Q (.inr k, β')).2 (Q (.inr (!k), β')).2 <
                circleGap (Q (.inr k, β')).2 (Q y).2) := by
  have hunf := h.exists_unfolding
  obtain ⟨i₀, s₀⟩ := a
  obtain ⟨j₀, t₀⟩ := b
  have hI₀ : τ₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ₀
  have hor : ∀ p q, F.IsMeeting τ₀ p q → F.cross τ₀ p q = 0 →
      SameParam (i₀, s₀) p ∧ SameParam (j₀, t₀) q ∨ SameParam (j₀, t₀) p ∧ SameParam (i₀, s₀) q :=
    h.sameParam
  -- at the time of the tangency the other meetings are transversal
  obtain ⟨C, _, P₀, hmem, hmeet, hlt, hcross, hlist, hpair⟩ :=
    exists_transversal_list hI₀ fun i j s _ t _ heq => by
      by_cases hst : SameParam (i, s) (j, t)
      · exact Or.inl ⟨hst, h.immersed i s⟩
      by_cases hx : F.cross τ₀ (i, s) (j, t) = 0
      · exact Or.inr (Or.inr (h.eventually_cross_eq_zero heq hst hx))
      · exact Or.inr (Or.inl hx)
  have hinj₀ := eq_of_sameParam_of_hasNoTriple h.noTriple hmeet hlt hmem hpair
  obtain ⟨P, hP, htrack⟩ := F.exists_isTracking τ₀ P₀ hmeet hlt hcross
  subst hP
  have hne : ∀ y, ¬ SameParam (i₀, s₀) (P τ₀ y) ∧ ¬ SameParam (j₀, t₀) (P τ₀ y) := by
    rintro ⟨c, e⟩
    have hy : F.IsMeeting τ₀ (P τ₀ (c, e)) (P τ₀ (c, !e)) ∧
        F.cross τ₀ (P τ₀ (c, e)) (P τ₀ (c, !e)) ≠ 0 := by
      have h₀ : F.IsMeeting τ₀ (P τ₀ (c, true)) (P τ₀ (c, false)) :=
        ⟨hmeet c, fun h => (hlt c).ne (height_eq_of_sameParam h τ₀)⟩
      cases e
      · refine ⟨h₀.symm, ?_⟩
        rw [cross_swap]
        exact neg_ne_zero.2 (hcross c)
      · exact ⟨h₀, hcross c⟩
    constructor <;> intro hs
    · have hq := h.noTriple _ _ _ h.isMeeting (hy.1.congr hs.symm ⟨rfl, 0, by simp⟩)
      refine hy.2 ?_
      rw [cross_eq_of_sameParam hs hq]
      exact h.cross_eq_zero
    · have hq := h.noTriple _ _ _ h.isMeeting.symm (hy.1.congr hs.symm ⟨rfl, 0, by simp⟩)
      refine hy.2 ?_
      rw [cross_eq_of_sameParam hs hq, cross_swap]
      exact neg_eq_zero.2 h.cross_eq_zero
  -- windows at the tangency, apart from each other and from the followed crossings
  have hwindow : ∀ (i : Fin F.numComponents) (t : ℝ), (∀ y, ¬ SameParam (i, t) (P τ₀ y)) →
      ∃ δ > 0, ∀ ε ≤ δ, ∀ᶠ τ in 𝓝 τ₀, ∀ y, ∀ s ∈ Icc (t - ε) (t + ε),
        ¬ SameParam (i, s) (P τ y) := by
    intro i t hit
    have hδ : ∀ y, ∃ δ > 0, ∀ ε ≤ δ, ∀ᶠ τ in 𝓝 τ₀, ∀ s ∈ Icc (t - ε) (t + ε),
        ¬ SameParam (i, s) (P τ y) := by
      intro y
      by_cases hy : (P τ₀ y).1 = i
      · obtain ⟨δ, hδ, hev⟩ := exists_forall_notMem_window (t := t) (a := (P τ₀ y).2)
          fun ⟨k, hk⟩ => hit y ⟨hy.symm, k, hk⟩
        refine ⟨δ, hδ, fun ε hε =>
          ((htrack.differentiableAt y).continuousAt.eventually (hev ε hε)).mono
            fun τ hτ s hs ⟨_, k, hk⟩ => hτ (-k) ?_⟩
        simp only at hk
        rw [hk]
        push_cast
        constructor <;> linarith [hs.1, hs.2]
      · exact ⟨1, one_pos, fun ε _ => Eventually.of_forall fun τ s _ hs =>
          hy ((htrack.comp τ y).symm.trans hs.1.symm)⟩
    choose δ hδpos hδev using hδ
    obtain ⟨δ₀, hδ₀, hle⟩ : ∃ δ₀ > 0, ∀ y, δ₀ ≤ δ y := by
      have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi 0 ∧ ∀ y, ε ≤ δ y :=
        eventually_mem_nhdsWithin.and (eventually_all.2 fun y =>
          eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hδpos y)))
      obtain ⟨ε, hε, hy⟩ := this.exists
      exact ⟨ε, hε, hy⟩
    exact ⟨δ₀, hδ₀, fun ε hε => eventually_all.2 fun y => hδev y ε (hε.trans (hle y))⟩
  obtain ⟨δA, hδA, hevA⟩ := hwindow i₀ s₀ fun y => (hne y).1
  obtain ⟨δB, hδB, hevB⟩ := hwindow j₀ t₀ fun y => (hne y).2
  obtain ⟨η, hη, hsep⟩ : ∃ η > 0, ∀ s t, |s - s₀| ≤ η → |t - t₀| ≤ η →
      ¬ SameParam (i₀, s) (j₀, t) := by
    by_cases hij : i₀ = j₀
    · have hk : ¬ ∃ k : ℤ, t₀ = s₀ + k := fun ⟨k, hk⟩ => h.isMeeting.2 ⟨hij, k, hk⟩
      obtain ⟨δ, hδ, hev⟩ := exists_forall_notMem_window hk
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hev δ le_rfl)
      refine ⟨min δ (r / 2), lt_min hδ (half_pos hr), fun s t hs ht ⟨_, k, hk⟩ => ?_⟩
      refine hball (y := t) ((Real.dist_eq t t₀).trans_lt
        (ht.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr)))) (-k) ?_
      simp only at hk
      rw [hk]
      push_cast
      obtain ⟨h₁, h₂⟩ := abs_le.1 (hs.trans (min_le_left _ _))
      constructor <;> linarith
    · exact ⟨1, one_pos, fun s t _ _ hst => hij hst.1⟩
  -- one of the two strands is upper all over the windows
  obtain ⟨β, hβ⟩ : ∃ β : Bool, cond β (F.height j₀ (τ₀, t₀) < F.height i₀ (τ₀, s₀))
      (F.height i₀ (τ₀, s₀) < F.height j₀ (τ₀, t₀)) :=
    (lt_or_gt_of_ne (height_ne_of_isMeeting hI₀ h.isMeeting)).elim (⟨false, ·⟩) (⟨true, ·⟩)
  obtain ⟨η', hη', hup⟩ : ∃ η' > 0, ∀ τ s t, |τ - τ₀| < η' → |s - s₀| < η' → |t - t₀| < η' →
      cond β (F.height j₀ (τ, t) < F.height i₀ (τ, s))
        (F.height i₀ (τ, s) < F.height j₀ (τ, t)) := by
    have hci : Continuous fun z : ℝ × ℝ × ℝ => F.height i₀ (z.1, z.2.1) := by
      have := (F.contDiff_height i₀).continuous
      fun_prop
    have hcj : Continuous fun z : ℝ × ℝ × ℝ => F.height j₀ (z.1, z.2.2) := by
      have := (F.contDiff_height j₀).continuous
      fun_prop
    have hev : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (τ₀, s₀, t₀),
        cond β (F.height j₀ (z.1, z.2.2) < F.height i₀ (z.1, z.2.1))
          (F.height i₀ (z.1, z.2.1) < F.height j₀ (z.1, z.2.2)) := by
      cases β
      · exact (hci.tendsto _).eventually_lt (hcj.tendsto _) hβ
      · exact (hcj.tendsto _).eventually_lt (hci.tendsto _) hβ
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨r, hr, fun τ s t hτ hs ht => hball (y := (τ, s, t)) ?_⟩
    simp only [Prod.dist_eq, Real.dist_eq]
    exact max_lt hτ (max_lt hs ht)
  obtain ⟨ε, hε, hεA, hεB, hεη, hεη', hεq, hεr⟩ :
      ∃ ε > 0, ε ≤ δA ∧ ε ≤ δB ∧ ε ≤ η ∧ ε < η' ∧ ε < 1 / 4 ∧ ε ≤ r := by
    obtain ⟨ε, hε, h'⟩ : ∃ ε > 0, ε < min (min δA δB) (min (min η η') (min r (1 / 4))) :=
      exists_between (lt_min (lt_min hδA hδB) (lt_min (lt_min hη hη') (lt_min hr (by norm_num))))
    simp only [lt_min_iff] at h'
    exact ⟨ε, hε, h'.1.1.le, h'.1.2.le, h'.2.1.1.le, h'.2.1.2, h'.2.2.2, h'.2.2.1.le⟩
  obtain ⟨δ, ρ, κ, hδ, hδε, hρ, hρε, hκ, hev⟩ := hunf ε hε
  have habs : ∀ {u v d : ℝ}, u ∈ Icc (v - d) (v + d) → |u - v| ≤ d := fun hu =>
    abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  let E : ℝ → Fin F.numComponents × ℝ → Fin F.numComponents × ℝ → Prop := fun _ p q =>
    ∃ s ∈ Icc (s₀ - δ) (s₀ + δ), ∃ t ∈ Icc (t₀ - ρ) (t₀ + ρ),
      SameParam (i₀, s) p ∧ SameParam (j₀, t) q ∨ SameParam (j₀, t) p ∧ SameParam (i₀, s) q
  have hcov := htrack.eventually_covered E
    (fun _ _ _ _ _ hp hq ⟨s, hs, t, ht, h'⟩ => ⟨s, hs, t, ht,
      h'.imp (fun ⟨h₁, h₂⟩ => ⟨h₁.trans hp, h₂.trans hq⟩)
        fun ⟨h₁, h₂⟩ => ⟨h₁.trans hp, h₂.trans hq⟩⟩)
    fun i j s _ t _ heq => by
      by_cases hst : SameParam (i, s) (j, t)
      · exact Or.inl ⟨hst, h.immersed i s⟩
      by_cases hx : F.cross τ₀ (i, s) (j, t) = 0
      · refine Or.inr (Or.inr ?_)
        rcases hor _ _ ⟨heq, hst⟩ hx with ⟨⟨hi, k, hk⟩, hj, m, hm⟩ | ⟨⟨hi, k, hk⟩, hj, m, hm⟩
        · simp only at hi hk hj hm
          filter_upwards [prod_mem_nhds univ_mem (prod_mem_nhds
            (Ioo_mem_nhds (by linarith : s₀ - δ + k < s) (by linarith : s < s₀ + δ + k))
            (Ioo_mem_nhds (by linarith : t₀ - ρ + m < t) (by linarith : t < t₀ + ρ + m)))]
            with z hz _
          exact ⟨z.2.1 - k, ⟨by linarith [hz.2.1.1], by linarith [hz.2.1.2]⟩,
            z.2.2 - m, ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩,
            Or.inl ⟨⟨hi, k, by simp⟩, hj, m, by simp⟩⟩
        · simp only at hi hk hj hm
          filter_upwards [prod_mem_nhds univ_mem (prod_mem_nhds
            (Ioo_mem_nhds (by linarith : t₀ - ρ + k < s) (by linarith : s < t₀ + ρ + k))
            (Ioo_mem_nhds (by linarith : s₀ - δ + m < t) (by linarith : t < s₀ + δ + m)))]
            with z hz _
          exact ⟨z.2.2 - m, ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩,
            z.2.1 - k, ⟨by linarith [hz.2.1.1], by linarith [hz.2.1.2]⟩,
            Or.inr ⟨⟨hi, k, by simp⟩, hj, m, by simp⟩⟩
      · obtain ⟨c, e, h₁, h₂⟩ := hlist _ _ ⟨heq, hst⟩ hx
        exact Or.inr (Or.inl ⟨c, e, h₁, h₂⟩)
  have himm := eventually_immersed (F := F) (τ₀ := τ₀) (Q := fun _ => True) fun i t _ =>
    ((contDiff_partialParam (F.contDiff_plane i)).continuous.continuousAt.eventually_ne
      (h.immersed i t)).mono fun z hz _ => hz
  have hnear : ∀ᶠ τ in 𝓝 τ₀, |τ - τ₀| < η' :=
    eventually_of_mem (Metric.ball_mem_nhds τ₀ hη') fun τ hτ =>
      (Real.dist_eq τ τ₀).symm.trans_lt hτ
  have hgood := htrack.eventually_crossing.and (htrack.eventually_floor_eq.and (hcov.and
    (himm.and ((hevA δ (hδε.trans hεA)).and ((hevB ρ (hρε.trans hεB)).and (hev.and (hnear.and
      (isOpen_Ioo.eventually_mem hτ₀ : ∀ᶠ τ in 𝓝 τ₀, τ ∈ Ioo (0 : ℝ) 1))))))))
  obtain ⟨G, hGnhds, hG⟩ := eventually_iff_exists_mem.1 hgood
  -- the side without the two crossings
  have hempty : ∀ τ ∈ G, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, 0 < κ * (τ - τ₀) →
      (F.link hτ).IsCrossingList (P τ) := fun τ hτG hτ hside => by
    obtain ⟨hcr, hfl, hco, -, -, -, hu, -⟩ := hG τ hτG
    refine isCrossingList hτ (fun c => (hcr c).1) (fun c => (hcr c).2.1)
      (htrack.eq_of_sameParam hinj₀ hfl) fun p q hm hz => (hco p q hm hz).resolve_right ?_
    rintro ⟨s, hs, t, ht, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
    · exact hu.1 hside s hs t ht (hm.congr h₁.symm h₂.symm).1
    · exact hu.1 hside s hs t ht (hm.congr h₁.symm h₂.symm).1.symm
  -- the side with the two crossings
  have hpair' : ∀ τ ∈ G, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, κ * (τ - τ₀) < 0 →
      ∃ (Q : (C ⊕ Bool) × Bool → Fin F.numComponents × ℝ) (u v u' v' : ℝ),
        (∀ c β', Q (.inl c, β') = P τ (c, β')) ∧ (F.link hτ).IsCrossingList Q ∧
        (∀ k, Q (.inr k, β) = (i₀, cond k v u) ∧ Q (.inr k, !β) = (j₀, cond k v' u')) ∧
        u ∈ Icc (s₀ - δ) (s₀ + δ) ∧ v ∈ Icc (s₀ - δ) (s₀ + δ) ∧
        u' ∈ Icc (t₀ - ρ) (t₀ + ρ) ∧ v' ∈ Icc (t₀ - ρ) (t₀ + ρ) ∧ u < v ∧ u' ≠ v' ∧
        F.cross τ (i₀, u) (j₀, u') * F.cross τ (i₀, v) (j₀, v') < 0 := fun τ hτG hτ hside => by
    obtain ⟨hcr, hfl, hco, -, hwA, hwB, hu, hn, -⟩ := hG τ hτG
    obtain ⟨u, v, u', v', hu₁, hv₁, hu₂, hv₂, huv, e₁, e₂, hprod, huniq⟩ := hu.2.2 hside
    obtain ⟨hne', Q, hQ, hQl, hval⟩ := exists_isCrossingList_sum hτ (fun c => (hcr c).1)
      (fun c => (hcr c).2.1) (htrack.eq_of_sameParam hinj₀ hfl) (β := β)
      (by linarith) (by linarith) hu₁ hv₁ hu₂ hv₂ huv e₁ e₂ huniq
      (fun s hs t ht => hup τ s t hn ((habs hs).trans_lt (hδε.trans_lt hεη'))
        ((habs ht).trans_lt (hρε.trans_lt hεη')))
      (fun s hs t ht => hsep s t ((habs hs).trans (hδε.trans hεη))
        ((habs ht).trans (hρε.trans hεη)))
      hwA hwB hco
    exact ⟨Q, u, v, u', v', hQ, hQl, hval, hu₁, hv₁, hu₂, hv₂, huv, hne', hprod⟩
  have hgen : ∀ τ ∈ G, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, τ ≠ τ₀ → (F.link hτ).IsGeneric := by
    intro τ hτG hτ hne'
    obtain ⟨hcr, -, -, himmτ, -⟩ := hG τ hτG
    rcases lt_or_gt_of_ne (mul_ne_zero hκ (sub_ne_zero.2 hne')) with hside | hside
    · obtain ⟨Q, u, v, u', v', hQ, hQl, hval, -, -, -, -, -, -, hprod⟩ :=
        hpair' τ hτG hτ hside
      refine isGeneric_link hτ hQl (himmτ trivial) fun c => ?_
      rcases c with c | k
      · rw [hQ, hQ]
        exact left_ne_zero_of_mul (hcr c).2.2.ne'
      · have hk : F.cross τ (i₀, cond k v u) (j₀, cond k v' u') ≠ 0 := by
          cases k
          exacts [left_ne_zero_of_mul hprod.ne, right_ne_zero_of_mul hprod.ne]
        obtain ⟨h₁, h₂⟩ := hval k
        cases β <;> simp only [Bool.not_true, Bool.not_false] at h₂
        · rw [h₁, h₂, cross_swap]
          exact neg_ne_zero.2 hk
        · rw [h₁, h₂]
          exact hk
    · exact isGeneric_link hτ (hempty τ hτG hτ hside) (himmτ trivial)
        fun c => left_ne_zero_of_mul (hcr c).2.2.ne'
  refine ⟨C, inferInstance, P, κ, β, htrack, hκ, hinj₀, hne, fun p q hpq hx => ?_, ?_⟩
  · obtain ⟨c, e, hc, -⟩ := hlist p q hpq hx
    exact ⟨_, hc⟩
  filter_upwards [hGnhds] with τ hτG hτ
  refine ⟨hgen τ hτG hτ, hempty τ hτG hτ, fun hside => ?_⟩
  obtain ⟨-, -, -, -, hwA, hwB, -⟩ := hG τ hτG
  obtain ⟨Q, u, v, u', v', hQ, hQl, hval, hu, hv, hu', hv', huv, hne', hprod⟩ :=
    hpair' τ hτG hτ hside
  have hlo : ∀ k, cond k v u ∈ Icc (s₀ - δ) (s₀ + δ) ∧
      cond k v' u' ∈ Icc (t₀ - ρ) (t₀ + ρ) := fun k => by
    cases k
    exacts [⟨hu, hu'⟩, ⟨hv, hv'⟩]
  have hfar : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ),
      ¬ SameParam (i₀, s) (j₀, t) := fun s hs t ht =>
    hsep s t ((habs hs).trans (hδε.trans hεη)) ((habs ht).trans (hρε.trans hεη))
  refine ⟨Q, hQ, hQl, fun k β' => ?_, ?_, ?_, ?_, fun k β' hlt y hy hy' => ?_⟩
  · rcases Bool.eq_or_eq_not β' β with rfl | rfl
    · rw [(hval k).1, beq_self_eq_true, cond_true]
      exact ⟨rfl, ((habs (hlo k).1).trans hδε).trans hεr⟩
    · rw [(hval k).2, show ((!β) == β) = false by cases β <;> rfl, cond_false]
      exact ⟨rfl, ((habs (hlo k).2).trans hρε).trans hεr⟩
  · rw [(hval false).1, (hval true).1]
    exact huv
  · rw [(hval false).2, (hval true).2]
    exact hne'
  · obtain ⟨ha, ha'⟩ := hval false
    obtain ⟨hb, hb'⟩ := hval true
    simp only [cond_false, cond_true] at ha ha' hb hb'
    rcases mul_neg_iff.1 hprod with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> cases β <;>
      simp only [Bool.not_true, Bool.not_false] at ha' hb' <;>
      rw [ha, ha', hb, hb'] <;>
      simp only [cross_swap τ (i₀, _) (j₀, _), neg_pos, h₁, h₂, h₁.not_gt, h₂.not_gt,
        iff_false, false_iff, not_true_eq_false, not_false_iff]
  · rcases Bool.eq_or_eq_not β' β with rfl | rfl
    · rw [(hval k).1] at hlt hy ⊢
      rw [(hval (!k)).1] at hlt ⊢
      refine circleGap_lt_of_eq_or_notMem (hlo k).1.1 hlt (hlo (!k)).1.2 (by linarith) ?_
      rcases y with ⟨c | j, e⟩
      · rw [hQ] at hy ⊢
        exact Or.inr fun n hn => hwA (c, e) _ hn ⟨hy.symm, -n, by push_cast; ring⟩
      · rcases Bool.eq_or_eq_not e β' with rfl | rfl
        · rcases Bool.eq_or_eq_not j k with rfl | rfl
          · exact Or.inl (by rw [(hval j).1])
          · exact absurd rfl hy'
        · rw [(hval j).2] at hy ⊢
          exact Or.inr fun n hn => hfar _ hn _ (hlo j).2 ⟨hy.symm, -n, by push_cast; ring⟩
    · rw [(hval k).2] at hlt hy ⊢
      rw [(hval (!k)).2] at hlt ⊢
      refine circleGap_lt_of_eq_or_notMem (hlo k).2.1 hlt (hlo (!k)).2.2 (by linarith) ?_
      rcases y with ⟨c | j, e⟩
      · rw [hQ] at hy ⊢
        exact Or.inr fun n hn => hwB (c, e) _ hn ⟨hy.symm, -n, by push_cast; ring⟩
      · rcases Bool.eq_or_eq_not e β with rfl | rfl
        · rw [(hval j).1] at hy ⊢
          exact Or.inr fun n hn => hfar _ (hlo j).1 _ hn ⟨hy, n, rfl⟩
        · rcases Bool.eq_or_eq_not j k with rfl | rfl
          · exact Or.inl (by rw [(hval j).2])
          · exact absurd rfl hy'

/-- The times near a tangency are joined by steps, if the parameters near its two branches have
the free mark. -/
theorem IsTangencyAt.isJoinedAt {K : Type*} {μ : Fin F.numComponents × ℝ → K} {free : K}
    (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1) {a b : Fin F.numComponents × ℝ} (h : F.IsTangencyAt τ₀ a b)
    (hμ : F.IsMarking μ) (hfa : ∀ᶠ t in 𝓝 a.2, μ (a.1, t) = free)
    (hfb : ∀ᶠ t in 𝓝 b.2, μ (b.1, t) = free) : F.IsJoinedAt μ free τ₀ := by
  have hI₀ : τ₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ₀
  obtain ⟨r₀, hr₀, hr₀f⟩ := Metric.eventually_nhds_iff.1 hfa
  obtain ⟨r₁, hr₁, hr₁f⟩ := Metric.eventually_nhds_iff.1 hfb
  obtain ⟨C, _, P, κ, β, htrack, hκ, hinj₀, -, -, hlists⟩ :=
    h.exists_lists hτ₀ (half_pos (lt_min hr₀ hr₁))
  obtain ⟨i₀, s₀⟩ := a
  obtain ⟨j₀, t₀⟩ := b
  obtain ⟨G, hGnhds, hG⟩ := eventually_iff_exists_mem.1 (htrack.eventually_crossing.and
    (htrack.eventually_floor_eq.and (hlists.and
      ((isOpen_Ioo.eventually_mem hτ₀ : ∀ᶠ τ in 𝓝 τ₀, τ ∈ Ioo (0 : ℝ) 1).and
        (htrack.eventually_mark_eq hμ hI₀)))))
  have hnotgen : ¬ (F.link hI₀).IsGeneric := fun hg => by
    have hs := (F.link hI₀).sameParam_fract'
    have h' := h.isMeeting.congr (SameParam.symm (hs (i₀, s₀))) (SameParam.symm (hs (j₀, t₀)))
    refine hg.transverse (i₀, Int.fract s₀) (j₀, Int.fract t₀)
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      (fun e => h'.2 (e ▸ ⟨rfl, 0, by simp⟩)) ((link_shadow_eq_iff hI₀ _ _).2 h'.1) ?_
    exact (planeCross_link hI₀ (i₀, Int.fract s₀) (j₀, Int.fract t₀)).trans
      ((cross_eq_of_sameParam (hs (i₀, s₀)) (hs (j₀, t₀)) τ₀).symm.trans h.cross_eq_zero)
  -- a time without the two crossings for comparison
  obtain ⟨σ, hσG, hσside⟩ : ∃ σ ∈ G, 0 < κ * (σ - τ₀) := by
    have ht : Tendsto (fun d : ℝ => τ₀ + d * κ) (𝓝[>] 0) (𝓝 τ₀) := by
      have : Tendsto (fun d : ℝ => τ₀ + d * κ) (𝓝 0) (𝓝 (τ₀ + 0 * κ)) :=
        (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    obtain ⟨d, hd, hd0⟩ := ((ht.eventually hGnhds).and
      (eventually_mem_nhdsWithin : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Ioi 0)).exists
    refine ⟨_, hd, ?_⟩
    have : 0 < κ * κ := mul_self_pos.2 hκ
    have hd0' : 0 < d := hd0
    nlinarith [mul_pos hd0' this]
  have hσI : σ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hG σ hσG).2.2.2.1
  have hgen : ∀ τ ∈ G, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, τ ≠ τ₀ → (F.link hτ).IsGeneric :=
    fun τ hτG hτ => ((hG τ hτG).2.2.1 hτ).1
  have hgenσ : (F.link hσI).IsGeneric := hgen σ hσG hσI fun e => by simp [e] at hσside
  have hPσ := ((hG σ hσG).2.2.1 hσI).2.1 hσside
  have key : ∀ τ ∈ G, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (F.link hτ).IsGeneric →
      F.Step μ free τ σ := fun τ hτG hτ hgτ => by
    obtain ⟨hcr, hfl, hl, -, hmark⟩ := hG τ hτG
    obtain ⟨hcrσ, hflσ, -, -, hmarkσ⟩ := hG σ hσG
    obtain ⟨-, hempty, hpair'⟩ := hl hτ
    have hmk : ∀ c, μ (P τ (c, false)) = μ (P σ (c, false)) := fun c =>
      (hmark c).trans (hmarkσ c).symm
    have hsign : ∀ c, 0 < F.cross τ (P τ (c, true)) (P τ (c, false)) ↔
        0 < F.cross σ (P σ (c, true)) (P σ (c, false)) := fun c =>
      pos_iff_pos_of_mul_pos (hcr c).2.2 (hcrσ c).2.2
    rcases lt_trichotomy (κ * (τ - τ₀)) 0 with hside | hside | hside
    · obtain ⟨Q, hQ, hQl, hnear, hlt, hne', hopp, hnext⟩ := hpair' hside
      obtain ⟨k, hk⟩ : ∃ k : Bool, (Q (.inr k, !β)).2 < (Q (.inr (!k), !β)).2 :=
        (lt_or_gt_of_ne hne').elim (⟨false, ·⟩) (⟨true, ·⟩)
      have hfree : ∀ j, μ (Q (.inr j, false)) = free := fun j => by
        obtain ⟨h₁, h₂⟩ := hnear j false
        have hm := lt_min hr₀ hr₁
        cases β <;> simp only [beq_self_eq_true, Bool.false_beq, Bool.not_true, cond_true,
          cond_false] at h₁ h₂ <;> rw [← Prod.mk.eta (p := Q (.inr j, false)), h₁]
        · exact hr₀f ((Real.dist_eq _ _).trans_lt (h₂.trans_lt
            ((half_lt_self hm).trans_le (min_le_left _ _))))
        · exact hr₁f ((Real.dist_eq _ _).trans_lt (h₂.trans_lt
            ((half_lt_self hm).trans_le (min_le_right _ _))))
      refine ⟨hτ, hσI, hgτ, hgenσ, Or.inr (Or.inr (Or.inl ⟨C, Q, P σ, β, k, hQl, hPσ,
        ⟨fun x => by simp only [Prod.map, id_eq, hQ, htrack.comp τ, htrack.comp σ],
          fun c => by simpa [hQ] using (hsign c).symm, fun c => by rw [hQ]; exact hmk c,
          fun x y hxy hne'' => by
            simpa [hQ, Prod.map] using htrack.floor_eq hinj₀ hflσ hfl hxy hne''⟩,
        hopp, hfree, ⟨(hnear true β).1.trans (hnear false β).1.symm, hnext false β hlt⟩,
        ⟨(hnear (!k) (!β)).1.trans (hnear k (!β)).1.symm, hnext k (!β) hk⟩⟩))⟩
    · obtain rfl : τ = τ₀ := sub_eq_zero.1 ((mul_eq_zero.1 hside).resolve_left hκ)
      exact absurd hgτ hnotgen
    · exact ⟨hτ, hσI, hgτ, hgenσ, Or.inl ⟨C, P τ, P σ, hempty hside, hPσ,
        ⟨fun x => by simp only [id_eq, htrack.comp τ, htrack.comp σ],
          hsign, fun c => (hmk c).symm, fun x y => htrack.floor_eq hinj₀ hfl hflσ⟩⟩⟩
  exact ⟨G, hGnhds, hgen, fun τ hτG τ' hτG' hτ hτ' hg hg' => .trans _ _ _
    (.rel _ _ (key τ hτG hτ hg)) (.symm _ _ (.rel _ _ (key τ' hτG' hτ' hg')))⟩

end CurveFamily

end Canon
