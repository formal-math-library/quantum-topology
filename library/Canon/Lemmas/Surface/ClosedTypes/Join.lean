/-
Two glued pieces joined along a circle.
-/
import Canon.Lemmas.Surface.ClosedTypes.Gluing
import Canon.Lemmas.Surface.TypeUnion

/-!
# Joining two glued pieces

* `Surface.IsClosedGluing.of_pieces`: two surfaces with glued boundary circles and one further
  boundary circle each, mapped into a space so as to meet exactly along these two circles, give a
  closed gluing of the space; genus and glued circles add up.
-/

open Set Function Metric Topology

namespace Surface

/-- **Joining two pieces.** -/
theorem IsClosedGluing.of_pieces {X : Type*} [TopologicalSpace X] [T2Space X]
    {A B : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A] [TopologicalSpace B]
    [CompactSpace B] [T2Space B] {g₀ a₀ b₀ g₁ a₁ b₁ : ℕ}
    (hA : IsOfType A g₀ (a₀ + 2 * b₀ + 1) 0) (hB : IsOfType B g₁ (a₁ + 2 * b₁ + 1) 0)
    {αf : Fin a₀ → Circle → A} {αt : Fin b₀ → Bool → Circle → A} {rA : A → X}
    (hrA : IsCircleGluing αf αt (fun i : Fin 0 => i.elim0) rA)
    {βf : Fin a₁ → Circle → B} {βt : Fin b₁ → Bool → Circle → B} {rB : B → X}
    (hrB : IsCircleGluing βf βt (fun i : Fin 0 => i.elim0) rB)
    {cA : Circle → A} {cB : Circle → B} (hcA : Continuous cA) (hcB : Continuous cB)
    (hcAi : Injective cA) (hcBi : Injective cB) (hcAb : ∀ z, ¬ IsPlanarAt (cA z))
    (hcBb : ∀ z, ¬ IsPlanarAt (cB z))
    (hcAd : ∀ k z w, gluingCircles αf αt (fun i : Fin 0 => i.elim0) k z ≠ cA w)
    (hcBd : ∀ k z w, gluingCircles βf βt (fun i : Fin 0 => i.elim0) k z ≠ cB w)
    (hc : ∀ z, rA (cA z) = rB (cB z))
    (hmeet : ∀ x y, rA x = rB y → ∃ z, x = cA z ∧ y = cB z)
    (hcover : ∀ p, p ∈ range rA ∨ p ∈ range rB) :
    IsClosedGluing X (g₀ + g₁) (a₀ + a₁) (b₀ + b₁) := by
  classical
  -- the two pieces glued along the circle
  let γt : Fin 1 → Bool → Circle → A ⊕ B := fun _ s z =>
    if s then Sum.inr (cB z) else Sum.inl (cA z)
  obtain ⟨P, _, _, _, π, hπc, hπs, hπ⟩ := exists_circle_gluing (a := 0) (b := 1)
    (fun i => i.elim0) γt
    (by
      rintro (i | ⟨i, s⟩ | i)
      · exact i.elim0
      · cases s <;> simp [γt, gluingCircles] <;>
          first | exact continuous_inl.comp hcA | exact continuous_inr.comp hcB
      · exact i.elim0)
    (by
      rintro (i | ⟨i, s⟩ | i)
      · exact i.elim0
      · cases s <;> simp only [γt, gluingCircles, Sum.elim_inl, Sum.elim_inr, if_true,
          Bool.false_eq_true, if_false]
        · exact Sum.inl_injective.comp hcAi
        · exact Sum.inr_injective.comp hcBi
      · exact i.elim0)
    (by
      rintro (i | ⟨i, s⟩ | i) (j | ⟨j, t⟩ | j) hne
      all_goals first | exact i.elim0 | exact j.elim0 | skip
      refine disjoint_left.2 ?_
      rintro x ⟨z, rfl⟩ ⟨w, hw⟩
      cases s <;> cases t <;> simp [γt, gluingCircles] at hw hne <;>
        exact hne (Subsingleton.elim _ _))
  have hπ' : ∀ x y, π x = π y ↔ x = y ∨ (∃ z, x = Sum.inl (cA z) ∧ y = Sum.inr (cB z)) ∨
      ∃ z, x = Sum.inr (cB z) ∧ y = Sum.inl (cA z) := by
    intro x y
    rw [hπ]
    constructor
    · rintro (h | ⟨i, -⟩ | ⟨i, s, z, h1, h2⟩)
      · exact Or.inl h
      · exact i.elim0
      · cases s <;> simp [γt] at h1 h2
        · exact Or.inr (Or.inl ⟨z, h1, h2⟩)
        · exact Or.inr (Or.inr ⟨z, h1, h2⟩)
    · rintro (h | ⟨z, h1, h2⟩ | ⟨z, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨0, false, z, by simp [γt, h1], by simp [γt, h2]⟩)
      · exact Or.inr (Or.inr ⟨0, true, z, by simp [γt, h1], by simp [γt, h2]⟩)
  set jA : A → P := fun x => π (Sum.inl x) with hjA
  set jB : B → P := fun x => π (Sum.inr x) with hjB
  have hjAc : Continuous jA := hπc.comp continuous_inl
  have hjBc : Continuous jB := hπc.comp continuous_inr
  have hjAi : Injective jA := fun x y h => by
    rcases (hπ' _ _).1 h with h | ⟨z, -, h⟩ | ⟨z, h, -⟩
    · exact Sum.inl_injective h
    · simp at h
    · simp at h
  have hjBi : Injective jB := fun x y h => by
    rcases (hπ' _ _).1 h with h | ⟨z, h, -⟩ | ⟨z, -, h⟩
    · exact Sum.inr_injective h
    · simp at h
    · simp at h
  have hjc : ∀ z, jA (cA z) = jB (cB z) := fun z =>
    (hπ' _ _).2 (Or.inr (Or.inl ⟨z, rfl, rfl⟩))
  have hAB : ∀ {x y}, jA x = jB y → ∃ z, x = cA z ∧ y = cB z := by
    intro x y h
    rcases (hπ' _ _).1 h with h | ⟨z, h1, h2⟩ | ⟨z, h1, -⟩
    · simp at h
    · exact ⟨z, Sum.inl_injective h1, Sum.inr_injective h2⟩
    · simp at h1
  have heA : IsClosedEmbedding jA := hjAc.isClosedEmbedding hjAi
  have heB : IsClosedEmbedding jB := hjBc.isClosedEmbedding hjBi
  -- planarity of the points of the pieces in the union
  have hunion : range jA ∪ range jB = univ := eq_univ_of_forall fun p => by
    obtain ⟨x | x, rfl⟩ := hπs p
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩
  let eA : A ≃ₜ range jA := heA.isEmbedding.toHomeomorph
  let eB : B ≃ₜ range jB := heB.isEmbedding.toHomeomorph
  have hinter : range jA ∩ range jB = range fun z => jA (cA z) := by
    ext p
    constructor
    · rintro ⟨⟨x, rfl⟩, y, hy⟩
      obtain ⟨z, rfl, -⟩ := hAB hy.symm
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨⟨_, rfl⟩, cB z, (hjc z).symm⟩
  have hT := (hA.of_homeomorph eA).union_of_inter_eq_range (hB.of_homeomorph eB)
    (γ := fun z => jA (cA z)) (hjAc.comp hcA) (hjAi.comp hcAi) hinter
    (by
      rintro x ⟨z, hz⟩
      rw [show x = eA (cA z) from Subtype.ext hz.symm, isPlanarAt_homeomorph_iff]
      exact hcAb z)
    (by
      rintro x ⟨z, hz⟩
      rw [show x = eB (cB z) from Subtype.ext (hz.symm.trans (hjc z)), isPlanarAt_homeomorph_iff]
      exact hcBb z)
  let eU : ↥(range jA ∪ range jB) ≃ₜ P :=
    (Homeomorph.setCongr hunion).trans (Homeomorph.Set.univ P)
  have hP : IsOfType P (g₀ + g₁) (a₀ + a₁ + 2 * (b₀ + b₁)) 0 := by
    have hn : a₀ + a₁ + 2 * (b₀ + b₁) = (a₀ + 2 * b₀) + (a₁ + 2 * b₁) := by omega
    rw [hn]
    exact hT.of_homeomorph eU
  have hpA : ∀ x, (∀ z, x ≠ cA z) → (IsPlanarAt (jA x) ↔ IsPlanarAt x) := by
    intro x hx
    have hxB : jA x ∉ range jB := fun ⟨y, hy⟩ => by
      obtain ⟨z, hz, -⟩ := hAB hy.symm
      exact hx z hz
    rw [show jA x = eU ⟨jA x, Or.inl ⟨x, rfl⟩⟩ from rfl, isPlanarAt_homeomorph_iff,
      isPlanarAt_union_iff heB.isClosed_range (mem_range_self x) hxB,
      show (⟨jA x, ⟨x, rfl⟩⟩ : range jA) = eA x from rfl, isPlanarAt_homeomorph_iff]
  have hpB : ∀ x, (∀ z, x ≠ cB z) → (IsPlanarAt (jB x) ↔ IsPlanarAt x) := by
    intro x hx
    have hxA : jB x ∉ range jA := fun ⟨y, hy⟩ => by
      obtain ⟨z, -, hz⟩ := hAB hy
      exact hx z hz
    have h1 : IsPlanarAt (⟨jB x, Or.inl ⟨x, rfl⟩⟩ : ↥(range jB ∪ range jA)) ↔
        IsPlanarAt (⟨jB x, ⟨x, rfl⟩⟩ : range jB) :=
      isPlanarAt_union_iff heA.isClosed_range (mem_range_self x) hxA
    rw [show jB x = ((Homeomorph.setCongr (union_comm (range jB) (range jA))).trans eU)
        ⟨jB x, Or.inl ⟨x, rfl⟩⟩ from rfl, isPlanarAt_homeomorph_iff, h1,
      show (⟨jB x, ⟨x, rfl⟩⟩ : range jB) = eB x from rfl, isPlanarAt_homeomorph_iff]
  -- the map into the space
  choose s hs using hπs
  let r : P → X := fun p => Sum.elim rA rB (s p)
  have hfib : ∀ x y, π x = π y → Sum.elim rA rB x = Sum.elim rA rB y := by
    intro x y h
    rcases (hπ' _ _).1 h with rfl | ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
    · rfl
    · exact hc z
    · exact (hc z).symm
  have hr : ∀ x, r (π x) = Sum.elim rA rB x := fun x => hfib _ _ (hs _)
  have hrc : Continuous r := by
    refine (IsClosedMap.isQuotientMap hπc.isClosedMap hπc fun p => ⟨s p, hs p⟩).continuous_iff.2 ?_
    rw [show r ∘ π = Sum.elim rA rB from funext hr]
    exact hrA.continuous.sumElim hrB.continuous
  have hrA' : ∀ x, r (jA x) = rA x := fun x => hr (Sum.inl x)
  have hrB' : ∀ x, r (jB x) = rB x := fun x => hr (Sum.inr x)
  -- the circles
  let γf : Fin (a₀ + a₁) → Circle → P :=
    Fin.addCases (fun i z => jA (αf i z)) (fun i z => jB (βf i z))
  let γt' : Fin (b₀ + b₁) → Bool → Circle → P :=
    Fin.addCases (fun i t z => jA (αt i t z)) (fun i t z => jB (βt i t z))
  refine ⟨P, inferInstance, inferInstance, inferInstance, γf, γt', r, hP, ⟨?_, ?_, ?_, ?_, hrc, ?_⟩,
    fun p => ?_⟩
  · rintro (i | ⟨i, t⟩ | i)
    · induction i using Fin.addCases with
      | left i => simpa [gluingCircles, γf, Function.comp_def] using
          hjAc.comp (hrA.continuous_circle (Sum.inl i))
      | right i => simpa [gluingCircles, γf, Function.comp_def] using
          hjBc.comp (hrB.continuous_circle (Sum.inl i))
    · induction i using Fin.addCases with
      | left i => simpa [gluingCircles, γt', Function.comp_def] using
          hjAc.comp (hrA.continuous_circle (Sum.inr (Sum.inl (i, t))))
      | right i => simpa [gluingCircles, γt', Function.comp_def] using
          hjBc.comp (hrB.continuous_circle (Sum.inr (Sum.inl (i, t))))
    · exact i.elim0
  · rintro (i | ⟨i, t⟩ | i)
    · induction i using Fin.addCases with
      | left i => simpa [gluingCircles, γf, Function.comp_def] using
          hjAi.comp (hrA.injective_circle (Sum.inl i))
      | right i => simpa [gluingCircles, γf, Function.comp_def] using
          hjBi.comp (hrB.injective_circle (Sum.inl i))
    · induction i using Fin.addCases with
      | left i => simpa [gluingCircles, γt', Function.comp_def] using
          hjAi.comp (hrA.injective_circle (Sum.inr (Sum.inl (i, t))))
      | right i => simpa [gluingCircles, γt', Function.comp_def] using
          hjBi.comp (hrB.injective_circle (Sum.inr (Sum.inl (i, t))))
    · exact i.elim0
  · rintro (i | ⟨i, t⟩ | i) z
    · induction i using Fin.addCases with
      | left i =>
        have h := (not_congr (hpA _ (hcAd (Sum.inl i) z))).2 (hrA.not_isPlanarAt (Sum.inl i) z)
        simpa [gluingCircles, γf] using h
      | right i =>
        have h := (not_congr (hpB _ (hcBd (Sum.inl i) z))).2 (hrB.not_isPlanarAt (Sum.inl i) z)
        simpa [gluingCircles, γf] using h
    · induction i using Fin.addCases with
      | left i =>
        have h := (not_congr (hpA _ (hcAd (Sum.inr (Sum.inl (i, t))) z))).2
          (hrA.not_isPlanarAt (Sum.inr (Sum.inl (i, t))) z)
        simpa [gluingCircles, γt'] using h
      | right i =>
        have h := (not_congr (hpB _ (hcBd (Sum.inr (Sum.inl (i, t))) z))).2
          (hrB.not_isPlanarAt (Sum.inr (Sum.inl (i, t))) z)
        simpa [gluingCircles, γt'] using h
    · exact i.elim0
  · -- every circle is a circle of one of the pieces
    let emb : (Fin (a₀ + a₁) ⊕ (Fin (b₀ + b₁) × Bool) ⊕ Fin 0) →
        (Fin a₀ ⊕ (Fin b₀ × Bool) ⊕ Fin 0) ⊕ (Fin a₁ ⊕ (Fin b₁ × Bool) ⊕ Fin 0) :=
      Sum.elim (Fin.addCases (fun i => Sum.inl (Sum.inl i)) fun i => Sum.inr (Sum.inl i))
        (Sum.elim (fun p => Fin.addCases (fun i => Sum.inl (Sum.inr (Sum.inl (i, p.2))))
          (fun i => Sum.inr (Sum.inr (Sum.inl (i, p.2)))) p.1) fun i => i.elim0)
    have hemb : ∀ k z, gluingCircles γf γt' (fun i : Fin 0 => i.elim0) k z =
        Sum.elim (fun k => jA (gluingCircles αf αt (fun i : Fin 0 => i.elim0) k z))
          (fun k => jB (gluingCircles βf βt (fun i : Fin 0 => i.elim0) k z)) (emb k) := by
      rintro (i | ⟨i, t⟩ | i) z
      · induction i using Fin.addCases <;> simp [gluingCircles, γf, emb]
      · induction i using Fin.addCases <;> simp [gluingCircles, γt', emb]
      · exact i.elim0
    let inv : (Fin a₀ ⊕ (Fin b₀ × Bool) ⊕ Fin 0) ⊕ (Fin a₁ ⊕ (Fin b₁ × Bool) ⊕ Fin 0) →
        Fin (a₀ + a₁) ⊕ (Fin (b₀ + b₁) × Bool) ⊕ Fin 0 :=
      Sum.elim (Sum.map (Fin.castAdd a₁) (Sum.map (Prod.map (Fin.castAdd b₁) id) id))
        (Sum.map (Fin.natAdd a₀) (Sum.map (Prod.map (Fin.natAdd b₀) id) id))
    have hembi : Injective emb := LeftInverse.injective (g := inv) (by
      rintro (i | ⟨i, t⟩ | i)
      · induction i using Fin.addCases <;> simp [inv, emb]
      · induction i using Fin.addCases <;> simp [inv, emb]
      · exact i.elim0)
    intro k l hkl
    refine disjoint_left.2 ?_
    rintro p ⟨z, rfl⟩ ⟨w, hw⟩
    rw [hemb, hemb] at hw
    have hne : emb l ≠ emb k := fun h => hkl (hembi h).symm
    cases hk : emb k with
    | inl k' => cases hl : emb l with
      | inl l' =>
        rw [hk, hl] at hw hne
        exact disjoint_left.1 (hrA.pairwise_disjoint fun h : l' = k' => hne (h ▸ rfl))
          ⟨w, rfl⟩ ⟨z, (hjAi hw).symm⟩
      | inr l' =>
        rw [hk, hl] at hw
        obtain ⟨u, hu, -⟩ := hAB hw.symm
        exact hcAd _ _ _ hu
    | inr k' => cases hl : emb l with
      | inl l' =>
        rw [hk, hl] at hw
        obtain ⟨u, hu, -⟩ := hAB hw
        exact hcAd _ _ _ hu
      | inr l' =>
        rw [hk, hl] at hw hne
        exact disjoint_left.1 (hrB.pairwise_disjoint fun h : l' = k' => hne (h ▸ rfl))
          ⟨w, rfl⟩ ⟨z, (hjBi hw).symm⟩
  · intro p q
    constructor
    · intro h
      obtain ⟨x | x, rfl⟩ : ∃ x, π x = p := ⟨s p, hs p⟩
      all_goals obtain ⟨y | y, rfl⟩ : ∃ y, π y = q := ⟨s q, hs q⟩
      · rw [hr, hr] at h
        rcases (hrA.eq_iff x y).1 h with rfl | ⟨i, z, rfl, rfl⟩ | ⟨i, t, z, rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨Fin.castAdd a₁ i, z, by simp [γf, jA], by simp [γf, jA]⟩)
        · exact Or.inr (Or.inr ⟨Fin.castAdd b₁ i, t, z, by simp [γt', jA], by simp [γt', jA]⟩)
      · rw [hr, hr] at h
        obtain ⟨z, rfl, rfl⟩ := hmeet x y h
        exact Or.inl (hjc z)
      · rw [hr, hr] at h
        obtain ⟨z, rfl, rfl⟩ := hmeet y x h.symm
        exact Or.inl (hjc z).symm
      · rw [hr, hr] at h
        rcases (hrB.eq_iff x y).1 h with rfl | ⟨i, z, rfl, rfl⟩ | ⟨i, t, z, rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨Fin.natAdd a₀ i, z, by simp [γf, jB], by simp [γf, jB]⟩)
        · exact Or.inr (Or.inr ⟨Fin.natAdd b₀ i, t, z, by simp [γt', jB], by simp [γt', jB]⟩)
    · rintro (rfl | ⟨i, z, rfl, rfl⟩ | ⟨i, t, z, rfl, rfl⟩)
      · rfl
      · induction i using Fin.addCases with
        | left i =>
          simp only [γf, Fin.addCases_left, hrA']
          exact (hrA.eq_iff _ _).2 (Or.inr (Or.inl ⟨i, z, rfl, rfl⟩))
        | right i =>
          simp only [γf, Fin.addCases_right, hrB']
          exact (hrB.eq_iff _ _).2 (Or.inr (Or.inl ⟨i, z, rfl, rfl⟩))
      · induction i using Fin.addCases with
        | left i =>
          simp only [γt', Fin.addCases_left, hrA']
          exact (hrA.eq_iff _ _).2 (Or.inr (Or.inr ⟨i, t, z, rfl, rfl⟩))
        | right i =>
          simp only [γt', Fin.addCases_right, hrB']
          exact (hrB.eq_iff _ _).2 (Or.inr (Or.inr ⟨i, t, z, rfl, rfl⟩))
  · rcases hcover p with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨jA x, hrA' x⟩
    · exact ⟨jB x, hrB' x⟩

end Surface
