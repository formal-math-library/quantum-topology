import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.WordTurn

/-!
# The map between two gluings which a word makes

When one closed manifold is glued from two collared pieces by the identity and another by the
inverse of the composite twist of a word, the composite half twists on the first piece and the
inclusion of the second give a bijection between them. Off the cores of the word it is an
orientation-preserving local diffeomorphism.

## Main results

* `IsGlueData.exists_regluedMap`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
  [IsManifold (𝓡 3) ∞ A]
  {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B]
  [IsManifold (𝓡 3) ∞ B]
  {oA : ManifoldOrientation (𝓡 3) A} {oB : ManifoldOrientation (𝓡 3) B}
  {CA : F × ℝ → A} {CB : F × ℝ → B} {M N : ClosedOrientedManifold 3}
  {jA : A → M.carrier} {jB : B → M.carrier} {jA' : A → N.carrier} {jB' : B → N.carrier}

/-- The manifold glued by the identity and the one glued by the inverse of a word are related by
the composite half twists. -/
theorem IsGlueData.exists_regluedMap (w : List (SignedBand F))
    (g : IsGlueData oA oB CA CB id jA jB)
    (g' : IsGlueData oA oB CA CB ((TwistWord.toDiffeomorph w).symm : F → F) jA' jB')
    (hA : IsCollar CA) (hB : IsCollar CB) :
    ∃ ψ : M.carrier → N.carrier, Bijective ψ ∧ (∀ a, ψ (jA a) = jA' (wordTurn CA 0 w a)) ∧
      ∀ x, (∀ i : Fin w.length, x ∉ jA '' (CA '' (w[i].core.range ×ˢ {((i : ℕ) : ℝ)}))) →
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ x ∧
          PreservesOrientationAt M.orientation N.orientation ψ x := by
  classical
  set G := wordTurn CA 0 w
  have hG := bijective_wordTurn hA 0 w
  have hcov : ∀ x, x ∉ range jA → ∃ b, jB b = x := fun x hx =>
    ((eq_univ_iff_forall.1 g.cover) x).resolve_left hx
  let ψ : M.carrier → N.carrier := fun x =>
    if h : x ∈ range jA then jA' (G h.choose) else jB' (hcov x h).choose
  have hψA : ∀ a, ψ (jA a) = jA' (G a) := fun a => by
    have h : jA a ∈ range jA := mem_range_self a
    simp only [ψ, dif_pos h]
    rw [g.injective_left h.choose_spec]
  have hψB : ∀ b, (∀ p t, b = CB (p, t) → t < -((w.length : ℝ))) → ψ (jB b) = jB' b := by
    intro b hb
    by_cases h : jB b ∈ range jA
    · obtain ⟨a, ha⟩ := h
      obtain ⟨p, t, rfl, rfl⟩ := (g.eq_iff _ _).1 ha
      have ht := hb p t rfl
      rw [← ha, hψA]
      refine (g'.eq_iff _ _).2 ⟨p, t, rfl, ?_⟩
      exact wordTurn_apply_of_gt hA 0 w (by push_cast; linarith)
    · simp only [ψ, dif_neg h]
      rw [g.injective_right (hcov _ h).choose_spec]
  have hnot : ∀ b, jB b ∉ range jA → ∀ p t, b ≠ CB (p, t) := fun b hb p t e =>
    hb ⟨CA (p, -t), (g.eq_iff _ _).2 ⟨p, t, e, rfl⟩⟩
  refine ⟨ψ, ⟨fun x y e => ?_, fun y => ?_⟩, hψA, fun x hx => ?_⟩
  · by_cases hxA : x ∈ range jA <;> by_cases hyA : y ∈ range jA
    · obtain ⟨a, rfl⟩ := hxA
      obtain ⟨a', rfl⟩ := hyA
      rw [hψA, hψA] at e
      rw [hG.1 (g'.injective_left e)]
    · obtain ⟨a, rfl⟩ := hxA
      obtain ⟨b, rfl⟩ := hcov y hyA
      rw [hψA, hψB b fun p t h => absurd h (hnot b hyA p t)] at e
      obtain ⟨p, t, h, -⟩ := (g'.eq_iff _ _).1 e
      exact absurd h (hnot b hyA p t)
    · obtain ⟨a, rfl⟩ := hyA
      obtain ⟨b, rfl⟩ := hcov x hxA
      rw [hψA, hψB b fun p t h => absurd h (hnot b hxA p t)] at e
      obtain ⟨p, t, h, -⟩ := (g'.eq_iff _ _).1 e.symm
      exact absurd h (hnot b hxA p t)
    · obtain ⟨b, rfl⟩ := hcov x hxA
      obtain ⟨b', rfl⟩ := hcov y hyA
      rw [hψB b fun p t h => absurd h (hnot b hxA p t),
        hψB b' fun p t h => absurd h (hnot b' hyA p t)] at e
      rw [g'.injective_right e]
  · rcases (eq_univ_iff_forall.1 g'.cover) y with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨a', rfl⟩ := hG.2 a
      exact ⟨jA a', hψA a'⟩
    · by_cases hb : b ∈ range CB
      · obtain ⟨⟨p, t⟩, rfl⟩ := hb
        obtain ⟨a', ha'⟩ := hG.2 (CA ((TwistWord.toDiffeomorph w).symm p, -t))
        refine ⟨jA a', ?_⟩
        rw [hψA, show G a' = _ from ha']
        exact (g'.eq_iff _ _).2 ⟨p, t, rfl, rfl⟩
      · exact ⟨jB b, hψB b fun p t h => absurd ⟨(p, t), h.symm⟩ hb⟩
  · by_cases hxA : x ∈ range jA
    · obtain ⟨a, rfl⟩ := hxA
      obtain ⟨hl, ho⟩ := wordTurn_regular hA oA 0 w (a := a) fun i h => hx i
        ⟨a, by simpa using h, rfl⟩
      have hl' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ jA) a :=
        (funext hψA : ψ ∘ jA = jA' ∘ G) ▸ hl.comp _ _ (g'.isLocalDiffeomorph_left _)
      have hlx := (g.isLocalDiffeomorph_left a).of_comp_right hl'
      refine ⟨hlx, PreservesOrientationAt.of_comp_right (g.preservesOrientation_left a) ?_
        (hlx.mdifferentiableAt (by simp))
        ((g.isLocalDiffeomorph_left a).mdifferentiableAt (by simp))⟩
      rw [(funext hψA : ψ ∘ jA = jA' ∘ G)]
      exact PreservesOrientationAt.comp (g := jA') (g'.preservesOrientation_left _) ho
        ((g'.isLocalDiffeomorph_left _).mdifferentiableAt (by simp))
        (hl.mdifferentiableAt (by simp))
    · obtain ⟨b, rfl⟩ := hcov x hxA
      have hb : ∀ᶠ y in 𝓝 b, (ψ ∘ jB) y = jB' y := by
        filter_upwards [(hB.isClosed_ends (-((w.length : ℝ)) - 1)).isOpen_compl.mem_nhds
          fun ⟨q, _, e⟩ => hnot b hxA q.1 q.2 e.symm] with y hy
        refine hψB y fun p t h => ?_
        by_contra hc
        exact hy ⟨(p, t), ⟨mem_univ _, show -(w.length : ℝ) - 1 ≤ t by
          linarith [not_lt.1 hc]⟩, h.symm⟩
      have hlx := (g.isLocalDiffeomorph_right b).of_comp_right
        ((g'.isLocalDiffeomorph_right b).congr_of_eventuallyEq hb)
      exact ⟨hlx, PreservesOrientationAt.of_comp_right (g.preservesOrientation_right b)
        (PreservesOrientationAt.congr (f := jB') (g'.preservesOrientation_right b) hb)
        (hlx.mdifferentiableAt (by simp))
        ((g.isLocalDiffeomorph_right b).mdifferentiableAt (by simp))⟩

end Canon
