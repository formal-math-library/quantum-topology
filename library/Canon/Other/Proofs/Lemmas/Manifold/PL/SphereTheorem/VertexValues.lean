import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.NestedCut
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.SideValue
import Canon.Other.Proofs.Lemmas.Topology.DeckGroup
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Data.Set.Card

/-!
# Averaged indicators of a nested cut

Averaging the indicator of a nested cut over the tetrahedra at a lifted vertex, and over finitely
many witnesses where two translates differ, gives values whose linear extension has disjoint
translates of its levels just above one half.
-/

open Set Topology Geometry
open scoped Manifold Classical Pointwise

noncomputable section

namespace Canon.SphereTheorem

section Share

variable {α : Type*} {S B B' T : Set α}

/-- The proportion of a finite set inside a set. -/
def share (S B : Set α) : ℝ := ((S ∩ B).ncard : ℝ) / S.ncard

/-- A proportion is between zero and one. -/
theorem share_mem_Icc (hS : S.Finite) (B : Set α) : share S B ∈ Icc (0 : ℝ) 1 :=
  ⟨by unfold share; positivity, div_le_one_of_le₀
    (Nat.cast_le.2 (ncard_le_ncard inter_subset_left hS)) (Nat.cast_nonneg _)⟩

/-- A larger set has a larger proportion. -/
theorem share_mono (hS : S.Finite) (h : B' ⊆ B) : share S B' ≤ share S B :=
  div_le_div_of_nonneg_right
    (Nat.cast_le.2 (ncard_le_ncard (inter_subset_inter_right S h) (hS.inter_of_left B)))
    (Nat.cast_nonneg _)

/-- A set larger by one of the points has a proportion larger by one point's worth. -/
theorem share_add_le_of_mem (hS : S.Finite) (h : B' ⊆ B) {a : α} (ha : a ∈ S) (haB : a ∈ B)
    (haB' : a ∉ B') : share S B' + 1 / S.ncard ≤ share S B := by
  have hlt : (S ∩ B').ncard < (S ∩ B).ncard :=
    ncard_lt_ncard ⟨inter_subset_inter_right S h, fun h' ↦ haB' (h' ⟨ha, haB⟩).2⟩
      (hS.inter_of_left B)
  rw [share, share, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast hlt

/-- Disjoint sets have proportions adding up to one at most. -/
theorem share_add_share_le_one (hS : S.Finite) (h : Disjoint B B') :
    share S B + share S B' ≤ 1 := by
  rw [share, share, ← add_div]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_add, Nat.cast_le, ← ncard_union_eq
    (h.mono inter_subset_right inter_subset_right) (hS.inter_of_left _) (hS.inter_of_left _)]
  exact ncard_le_ncard (union_subset inter_subset_left inter_subset_left) hS

/-- A set holding all the points has proportion one. -/
theorem share_eq_one (hS : S.Finite) (hne : S.Nonempty) (h : S ⊆ B) : share S B = 1 := by
  rw [share, inter_eq_left.2 h, div_self]
  exact Nat.cast_ne_zero.2 ((ncard_pos hS).2 hne).ne'

/-- Complementary proportions add up to one. -/
theorem share_sdiff (hS : S.Finite) (hne : S.Nonempty) (hST : S ⊆ T) :
    share S (T \ B) = 1 - share S B := by
  have e : S ∩ (T \ B) = S \ (S ∩ B) := by
    ext a
    exact ⟨fun ha ↦ ⟨ha.1, fun h ↦ ha.2.2 h.2⟩, fun ha ↦ ⟨ha.1, hST ha.1, fun h ↦ ha.2 ⟨ha.1, h⟩⟩⟩
  rw [share, share, e, ncard_sdiff inter_subset_left (hS.inter_of_left B),
    Nat.cast_sub (ncard_le_ncard inter_subset_left hS), sub_div, div_self]
  exact Nat.cast_ne_zero.2 ((ncard_pos hS).2 hne).ne'

/-- Proportions are kept by a group action. -/
theorem share_smul {G : Type*} [Group G] [MulAction G α] (g : G) (S B : Set α) :
    share (g • S) (g • B) = share S B := by
  simp only [share, ← smul_set_inter]
  rw [← image_smul, ← image_smul, ncard_image_of_injective _ (MulAction.injective g),
    ncard_image_of_injective _ (MulAction.injective g)]

end Share

variable {M X E : Type*} [TopologicalSpace M] [TopologicalSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [ChartedSpace (EuclideanHalfSpace 3) M] {p : X → M}
  {K K₂ : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E} {A : Set (Finset X)}

/-- **Averaged indicators.** A nested cut has values at the lifted vertices, invariant under the
deck transformations which keep it, such that at a level near one half no lifted point and its
translate by another deck transformation are both present. -/
theorem IsCoveredPolyhedron.exists_vertexValues [FiniteDimensional ℝ E] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (h : IsCoveredPolyhedron p K K₂ ρ coord) (hA : IsCut p K ρ A)
    (hnest : ∀ g : X ≃ₜ X, (∀ z, p (g z) = p z) →
      Disjoint A (Finset.image g '' A) ∨ A ⊆ Finset.image g '' A ∨ Finset.image g '' A ⊆ A ∨
        tetrahedra p K ρ ⊆ A ∪ Finset.image g '' A) :
    ∃ (f : X → ℝ) (c η : ℝ), 0 < η ∧ 3 / 8 ≤ c - 4 * η ∧ c + 4 * η ≤ 5 / 8 ∧
      IsSideValue p K ρ A f ∧
      (∀ g : deckTransformations p, g • A = A → ∀ v, f (g • v) = f v) ∧
      ∀ g : deckTransformations p, g • A ≠ A → ∀ s ∈ K.faces, ∀ σ, IsSimplexLift p ρ s σ →
        ∀ w : E → ℝ, (∀ u ∈ s, 0 ≤ w u) → ∑ u ∈ s, w u = 1 →
          |∑ u ∈ s, w u * f (σ u) - c| < 3 * η →
            3 * η ≤ |∑ u ∈ s, w u * f (g • σ u) - c| := by
  set T := tetrahedra p K ρ with hTdef
  have hp : ∀ (g : deckTransformations p) v, p (g • v) = p v := fun g v ↦ g.2 v
  have hfree : ∀ (g g' : deckTransformations p) v, g • v = g' • v → g = g' := fun g g' v e ↦
    Subtype.ext (Homeomorph.ext (congrFun (h.isCoveringMap.eq_of_comp_eq g.1.continuous
      g'.1.continuous (funext fun y ↦ (g.2 y).trans (g'.2 y).symm) v e)))
  have hTmem : ∀ (g : deckTransformations p) q, g • q ∈ T ↔ q ∈ T := fun g q ↦
    image_mem_tetrahedra_iff g.2
  have hT : ∀ g : deckTransformations p, g • T = T := fun g ↦ Set.ext fun q ↦ by
    rw [mem_smul_set_iff_inv_smul_mem, hTmem]
  have hmix : ∀ (g : deckTransformations p) B v,
      g • v ∈ mixedVertices p K ρ (g • B) ↔ v ∈ mixedVertices p K ρ B := by
    have key : ∀ (g : deckTransformations p) B v, v ∈ mixedVertices p K ρ B →
        g • v ∈ mixedVertices p K ρ (g • B) :=
      fun g B v ⟨⟨q, hq, hvq, hqB⟩, q', hq', hvq', hq'B⟩ ↦
        ⟨⟨g • q, (hTmem g q).2 hq, Finset.smul_mem_smul_finset hvq, smul_mem_smul_set hqB⟩,
          g • q', (hTmem g q').2 hq', Finset.smul_mem_smul_finset hvq',
          fun h' ↦ hq'B (smul_mem_smul_set_iff.1 h')⟩
    exact fun g B v ↦ ⟨fun hv ↦ by simpa using key g⁻¹ _ _ hv, key g B v⟩
  -- the family of translates and complements with a given vertex on both sides, and the witnesses
  let O : Set (Set (Finset X)) :=
    {B | ∃ g : deckTransformations p, B = g • A ∨ B = T \ g • A}
  have hO : ∀ (g : deckTransformations p) {B}, B ∈ O → g • B ∈ O := by
    rintro g _ ⟨g', rfl | rfl⟩
    · exact ⟨g * g', .inl (smul_smul g g' A)⟩
    · exact ⟨g * g', .inr (by rw [smul_set_sdiff, hT, smul_smul])⟩
  have hOT : ∀ {B}, B ∈ O → B ⊆ T := by
    rintro _ ⟨g, rfl | rfl⟩
    exacts [hT g ▸ smul_set_mono hA.subset, sdiff_subset]
  let fam : X → Set (Set (Finset X)) := fun u ↦ {B | B ∈ O ∧ u ∈ mixedVertices p K ρ B}
  have hfam : ∀ u, (fam u).Finite := by
    intro u
    have hfin : {g : deckTransformations p | u ∈ mixedVertices p K ρ (g • A)}.Finite := by
      refine Set.Finite.of_finite_image (f := fun g ↦ g⁻¹ • u)
        ((h.finite_mixedVertices hA).subset ?_) fun g _ g' _ e ↦ inv_inj.1 (hfree _ _ u e)
      rintro _ ⟨g, hg, rfl⟩
      exact (hmix g A _).1 (by simpa using hg)
    refine ((hfin.image fun g ↦ g • A).union (hfin.image fun g ↦ T \ g • A)).subset ?_
    rintro _ ⟨⟨g, rfl | rfl⟩, hu⟩
    · exact .inl ⟨g, hu, rfl⟩
    · exact .inr ⟨g, by rwa [mixedVertices_sdiff] at hu, rfl⟩
  let W₀ : X → Set (Finset X) := fun u ↦
    range fun P : {P : Set (Finset X) × Set (Finset X) //
      P.1 ∈ fam u ∧ P.2 ∈ fam u ∧ (P.1 \ P.2).Nonempty} ↦ P.2.2.2.some
  have hW₀ : ∀ u, (W₀ u).Finite := fun u ↦ by
    have : Finite {P : Set (Finset X) × Set (Finset X) //
        P.1 ∈ fam u ∧ P.2 ∈ fam u ∧ (P.1 \ P.2).Nonempty} :=
      (((hfam u).prod (hfam u)).subset fun P hP ↦ ⟨hP.1, hP.2.1⟩).to_subtype
    exact finite_range _
  let r : X → X := fun v ↦ Function.invFun p (p v)
  have hr : ∀ v, p v = p (r v) := fun v ↦ (Function.invFun_eq ⟨v, rfl⟩).symm
  choose γ hγr using fun v ↦ exists_deckTransformation_apply_eq h.isCoveringMap (hr v)
  have hrg : ∀ (g : deckTransformations p) v, r (g • v) = r v := fun g v ↦ by
    simp only [r, hp]
  have hγ : ∀ (g : deckTransformations p) v, γ (g • v) = g * γ v := fun g v ↦
    hfree _ _ (r v) (by rw [mul_smul, hγr, ← hrg g v, hγr])
  let W : X → Set (Finset X) := fun v ↦ γ v • W₀ (r v)
  let S : X → Set (Finset X) := fun v ↦ {q ∈ T | v ∈ q}
  have hS : ∀ v, (S v).Finite := fun v ↦
    (h.finite_liftedFaces_mem v).subset fun q hq ↦ ⟨hq.1.1, hq.2⟩
  have hU : ∀ v, (S v ∪ W v).Finite := fun v ↦ (hS v).union (hW₀ (r v)).smul_set
  have hSg : ∀ (g : deckTransformations p) v, S (g • v) = g • S v := fun g v ↦ Set.ext fun q ↦ by
    rw [mem_smul_set_iff_inv_smul_mem]
    exact and_congr (hTmem g⁻¹ q).symm Finset.mem_inv_smul_finset_iff.symm
  have hWg : ∀ (g : deckTransformations p) v, W (g • v) = g • W v := fun g v ↦ by
    simp only [W, hγ, hrg, mul_smul]
  let F : Set (Finset X) → X → ℝ := fun B v ↦ (7 * share (S v) B + share (S v ∪ W v) B) / 8
  have hFg : ∀ (g : deckTransformations p) B v, F (g • B) (g • v) = F B v := fun g B v ↦ by
    simp only [F, hSg, hWg, ← smul_set_union, share_smul]
  have hF01 : ∀ B v, F B v ∈ Icc (0 : ℝ) 1 := fun B v ↦ by
    obtain ⟨h₁, h₂⟩ := share_mem_Icc (hS v) B
    obtain ⟨h₃, h₄⟩ := share_mem_Icc (hU v) B
    constructor <;> simp only [F] <;> linarith
  have hFmono : ∀ {B B'}, B' ⊆ B → ∀ v, F B' v ≤ F B v := fun hB v ↦ by
    simp only [F]
    linarith [share_mono (hS v) hB, share_mono (hU v) hB]
  have hFcompl : ∀ v, (S v).Nonempty → F (T \ A) v = 1 - F A v := fun v hne ↦ by
    have hWT : W v ⊆ T := by
      rintro q hq
      obtain ⟨_, ⟨P, rfl⟩, rfl⟩ := mem_smul_set.1 hq
      exact (hTmem _ _).2 (hOT P.2.1.1 P.2.2.2.some_mem.1)
    simp only [F, share_sdiff (hS v) hne (sep_subset _ _),
      share_sdiff (hU v) (hne.mono subset_union_left) (union_subset (sep_subset _ _) hWT)]
    ring
  -- the gap between two of the family
  have hgap : ∀ {B B' : Set (Finset X)} {v : X}, B ∈ O → B' ∈ O → B' ⊆ B → B' ≠ B →
      (v ∈ mixedVertices p K ρ B ∨ v ∈ mixedVertices p K ρ B') →
      F B' v + 1 / (8 * (S v ∪ W v).ncard) ≤ F B v := by
    intro B B' v hB hB' hsub hne hv
    obtain ⟨q, hqU, hqB, hqB'⟩ : ∃ q ∈ S v ∪ W v, q ∈ B ∧ q ∉ B' := by
      by_cases hvB : v ∈ mixedVertices p K ρ B
      · by_cases hvB' : v ∈ mixedVertices p K ρ B'
        · have hback : ∀ {C}, C ∈ O → v ∈ mixedVertices p K ρ C → (γ v)⁻¹ • C ∈ fam (r v) :=
            fun {C} hC hvC ↦ ⟨hO _ hC, by
              rw [show r v = (γ v)⁻¹ • v from eq_inv_smul_iff.2 (hγr v)]
              exact (hmix _ C v).2 hvC⟩
          have hne' : ((γ v)⁻¹ • B \ (γ v)⁻¹ • B').Nonempty := by
            rw [← smul_set_sdiff]
            exact (sdiff_nonempty.2 fun hB'' ↦ hne (hsub.antisymm hB'')).smul_set
          let P : {P : Set (Finset X) × Set (Finset X) //
              P.1 ∈ fam (r v) ∧ P.2 ∈ fam (r v) ∧ (P.1 \ P.2).Nonempty} :=
            ⟨((γ v)⁻¹ • B, (γ v)⁻¹ • B'), hback hB hvB, hback hB' hvB', hne'⟩
          obtain ⟨h₁, h₂⟩ := P.2.2.2.some_mem
          rw [mem_inv_smul_set_iff] at h₁
          exact ⟨_, .inr (smul_mem_smul_set ⟨P, rfl⟩), h₁,
            fun h' ↦ h₂ (mem_inv_smul_set_iff.2 h')⟩
        · obtain ⟨⟨q, hq, hvq, hqB⟩, q', hq', hvq', hq'B⟩ := hvB
          exact ⟨q, .inl ⟨hq, hvq⟩, hqB, fun hqB' ↦ hq'B (hsub
            ((mem_iff_of_notMem_mixedVertices hvB' hq hq' hvq hvq').1 hqB'))⟩
      · obtain ⟨⟨q, hq, hvq, hqB'⟩, q', hq', hvq', hq'B'⟩ := hv.resolve_left hvB
        exact ⟨q', .inl ⟨hq', hvq'⟩,
          (mem_iff_of_notMem_mixedVertices hvB hq hq' hvq hvq').1 (hsub hqB'), hq'B'⟩
    have h₁ := share_add_le_of_mem (hU v) hsub hqU hqB hqB'
    have h₂ := share_mono (hS v) hsub
    have e : (1 : ℝ) / (8 * (S v ∪ W v).ncard) = 1 / (S v ∪ W v).ncard / 8 := by
      rw [div_div, mul_comm]
    simp only [F]
    linarith
  set N : ℕ := ∑ v ∈ (h.finite_mixedVertices hA).toFinset, (S v ∪ W v).ncard + 1 with hN
  set δ : ℝ := 1 / (32 * N) with hδ
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast Nat.succ_pos _
  have hδpos : 0 < δ := by positivity
  have hδle : δ ≤ 1 / 32 := by
    rw [hδ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hside : IsSideValue p K ρ A (F A) := by
    have hone : ∀ {B v}, (S v).Nonempty → S v ⊆ B →
        7 / 8 ≤ F B v ∧ (W v = ∅ → F B v = 1) := fun {B v} hne hsub ↦ by
      have e := share_eq_one (hS v) hne hsub
      refine ⟨?_, fun hW ↦ ?_⟩
      · simp only [F, e]
        linarith [(share_mem_Icc (hU v) B).1]
      · simp only [F, hW, union_empty, e]
        norm_num
    have hWnone : ∀ {v}, p v ∈ outside K ρ → W v = ∅ := fun {v} hvo ↦ by
      have hfam₀ : ∀ B, B ∉ fam (r v) := by
        rintro _ ⟨⟨g, rfl | rfl⟩, hu⟩
        · rw [← smul_inv_smul g (r v), hmix] at hu
          exact hA.notMem_mixedVertices (by rwa [hp, ← hr]) hu
        · rw [mixedVertices_sdiff, ← smul_inv_smul g (r v), hmix] at hu
          exact hA.notMem_mixedVertices (by rwa [hp, ← hr]) hu
      have : W₀ (r v) = ∅ := range_eq_empty_iff.2 ⟨fun P ↦ hfam₀ _ P.2.1⟩
      simp only [W, this, smul_set_empty]
    have hall : ∀ {B q v}, v ∉ mixedVertices p K ρ B → q ∈ T → v ∈ q → q ∈ B → S v ⊆ B :=
      fun hv hq hvq hqB q' hq' ↦
        (mem_iff_of_notMem_mixedVertices hv hq hq'.1 hvq hq'.2).1 hqB
    refine ⟨hF01 A, fun q hq hqA v hvq hv ↦ (hone ⟨q, hq, hvq⟩ (hall hv hq hvq hqA)).1,
      fun q hq hqA v hvq hv ↦ ?_, fun q hq hqA v hvq hvo ↦ ?_, fun q hq hqA v hvq hvo ↦ ?_⟩
    · have := (hone ⟨q, hq, hvq⟩
        (hall (B := T \ A) (by rwa [mixedVertices_sdiff]) hq hvq ⟨hq, hqA⟩)).1
      rw [hFcompl v ⟨q, hq, hvq⟩] at this
      linarith
    · exact (hone ⟨q, hq, hvq⟩ (hall (hA.notMem_mixedVertices hvo) hq hvq hqA)).2 (hWnone hvo)
    · have := (hone ⟨q, hq, hvq⟩ (hall (B := T \ A)
        (by rw [mixedVertices_sdiff]; exact hA.notMem_mixedVertices hvo) hq hvq ⟨hq, hqA⟩)).2
        (hWnone hvo)
      rw [hFcompl v ⟨q, hq, hvq⟩] at this
      linarith
  refine ⟨F A, 1 / 2 + δ / 5, δ / 40, by positivity, by linarith, by linarith, hside,
    fun g hg v ↦ by simpa [hg] using hFg g A v, fun g hg s hs σ hσ w hw hw₁ ha ↦ ?_⟩
  have hB : ∀ v, F A (g • v) = F (g⁻¹ • A) v := fun v ↦ by simpa using hFg g (g⁻¹ • A) v
  simp only [hB]
  by_contra! hb
  rw [abs_lt] at ha hb
  have hAO : A ∈ O := ⟨1, .inl (one_smul _ A).symm⟩
  have hA'O : T \ A ∈ O := ⟨1, .inr (by rw [one_smul])⟩
  have hBO : g⁻¹ • A ∈ O := hO _ hAO
  have hne : g⁻¹ • A ≠ A := fun e ↦ hg (smul_eq_iff_eq_inv_smul g |>.2 e.symm)
  have hm := h.one_fourth_le_sum_mixedVertices hside hs hσ hw hw₁ ⟨by linarith, by linarith⟩
  have hlin : ∀ {P Q : X → ℝ}, (∀ u ∈ s, P (σ u) ≤ Q (σ u)) →
      (∀ u ∈ s, σ u ∈ mixedVertices p K ρ A → P (σ u) + 4 * δ ≤ Q (σ u)) →
      ∑ u ∈ s, w u * P (σ u) + δ ≤ ∑ u ∈ s, w u * Q (σ u) := by
    intro P Q h₁ h₂
    have hle : ∑ u ∈ s, (w u * P (σ u) +
        if σ u ∈ mixedVertices p K ρ A then 4 * δ * w u else 0) ≤ ∑ u ∈ s, w u * Q (σ u) :=
      Finset.sum_le_sum fun u hu ↦ by
        split_ifs with hum
        · nlinarith [hw u hu, h₂ u hu hum]
        · rw [add_zero]
          exact mul_le_mul_of_nonneg_left (h₁ u hu) (hw u hu)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum] at hle
    nlinarith
  have hstep : ∀ {v}, v ∈ mixedVertices p K ρ A →
      4 * δ ≤ 1 / (8 * ((S v ∪ W v).ncard : ℝ)) := fun {v} hv ↦ by
    have hle : (S v ∪ W v).ncard ≤ N := by
      rw [hN]
      exact Nat.le_succ_of_le (Finset.single_le_sum (f := fun v ↦ (S v ∪ W v).ncard)
        (fun _ _ ↦ Nat.zero_le _) ((h.finite_mixedVertices hA).mem_toFinset.2 hv))
    obtain ⟨⟨q, hq, hvq, -⟩, -⟩ := hv
    have hpos : 0 < (S v ∪ W v).ncard := (ncard_pos (hU v)).2 ⟨q, .inl ⟨hq, hvq⟩⟩
    rw [hδ, show 4 * (1 / (32 * (N : ℝ))) = 1 / (8 * N) by field_simp; norm_num]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by norm_num))
  have hcone : ∀ u ∈ s, (S (σ u)).Nonempty := fun u hu ↦ by
    obtain ⟨q, hq, hsq⟩ := h.exists_mem_tetrahedra ⟨s, hs, σ, hσ, rfl⟩
    exact ⟨q, hq, hsq (Finset.mem_image_of_mem σ hu)⟩
  rcases hnest g⁻¹.1 g⁻¹.2 with hd | hd | hd | hd
  · have hd' : Disjoint A (g⁻¹ • A) := hd
    have hle : ∑ u ∈ s, w u * F A (σ u) + ∑ u ∈ s, w u * F (g⁻¹ • A) (σ u) ≤ 1 := by
      rw [← Finset.sum_add_distrib, ← hw₁]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      rw [← mul_add]
      refine mul_le_of_le_one_right (hw u hu) ?_
      simp only [F]
      linarith [share_add_share_le_one (hS (σ u)) hd', share_add_share_le_one (hU (σ u)) hd']
    linarith
  · have hd' : A ⊆ g⁻¹ • A := hd
    linarith [hlin (fun u _ ↦ hFmono hd' _) fun u _ hum ↦
      le_trans (by linarith [hstep hum]) (hgap hBO hAO hd' hne.symm (.inr hum))]
  · have hd' : g⁻¹ • A ⊆ A := hd
    linarith [hlin (fun u _ ↦ hFmono hd' _) fun u _ hum ↦
      le_trans (by linarith [hstep hum]) (hgap hAO hBO hd' hne (.inl hum))]
  · have hd' : T \ A ⊆ g⁻¹ • A := fun q hq ↦ (hd hq.1).resolve_left hq.2
    have hcompl : ∑ u ∈ s, w u * F (T \ A) (σ u) = 1 - ∑ u ∈ s, w u * F A (σ u) := by
      rw [← hw₁, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u hu ↦ by rw [hFcompl _ (hcone u hu)]; ring
    by_cases he : T \ A = g⁻¹ • A
    · rw [he] at hcompl
      linarith
    · linarith [hlin (fun u _ ↦ hFmono hd' _) fun u _ hum ↦
        le_trans (by linarith [hstep hum]) (hgap hBO hA'O hd' he
          (.inr (by rwa [mixedVertices_sdiff])))]

end Canon.SphereTheorem
