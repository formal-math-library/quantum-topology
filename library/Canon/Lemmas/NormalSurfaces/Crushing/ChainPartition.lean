/-
The central region as the survivor region and the regions of closed chains.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.ClosedChains

/-!
# The parts of the central region

A prism lies either on a chain between surviving tetrahedra or on a closed chain, so the central
region is the survivor region together with finitely many regions of closed chains, compact and
apart from each other.  For a gluing with signs each of these is the truncated triangle times the
line modulo turns with an even relabelling.

## Main results

* `NormalSurfaces.IsCentralData.exists_chains`: the parts, with the maps of the chains.
-/

open Equiv Set NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} [Finite τ] {g : TetrahedralGluing τ} {q : τ → Option (Fin 3)}
  {x : τ × Fin 10 → ℕ} {η ε : ℝ}

omit [Finite τ] in
/-- A prism of a deleted tetrahedron is one of its central cells. -/
theorem centralPrism_subset_cells {F : τ × Fin 4} (h : q F.1 ≠ none) :
    centralPrism x η ε F.1 (faceKind q F) F.2 ⊆ centralCells x η ε F.1 q := fun y hy => by
  simp only [centralCells, faceKind_spec h, Option.elim, mem_iUnion]
  exact ⟨_, hy⟩

omit [Finite τ] in
/-- A face and its turn read one prism. -/
theorem centralPrism_chainTurn {F : τ × Fin 4} (h : q F.1 ≠ none) :
    centralPrism x η ε (chainTurn q F).1 (faceKind q (chainTurn q F)) (chainTurn q F).2 =
      centralPrism x η ε F.1 (faceKind q F) F.2 := by
  rw [chainTurn_eq h]
  exact centralPrism_mate _ _

/-- A chain region depends on the chain only. -/
theorem chainRegion_zpow (p : τ × Fin 4) (m : ℤ) :
    chainRegion g q x η ε ((chainShift g q ^ m) p) = chainRegion g q x η ε p := by
  ext z
  constructor <;> rintro ⟨k, hk⟩
  · refine ⟨k + m, ?_⟩
    rwa [zpow_add, Perm.mul_apply]
  · refine ⟨k - m, ?_⟩
    rwa [← Perm.mul_apply, ← zpow_add, sub_add_cancel]

/-- The two directions of a closed chain have one region. -/
theorem chainRegion_chainTurn {p : τ × Fin 4} (hp : IsClosedChain g q p) :
    chainRegion g q x η ε (chainTurn q p) = chainRegion g q x η ε p := by
  have key : ∀ {p : τ × Fin 4}, IsClosedChain g q p →
      chainRegion g q x η ε (chainTurn q p) ⊆ chainRegion g q x η ε p := by
    rintro p hp z ⟨m, hm⟩
    rw [zpow_chainTurn] at hm
    obtain ⟨y, hy, rfl⟩ := hm
    rw [centralPrism_chainTurn (hp _)] at hy
    have e : (chainTurn q ((chainShift g q ^ (-m)) p)).1 = ((chainShift g q ^ (-m)) p).1 := by
      rw [chainTurn_eq (hp _)]
    exact ⟨-m, y, hy, by rw [e]⟩
  exact (key hp).antisymm
    (by simpa [chainTurn_chainTurn] using key hp.turn)

/-- A chain region lies in the central region. -/
theorem chainRegion_subset {p : τ × Fin 4} (hp : IsClosedChain g q p) :
    chainRegion g q x η ε p ⊆ centralRegion x η ε g q := by
  rintro z ⟨m, y, hy, rfl⟩
  exact mem_iUnion.2 ⟨_, y, centralPrism_subset_cells (hp m) hy, rfl⟩

namespace IsCentralData

variable (H : IsCentralData g q x η ε)
include H

omit [Finite τ] in
/-- Two readings of one prism are equal or turns of each other. -/
theorem eq_or_eq_turn {F F' : τ × Fin 4} (hF : q F.1 ≠ none) {t : τ} (ht : F.1 = t)
    (ht' : F'.1 = t) {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ centralPrism x η ε t (faceKind q F) F.2)
    (hy' : y ∈ centralPrism x η ε t (faceKind q F') F'.2) :
    F' = F ∨ F' = chainTurn q F := by
  subst ht
  have hk : faceKind q F' = faceKind q F := by simp [faceKind, ht']
  rw [hk] at hy'
  by_cases hc : F'.2 = F.2
  · exact .inl (Prod.ext ht' hc)
  by_cases hc' : F'.2 = squareMate (faceKind q F) F.2
  · exact .inr (by rw [chainTurn_eq hF]; exact Prod.ext ht' hc')
  exact (prism_pair_disjoint H.margin (H.squares_ne_zero (faceKind_spec hF)) hc hc'
    y.2.2 hy hy').elim

/-- Chains that meet have one region. -/
theorem chainRegion_eq_of_meet {p p' : τ × Fin 4} (hp : IsClosedChain g q p)
    (hp' : IsClosedChain g q p') {z : g.space} (hz : z ∈ chainRegion g q x η ε p)
    (hz' : z ∈ chainRegion g q x η ε p') :
    chainRegion g q x η ε p = chainRegion g q x η ε p' := by
  obtain ⟨m, y, hy, rfl⟩ := hz
  obtain ⟨m', ht, hm'⟩ := H.exists_chain_reading hp' (centralPrism_subset_cells (hp m) hy) hz'
  rcases H.eq_or_eq_turn (hp m) rfl ht hy hm' with e | e
  · rw [← chainRegion_zpow p m, ← chainRegion_zpow p' m', e]
  · rw [← chainRegion_zpow p m, ← chainRegion_zpow p' m', e, chainRegion_chainTurn (hp.zpow m)]

/-- **The survivor region meets no closed chain.** -/
theorem disjoint_survivorRegion {p : τ × Fin 4} (hp : IsClosedChain g q p) :
    Disjoint (chainRegion g q x η ε p) (survivorRegion g q x η ε) := by
  rw [Set.disjoint_left]
  rintro z ⟨m, y, hy, rfl⟩ hz
  obtain ⟨a, ha⟩ := H.range_centralMap.superset hz
  obtain ⟨⟨t | s, w⟩, ha'⟩ := H.exists_cellPoint (centralPrism_subset_cells (hp m) hy) a ha
  · obtain ⟨ht, -⟩ := Sigma.mk.inj_iff.1 ha'
    exact hp m ((congrArg q ht).symm.trans t.2)
  · obtain ⟨ht, hw⟩ := Sigma.mk.inj_iff.1 ha'
    change (placeFace s).1 = ((chainShift g q ^ m) p).1 at ht
    have hy' : y ∈ centralPrism x η ε ((chainShift g q ^ m) p).1 (faceKind q (placeFace s))
        (placeFace s).2 := by
      have := w.2.2
      obtain ⟨⟨z₀, hz₀⟩, hw₀⟩ : ∃ v : stdSimplex ℝ (Fin 4), (v : Fin 4 → ℝ) = w.1 :=
        ⟨⟨w.1, H.cell_nonneg _ w, cell_sum _ w⟩, rfl⟩
      generalize ((chainShift g q ^ m) p).1 = t' at ht y hw
      subst ht
      rw [← eq_of_heq hw]
      exact this
    rcases H.eq_or_eq_turn (hp m) rfl ht hy hy' with e | e
    · exact not_isClosedChain_chainFace s.1.1 s.2.2.le
        (show IsClosedChain g q (placeFace s) from e ▸ hp.zpow m)
    · exact not_isClosedChain_chainFace s.1.1 s.2.2.le
        (show IsClosedChain g q (placeFace s) from e ▸ (hp.zpow m).turn)

omit [Finite τ] in
/-- The prism read from a face is compact. -/
theorem isCompact_prism {F : τ × Fin 4} (hF : q F.1 ≠ none) :
    IsCompact (centralPrism x η ε F.1 (faceKind q F) F.2) := by
  have h : H.prismSpot F '' {y | y ∈ productPlane F.2 ∧ ∀ i, 0 ≤ productForm F.2 i y} =
      centralPrism x η ε F.1 (faceKind q F) F.2 := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (H.prismSpot_spec hF hw).1
    · exact fun hy => (H.exists_prismSpot hF hy)
  exact h ▸ (isCornerModel_product F.2).compact.image_of_continuousOn (H.continuousOn_prismSpot hF)

/-- **A chain region is compact.** -/
theorem isCompact_chainRegion {p : τ × Fin 4} (hp : IsClosedChain g q p) :
    IsCompact (chainRegion g q x η ε p) := by
  have h : chainRegion g q x η ε p = ⋃ F ∈ range fun m : ℤ => (chainShift g q ^ m) p,
      (fun y => Quot.mk g.Glued ⟨F.1, y⟩) '' centralPrism x η ε F.1 (faceKind q F) F.2 := by
    ext z
    simp only [biUnion_range, mem_iUnion]
    rfl
  rw [h]
  refine (Set.toFinite _).isCompact_biUnion fun F hF => ?_
  obtain ⟨m, rfl⟩ := hF
  exact (H.isCompact_prism (hp m)).image
    (continuous_quot_mk.comp (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4))))

/-- **The parts of the central region.** -/
theorem exists_chains {μ : τ → ZMod 2} (hμ : IsSigning g μ) :
    ∃ (n : ℕ) (C : Fin n → Set g.space), Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      (∀ i, Disjoint (C i) (survivorRegion g q x η ε)) ∧
      IsCompact (survivorRegion g q x η ε) ∧ (∀ i, IsCompact (C i)) ∧
      survivorRegion g q x η ε ∪ ⋃ i, C i = centralRegion x η ε g q ∧
      ∀ i, ∃ π : Perm (Fin 3), Perm.sign π = 1 ∧ ∃ Φ : (Fin 3 → ℝ) × ℝ → g.space,
        ContinuousOn Φ ({w ∈ stdSimplex ℝ (Fin 3) | ∀ a, w a ≤ 3 / 4} ×ˢ univ) ∧
        Φ '' ({w ∈ stdSimplex ℝ (Fin 3) | ∀ a, w a ≤ 3 / 4} ×ˢ univ) = C i ∧
        (∀ h ∈ {w ∈ stdSimplex ℝ (Fin 3) | ∀ a, w a ≤ 3 / 4},
          ∀ h' ∈ {w ∈ stdSimplex ℝ (Fin 3) | ∀ a, w a ≤ 3 / 4}, ∀ s s',
            Φ (h, s) = Φ (h', s') ↔ ∃ k : ℤ, s' = s + k ∧ ∀ a, h' ((π ^ k) a) = h a) ∧
        Φ '' ({h ∈ {w ∈ stdSimplex ℝ (Fin 3) | ∀ a, w a ≤ 3 / 4} | ∃ a, h a = 3 / 4} ×ˢ univ) =
          C i ∩ cornerSides g q x η ε ∧
        Φ '' ({h ∈ {w ∈ stdSimplex ℝ (Fin 3) | ∀ a, w a ≤ 3 / 4} | ∃ a, h a = 0} ×ˢ univ) =
          C i ∩ stripSides g q x η ε := by
  obtain ⟨n, C, hC, hr⟩ :=
    ((Set.toFinite {p : τ × Fin 4 | IsClosedChain g q p}).image
      (chainRegion g q x η ε)).fin_param
  have hmem : ∀ i, ∃ p, IsClosedChain g q p ∧ chainRegion g q x η ε p = C i := fun i =>
    (hr ▸ mem_range_self i : C i ∈ chainRegion g q x η ε '' _)
  refine ⟨n, C, fun i j hij => ?_, fun i => ?_, ?_, fun i => ?_, ?_, fun i => ?_⟩
  · obtain ⟨p, hp, hpC⟩ := hmem i
    obtain ⟨p', hp', hpC'⟩ := hmem j
    refine Set.disjoint_left.2 fun z hz hz' => hij (hC ?_)
    rw [← hpC] at hz ⊢
    rw [← hpC'] at hz' ⊢
    exact H.chainRegion_eq_of_meet hp hp' hz hz'
  · obtain ⟨p, hp, hpC⟩ := hmem i
    exact hpC ▸ H.disjoint_survivorRegion hp
  · have : ∀ i : CoreCell g q, CompactSpace (cellSet x η ε i) := compactSpace_cellSet H
    exact H.range_centralMap ▸ isCompact_range H.continuous_centralMap
  · obtain ⟨p, hp, hpC⟩ := hmem i
    exact hpC ▸ H.isCompact_chainRegion hp
  · refine Subset.antisymm (union_subset ?_ (iUnion_subset fun i => ?_)) ?_
    · rintro z ⟨i | s, y, hy, rfl⟩ <;> refine mem_iUnion.2 ⟨_, y, ?_, rfl⟩
      · simp only [cellTet, centralCells, i.2, Option.elim]
        exact hy.2
      · simp only [cellTet, centralCells, placeKind_spec s, Option.elim, mem_iUnion]
        exact ⟨_, hy.2⟩
    · obtain ⟨p, hp, hpC⟩ := hmem i
      exact hpC ▸ chainRegion_subset hp
    · intro z hz
      obtain ⟨t, y, hy, rfl⟩ := mem_iUnion.1 hz
      rcases ht : q t with _ | k
      · simp only [centralCells, ht, Option.elim] at hy
        exact .inl ⟨.inl ⟨t, ht⟩, y, ⟨y.2.2, hy⟩, rfl⟩
      simp only [centralCells, ht, Option.elim, mem_iUnion] at hy
      obtain ⟨c, hc⟩ := hy
      have hne : q (t, c).1 ≠ none := by simp [ht]
      have hy : y ∈ centralPrism x η ε (t, c).1 (faceKind q (t, c)) (t, c).2 := by
        simpa [faceKind, ht] using hc
      by_cases hp : IsClosedChain g q (t, c)
      · obtain ⟨i, hi⟩ : chainRegion g q x η ε (t, c) ∈ range C :=
          hr ▸ mem_image_of_mem _ hp
        exact .inr (mem_iUnion.2 ⟨i, hi ▸ ⟨0, y, by simpa using hy, by simp⟩⟩)
      obtain ⟨f, hf, j, hj, he⟩ := exists_owner_of_not_closed hne hp
      refine .inl ⟨.inr ⟨⟨f, hf⟩, ⟨j, hj⟩⟩, y, ⟨y.2.2, ?_⟩, ?_⟩
      · change y ∈ centralPrism x η ε (chainFace g f j).1 (faceKind q (chainFace g f j))
          (chainFace g f j).2
        rcases he with e | e <;> rw [e]
        · exact hy
        · rwa [centralPrism_chainTurn hne]
      · have e1 : (chainFace g f j).1 = t := by
          rcases he with e | e <;> rw [e]
          rw [chainTurn_eq hne]
        subst e1
        rfl
  · obtain ⟨p, hp, hpC⟩ := hmem i
    rw [← hpC]
    obtain ⟨π, hs, hπ⟩ := hp.exists_turn_perm hμ
    exact ⟨π⁻¹, by rw [Perm.sign_inv, hs], H.chainMap p, H.continuousOn_chainMap hp,
      H.image_chainMap hp, fun h hh h' hh' s s' => H.chainMap_eq_iff hp hπ hh hh' s s',
      (H.image_chainMap_sides hp).1, (H.image_chainMap_sides hp).2⟩

end IsCentralData

end NormalSurfaces
