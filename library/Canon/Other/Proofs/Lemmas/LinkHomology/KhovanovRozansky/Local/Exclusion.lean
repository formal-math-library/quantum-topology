import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Homotopy
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.ExclusionDegree

/-!
# Marks inside a disc can be taken away

A refinement that adds marks and arcs inside a disc only gives a replacement of the finer marked
diagram by the coarser with the same outside. The projection is a chain map of it, and where one
arc is added the corrected lift is one back, inverse to it up to homotopy relative to the outside.

## Main definitions

* `DiagramMatching.AddsInside`, `DiagramMatching.coarsen`, `DiagramMatching.exclusion`;
* `DiagramMatching.IsInclusion`: an inverse of the projection up to homotopy.

## Main results

* `DiagramMatching.isChainMap_project`;
* `DiagramMatching.isInclusion_inclusion`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open Outside LinkMarking.Refinement

/-- An injective map as a partial bijection. -/
def injectivePEquiv {α β : Type*} {f : α → β} (hf : Function.Injective f) : α ≃. β where
  toFun := some ∘ f
  invFun := Function.partialInv f
  inv a b := by
    simp only [Function.comp_apply, Option.some.injEq]
    exact hf.isPartialInv a b

lemma mem_injectivePEquiv {α β : Type*} {f : α → β} (hf : Function.Injective f) {a : α} {b : β} :
    b ∈ injectivePEquiv hf a ↔ f a = b :=
  show some (f a) = some b ↔ _ from Option.some_inj

namespace DiagramMatching

variable {D D' : LinkDiagram} {L : DiagramMatching D D'} {μ : LinkMarking D}

/-- The refinement of the first marking adds marks and arcs inside only, and keeps a mark on each
circle. -/
structure AddsInside (L : DiagramMatching D D') (R : μ.Refinement L.marking) : Prop where
  circleMarks_pos : ∀ k, 0 < μ.circleMarks k
  marks : ∀ m m', m' ∈ L.marks m → m ∈ Set.range R.mark
  arcs : ∀ j j', j' ∈ L.arcs j → j ∈ Set.range R.arc

variable {R : μ.Refinement L.marking}

lemma injective_mark (R : μ.Refinement L.marking) : Function.Injective R.mark :=
  Function.LeftInverse.injective R.retract_mark

/-- The replacement with the coarser marking on the first diagram. -/
def coarsen (h : L.AddsInside R) : DiagramMatching D D' where
  marking := μ
  marking' := L.marking'
  circleMarks_pos := h.circleMarks_pos
  circleMarks_pos' := L.circleMarks_pos'
  crossings := L.crossings
  marks := (injectivePEquiv (injective_mark R)).trans L.marks
  arcs := (injectivePEquiv R.strictMono_arc.injective).trans L.arcs
  isPositive_eq := L.isPositive_eq
  slot_eq c c' hc k := by
    obtain ⟨m, m', hm, e, e'⟩ := L.slot_eq c c' hc k
    obtain ⟨x, rfl⟩ := h.marks m m' hm
    refine ⟨x, m', (PEquiv.mem_trans _ _ _ _).2
      ⟨_, (mem_injectivePEquiv _).2 rfl, hm⟩, ?_, e'⟩
    rw [← R.slotVariable_retract, e, rename_X, R.retract_mark]
  arc_eq j j' hj := by
    obtain ⟨k, hk, hj'⟩ := (PEquiv.mem_trans _ _ _ _).1 hj
    obtain rfl := (mem_injectivePEquiv _).1 hk
    obtain ⟨m, m', l, l', hm, hl, e, e'⟩ := L.arc_eq _ j' hj'
    obtain ⟨x, rfl⟩ := h.marks m m' hm
    obtain ⟨y, rfl⟩ := h.marks l l' hl
    refine ⟨x, m', y, l', (PEquiv.mem_trans _ _ _ _).2 ⟨_, (mem_injectivePEquiv _).2 rfl, hm⟩,
      (PEquiv.mem_trans _ _ _ _).2 ⟨_, (mem_injectivePEquiv _).2 rfl, hl⟩, ?_, e'⟩
    obtain ⟨h₁, h₂⟩ := R.arc_retract j
    rw [e] at h₁ h₂
    rw [rename_X, R.retract_mark] at h₁ h₂
    exact Prod.ext h₁.symm h₂.symm

/-- The replacement of the finer marked diagram by the coarser, with the same outside. -/
@[reducible] def exclusion (h : L.AddsInside R) : DiagramMatching D D where
  marking := L.marking
  marking' := μ
  circleMarks_pos := L.circleMarks_pos
  circleMarks_pos' := h.circleMarks_pos
  crossings := L.crossings.trans (L.coarsen h).crossings.symm
  marks := L.marks.trans (L.coarsen h).marks.symm
  arcs := L.arcs.trans (L.coarsen h).arcs.symm
  isPositive_eq := (L.trans (L.coarsen h).symm rfl).isPositive_eq
  slot_eq := (L.trans (L.coarsen h).symm rfl).slot_eq
  arc_eq := (L.trans (L.coarsen h).symm rfl).arc_eq

variable {h : L.AddsInside R}

lemma mem_coarsen_marks {x : μ.InternalMark} {m' : L.marking'.InternalMark} :
    m' ∈ (L.coarsen h).marks x ↔ m' ∈ L.marks (R.mark x) := by
  refine (PEquiv.mem_trans _ _ _ _).trans ⟨?_, fun h' => ⟨_, (mem_injectivePEquiv _).2 rfl, h'⟩⟩
  rintro ⟨k, hk, hk'⟩
  exact (mem_injectivePEquiv _).1 hk ▸ hk'

lemma mem_coarsen_arcs {i : Fin μ.arcs.length} {j' : Fin L.marking'.arcs.length} :
    j' ∈ (L.coarsen h).arcs i ↔ j' ∈ L.arcs (R.arc i) := by
  refine (PEquiv.mem_trans _ _ _ _).trans ⟨?_, fun h' => ⟨_, (mem_injectivePEquiv _).2 rfl, h'⟩⟩
  rintro ⟨k, hk, hk'⟩
  exact (mem_injectivePEquiv _).1 hk ▸ hk'

lemma mem_exclusion_marks {m : L.marking.InternalMark} {x : μ.InternalMark} :
    x ∈ (L.exclusion h).marks m ↔ R.mark x = m ∧ ∃ m', m' ∈ L.marks m := by
  refine (PEquiv.mem_trans _ _ _ _).trans ⟨?_, ?_⟩
  · rintro ⟨m', hm, hx⟩
    exact ⟨L.marks.inj (mem_coarsen_marks.1 ((PEquiv.mem_iff_mem _).1 hx)) hm, m', hm⟩
  · rintro ⟨rfl, m', hm⟩
    exact ⟨m', hm, (PEquiv.mem_iff_mem _).2 (mem_coarsen_marks.2 hm)⟩

lemma mem_exclusion_arcs {j : Fin L.marking.arcs.length} {i : Fin μ.arcs.length} :
    i ∈ (L.exclusion h).arcs j ↔ R.arc i = j ∧ ∃ j', j' ∈ L.arcs j := by
  refine (PEquiv.mem_trans _ _ _ _).trans ⟨?_, ?_⟩
  · rintro ⟨j', hj, hi⟩
    exact ⟨L.arcs.inj (mem_coarsen_arcs.1 ((PEquiv.mem_iff_mem _).1 hi)) hj, j', hj⟩
  · rintro ⟨rfl, j', hj⟩
    exact ⟨j', hj, (PEquiv.mem_iff_mem _).2 (mem_coarsen_arcs.2 hj)⟩

lemma mem_exclusion_crossings {c c' : Fin D.numCrossings} :
    c' ∈ (L.exclusion h).crossings c ↔ c' = c ∧ ∃ d, d ∈ L.crossings c := by
  refine (PEquiv.mem_trans _ _ _ _).trans ⟨?_, ?_⟩
  · rintro ⟨d, hd, hc⟩
    exact ⟨L.crossings.inj ((PEquiv.mem_iff_mem _).1 hc) hd, d, hd⟩
  · rintro ⟨rfl, d, hd⟩
    exact ⟨d, hd, (PEquiv.mem_iff_mem _).2 hd⟩

/-- A mark matched outside is matched with itself in the replacement by itself. -/
lemma mem_source_marks {m : L.marking.InternalMark} {m' : L.marking'.InternalMark}
    (hm : m' ∈ L.marks m) : m ∈ L.source.marks m :=
  (PEquiv.mem_trans _ _ _ _).2 ⟨m', hm, (PEquiv.mem_iff_mem _).2 hm⟩

lemma mem_source_crossings {c : Fin D.numCrossings} {c' : Fin D'.numCrossings}
    (hc : c' ∈ L.crossings c) : c ∈ L.source.crossings c :=
  (PEquiv.mem_trans _ _ _ _).2 ⟨c', hc, (PEquiv.mem_iff_mem _).2 hc⟩

lemma rowsMatch_exclusion {r : Fin L.marking.numRows} {r' : Fin μ.numRows}
    (hr : (L.exclusion h).RowsMatch r r') : R.row r' = r ∧ L.source.RowsMatch r r := by
  rcases hr with ⟨c, c', t, hc, rfl, rfl⟩ | ⟨j, i, hj, rfl, rfl⟩
  · obtain ⟨rfl, d, hd⟩ := mem_exclusion_crossings.1 hc
    exact ⟨R.row_castAdd _, .inl ⟨c', c', t, mem_source_crossings hd, rfl, rfl⟩⟩
  · obtain ⟨rfl, j', hj'⟩ := mem_exclusion_arcs.1 hj
    refine ⟨R.row_natAdd i, .inr ⟨_, _, ?_, rfl, rfl⟩⟩
    exact (PEquiv.mem_trans _ _ _ _).2 ⟨j', hj', (PEquiv.mem_iff_mem _).2 hj'⟩

variable (n : ℕ)

/-- The projection is a chain map of the replacement by the coarser marking. -/
theorem isChainMap_project (h : L.AddsInside R) :
    (L.exclusion h).IsChainMap n 0 0 R.project := by
  have h₀ : (-1 : ℚ) ^ (0 : ZMod 2).val = 1 := by rw [ZMod.val_zero, pow_zero]
  refine ⟨isOutsideLinear_of_skew h₀ h₀ (fun m x hm v => ?_) (fun r r' hr => ?_)
      (fun c c' hc => ?_), fun p₀ i j v hv => ?_, ?_,
    0, isOutsideLinear_zero _ _ _, fun p₀ i j v _ s S a b hne => absurd (by simp) hne, ?_⟩
  · obtain ⟨rfl, -⟩ := mem_exclusion_marks.1 hm
    exact (R.project_X_smul _ v).trans
      (congrArg (fun z => (X z : μ.Ring) • R.project v) (R.retract_mark x))
  · obtain ⟨rfl, -⟩ := rowsMatch_exclusion hr
    exact ⟨.of_apply fun v => (R.project_rowUp r' v).trans (one_smul _ _).symm,
      .of_apply fun v => (R.project_rowDown r' v).trans (one_smul _ _).symm⟩
  · obtain ⟨rfl, -⟩ := mem_exclusion_crossings.1 hc
    exact ⟨.of_apply fun v => (R.project_wideUp c' v).trans (one_smul _ _).symm,
      .of_apply fun v => (R.project_wideDown c' v).trans (one_smul _ _).symm⟩
  · rw [add_zero, add_zero, add_zero]
    exact R.project_mem_part n hv
  · refine LinearMap.ext fun v => ?_
    show μ.totalDifferential n (R.project v) =
      (-1 : ℚ) ^ (0 : ℕ) • R.project (L.marking.totalDifferential n v)
    rw [pow_zero, one_smul]
    exact (R.project_totalDifferential n v).symm
  · rw [LinearMap.comp_zero, LinearMap.zero_comp, smul_zero, add_zero]
    exact LinearMap.ext fun v => sub_eq_zero.2 (R.project_edgeDifferential n v).symm

/-- A map back that the projection undoes, a chain map that is inverse to it up to homotopy
relative to the outside. -/
structure IsInclusion (h : L.AddsInside R) (I : μ.Chain →ₗ[ℚ] L.marking.Chain) : Prop where
  project_apply : ∀ u, R.project (I u) = u
  isChainMap : (L.exclusion h).symm.IsChainMap n 0 0 I
  isNullHomotopic : L.source.IsNullHomotopic n 0 0 (I ∘ₗ R.project - LinearMap.id)

section Merge

variable {l : Fin L.marking.arcs.length} (e : R.ArcSection l)

/-- The homotopy that excludes one mark is linear over the outside. -/
lemma isOutsideLinear_excludeHomotopy (h : L.AddsInside R)
    (he : ∀ u, e.lift u = rename R.mark u) (hl : ∀ i, i ∈ Set.range R.arc ↔ i ≠ l) :
    L.source.IsOutsideLinear 1 0 (excludeHomotopy e) := by
  refine isOutsideLinear_of_skew (ε := -1) (δ := 1) (by simp [ZMod.val_one]) (by simp)
    (fun m m' hm v => ?_) (fun r r' hr => ?_) fun c c' hc => ?_
  · obtain ⟨d, hd, hd'⟩ := (PEquiv.mem_trans _ _ _ _).1 hm
    obtain rfl := L.marks.inj hd ((PEquiv.mem_iff_mem _).1 hd')
    obtain ⟨x, rfl⟩ := h.marks _ _ hd
    exact excludeHomotopy_X_smul e he x v
  · obtain ⟨rfl, k, hk⟩ := L.rowsMatch_of_source hr
    have hne : r ≠ Fin.natAdd _ l := by
      rintro rfl
      rcases hk with ⟨c, c', t, -, ec, -⟩ | ⟨i, i', hi, ei, -⟩
      · exact absurd (congrArg Fin.val ec)
          (Nat.ne_of_gt ((finProdFinEquiv (c, t)).isLt.trans_le (Nat.le_add_right _ _)))
      · obtain rfl := Fin.natAdd_injective _ _ ei
        exact (hl _).1 (h.arcs _ _ hi) rfl
    exact ⟨.of_apply (excludeHomotopy_rowUp e hne), .of_apply (excludeHomotopy_rowDown e hne)⟩
  · obtain ⟨d, hd, hd'⟩ := (PEquiv.mem_trans _ _ _ _).1 hc
    obtain rfl := L.crossings.inj hd ((PEquiv.mem_iff_mem _).1 hd')
    exact ⟨.of_apply fun v => (excludeHomotopy_wideUp e c v).trans (one_smul _ _).symm,
      .of_apply fun v => (excludeHomotopy_wideDown e c v).trans (one_smul _ _).symm⟩

/-- The defect of the inclusion after the projection is linear over the outside. -/
lemma isOutsideLinear_defect (h : L.AddsInside R) (he : ∀ u, e.lift u = rename R.mark u)
    (hl : ∀ i, i ∈ Set.range R.arc ↔ i ≠ l) :
    L.source.IsOutsideLinear 0 0 (L.marking.totalDifferential n ∘ₗ excludeHomotopy e +
      excludeHomotopy e ∘ₗ L.marking.totalDifferential n) := by
  have hh := isOutsideLinear_excludeHomotopy e h he hl
  have e₁ := hh.totalDifferential_comm (n := n)
  have e₂ := (hh.inner_comm n).1
  have hs : (-1 : ℚ) ^ (1 : ZMod 2).val = -1 := by rw [ZMod.val_one, pow_one]
  rw [← e₁, hs, show (1 : ZMod 2) + 1 = 0 from by decide] at e₂
  refine (congrArg (L.source.IsOutsideLinear (0 : ZMod 2) (0 : ZMod 2))
    (?_ : (L.marking.totalDifferential n ∘ₗ excludeHomotopy e -
      (-1 : ℚ) • excludeHomotopy e ∘ₗ L.marking.totalDifferential n :
        L.marking.Chain →ₗ[ℚ] L.marking.Chain) = _)).mp e₂
  module

/-- Where one arc is added inside the corrected lift is linear over the outside. -/
lemma isOutsideLinear_inclusion (h : L.AddsInside R) (he : ∀ u, e.lift u = rename R.mark u)
    (hl : ∀ i, i ∈ Set.range R.arc ↔ i ≠ l) :
    (L.exclusion h).symm.IsOutsideLinear 0 0 (inclusion e n) := by
  have h₀ : (-1 : ℚ) ^ (0 : ZMod 2).val = 1 := by rw [ZMod.val_zero, pow_zero]
  obtain ⟨E₁, E₂, E₃⟩ := isOutsideLinear_defect n e h he hl
  have key : ∀ (A : μ.Chain → μ.Chain) (B : L.marking.Chain →ₗ[ℚ] L.marking.Chain),
      (∀ v, R.project (B v) = A (R.project v)) →
      (∀ v, L.marking.totalDifferential n (excludeHomotopy e (B v)) +
        excludeHomotopy e (L.marking.totalDifferential n (B v)) =
          B (L.marking.totalDifferential n (excludeHomotopy e v) +
            excludeHomotopy e (L.marking.totalDifferential n v))) →
      ∀ u, inclusion e n (A u) = B (inclusion e n u) := by
    intro A B hP hE u
    conv_lhs => rw [← project_inclusion e hl (n := n) u, ← hP, inclusion_project e hl he, hE,
      excludeHomotopy_inclusion e he, excludeHomotopy_totalDifferential_inclusion e hl he,
      map_zero, add_zero, map_zero, sub_zero]
  have hone : ∀ {B : L.marking.Chain →ₗ[ℚ] L.marking.Chain},
      (L.marking.totalDifferential n ∘ₗ excludeHomotopy e +
        excludeHomotopy e ∘ₗ L.marking.totalDifferential n) ∘ₗ B =
        (-1 : ℚ) ^ (0 : ZMod 2).val • B ∘ₗ (L.marking.totalDifferential n ∘ₗ excludeHomotopy e +
          excludeHomotopy e ∘ₗ L.marking.totalDifferential n) →
      ∀ v, L.marking.totalDifferential n (excludeHomotopy e (B v)) +
        excludeHomotopy e (L.marking.totalDifferential n (B v)) =
          B (L.marking.totalDifferential n (excludeHomotopy e v) +
            excludeHomotopy e (L.marking.totalDifferential n v)) := fun hB v => by
    have := LinearMap.congr_fun hB v
    rw [h₀, one_smul] at this
    exact this
  refine isOutsideLinear_of_skew h₀ h₀ (fun x m hm u => ?_) (fun r r' hr => ?_) fun c c' hc => ?_
  · obtain ⟨rfl, m', hm'⟩ := mem_exclusion_marks.1 ((PEquiv.mem_iff_mem _).1 hm)
    exact key (fun w => (X x : μ.Ring) • w) (LinkMarking.scale _ (X (R.mark x)))
      (fun v => (R.project_X_smul _ v).trans
        (congrArg (fun z => (X z : μ.Ring) • R.project v) (R.retract_mark x)))
      (fun v => E₁ _ _ (mem_source_marks hm') v) u
  · obtain ⟨rfl, hs⟩ := rowsMatch_exclusion (rowsMatch_symm hr)
    exact ⟨.of_apply fun u => (key _ _ (fun v => R.project_rowUp r v) (hone (E₂ _ _ hs).1) u).trans
        (one_smul _ _).symm,
      .of_apply fun u => (key _ _ (fun v => R.project_rowDown r v) (hone (E₂ _ _ hs).2) u).trans
        (one_smul _ _).symm⟩
  · obtain ⟨rfl, d, hd⟩ := mem_exclusion_crossings.1 ((PEquiv.mem_iff_mem _).1 hc)
    have hs := mem_source_crossings hd
    exact ⟨.of_apply fun u => (key _ _ (fun v => R.project_wideUp c v) (hone (E₃ _ _ hs).1) u).trans
        (one_smul _ _).symm,
      .of_apply fun u =>
        (key _ _ (fun v => R.project_wideDown c v) (hone (E₃ _ _ hs).2) u).trans
          (one_smul _ _).symm⟩

/-- Where one arc is added inside, the corrected lift is inverse to the projection. -/
theorem isInclusion_inclusion (h : L.AddsInside R) (he : ∀ u, e.lift u = rename R.mark u)
    (hq : ∀ (u : L.marking.Ring) (d : ℤ), HasTotalDegree u d → HasTotalDegree (e.quot u) (d - 2))
    (hl : ∀ i, i ∈ Set.range R.arc ↔ i ≠ l) :
    L.IsInclusion n h (inclusion e n) := by
  set I := inclusion e n
  set H := excludeHomotopy e
  set T := L.marking.totalDifferential n
  set G := L.marking.edgeDifferential n
  have h₀ : (-1 : ℚ) ^ (0 : ZMod 2).val = 1 := by rw [ZMod.val_zero, pow_zero]
  have hI := isOutsideLinear_inclusion n e h he hl
  have hH := isOutsideLinear_excludeHomotopy e h he hl
  have hcomm := (hI.inner_comm n).2
  rw [← hI.edgeDifferential_comm (n := n), h₀, one_smul, zero_add] at hcomm
  change (L.exclusion h).symm.IsOutsideLinear 0 1 (G ∘ₗ I - I ∘ₗ μ.edgeDifferential n) at hcomm
  have hK : ∀ w, H (G (I w) - I (μ.edgeDifferential n w)) = H (G (I w)) := fun w => by
    rw [map_sub, excludeHomotopy_inclusion e he, sub_zero]
  have hdeg : ∀ (q : ZMod 2) (i j : ℤ) (u : μ.Chain), u ∈ μ.part n q i j →
      H (G (I u) - I (μ.edgeDifferential n u)) ∈
        L.marking.part n (q + (0 + 1)) (i + 1) (j + (0 - ((n : ℤ) + 1))) := fun q i j u hu => by
    rw [hK, zero_add, zero_sub, ← sub_eq_add_neg]
    exact excludeHomotopy_mem_part e hq
      (L.marking.edgeDifferential_mem_part n (inclusion_mem_part e hq hu))
  have hedge : ∀ u : μ.Chain, G (I u) - I (μ.edgeDifferential n u) =
      T (H (G (I u) - I (μ.edgeDifferential n u))) + (-1 : ℚ) ^ (0 : ℕ) •
        H (G (I (μ.totalDifferential n u)) -
          I (μ.edgeDifferential n (μ.totalDifferential n u))) := fun u => by
    have hX := inclusion_project e hl he (n := n) (G (I u))
    have hP : R.project (G (I u)) = μ.edgeDifferential n u := by
      rw [R.project_edgeDifferential, project_inclusion e hl]
    have hD : T (G (I u)) = G (I (μ.totalDifferential n u)) := by
      rw [L.marking.totalDifferential_edgeDifferential_comm, totalDifferential_inclusion e hl he]
    rw [hP] at hX
    rw [pow_zero, one_smul, hK, hK, ← hD, hX]
    abel
  have hnull : ∀ v : L.marking.Chain, I (R.project v) - v = G 0 + 0 +
      (T ((-1 : ℚ) • H v) + (-1 : ℚ) ^ (0 : ℕ) • (-1 : ℚ) • H (T v)) := fun v => by
    rw [map_zero, add_zero, zero_add, pow_zero, one_smul, map_smul, inclusion_project e hl he]
    module
  refine ⟨project_inclusion e hl, ⟨hI, fun p₀ i j u hu => ?_, ?_,
    H ∘ₗ (G ∘ₗ I - I ∘ₗ μ.edgeDifferential n), ?_, fun p₀ i j u hu => hdeg _ _ _ u hu,
    LinearMap.ext hedge⟩, ?_⟩
  · show I u ∈ L.marking.part n (p₀ + 0) (i + 0) (j + 0)
    rw [add_zero, add_zero, add_zero]
    exact inclusion_mem_part e hq hu
  · refine LinearMap.ext fun u => ?_
    show T (I u) = (-1 : ℚ) ^ (0 : ℕ) • I (μ.totalDifferential n u)
    rw [pow_zero, one_smul]
    exact totalDifferential_inclusion e hl he u
  · refine isOutsideLinear_of_skew (ε := (-1 : ℚ) * 1) (δ := 1 * (-1 : ℚ))
      (by simp [ZMod.val_one]) (by simp [ZMod.val_one]) (fun x m hm u => ?_) (fun r r' hr => ?_)
      fun c c' hc => ?_
    · obtain ⟨rfl, m', hm'⟩ := mem_exclusion_marks.1 ((PEquiv.mem_iff_mem _).1 hm)
      exact (congrArg H (hcomm.1 x _ hm u)).trans (hH.1 _ _ (mem_source_marks hm') _)
    · obtain ⟨rfl, hs⟩ := rowsMatch_exclusion (rowsMatch_symm hr)
      have a : Skew H (L.marking.rowUp (R.row r)) (L.marking.rowUp (R.row r))
            ((-1) ^ (1 : ℕ)) ∧
          Skew H (L.marking.rowDown (R.row r)) (L.marking.rowDown (R.row r))
            ((-1) ^ (1 : ℕ)) := hH.2.1 _ _ hs
      rw [pow_one] at a
      have b : Skew (G ∘ₗ I - I ∘ₗ μ.edgeDifferential n) (μ.rowUp r) (L.marking.rowUp (R.row r))
            ((-1) ^ (0 : ℕ)) ∧
          Skew (G ∘ₗ I - I ∘ₗ μ.edgeDifferential n) (μ.rowDown r) (L.marking.rowDown (R.row r))
            ((-1) ^ (0 : ℕ)) := hcomm.2.1 _ _ hr
      rw [pow_zero] at b
      exact ⟨a.1.map_comp b.1, a.2.map_comp b.2⟩
    · obtain ⟨rfl, d, hd⟩ := mem_exclusion_crossings.1 ((PEquiv.mem_iff_mem _).1 hc)
      have a : Skew H (L.marking.wideUp c) (L.marking.wideUp c) ((-1) ^ (0 : ℕ)) ∧
          Skew H (L.marking.wideDown c) (L.marking.wideDown c) ((-1) ^ (0 : ℕ)) :=
        hH.2.2 _ _ (mem_source_crossings hd)
      have b : Skew (G ∘ₗ I - I ∘ₗ μ.edgeDifferential n) (μ.wideUp c) (L.marking.wideUp c)
            ((-1) ^ (1 : ℕ)) ∧
          Skew (G ∘ₗ I - I ∘ₗ μ.edgeDifferential n) (μ.wideDown c) (L.marking.wideDown c)
            ((-1) ^ (1 : ℕ)) := hcomm.2.2 _ _ hc
      rw [pow_zero] at a
      rw [pow_one] at b
      exact ⟨a.1.map_comp b.1, a.2.map_comp b.2⟩
  · refine ⟨0, (-1 : ℚ) • H, isOutsideLinear_zero _ _ _,
      fun p₀ i j v _ s S a b hne => absurd (by simp) hne, ?_, hH.smul _, fun p₀ i j v hv => ?_,
      LinearMap.ext fun v => ?_⟩
    · rw [LinearMap.comp_zero, LinearMap.zero_comp, smul_zero]
    · show (-1 : ℚ) • H v ∈ L.marking.part n (p₀ + (0 + 1)) (i + 0) (j + (0 - ((n : ℤ) + 1)))
      rw [zero_add, zero_sub, ← sub_eq_add_neg, add_zero]
      exact L.marking.smul_mem_part n _ (excludeHomotopy_mem_part e hq hv)
    · exact hnull v

end Merge

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
