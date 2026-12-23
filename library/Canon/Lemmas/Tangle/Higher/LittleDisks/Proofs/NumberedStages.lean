import Canon.Lemmas.Tangle.Higher.LittleDisks.Proofs.Numbered
import Canon.TangleGeneral.Slices.Proofs.LabelledZero.Stages

/-!
# Numbered configurations with at most one point suffice

In one simplicial degree the small numbered configurations with at most `r + 1` points arise from
those with at most `r` by attaching, for each set of `r + 1` numbered curves, the representable of
its cuts along the maps that miss an end.  For `r ≥ 1` some direction has two cuts, so this is
local; hence the configurations with at most one point include locally in all numbered
configurations.

## Main definitions

* `TangleGeneral.DimensionZero.numberedFewSub p d r`: at most `r` points.
* `TangleGeneral.DimensionZero.Numbered.toFinest`: the finest configuration with the same numbered
  curves.

## Main results

* `TangleGeneral.DimensionZero.isLocal_numberedFewSub_ι`: one point suffices.
-/

open CategoryTheory Simplicial Opposite InfinityCat
open Canon (TopologicalSimplex)

noncomputable section

namespace TangleGeneral.DimensionZero

variable {p d q : ℕ}

namespace Numbered

variable {K K' : Fin d → SimplexCategory}

/-- Configurations with the same curves in the same cells are equal when the curves have the same
numbers. -/
theorem ext_forget {σ τ : Numbered p K q} (h : σ.forget = τ.forget)
    (hn : ∀ i j b, σ.part i = some b → τ.part j = some b → i = j) : σ = τ := by
  have key : ∀ {σ τ : Numbered p K q}, σ.forget = τ.forget →
      (∀ i j b, σ.part i = some b → τ.part j = some b → i = j) →
        ∀ i b, σ.part i = some b → τ.part i = some b := fun {σ τ} h hn i b hb => by
    obtain ⟨j, hj⟩ := mem_forget.1 (h ▸ mem_forget.2 ⟨i, hb⟩)
    exact hn i j b hb hj ▸ hj
  refine Numbered.ext (funext fun i => Option.ext fun b => ⟨key h hn i b, ?_⟩)
  exact key h.symm (fun i j b hi hj => (hn j i b hj hi).symm) i b

/-- The curves of different numbers are different. -/
theorem eq_of_part_eq {σ : Numbered p K q} {i j : Fin p} {c : Curve d q} {e e' : DeltaN.Cell K}
    (hi : σ.part i = some (c, e)) (hj : σ.part j = some (c, e')) : i = j :=
  σ.eq_of_toFun_eq i j _ _ hi hj (stdSimplex.vertex 0) rfl

/-- A numbered curve of a relabelling comes from the same numbered curve. -/
theorem exists_part_of_reindex {g : K' ⟶ K} {σ : Numbered p K q} {i : Fin p}
    {b : Curve d q × DeltaN.Cell K'} (h : (σ.reindex g).part i = some b) :
    ∃ e, σ.part i = some (b.1, e) := by
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨a.2, ha⟩

/-- The curves of a configuration never meet. -/
theorem curves_eq_of_toFun_eq (σ : Numbered p K q) :
    ∀ a ∈ σ.forget.curves, ∀ b ∈ σ.forget.curves, ∀ t, a.toFun t = b.toFun t → a = b :=
  fun _ ha _ hb _ => Labelled.curves_eq_of_toFun_eq ha hb

/-- A numbered curve is a curve. -/
theorem mem_curves_of_part {σ : Numbered p K q} {i : Fin p} {a : Curve d q × DeltaN.Cell K}
    (h : a ∈ σ.part i) : a.1 ∈ σ.forget.curves :=
  Labelled.mem_curves.2 ⟨a.2, mem_forget.2 ⟨i, h⟩⟩

/-- The finest configuration with the same numbered curves. -/
def toFinest (σ : Numbered p K q) : Numbered p (cutShape σ.forget.curves) q where
  part i := (σ.part i).pmap (fun a h => (a.1, finestCell ⟨a.1, h⟩)) fun _ => mem_curves_of_part
  eq_of_toFun_eq i j a b ha hb t h := by
    obtain ⟨a', _, ha', rfl⟩ := Option.pmap_eq_some_iff.1 ha
    obtain ⟨b', _, hb', rfl⟩ := Option.pmap_eq_some_iff.1 hb
    exact σ.eq_of_toFun_eq i j a' b' ha' hb' t h
  lt_of_cell_lt i j a b ha hb k h t := by
    obtain ⟨a', ha', _, rfl⟩ := Option.pmap_eq_some_iff.1 ha
    obtain ⟨b', hb', _, rfl⟩ := Option.pmap_eq_some_iff.1 hb
    exact (finest _ σ.curves_eq_of_toFun_eq).lt_of_cell_lt _ (mem_finest.2 ⟨ha', rfl⟩) _
      (mem_finest.2 ⟨hb', rfl⟩) k h t

/-- The numbered curves of the finest configuration. -/
theorem part_toFinest_eq_some_iff {σ : Numbered p K q} {i : Fin p}
    {b : Curve d q × DeltaN.Cell (cutShape σ.forget.curves)} : σ.toFinest.part i = some b ↔
      ∃ e, σ.part i = some (b.1, e) ∧ ∃ h : b.1 ∈ σ.forget.curves, finestCell ⟨b.1, h⟩ = b.2 := by
  change (σ.part i).pmap (fun a h => (a.1, finestCell ⟨a.1, h⟩)) _ = some b ↔ _
  rw [Option.pmap_eq_some_iff]
  constructor
  · rintro ⟨a, h, ha, rfl⟩
    exact ⟨a.2, ha, h, rfl⟩
  · rintro ⟨e, ha, h, he⟩
    exact ⟨_, h, ha, Prod.ext rfl he.symm⟩

/-- Without its numbers it is the finest configuration of the curves. -/
theorem forget_toFinest (σ : Numbered p K q) :
    σ.toFinest.forget = finest σ.forget.curves σ.curves_eq_of_toFun_eq := by
  refine Labelled.ext (Finset.ext fun b => ?_)
  rw [mem_forget, mem_finest]
  constructor
  · rintro ⟨i, h⟩
    obtain ⟨-, -, h⟩ := part_toFinest_eq_some_iff.1 h
    exact h
  · rintro ⟨h, e⟩
    obtain ⟨e', h'⟩ := Labelled.mem_curves.1 h
    obtain ⟨i, hi⟩ := mem_forget.1 h'
    exact ⟨i, part_toFinest_eq_some_iff.2 ⟨e', hi, h, e⟩⟩

/-- A configuration is a relabelling of the finest one. -/
theorem reindex_toFinest (σ : Numbered p K q) : σ.toFinest.reindex σ.forget.cutMap = σ := by
  refine ext_forget ?_ fun i j b hi hj => ?_
  · rw [forget_reindex, forget_toFinest]
    exact σ.forget.reindex_cutMap
  · obtain ⟨e, he⟩ := exists_part_of_reindex hi
    obtain ⟨e', he', -⟩ := part_toFinest_eq_some_iff.1 he
    exact eq_of_part_eq he' hj

end Numbered

variable (p d) in
/-- The small numbered configurations. -/
def numberedSmallSub : Local.Sub (numbered p d) :=
  Local.Sub.preimage (numberedForget p d) (smallSub d)

variable (p d) in
/-- The small numbered configurations with at most `r` points. -/
def numberedFewSub (r : ℕ) : Local.Sub (numbered p d) :=
  Local.Sub.preimage (numberedForget p d) (fewSub d r)

/-- **Small numbered configurations suffice**: at each level their inclusion is a weak
equivalence. -/
theorem isWeakEquivalence_numberedSmallSub_ι_app (K : (Fin d → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence ((numberedSmallSub p d).ι.app K) :=
  (numberedPullback K).isWeakEquivalence_of_local (A := (numberedSmallSub p d).set K)
    (fun x σ h => Eq.mpr (congrArg Labelled.IsSmall (Numbered.forget_pull x σ))
      (Labelled.isSmall_pull x h)) fun n σ => by
      obtain ⟨δ, hδ, h⟩ := (Numbered.forget (show Numbered p K.unop n from σ)).exists_isSmall_pull
      exact ⟨δ, hδ, fun m x hx =>
        Eq.mpr (congrArg Labelled.IsSmall (Numbered.forget_pull x σ)) (h m x hx)⟩

/-- More points are allowed by a larger bound. -/
theorem numberedFewSub_le_succ (r : ℕ) : numberedFewSub p d r ≤ numberedFewSub p d (r + 1) :=
  fun _ _ _ h => ⟨h.1, h.2.trans r.le_succ⟩

variable (p d) in
/-- A cell of the step from `r` to `r + 1` points in one degree: a set of `r + 1` curves with a
small finest configuration, and its numbers. -/
structure NumberedCell (r q : ℕ) where
  /-- The curves. -/
  curves : Finset (Curve d q)
  /-- Curves which meet are one. -/
  eq_of_toFun_eq : ∀ a ∈ curves, ∀ b ∈ curves, ∀ t, a.toFun t = b.toFun t → a = b
  /-- Their finest configuration is small. -/
  isSmall : (finest curves eq_of_toFun_eq).IsSmall
  /-- There are `r + 1` curves. -/
  card_curves : curves.card = r + 1
  /-- The finest configuration with numbers. -/
  config : Numbered p (cutShape curves) q
  /-- Without its numbers it is the finest configuration. -/
  forget_config : config.forget = finest curves eq_of_toFun_eq

namespace NumberedCell

variable {r : ℕ} {a : SimplexCategoryᵒᵖ}

/-- The configurations that a cell of the step gives are small with at most `r + 1` points. -/
theorem mem_numberedFewSub (c : NumberedCell p d r a.unop.len)
    {K : (Fin d → SimplexCategory)ᵒᵖ} (g : K.unop ⟶ cutShape c.curves) :
    (numberedFewSub p d (r + 1)).Mem (K := K) (l := a) (c.config.reindex g) := by
  change (c.config.reindex g).forget.IsSmall ∧ (c.config.reindex g).forget.points.card ≤ r + 1
  rw [Numbered.forget_reindex, c.forget_config]
  refine ⟨Labelled.isSmall_reindex g c.isSmall, (Labelled.card_reindex_le g _).trans ?_⟩
  rw [← Labelled.card_curves, curves_finest, c.card_curves]

/-- The map of a cell of the step into its degree. -/
def map (c : NumberedCell p d r a.unop.len) :
    HigherCat.representable.{0} (cutShape c.curves) ⟶
      Local.degree (numberedFewSub p d (r + 1)).toDiagram a where
  app K := (Functor.const SimplexCategoryᵒᵖ).map (TypeCat.ofHom fun g =>
    ⟨c.config.reindex (ULift.down g), c.mem_numberedFewSub _⟩)
  naturality K K' h := by
    ext l g
    exact Subtype.ext (Numbered.reindex_comp _ h.unop _)

/-- Relabellings of two cells with all their points are equal only for equal cells and maps. -/
theorem ext_of_reindex {c c' : NumberedCell p d r q} {K : Fin d → SimplexCategory}
    {g : K ⟶ cutShape c.curves} {g' : K ⟶ cutShape c'.curves}
    (e : c.config.reindex g = c'.config.reindex g')
    (h : r + 1 ≤ ((finest c.curves c.eq_of_toFun_eq).reindex g).curves.card) :
    c = c' ∧ HEq g g' := by
  obtain ⟨T, hT, hs, hc, σ, hσ⟩ := c
  obtain ⟨T', hT', hs', hc', σ', hσ'⟩ := c'
  have e₂ : (finest T hT).reindex g = (finest T' hT').reindex g' := by
    rw [← hσ, ← hσ', ← Numbered.forget_reindex, ← Numbered.forget_reindex, e]
  have h₁ : ((finest T hT).reindex g).curves = T :=
    Finset.eq_of_subset_of_card_le (curves_reindex_finest_subset hT g) (hc.trans_le h)
  have h₂ : ((finest T hT).reindex g).curves = T' := by
    rw [e₂] at h ⊢
    exact Finset.eq_of_subset_of_card_le (curves_reindex_finest_subset hT' g') (hc'.trans_le h)
  obtain rfl : T = T' := h₁.symm.trans h₂
  obtain ⟨g₀, -, huniq⟩ := existsUnique_reindex_finest hT _ h₁
  obtain rfl : g = g' := (huniq g rfl).trans (huniq g' e₂.symm).symm
  obtain rfl : σ = σ' := by
    refine Numbered.ext_forget (hσ.trans hσ'.symm) fun i j b hi hj => ?_
    obtain ⟨hb, -⟩ := mem_finest.1 (hσ ▸ Numbered.mem_forget.2 ⟨i, hi⟩)
    obtain ⟨f, hf⟩ := Labelled.mem_curves.1 (show b.1 ∈ ((finest T hT).reindex g).curves by
      rwa [h₁])
    rw [← hσ, ← Numbered.forget_reindex] at hf
    obtain ⟨l, hl⟩ := Numbered.mem_forget.1 hf
    obtain ⟨_, h₃⟩ := Numbered.exists_part_of_reindex hl
    obtain ⟨_, h₄⟩ := Numbered.exists_part_of_reindex (e ▸ hl)
    exact (Numbered.eq_of_part_eq hi h₃).trans (Numbered.eq_of_part_eq h₄ hj)
  exact ⟨rfl, HEq.rfl⟩

end NumberedCell

/-- In one degree the configurations with at most `r ≥ 1` points include locally in those with
one more. -/
theorem isLocal_degreeMap_numberedFewSub {r : ℕ} (hr : 1 ≤ r) (a : SimplexCategoryᵒᵖ) :
    Local.IsLocal (Local.degreeMap
      (Local.Sub.homOfLE (numberedFewSub_le_succ (p := p) (d := d) r)) a) := by
  let α := Local.degreeMap (Local.Sub.homOfLE (numberedFewSub_le_succ (p := p) (d := d) r)) a
  have hrange : ∀ {K : (Fin d → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : ((Local.degree (numberedFewSub p d (r + 1)).toDiagram a).obj K).obj l),
      (Local.Sub.range α).Mem z ↔ (Numbered.forget z.1).points.card ≤ r := fun {K l} z =>
    ⟨fun ⟨x, hx⟩ => hx ▸ x.2.2, fun h => ⟨⟨z.1, z.2.1, h⟩, rfl⟩⟩
  refine Local.isLocal_degreeMap_of_cells (ι := NumberedCell p d r a.unop.len)
    _ a (fun c => c.map) (fun {K l} z => ?_) (fun {K l} c c' y y' hy e => ?_) fun c => ?_
  · by_cases hz : (Numbered.forget z.1).points.card ≤ r
    · exact Or.inl ((hrange z).2 hz)
    let σ : Numbered p K.unop a.unop.len := z.1
    refine Or.inr ⟨⟨σ.forget.curves, σ.curves_eq_of_toFun_eq, ?_, ?_, σ.toFinest,
      σ.forget_toFinest⟩, ⟨σ.forget.cutMap⟩, Subtype.ext σ.reindex_toFinest⟩
    · intro x hx y hy hne
      rw [curves_finest] at hx hy ⊢
      exact z.2.1 x hx y hy hne
    · exact σ.forget.card_curves.trans (le_antisymm z.2.2 (not_le.1 hz))
  · obtain ⟨g⟩ := y
    obtain ⟨g'⟩ := y'
    have hlt : r < ((finest c.curves c.eq_of_toFun_eq).reindex g).points.card := by
      refine not_le.1 fun h => hy ((hrange _).2 ?_)
      change (c.config.reindex g).forget.points.card ≤ r
      rwa [Numbered.forget_reindex, c.forget_config]
    rw [← Labelled.card_curves] at hlt
    obtain ⟨rfl, hg⟩ := NumberedCell.ext_of_reindex (congrArg Subtype.val e) hlt
    obtain rfl := eq_of_heq hg
    rfl
  · have hpre : Local.Sub.preimage c.map (Local.Sub.range α) =
        Local.nonSpanning (cutShape c.curves) := by
      refine Local.Sub.ext fun {K l} g => ?_
      refine (hrange _).trans ?_
      change (c.config.reindex (ULift.down g)).forget.points.card ≤ r ↔ _
      rw [Numbered.forget_reindex, c.forget_config]
      have h := isSpanning_iff_card_le c.eq_of_toFun_eq (ULift.down g)
      rw [c.card_curves, Nat.succ_le_iff] at h
      rw [← not_lt, ← h]
      exact not_forall.trans (exists_congr fun _ => not_and_or)
    obtain ⟨i, hi⟩ := c.isSmall.exists_two_le_cutShape (by
      rw [← Labelled.card_curves, curves_finest, c.card_curves]; omega)
    rw [curves_finest] at hi
    exact hpre ▸ Local.isLocal_nonSpanning hi

variable (p d) in
/-- **One point suffices**: the configurations with at most one point include locally in all
numbered configurations. -/
theorem isLocal_numberedFewSub_ι : Local.IsLocal (numberedFewSub p d 1).ι := by
  have hstep : ∀ n, Local.IsLocal (Local.Sub.homOfLE
      (numberedFewSub_le_succ (p := p) (d := d) (n + 1))) := fun n =>
    Local.isLocal_of_degrees _ fun a =>
      isLocal_degreeMap_numberedFewSub (Nat.le_add_left 1 n) a
  have h₁ : Local.Sub.iUnion (fun n => numberedFewSub p d (n + 1)) ≤ numberedSmallSub p d :=
    fun _ _ _ ⟨_, hn⟩ => hn.1
  have h₂ : numberedSmallSub p d ≤ Local.Sub.iUnion fun n => numberedFewSub p d (n + 1) :=
    fun _ _ z hz => ⟨(Numbered.forget z).points.card, hz, Nat.le_succ _⟩
  have : IsIso (Local.Sub.homOfLE h₁) := ⟨Local.Sub.homOfLE h₂, rfl, rfl⟩
  have h₃ := (Local.Sub.isLocal_of_chain (fun n => numberedFewSub p d (n + 1))
    (fun n => numberedFewSub_le_succ (n + 1)) hstep).comp
      (Local.isLocal_of_isIso (Local.Sub.homOfLE h₁))
  rw [Local.Sub.homOfLE_comp] at h₃
  exact Local.Sub.isLocal_ι_of_le _ h₃
    (Local.isLocal_of_levelwise isWeakEquivalence_numberedSmallSub_ι_app)

end TangleGeneral.DimensionZero
