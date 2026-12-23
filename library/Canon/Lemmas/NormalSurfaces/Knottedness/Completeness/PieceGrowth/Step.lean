/-
The pieces through one step of a hierarchy.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.Counts
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CoreChildren

/-!
# The pieces through a step

The cells after a purge come from kept cells before it or are plates.  The kept cells from prism
cells of the old stage obey the rules on children, those from its core are no heavier than 120
and are counted by their darts.  A plate with more than one glued side receives darts from the
core only, and one with a single glued side is small and receives from a cell from the core or
from a piece of a cell that is not small.  So the excess grows with the darts from the core, the
larger pieces with the excess and these, the small ones with all three.

## Main definitions

* `PatternedComplex.coreOriginDarts`: the darts from the core outside the product part.

## Main results

* `PatternedComplex.pieces_le_of_origins`: the three inequalities of a step.
* `PatternedComplex.HasBoundedPieces.succ_of_origins`: the bound through a purge of a cut.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Finset

open scoped Classical

variable {C X C' : PatternedComplex}

/-- The darts from core cells outside the product part. -/
noncomputable def coreOriginDarts (φ : Fin X.size → Fin C.size) (V : Finset (Fin X.size)) :
    Finset (Fin X.size) :=
  {u | C.IsCore (φ u) ∧ u ∉ X.productDarts V}

/-- The regions of a chain that passes its test are different. -/
theorem IsCollapsible.nodup_out {V : Finset (Fin X.size)} {r : X.CapRecord}
    (h : X.IsCollapsible V r) : r.out.Nodup := by
  obtain ⟨hQ, D, out, -, hout, hdis⟩ := h
  obtain ⟨closed, hchain⟩ : ∃ closed, ((X.unglue hQ).plated D).IsOuterChain out closed :=
    hdis.elim (fun hc => ⟨_, hc.chain⟩) fun ⟨_, _, hc, _⟩ => ⟨_, hc⟩
  have hn : out.Nodup := hchain.nodup_out
  suffices key : ∀ (as : List (Fin X.size)) (bs : List _),
      List.Forall₂ (fun o u => ∃ h, u = D.dartNumber (.old ⟨o, h⟩)) as bs → bs.Nodup → as.Nodup
    from key _ _ hout hn
  clear hchain hdis hout hn
  intro as bs hout hn
  induction hout with
  | nil => exact List.nodup_nil
  | @cons a b as bs hab hrest ih =>
    obtain ⟨hb, hn'⟩ := List.nodup_cons.1 hn
    refine List.nodup_cons.2 ⟨fun hm => hb ?_, ih hn'⟩
    obtain ⟨_, rfl⟩ := hab
    clear ih hn' hn hb
    induction hrest with
    | nil => simp at hm
    | @cons o u os us hou _ ih =>
      rcases List.mem_cons.1 hm with rfl | hm
      · obtain ⟨_, rfl⟩ := hou
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hm)

/-- **The receivers of the plates of a step**: by their number a plate weighs no more than twelve
times one more, a single one keeps it below twenty-four, those of the other plates are darts from
the core, and all are few. -/
theorem exists_receiverCount {φ : Fin X.size → Fin C.size}
    (hφ : ∀ u v, X.cellSetoid u v → C.cellSetoid (φ u) (φ v))
    {V : Finset (Fin X.size)} {rs : List X.CapRecord} (hrs : X.IsCollapseList V rs)
    {s : Finset (Fin X.size)} (hchild : HasPieceChildren φ s)
    (hkept : ∀ u ∈ X.keptDarts rs, u ∉ X.productDarts V → ¬ C.IsCore (φ u) →
      ∃ e ∈ s, X.cellSetoid u e)
    (hrecv : ∀ r ∈ rs, (∀ o ∈ r.out, X.glue o ∈ X.productDarts V) ∨
      ∀ o ∈ r.out, X.glue o ∈ X.keptDarts rs ∧ X.glue o ∉ X.productDarts V ∧
        (C.IsCore (φ (X.glue o)) ∨
          (r.out.length = 1 ∧ 24 ≤ weight (cellDarts (φ (X.glue o))))))
    {ψ : Fin C'.size → Fin X.size ⊕ X.CapRecord} (hψ : HasPieceOrigins V rs ψ)
    {E₂ : Finset (Fin C'.size)} (hE₂ : ∀ e ∈ E₂, e ∈ C'.pieceCells ∧ ∃ r, ψ e = .inr r) :
    ∃ L : Fin C'.size → ℕ,
      (∀ e ∈ E₂, 1 ≤ L e ∧ weight (cellDarts e) ≤ 12 * (L e + 1) ∧
        (L e = 1 → weight (cellDarts e) < 24)) ∧
      ∑ e ∈ E₂ with L e ≠ 1, L e ≤ (coreOriginDarts φ V).card ∧
      ∑ e ∈ E₂, L e ≤
        (coreOriginDarts φ V).card + (1201 * C.pieceExcess + 1152 * C.pieceCount) := by
  set K := coreOriginDarts φ V with hK
  -- the plates and their receivers
  let rec' : Fin C'.size → Finset (Fin X.size) := fun e =>
    (ψ e).elim (fun _ => ∅) fun r => r.out.toFinset.image X.glue
  have hdisj : Set.PairwiseDisjoint (↑E₂ : Set (Fin C'.size)) rec' := fun a ha b hb hab => by
    obtain ⟨haE, r, hr⟩ := hE₂ a ha
    obtain ⟨hbE, r', hr'⟩ := hE₂ b hb
    have hne : r ≠ r' := fun h => hab (hψ.plate_injective a haE b hbE r hr (h ▸ hr'))
    refine disjoint_left.2 fun x hx hx' => ?_
    simp only [rec', hr, hr', Sum.elim_inr, mem_image, List.mem_toFinset] at hx hx'
    obtain ⟨o, ho, rfl⟩ := hx
    obtain ⟨o', ho', hoo⟩ := hx'
    have hmem := (hψ.plate a haE r hr).1
    have hmem' := (hψ.plate b hbE r' hr').1
    have : Std.Symm fun r s : X.CapRecord => Disjoint r.node s.node := ⟨fun _ _ h => h.symm⟩
    have := hrs.disjoint.forall hmem hmem' hne
    exact disjoint_left.1 this (hrs.out_mem r hmem o ho).1
      (X.glue.injective hoo ▸ (hrs.out_mem r' hmem' o' ho').1)
  -- a plate does not lead into the product part
  have hout : ∀ e ∈ C'.pieceCells, ∀ r, ψ e = .inr r → ∀ o ∈ r.out,
      X.glue o ∈ X.keptDarts rs ∧ X.glue o ∉ X.productDarts V ∧
        (C.IsCore (φ (X.glue o)) ∨
          (r.out.length = 1 ∧ 24 ≤ weight (cellDarts (φ (X.glue o))))) := fun e he r hr => by
    obtain ⟨hmem, -, -, x, hx, -, hxp⟩ := hψ.plate e he r hr
    refine (hrecv r hmem).resolve_left fun h => hxp ?_
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact h o (List.mem_of_mem_head? ho)
  have hrec : ∀ e ∈ E₂, ∀ r, ψ e = .inr r → r.out ≠ [] ∧ (rec' e).card = r.out.length ∧
      (r.out.length ≠ 1 → rec' e ⊆ K) := fun e he r hr => by
    obtain ⟨hmem, -, -, -⟩ := hψ.plate e (hE₂ e he).1 r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    refine ⟨fun hnil => ?_, ?_, fun hlen x hx => ?_⟩
    · have := hrs.receiver _ (List.getElem_mem hi)
      simp [CapRecord.isInto, CapRecord.receiver, hnil] at this
    · simp only [rec', hr, Sum.elim_inr]
      rw [card_image_of_injective _ X.glue.injective, List.toFinset_card_of_nodup
        (hrs.collapsible _ (List.getElem_mem hi)).nodup_out]
    · simp only [rec', hr, Sum.elim_inr, mem_image, List.mem_toFinset] at hx
      obtain ⟨o, ho, rfl⟩ := hx
      obtain ⟨-, hp, hc⟩ := hout e (hE₂ e he).1 _ hr o ho
      exact mem_filter.2 ⟨mem_univ _, hc.resolve_right fun h => hlen h.1, hp⟩
  let L : Fin C'.size → ℕ := fun e => (rec' e).card
  have hlarge : ∑ e ∈ E₂ with L e ≠ 1, L e ≤ K.card := by
    simp only [L]
    rw [← card_biUnion (hdisj.subset (coe_subset.2 (filter_subset _ _)))]
    refine card_le_card (biUnion_subset.2 fun e he => ?_)
    obtain ⟨he, hne⟩ := mem_filter.1 he
    obtain ⟨-, r, hr⟩ := hE₂ e he
    obtain ⟨-, hc, hsub⟩ := hrec e he r hr
    exact hsub (hc ▸ hne)
  have hall : ∑ e ∈ E₂, L e ≤ K.card + (1201 * C.pieceExcess + 1152 * C.pieceCount) := by
    simp only [L]
    rw [← card_biUnion hdisj]
    let t : Finset (Fin X.size) := {v ∈ s | 24 ≤ weight (cellDarts (φ v))}
    refine le_trans (card_le_card (t := K ∪ t.biUnion cellDarts) fun x hx => ?_) ?_
    · obtain ⟨e, he, hx⟩ := mem_biUnion.1 hx
      obtain ⟨heE, r, hr⟩ := hE₂ e he
      simp only [rec', hr, Sum.elim_inr, mem_image, List.mem_toFinset] at hx
      obtain ⟨o, ho, rfl⟩ := hx
      obtain ⟨hk, hp, hc⟩ := hout e heE r hr o ho
      by_cases hcore' : C.IsCore (φ (X.glue o))
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hcore', hp⟩)
      · obtain ⟨v, hv, huv⟩ := hkept _ hk hp hcore'
        refine mem_union_right _ (mem_biUnion.2 ⟨v, mem_filter.2 ⟨hv, ?_⟩,
          mem_cellDarts.2 (Setoid.symm' _ huv)⟩)
        rw [← cellDarts_eq_of_cellSetoid (hφ _ _ huv)]
        exact (hc.resolve_left hcore').2
    · refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      exact card_biUnion_le.trans ((sum_le_sum fun v _ => (card_le_weight _).1).trans
        (hchild.sum_weight_le (filter_subset _ _) fun v hv => (mem_filter.1 hv).2))
  have hw₂ : ∀ e ∈ E₂, 1 ≤ L e ∧ weight (cellDarts e) ≤ 12 * (L e + 1) ∧
      (L e = 1 → weight (cellDarts e) < 24) := fun e he => by
    obtain ⟨heE, r, hr⟩ := hE₂ e he
    obtain ⟨hne, hc, -⟩ := hrec e he r hr
    obtain ⟨-, hw, hs, -⟩ := hψ.plate e heE r hr
    simp only [L, hc]
    exact ⟨List.length_pos_of_ne_nil hne, hw, hs⟩
  exact ⟨L, hw₂, hlarge, hall⟩

/-- **The pieces through a step**: with `c` the darts from the core outside the product part, the
excess grows by a multiple of `c`, the larger pieces by one of the excess and `c` and the small
ones by one of all three. -/
theorem pieces_le_of_origins {φ : Fin X.size → Fin C.size}
    (hφ : ∀ u v, X.cellSetoid u v → C.cellSetoid (φ u) (φ v))
    {V : Finset (Fin X.size)} {rs : List X.CapRecord} (hrs : X.IsCollapseList V rs)
    {s : Finset (Fin X.size)} (hchild : HasPieceChildren φ s)
    (hkept : ∀ u ∈ X.keptDarts rs, u ∉ X.productDarts V → ¬ C.IsCore (φ u) →
      ∃ e ∈ s, X.cellSetoid u e)
    (hcore : ∀ u, C.IsCore (φ u) → weight (cellDarts u) ≤ 120)
    (hrecv : ∀ r ∈ rs, (∀ o ∈ r.out, X.glue o ∈ X.productDarts V) ∨
      ∀ o ∈ r.out, X.glue o ∈ X.keptDarts rs ∧ X.glue o ∉ X.productDarts V ∧
        (C.IsCore (φ (X.glue o)) ∨
          (r.out.length = 1 ∧ 24 ≤ weight (cellDarts (φ (X.glue o))))))
    {ψ : Fin C'.size → Fin X.size ⊕ X.CapRecord} (hψ : HasPieceOrigins V rs ψ) :
    C'.pieceExcess ≤ C.pieceExcess + 2000 * (coreOriginDarts φ V).card ∧
      C'.pieceCount ≤ C.pieceCount + 2000 * (C.pieceExcess + (coreOriginDarts φ V).card) ∧
      C'.smallPieceCount ≤ C.smallPieceCount +
        2000 * (C.pieceExcess + C.pieceCount + (coreOriginDarts φ V).card) := by
  set K := coreOriginDarts φ V with hK
  set E := C'.pieceCells
  -- the three kinds of origin
  let E₀ : Finset (Fin C'.size) := {e ∈ E | ∃ u, ψ e = .inl u ∧ ¬ C.IsCore (φ u)}
  let E₁ : Finset (Fin C'.size) := {e ∈ E | ∃ u, ψ e = .inl u ∧ C.IsCore (φ u)}
  let E₂ : Finset (Fin C'.size) := {e ∈ E | ∃ r, ψ e = .inr r}
  have hsplit : ∀ f : Fin C'.size → ℕ,
      ∑ e ∈ E, f e = (∑ e ∈ E₀, f e + ∑ e ∈ E₁, f e) + ∑ e ∈ E₂, f e := fun f => by
    have h₀₁ : Disjoint E₀ E₁ := disjoint_left.2 fun e he he' => by
      obtain ⟨-, u, hu, hn⟩ := mem_filter.1 he
      obtain ⟨-, u', hu', hc⟩ := mem_filter.1 he'
      rw [hu] at hu'
      cases hu'
      exact hn hc
    have h₂ : Disjoint (E₀ ∪ E₁) E₂ := disjoint_left.2 fun e he he' => by
      obtain ⟨-, r, hr⟩ := mem_filter.1 he'
      rcases mem_union.1 he with he | he <;> obtain ⟨-, u, hu, -⟩ := mem_filter.1 he <;>
        simp [hr] at hu
    rw [← sum_union h₀₁, ← sum_union h₂]
    refine sum_congr (ext fun e => ?_) fun _ _ => rfl
    simp only [mem_union, E₀, E₁, E₂, mem_filter]
    rcases h : ψ e with u | r <;> by_cases hc : e ∈ E <;> simp [hc]
    exact (em _).symm
  -- the cells from prism cells
  have hs₀ : ∀ e ∈ E₀, ∃ v ∈ s, weight (cellDarts e) ≤ weight (cellDarts v) ∧
      (weight (cellDarts v) = 24 → pieceMultiplicity e ≤ pieceMultiplicity v) ∧
      ∀ u, ψ e = .inl u → X.cellSetoid u v := fun e he => by
    obtain ⟨heE, u, hu, hn⟩ := mem_filter.1 he
    obtain ⟨hk, hp, hw, hb, hg⟩ := hψ.old e heE u hu
    obtain ⟨v, hv, huv⟩ := hkept u hk hp hn
    rw [cellDarts_eq_of_cellSetoid huv] at hw hb hg
    exact ⟨v, hv, hw, fun h24 => pieceMultiplicity_mono h24 hw hb hg, fun u' hu' => by
      rw [hu] at hu'
      cases hu'
      exact huv⟩
  choose g hgs hgw hgm hgc using hs₀
  have hinj : ∀ a (ha : a ∈ E₀) b (hb : b ∈ E₀), g a ha = g b hb → a = b := fun a ha b hb hab => by
    obtain ⟨haE, u, hu, -⟩ := mem_filter.1 ha
    obtain ⟨hbE, u', hu', -⟩ := mem_filter.1 hb
    exact hψ.old_injective a haE b hbE u u' hu hu'
      (Setoid.trans' _ (hgc a ha u hu) (hab ▸ Setoid.symm' _ (hgc b hb u' hu')))
  let im : Finset (Fin X.size) := E₀.attach.image fun e => g e.1 e.2
  have him : ∀ f : Fin X.size → ℕ, ∑ e ∈ E₀.attach, f (g e.1 e.2) ≤ ∑ v ∈ s, f v := fun f => by
    rw [← sum_image (f := f) fun a _ b _ hab => Subtype.ext (hinj a.1 a.2 b.1 b.2 hab)]
    exact sum_le_sum_of_subset fun v hv => by
      obtain ⟨a, -, rfl⟩ := mem_image.1 hv
      exact hgs a.1 a.2
  -- the cells from the core
  have hE₁ : E₁.card ≤ K.card := by
    refine le_of_le_of_eq (card_le_card_of_injOn (t := K.map ⟨some, Option.some_injective _⟩)
      (fun e => (ψ e).elim some fun _ => none) (fun e he => ?_) fun a ha b hb hab => ?_)
      (card_map _)
    · obtain ⟨heE, u, hu, hc⟩ := mem_filter.1 he
      simp only [hu, Sum.elim_inl, mem_coe, mem_map, Function.Embedding.coeFn_mk]
      exact ⟨u, mem_filter.2 ⟨mem_univ _, hc, (hψ.old e heE u hu).2.1⟩, rfl⟩
    · obtain ⟨haE, u, hu, -⟩ := mem_filter.1 ha
      obtain ⟨hbE, u', hu', -⟩ := mem_filter.1 hb
      simp only [hu, hu', Sum.elim_inl, Option.some.injEq] at hab
      exact hψ.old_injective a haE b hbE u u' hu hu' (hab ▸ Setoid.refl' _ u)
  have hw₁ : ∀ e ∈ E₁, weight (cellDarts e) ≤ 120 := fun e he => by
    obtain ⟨heE, u, hu, hc⟩ := mem_filter.1 he
    exact (hψ.old e heE u hu).2.2.1.trans (hcore u hc)
  -- the plates
  obtain ⟨L, hw₂, hlarge, hall⟩ := exists_receiverCount (E₂ := E₂) hφ hrs hchild hkept hrecv hψ
    fun e he => mem_filter.1 he
  have h₂ : ∀ f : Fin C'.size → ℕ, (∀ e ∈ E₂, f e ≤ if L e = 1 then 0 else 27 * L e) →
      ∑ e ∈ E₂, f e ≤ 27 * K.card := fun f hf => by
    refine (sum_le_sum hf).trans ?_
    rw [sum_ite, sum_const_zero, zero_add, ← mul_sum]
    exact Nat.mul_le_mul_left _ hlarge
  refine ⟨?_, ?_, ?_⟩
  · rw [pieceExcess, hsplit, add_assoc]
    have a₀ : ∑ e ∈ E₀, (weight (cellDarts e) - 24) ≤ C.pieceExcess := by
      rw [← sum_attach E₀]
      exact (sum_le_sum fun e _ => Nat.sub_le_sub_right (hgw e.1 e.2) 24).trans
        ((him fun v => weight (cellDarts v) - 24).trans hchild.sum_excess_le)
    have a₁ : ∑ e ∈ E₁, (weight (cellDarts e) - 24) ≤ 96 * K.card := by
      refine (sum_le_card_nsmul _ _ 96 fun e he => ?_).trans ?_
      · have := hw₁ e he
        omega
      · rw [smul_eq_mul]
        omega
    have a₂ := h₂ (fun e => weight (cellDarts e) - 24) fun e he => by
      obtain ⟨p₁, p₂, p₃⟩ := hw₂ e he
      split_ifs with hL
      · have := p₃ hL
        omega
      · omega
    omega
  · rw [pieceCount, hsplit, add_assoc]
    have a₀ : ∑ e ∈ E₀, pieceMultiplicity e ≤ C.pieceCount + 600 * C.pieceExcess := by
      rw [← sum_attach E₀]
      refine (sum_le_sum fun e _ => ?_).trans ((him fun v => pieceMultiplicity v +
        4 * (weight (cellDarts v) - 24)).trans ?_)
      · have := hgw e.1 e.2
        have := pieceMultiplicity_le_four e.1
        by_cases h24 : weight (cellDarts (g e.1 e.2)) = 24
        · exact (hgm e.1 e.2 h24).trans (Nat.le_add_right _ _)
        · simp only [pieceMultiplicity] at this ⊢
          split_ifs at this ⊢ <;> omega
      · rw [sum_add_distrib, ← mul_sum]
        have := hchild.sum_count_le
        have := hchild.sum_excess_le
        omega
    have a₁ : ∑ e ∈ E₁, pieceMultiplicity e ≤ 4 * K.card := by
      refine (sum_le_card_nsmul _ _ 4 fun e _ => pieceMultiplicity_le_four e).trans ?_
      rw [smul_eq_mul]
      omega
    have a₂ := h₂ (fun e => pieceMultiplicity e) fun e he => by
      obtain ⟨p₁, p₂, p₃⟩ := hw₂ e he
      split_ifs with hL
      · simp [pieceMultiplicity, p₃ hL]
      · have := pieceMultiplicity_le_four e
        omega
    omega
  · rw [smallPieceCount, card_filter, hsplit, add_assoc]
    have a₀ : ∑ e ∈ E₀, (if weight (cellDarts e) < 24 then 1 else 0) ≤
        C.smallPieceCount + 250 * C.pieceExcess + 49 * C.pieceCount := by
      rw [← sum_attach E₀]
      refine (sum_le_sum fun e _ => ?_).trans ((him fun v =>
        (if weight (cellDarts v) < 24 then 1 else 0) + pieceMultiplicity v).trans ?_)
      · simp only [pieceMultiplicity]
        split_ifs <;> omega
      · rw [sum_add_distrib, ← card_filter]
        have := hchild.card_small_le
        have := hchild.sum_count_le
        omega
    have a₁ : ∑ e ∈ E₁, (if weight (cellDarts e) < 24 then 1 else 0) ≤ K.card := by
      refine le_trans ?_ hE₁
      rw [← card_filter]
      exact card_filter_le _ _
    have a₂ : ∑ e ∈ E₂, (if weight (cellDarts e) < 24 then 1 else 0) ≤
        K.card + (1201 * C.pieceExcess + 1152 * C.pieceCount) := by
      refine (sum_le_sum fun e he => ?_).trans hall
      obtain ⟨p₁, -, -⟩ := hw₂ e he
      split_ifs <;> omega
    omega

/-- **The bound through a purge of a cut**, the parallel cells being the product part. -/
theorem HasBoundedPieces.succ_of_origins {k b : ℕ} (hb : C.HasBoundedPieces k b)
    {P : C.Pattern} (hP : P.IsNormal) (hC : C.IsSpherical) (hV : C.IsVertexCapped)
    (hB : C.IsBridgeless) (hw : ∀ d, C.IsCore d → weight (cellDarts d) ≤ 120)
    (hμ : C.stagePotential ≤ b) {rs : List (C.cut P).CapRecord}
    (hrs : (C.cut P).IsCollapseList (P.bundleVerticals P.parallelGaps) rs)
    {s : Finset (Fin (C.cut P).size)}
    (hchild : HasPieceChildren (fun e => P.origin ((cutEquiv P).symm e)) s)
    (hkept : ∀ u ∈ (C.cut P).keptDarts rs,
      u ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
      ¬ C.IsCore (P.origin ((cutEquiv P).symm u)) → ∃ e ∈ s, (C.cut P).cellSetoid u e)
    (hrecv : ∀ r ∈ rs, (∀ o ∈ r.out,
        (C.cut P).glue o ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) ∨
      ∀ o ∈ r.out, (C.cut P).glue o ∈ (C.cut P).keptDarts rs ∧
        (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ∧
        (C.IsCore (P.origin ((cutEquiv P).symm ((C.cut P).glue o))) ∨
          (r.out.length = 1 ∧
            24 ≤ weight (cellDarts (P.origin ((cutEquiv P).symm ((C.cut P).glue o)))))))
    {ψ : Fin C'.size → Fin (C.cut P).size ⊕ (C.cut P).CapRecord}
    (hψ : HasPieceOrigins (P.bundleVerticals P.parallelGaps) rs ψ) :
    C'.HasBoundedPieces (k + 1) b := by
  have hφ : ∀ u v, (C.cut P).cellSetoid u v →
      C.cellSetoid (P.origin ((cutEquiv P).symm u)) (P.origin ((cutEquiv P).symm v)) := by
    intro u v h
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective u
    obtain ⟨v, rfl⟩ := (cutEquiv P).surjective v
    simp only [Equiv.symm_apply_apply]
    exact Pattern.SameCutCell.cellSetoid_origin h
  obtain ⟨hA, hN, hT⟩ := pieces_le_of_origins hφ hrs hchild hkept
    (fun u hu => (hP.weight_cut_le hC hV hB
      (u := (cutEquiv P).symm u) (hw _ hu)).trans (hw _ hu) |> fun h => by
        rwa [Equiv.apply_symm_apply] at h) hrecv hψ
  refine hb.succ (c := (coreOriginDarts (fun e => P.origin ((cutEquiv P).symm e))
    (P.bundleVerticals P.parallelGaps)).card) ?_ hA hN hT
  exact (hP.card_coreChildren_le hC hV hB hw).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hμ))

end NormalSurfaces.Knottedness.PatternedComplex
