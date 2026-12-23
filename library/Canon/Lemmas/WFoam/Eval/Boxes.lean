import Canon.Lemmas.WFoam.Eval.Series
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.NoncommProd

/-!
# Boxes inserted at the sites of a diagram

A *site* of a diagram is a mark or an end; along a strand the sites are met in the order: the
end where it starts, its marks, the end where it stops. Boxes with two slots, indexed by `ι₂`,
and with one slot, indexed by `ι₁`, each carry a series of arrow diagrams on as many strands; a
labelling lists the slots met at every site. The product of the series, inserted at the sites,
depends neither on the numbering of the slots nor on that of the boxes, and changing some of
the boxes is a computation in the algebra of arrow diagrams on the few strands of their merged
slots (`WFoamB.ArrowSpace.boxEval_local`).

## Main definitions

* `WFoamB.Site`, `WFoamB.Diagram.frameWith`, `WFoamB.Diagram.IsLabelling`.
* `WFoamB.BoxSlot`, `WFoamB.ArrowAlgebra.boxProd`, `WFoamB.ArrowSpace.boxEval`.
-/

namespace WFoamB

open Diagram

/-- A place where slots may stand: a mark or an end. -/
abbrev Site : Type := Mark ⊕ End

namespace Diagram

variable {σ : Type} {α β : Type*}

/-- The sites met along a strand. -/
def strandSites (s : Strand) : List Site :=
  Sum.inr s.1 :: s.2.1.map Sum.inl ++ [Sum.inr s.2.2]

/-- The sites of a diagram, wens aside. -/
def sites (d : Diagram σ) : List Site :=
  ((d.strands.flatMap strandSites) ++ d.loops.flatten.map Sum.inl).filter
    fun x => x ≠ Sum.inl Mark.wen

/-- The slots that replace a site: a wen stays. -/
def siteWord {n : ℕ} (ψ : Site → List (Fin n)) : Site → List Mark
  | Sum.inl x => if x = Mark.wen then [Mark.wen] else (ψ (Sum.inl x)).map fun i => Mark.over i.1
  | Sum.inr ε => (ψ (Sum.inr ε)).map fun i => Mark.over i.1

/-- The frame in which every site of `d` is replaced by its slots. -/
def frameWith {n : ℕ} (ψ : Site → List (Fin n)) (d : Diagram σ) : Diagram Unit :=
  mk d.ends d.vertices d.caps
    (d.strands.map fun s => (s.1, (strandSites s).flatMap (siteWord ψ), s.2.2))
    (d.loops.map fun w => (w.map Sum.inl).flatMap (siteWord ψ)) (List.replicate n ())

variable [Fintype α] in
/-- Every slot is met exactly once, and the ends of the diagram are those of its skeleton. -/
def IsLabelling (ψ : Site → List α) (d : Diagram σ) : Prop :=
  d.HasSkeleton ∧ ((d.sites.flatMap ψ : List α) : Multiset α) = Finset.univ.val

theorem IsLabelling.map [Fintype α] [Fintype β] {ψ : Site → List α} {d : Diagram σ}
    (h : d.IsLabelling ψ) (e : α ≃ β) : d.IsLabelling fun x => (ψ x).map e := by
  refine ⟨h.1, ?_⟩
  rw [← List.map_flatMap, ← Multiset.map_coe, h.2]
  exact congrArg Finset.val (Finset.map_univ_equiv e)

/-- A labelling by `Fin n` gives a frame. -/
theorem IsLabelling.isFrame {n : ℕ} {ψ : Site → List (Fin n)} {d : Diagram σ}
    (h : d.IsLabelling ψ) : (d.frameWith ψ).IsFrame n := by
  refine ⟨?_, by simp [frameWith], ?_⟩
  · have := h.1
    unfold HasSkeleton at this ⊢
    simpa [frameWith, strandEnds, skeletonEnds, List.flatMap_map] using this
  · have hw : (d.frameWith ψ).marks =
        ((d.strands.flatMap strandSites) ++ d.loops.flatten.map Sum.inl).flatMap
          (siteWord ψ) := by
      unfold marks words frameWith
      simp only [strands_mk, loops_mk, List.map_map, List.flatten_append, List.flatMap_append]
      congr 1
      · rw [List.flatMap_assoc, ← List.flatMap_def]
        rfl
      · induction d.loops with
        | nil => rfl
        | cons w l ih =>
          rw [List.map_cons, List.flatten_cons, ih, List.flatten_cons, List.map_append,
            List.flatMap_append]
    have hp : (d.sites.flatMap ψ).Perm (List.finRange n) := by
      have := h.2
      exact Multiset.coe_eq_coe.1 (this.trans (Fin.univ_val_map id ▸ by simp))
    rw [hw, List.filter_flatMap, ← List.map_coe_finRange_eq_range, List.map_map]
    refine (List.Perm.of_eq ?_).trans (hp.map _)
    unfold sites
    induction (d.strands.flatMap strandSites) ++ d.loops.flatten.map Sum.inl with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons, ih, List.filter_cons]
      rcases x with x | ε
      · by_cases hx : x = Mark.wen
        · subst hx
          rw [if_neg fun h => (of_decide_eq_true h : Sum.inl Mark.wen ≠ (Sum.inl Mark.wen : Site)) rfl]
          simp [siteWord]
        · rw [if_pos (decide_eq_true (p := (Sum.inl x : Site) ≠ Sum.inl Mark.wen)
            fun e => hx (Sum.inl.inj e)), List.flatMap_cons,
            List.map_append]
          congr 1
          simp only [siteWord, if_neg hx]
          exact List.filter_eq_self.2 fun y hy => by
            obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
            exact decide_eq_true fun e => by cases e
      · rw [if_pos (decide_eq_true Sum.inr_ne_inl), List.flatMap_cons, List.map_append]
        congr 1
        simp only [siteWord]
        exact List.filter_eq_self.2 fun y hy => by
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
          exact decide_eq_true fun e => by cases e

/-- Replacing slots by slots in a frame of sites. -/
theorem regroup_frameWith {n m : ℕ} (g : Fin m → List (Fin n)) (ψ : Site → List (Fin m))
    (d : Diagram σ) : (d.frameWith ψ).regroup g = d.frameWith fun x => (ψ x).flatMap g := by
  have key : ∀ x : Site, (siteWord ψ x).flatMap
      (slotWord fun q => (g q).map fun i => Mark.over i.1) =
      siteWord (fun x => (ψ x).flatMap g) x := by
    have h : ∀ l : List (Fin m), (l.map fun i => Mark.over i.1).flatMap
        (slotWord fun q => (g q).map fun i => Mark.over i.1) =
        (l.flatMap g).map fun i => Mark.over i.1 := fun l => by
      rw [List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun i _ => ?_
      change (if h : i.1 < m then _ else []) = _
      rw [dif_pos i.2]
    rintro (x | ε)
    · simp only [siteWord]
      split_ifs with hx
      · rw [List.flatMap_cons, List.flatMap_nil]
        rfl
      · exact h _
    · exact h _
  unfold regroup frameWith
  simp only [Diagram.reword, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, List.map_map]
  refine congrArg₂ (fun a b => Diagram.mk _ _ _ a b _) ?_ ?_
  · refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply, List.flatMap_assoc]
    exact Prod.ext rfl (Prod.ext (List.flatMap_congr fun x _ => key x) rfl)
  · refine List.map_congr_left fun w _ => ?_
    simp only [Function.comp_apply, List.flatMap_assoc]
    exact List.flatMap_congr fun x _ => key x

end Diagram

/-! ### Boxes -/

/-- The slots of boxes with two slots indexed by `ι₂` and with one slot indexed by `ι₁`. -/
abbrev BoxSlot (ι₂ ι₁ : Type) : Type := ι₂ × Fin 2 ⊕ ι₁

namespace ArrowAlgebra

variable {K : Type*} [Field K] {ι₂ ι₁ : Type}

/-- The series of one box, drawn on its slots. -/
noncomputable def boxTerm {n : ℕ} (e : BoxSlot ι₂ ι₁ ↪ Fin n) (X₂ : ι₂ → Series K 2)
    (X₁ : ι₁ → Series K 1) : ι₂ ⊕ ι₁ → Series K n
  | Sum.inl i => placeSeries K (fun j => e (Sum.inl (i, j)))
      (fun _ _ h => (Prod.mk.inj (Sum.inl.inj (e.injective h))).2) (X₂ i)
  | Sum.inr i => placeSeries K (fun _ => e (Sum.inr i)) (fun _ _ _ => Subsingleton.elim _ _) (X₁ i)

theorem commute_boxTerm {n : ℕ} (e : BoxSlot ι₂ ι₁ ↪ Fin n) (X₂ : ι₂ → Series K 2)
    (X₁ : ι₁ → Series K 1) {a b : ι₂ ⊕ ι₁} (hab : a ≠ b) :
    Commute (boxTerm e X₂ X₁ a) (boxTerm e X₂ X₁ b) := by
  rcases a with a | a <;> rcases b with b | b <;>
    refine commute_placeSeries _ _ _ _ (fun i j h => ?_) _ _
  · exact hab (congrArg Sum.inl (Prod.mk.inj (Sum.inl.inj (e.injective h))).1)
  · exact Sum.inl_ne_inr (e.injective h)
  · exact Sum.inr_ne_inl (e.injective h)
  · exact hab (congrArg Sum.inr (Sum.inr.inj (e.injective h)))

variable [Fintype ι₂] [Fintype ι₁]

/-- The product of the series of all boxes, each drawn on its slots. -/
noncomputable def boxProd {n : ℕ} (e : BoxSlot ι₂ ι₁ ↪ Fin n) (X₂ : ι₂ → Series K 2)
    (X₁ : ι₁ → Series K 1) : Series K n :=
  Finset.univ.noncommProd (boxTerm e X₂ X₁) fun _ _ _ _ hab => commute_boxTerm e X₂ X₁ hab

/-- Drawing all the boxes on other strands. -/
theorem placeSeries_boxProd {n m : ℕ} (e : BoxSlot ι₂ ι₁ ↪ Fin n) (f : Fin n ↪ Fin m)
    (X₂ : ι₂ → Series K 2) (X₁ : ι₁ → Series K 1) :
    placeSeries K f f.injective (boxProd e X₂ X₁) = boxProd (e.trans f) X₂ X₁ := by
  unfold boxProd
  refine (Finset.map_noncommProd _ _ _ (placeSeries K f f.injective)).trans
    (Finset.noncommProd_congr rfl (fun a _ => ?_) _)
  rcases a with a | a <;> exact placeSeries_placeSeries _ _ _ _ _

/-- The product does not depend on the numbering of the boxes. -/
theorem boxProd_reindex {κ₂ κ₁ : Type} [Fintype κ₂] [Fintype κ₁] {n : ℕ}
    (e : BoxSlot ι₂ ι₁ ↪ Fin n) (r₂ : κ₂ ≃ ι₂) (r₁ : κ₁ ≃ ι₁) (X₂ : ι₂ → Series K 2)
    (X₁ : ι₁ → Series K 1) :
    boxProd ((Equiv.sumCongr (r₂.prodCongr (Equiv.refl _)) r₁).toEmbedding.trans e)
      (X₂ ∘ r₂) (X₁ ∘ r₁) = boxProd e X₂ X₁ := by
  unfold boxProd Finset.noncommProd
  congr 1
  rw [← Finset.map_univ_equiv (Equiv.sumCongr r₂ r₁), Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  rcases a with a | a <;> rfl

/-- Two families of boxes side by side. -/
theorem boxProd_sum {κ₂ κ₁ : Type} [Fintype κ₂] [Fintype κ₁] {p q : ℕ}
    (eL : BoxSlot ι₂ ι₁ ↪ Fin p) (eR : BoxSlot κ₂ κ₁ ↪ Fin q)
    (e : BoxSlot (ι₂ ⊕ κ₂) (ι₁ ⊕ κ₁) ↪ Fin (p + q))
    (hl : ∀ i j, e (Sum.inl (Sum.inl i, j)) = Fin.castAdd q (eL (Sum.inl (i, j))))
    (hl' : ∀ i, e (Sum.inr (Sum.inl i)) = Fin.castAdd q (eL (Sum.inr i)))
    (hr : ∀ i j, e (Sum.inl (Sum.inr i, j)) = Fin.natAdd p (eR (Sum.inl (i, j))))
    (hr' : ∀ i, e (Sum.inr (Sum.inr i)) = Fin.natAdd p (eR (Sum.inr i)))
    (X₂ : ι₂ → Series K 2) (X₁ : ι₁ → Series K 1) (Y₂ : κ₂ → Series K 2)
    (Y₁ : κ₁ → Series K 1) :
    boxProd e (Sum.elim X₂ Y₂) (Sum.elim X₁ Y₁) =
      tensorSeries (boxProd eL X₂ X₁) (boxProd eR Y₂ Y₁) := by
  have h1 := placeSeries_boxProd (K := K) eL ⟨Fin.castAdd q, Fin.castAdd_injective p q⟩ X₂ X₁
  have h2 := placeSeries_boxProd (K := K) eR ⟨Fin.natAdd p, Fin.natAdd_injective q p⟩ Y₂ Y₁
  rw [tensorSeries]
  refine Eq.trans ?_ (congrArg₂ (· * ·) h1 h2).symm
  unfold boxProd Finset.noncommProd
  rw [← Multiset.noncommProd_add _ _ ?_]
  · congr 1
    rw [← Finset.map_univ_equiv (Equiv.sumSumSumComm ι₂ ι₁ κ₂ κ₁), Finset.map_val,
      Multiset.map_map, ← Finset.univ_disjSum_univ, Finset.val_disjSum,
      Multiset.disjSum, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    congr 1 <;> refine Multiset.map_congr rfl fun a _ => ?_
    · rcases a with a | a <;>
        simp [Equiv.sumSumSumComm, Equiv.sumAssoc, Equiv.sumComm, boxTerm] <;>
        refine placeSeries_congr _ ?_ _ <;> funext j <;>
        simp [hl, hl']
    · rcases a with a | a <;>
        simp [Equiv.sumSumSumComm, Equiv.sumAssoc, Equiv.sumComm, boxTerm] <;>
        refine placeSeries_congr _ ?_ _ <;> funext j <;>
        simp [hr, hr']
  · intro x hx y hy hxy
    simp only [Multiset.mem_add, Multiset.mem_map] at hx hy
    rcases hx with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> rcases hy with ⟨b, -, rfl⟩ | ⟨b, -, rfl⟩
    · exact commute_boxTerm _ _ _ fun h => hxy (by rw [h])
    · rcases a with a | a <;> rcases b with b | b <;>
        refine commute_placeSeries _ _ _ _ (fun i j h => ?_) _ _ <;>
        simp [Function.Embedding.trans, Fin.ext_iff] at h <;> omega
    · rcases a with a | a <;> rcases b with b | b <;>
        refine commute_placeSeries _ _ _ _ (fun i j h => ?_) _ _ <;>
        simp [Function.Embedding.trans, Fin.ext_iff] at h <;> omega
    · exact commute_boxTerm _ _ _ fun h => hxy (by rw [h])

end ArrowAlgebra

namespace ArrowSpace

open ArrowAlgebra

variable (K : Type*) [Field K] (o : Bool) {σ τ : Type} {ι₂ ι₁ κ₂ κ₁ : Type}
  [Fintype ι₂] [Fintype ι₁] [Fintype κ₂] [Fintype κ₁]

open Classical in
/-- The product of the series of the boxes, inserted at the sites of `d` as the labelling
says. -/
noncomputable def boxEval (X₂ : ι₂ → Series K 2) (X₁ : ι₁ → Series K 1)
    (ψ : Site → List (BoxSlot ι₂ ι₁)) (d : Diagram σ) : ℕ → Raw K o :=
  fillSeries K o (d.frameWith fun x => (ψ x).map (Fintype.equivFin (BoxSlot ι₂ ι₁)))
    (boxProd (Fintype.equivFin (BoxSlot ι₂ ι₁)).toEmbedding X₂ X₁)

theorem rewordSeries_collect {n m : ℕ} (f : Fin n ↪ Fin m) (X : Series K n) :
    rewordSeries K (collect f) (isRewiring_collect f) X = placeSeries K f f.injective X := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_rewordSeries, component_placeSeries, placeHom_apply]

open Classical in
/-- The inserted product does not depend on the numbering of the slots. -/
theorem boxEval_eq (X₂ : ι₂ → Series K 2) (X₁ : ι₁ → Series K 1)
    {ψ : Site → List (BoxSlot ι₂ ι₁)} {d : Diagram σ} (h : d.IsLabelling ψ) {n : ℕ}
    (e : BoxSlot ι₂ ι₁ ≃ Fin n) :
    boxEval K o X₂ X₁ ψ d =
      fillSeries K o (d.frameWith fun x => (ψ x).map e) (boxProd e.toEmbedding X₂ X₁) := by
  set e₀ := Fintype.equivFin (BoxSlot ι₂ ι₁) with he₀
  let f := (e.symm.trans e₀).toEmbedding
  have hp : (d.frameWith fun x => (ψ x).map e).regroup (fun q => [f q]) =
      d.frameWith fun x => (ψ x).map e₀ := by
    rw [regroup_frameWith]
    congr 1
    funext x
    rw [List.flatMap_map]
    simp [f, ← List.map_eq_flatMap, Function.comp_def]
  have hr : IsRewiring fun q => [f q] := by
    unfold IsRewiring
    rw [← List.map_eq_flatMap]
    exact (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map f.injective)
      (List.nodup_finRange _)).2 fun a => by
        simp only [List.mem_finRange, List.mem_map, true_and, iff_true]
        exact ⟨e (e₀.symm a), by simp [f]⟩
  change fillSeries K o _ _ = _
  rw [← hp, fillSeries_regroup K o (IsLabelling.isFrame (h.map e)) hr]
  congr 1
  have hP : boxProd (K := K) e₀.toEmbedding X₂ X₁ =
      placeSeries K f f.injective (boxProd e.toEmbedding X₂ X₁) := by
    rw [placeSeries_boxProd]
    exact congrArg (fun u => boxProd u X₂ X₁) (by ext s; simp [f])
  rw [← he₀, hP, ← rewordSeries_collect, rewordSeries_rewordSeries]
  convert rewordSeries_id _ using 3
  funext q
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact collect_apply f.injective q

/-- Diagrams whose frames agree give the same value. -/
theorem boxEval_congr (X₂ : ι₂ → Series K 2) (X₁ : ι₁ → Series K 1)
    {ψ ψ' : Site → List (BoxSlot ι₂ ι₁)} {d : Diagram σ} {d' : Diagram τ}
    (h : ∀ {n : ℕ} (e : BoxSlot ι₂ ι₁ → Fin n),
      (d.frameWith fun x => (ψ x).map e) = d'.frameWith fun x => (ψ' x).map e) :
    boxEval K o X₂ X₁ ψ d = boxEval K o X₂ X₁ ψ' d' := by
  unfold boxEval
  rw [h]

open Classical in
/-- The inserted product does not depend on the numbering of the boxes. -/
theorem boxEval_reindex (X₂ : ι₂ → Series K 2) (X₁ : ι₁ → Series K 1) (r₂ : κ₂ ≃ ι₂)
    (r₁ : κ₁ ≃ ι₁) {ψ : Site → List (BoxSlot κ₂ κ₁)} {d : Diagram σ} (h : d.IsLabelling ψ) :
    boxEval K o X₂ X₁
        (fun x => (ψ x).map (Equiv.sumCongr (r₂.prodCongr (Equiv.refl _)) r₁)) d =
      boxEval K o (X₂ ∘ r₂) (X₁ ∘ r₁) ψ d := by
  rw [boxEval_eq K o (X₂ ∘ r₂) (X₁ ∘ r₁) h ((Equiv.sumCongr (r₂.prodCongr (Equiv.refl _)) r₁).trans
    (Fintype.equivFin (BoxSlot ι₂ ι₁)))]
  unfold boxEval
  congr 1
  · congr 1
    funext x
    simp [List.map_map, Function.comp_def]
  · rw [← boxProd_reindex (Fintype.equivFin (BoxSlot ι₂ ι₁)).toEmbedding r₂ r₁]
    rfl

end ArrowSpace

end WFoamB
