import Canon.Lemmas.WFoam.Eval.Local
import Canon.Lemmas.WFoam.Eval.VertexSlide

/-!
# Frames of moved diagrams

A mark inserted nearest to an end gives its slots to the site of the end, and boxes may be
numbered in groups, the product of the groups being their side by side union.

## Main definitions

* `WFoamB.slotSplit`: slots numbered with some boxes with two slots first.

## Main results

* `WFoamB.Diagram.frameWith_insertAt`, `insertAt_frameWith`, `Valid.site_cases`.
* `WFoamB.ArrowAlgebra.boxProd_split`.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ τ : Type} {n m : ℕ} {d : Diagram σ} {ε : End} {a : Bool}

theorem frameWith_setChords (ψ : Site → List (Fin n)) (cs : List τ) (d : Diagram σ) :
    (d.setChords cs).frameWith ψ = d.frameWith ψ :=
  rfl

/-- The sites along a strand with a mark inserted next to `ε`. -/
theorem flatMap_strandSites_insert {β : Type*} (h : d.StartsAt ε a) {s : Strand}
    (hs : s ∈ d.strands) (x : Mark) {f g : Site → List β}
    (hm : ∀ y, g (Sum.inl y) = f (Sum.inl y)) (he : ∀ ε', ε' ≠ ε → g (Sum.inr ε') = f (Sum.inr ε'))
    (hε : g (Sum.inr ε) =
      if a then f (Sum.inr ε) ++ f (Sum.inl x) else f (Sum.inl x) ++ f (Sum.inr ε)) :
    (strandSites (if s.1 = ε then (s.1, x :: s.2.1, s.2.2)
      else if s.2.2 = ε then (s.1, s.2.1 ++ [x], s.2.2) else s)).flatMap f =
      (strandSites s).flatMap g := by
  have hw : s.2.1.flatMap (fun y => g (Sum.inl y)) = s.2.1.flatMap fun y => f (Sum.inl y) :=
    List.flatMap_congr fun y _ => hm y
  obtain ⟨h1, h2⟩ := h s hs
  by_cases e1 : s.1 = ε
  · obtain rfl := h1 e1
    have e2 : s.2.2 ≠ ε := fun e => Bool.noConfusion (h2 e)
    simp only [strandSites, e1, if_true, List.flatMap_cons, List.flatMap_append, List.flatMap_nil,
      List.map_cons, List.cons_append, List.flatMap_map, hw, he _ e2, hε, List.append_assoc]
  · by_cases e2 : s.2.2 = ε
    · obtain rfl := h2 e2
      simp only [strandSites, e1, e2, if_false, if_true, Bool.false_eq_true, List.flatMap_cons,
        List.flatMap_append, List.flatMap_nil, List.map_append, List.map_cons, List.map_nil,
        List.cons_append, List.flatMap_map, hw, he _ e1, hε, List.append_nil, List.nil_append,
        List.append_assoc]
    · simp only [strandSites, e1, e2, if_false, List.flatMap_cons, List.flatMap_append,
        List.flatMap_nil, List.cons_append, List.flatMap_map, hw, he _ e1, he _ e2,
        List.append_nil]

/-- A mark inserted nearest to an end gives its slots to the site of the end. -/
theorem frameWith_insertAt (h : d.StartsAt ε a) {x : Mark} (hx : x ≠ Mark.wen)
    (ψ : Site → List (Fin n)) :
    (insertAt ε x d).frameWith ψ = d.frameWith fun z =>
      if z = Sum.inr ε then
        (if a then ψ (Sum.inr ε) ++ ψ (Sum.inl x) else ψ (Sum.inl x) ++ ψ (Sum.inr ε))
      else ψ z := by
  unfold frameWith insertAt setStrands
  simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, List.map_map]
  refine congrArg₂ (fun u v => Diagram.mk _ _ _ u v _) ?_ ?_
  · refine List.map_congr_left fun s hs => ?_
    simp only [Function.comp_apply]
    have hsite := flatMap_strandSites_insert h hs x (f := siteWord ψ) (g := siteWord fun z =>
        if z = Sum.inr ε then
          (if a then ψ (Sum.inr ε) ++ ψ (Sum.inl x) else ψ (Sum.inl x) ++ ψ (Sum.inr ε))
        else ψ z) (fun y => by simp [siteWord]) (fun ε' he => by simp [siteWord, he])
      (by cases a <;> simp [siteWord, hx])
    rw [hsite]
    split_ifs <;> rfl
  · exact List.map_congr_left fun w _ => List.flatMap_congr fun z hz => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
      simp [siteWord]

/-- A slot inserted nearest to an end of a frame of sites. -/
theorem insertAt_frameWith (h : d.StartsAt ε a) (q : Fin n) (ψ : Site → List (Fin n)) :
    insertAt ε (Mark.over q.1) (d.frameWith ψ) = d.frameWith fun z =>
      if z = Sum.inr ε then (if a then q :: ψ (Sum.inr ε) else ψ (Sum.inr ε) ++ [q])
      else ψ z := by
  set ψ' : Site → List (Fin n) := fun z =>
    if z = Sum.inr ε then (if a then q :: ψ (Sum.inr ε) else ψ (Sum.inr ε) ++ [q]) else ψ z
  have hm : ∀ y, siteWord ψ' (Sum.inl y) = siteWord ψ (Sum.inl y) := fun y => by
    simp [siteWord, ψ']
  have he : ∀ ε', ε' ≠ ε → siteWord ψ' (Sum.inr ε') = siteWord ψ (Sum.inr ε') := fun ε' he => by
    simp [siteWord, ψ', he]
  unfold frameWith insertAt setStrands
  simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, List.map_map]
  refine congrArg₂ (fun u v => Diagram.mk _ _ _ u v _) ?_ ?_
  · refine List.map_congr_left fun s hs => ?_
    have hw : s.2.1.flatMap (fun y => siteWord ψ' (Sum.inl y)) =
        s.2.1.flatMap fun y => siteWord ψ (Sum.inl y) := List.flatMap_congr fun y _ => hm y
    obtain ⟨h1, h2⟩ := h s hs
    simp only [Function.comp_apply, strandSites, List.flatMap_cons, List.flatMap_append,
      List.flatMap_nil, List.cons_append, List.flatMap_map, hw, List.append_nil]
    by_cases e1 : s.1 = ε
    · obtain rfl := h1 e1
      have e2 : s.2.2 ≠ ε := fun e => Bool.noConfusion (h2 e)
      rw [if_pos e1, he _ e2, e1]
      simp [siteWord, ψ']
    · by_cases e2 : s.2.2 = ε
      · obtain rfl := h2 e2
        rw [if_neg e1, if_pos e2, he _ e1, e2]
        simp [siteWord, ψ', List.append_assoc]
      · rw [if_neg e1, if_neg e2, he _ e1, he _ e2]
  · exact List.map_congr_left fun w _ => List.flatMap_congr fun z hz => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
      exact (hm y).symm

/-- The slot of the mark next to an end may be inserted nearest to the end instead. -/
theorem Valid.frameWith_eq_insertAt (hd : d.Valid) {x : Mark} (hnext : NextTo x ε d)
    (hx : x ≠ Mark.wen) {q : Fin n} {ψ : Site → List (Fin n)} (hε : ψ (Sum.inr ε) = [])
    (hq : ψ (Sum.inl x) = [q]) :
    d.frameWith ψ = insertAt ε (Mark.over q.1)
      (d.frameWith fun z => if z = Sum.inl x then [] else ψ z) := by
  rw [insertAt_frameWith (HasSkeleton.startsAt hd.1 ε)]
  obtain ⟨L, hL, hside⟩ := exists_siteList_of_nextTo hnext
  have hx' : (Sum.inl x : Site) ≠ Sum.inl Mark.wen := fun e => hx (Sum.inl_injective e)
  rcases hside with ⟨-, hab⟩ | ⟨-, hab⟩
  · exact hd.frameWith_eq_of_pair hL hab Sum.inr_ne_inl hx'
      (fun z h1 h2 => by rw [if_neg h1, if_neg h2]) (by simp [hε, hq])
  · exact hd.frameWith_eq_of_pair hL hab hx' Sum.inr_ne_inl
      (fun z h1 h2 => by rw [if_neg h2, if_neg h1]) (by simp [hε, hq])

theorem starts_frameWith (ψ : Site → List (Fin n)) (d : Diagram σ) :
    (d.frameWith ψ).starts = d.starts := by
  unfold starts frameWith
  simp [Function.comp_def]

theorem isSome_strandFrom_frameWith (ψ : Site → List (Fin n)) (d : Diagram σ) (ε : End) :
    ((d.frameWith ψ).strandFrom ε).isSome = (d.strandFrom ε).isSome :=
  Bool.eq_iff_iff.2 (by rw [strandFrom_isSome_iff, strandFrom_isSome_iff, starts_frameWith])

theorem StartsAt.bindMarks (h : d.StartsAt ε a) (f : Mark → List Mark) :
    (d.bindMarks f).StartsAt ε a := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  exact h t ht

theorem StartsAt.insertAt (h : d.StartsAt ε a) (ε' : End) (x : Mark) :
    (Diagram.insertAt ε' x d).StartsAt ε a :=
  insertWord_singleton ε' x d ▸ h.insertWord ε' [x]

theorem stops_insertAt (ε : End) (x : Mark) (d : Diagram σ) :
    (Diagram.insertAt ε x d).stops = d.stops := by
  unfold stops Diagram.insertAt setStrands
  rw [strands_mk, List.map_map]
  exact List.map_congr_left fun s _ => by
    simp only [Function.comp_apply]
    split_ifs <;> rfl

theorem stops_bindMarks (f : Mark → List Mark) (d : Diagram σ) :
    (d.bindMarks f).stops = d.stops := by
  unfold stops Diagram.bindMarks setStrands setLoops
  simp [Function.comp_def]

theorem slotAt_siteOf (d : Diagram σ)
    (y : BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps)) :
    d.slotAt (d.siteOf y) = [y] := by
  rcases y with ⟨c | v, j⟩ | k
  · fin_cases j <;> simp [siteOf, slotAt]
  · fin_cases j <;> simp [siteOf, slotAt]
  · simp [siteOf, slotAt]

/-- A site of a valid diagram is the site of a slot, a tangle end or a stem. -/
theorem Valid.site_cases (hd : d.Valid) {z : Site} (hz : z ∈ d.sites) :
    (∃ y, d.siteOf y = z) ∨ (∃ i, z = Sum.inr (End.tangle i)) ∨
      ∃ u, z = Sum.inr (End.leg u 0) := by
  rcases List.mem_append.1 (hd.sites_perm.mem_iff.1 hz) with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
    rcases e with i | ⟨u, l⟩ | k
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · have hu : u < d.vertices.length := lt_of_mem_skeletonEnds.2.1 he
      fin_cases l
      · exact Or.inr (Or.inr ⟨u, rfl⟩)
      · exact Or.inl ⟨Sum.inl (Sum.inr ⟨u, hu⟩, 1), rfl⟩
      · exact Or.inl ⟨Sum.inl (Sum.inr ⟨u, hu⟩, 0), rfl⟩
    · exact Or.inl ⟨Sum.inr ⟨k, lt_of_mem_skeletonEnds.2.2 he⟩, rfl⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 h
    obtain ⟨c, hc, hm⟩ := List.mem_flatMap.1 hm
    rw [List.mem_cons, List.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact Or.inl ⟨Sum.inl (Sum.inl ⟨c, List.mem_range.1 hc⟩, 0), rfl⟩
    · exact Or.inl ⟨Sum.inl (Sum.inl ⟨c, List.mem_range.1 hc⟩, 1), rfl⟩

end Diagram

section Split

variable {ι₂ ι₁ L R : Type} {l r : ℕ}

/-- The slots numbered in two groups: those of the boxes `L` first. -/
def slotSplit (r₂ : L ⊕ R ≃ ι₂) (eL : BoxSlot L Empty ≃ Fin l) (eR : BoxSlot R ι₁ ≃ Fin r) :
    BoxSlot ι₂ ι₁ ≃ Fin (l + r) :=
  (Equiv.sumCongr ((r₂.symm.prodCongr (Equiv.refl (Fin 2))).trans (Equiv.sumProdDistrib L R _))
    (Equiv.refl ι₁)).trans ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr
      ((Equiv.sumEmpty (L × Fin 2) Empty).symm.trans eL) eR).trans finSumFinEquiv))

variable (r₂ : L ⊕ R ≃ ι₂) (eL : BoxSlot L Empty ≃ Fin l) (eR : BoxSlot R ι₁ ≃ Fin r)

theorem slotSplit_left (i : L) (j : Fin 2) :
    slotSplit r₂ eL eR (Sum.inl (r₂ (Sum.inl i), j)) = Fin.castAdd r (eL (Sum.inl (i, j))) := by
  simp [slotSplit]

theorem slotSplit_right (i : R) (j : Fin 2) :
    slotSplit r₂ eL eR (Sum.inl (r₂ (Sum.inr i), j)) = Fin.natAdd l (eR (Sum.inl (i, j))) := by
  simp [slotSplit]

theorem slotSplit_one (k : ι₁) :
    slotSplit r₂ eL eR (Sum.inr k) = Fin.natAdd l (eR (Sum.inr k)) := by
  simp [slotSplit]

namespace ArrowAlgebra

variable {K : Type*} [Field K] [Fintype ι₂] [Fintype ι₁] [Fintype L] [Fintype R]

/-- The product of all boxes is the side by side union of the two groups. -/
theorem boxProd_split (X₂ : ι₂ → Series K 2) (X₁ : ι₁ → Series K 1) :
    boxProd (slotSplit r₂ eL eR).toEmbedding X₂ X₁ =
      tensorSeries (boxProd eL.toEmbedding (fun i => X₂ (r₂ (Sum.inl i))) Empty.elim)
        (boxProd eR.toEmbedding (fun i => X₂ (r₂ (Sum.inr i))) X₁) := by
  rw [← boxProd_reindex (slotSplit r₂ eL eR).toEmbedding r₂ (Equiv.emptySum Empty ι₁)]
  have h₂ : X₂ ∘ r₂ = Sum.elim (fun i => X₂ (r₂ (Sum.inl i))) fun i => X₂ (r₂ (Sum.inr i)) := by
    funext i
    rcases i with i | i <;> rfl
  have h₁ : X₁ ∘ Equiv.emptySum Empty ι₁ = Sum.elim Empty.elim X₁ := by
    funext i
    rcases i with i | i
    · exact i.elim
    · rfl
  rw [h₂, h₁]
  refine boxProd_sum eL.toEmbedding eR.toEmbedding _ (fun i j => ?_) (fun i => i.elim)
    (fun i j => ?_) (fun i => ?_) _ _ _ _ <;>
    simp [slotSplit]

/-- Two boxes. -/
theorem boxProd_two (e : BoxSlot (Fin 2) Empty ↪ Fin l) (X : Fin 2 → Series K 2)
    {f₀ f₁ : Fin 2 → Fin l} (hf₀ : Function.Injective f₀) (hf₁ : Function.Injective f₁)
    (h₀ : ∀ j, e (Sum.inl (0, j)) = f₀ j) (h₁ : ∀ j, e (Sum.inl (1, j)) = f₁ j) :
    boxProd e X Empty.elim = placeSeries K f₀ hf₀ (X 0) * placeSeries K f₁ hf₁ (X 1) := by
  classical
  unfold boxProd
  refine (Finset.noncommProd_congr (s₂ := [Sum.inl 0, Sum.inl 1].toFinset)
    (g := boxTerm e X Empty.elim) (by decide) (fun _ _ => rfl) _).trans
      ((Finset.noncommProd_toFinset _ _ _ (by decide)).trans ?_)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact congrArg₂ (· * ·) (placeSeries_congr _ (funext h₀) _) (placeSeries_congr _ (funext h₁) _)

/-- Three boxes. -/
theorem boxProd_three (e : BoxSlot (Fin 3) Empty ↪ Fin l) (X : Fin 3 → Series K 2)
    {f₀ f₁ f₂ : Fin 2 → Fin l} (hf₀ : Function.Injective f₀) (hf₁ : Function.Injective f₁)
    (hf₂ : Function.Injective f₂) (h₀ : ∀ j, e (Sum.inl (0, j)) = f₀ j)
    (h₁ : ∀ j, e (Sum.inl (1, j)) = f₁ j) (h₂ : ∀ j, e (Sum.inl (2, j)) = f₂ j) :
    boxProd e X Empty.elim = placeSeries K f₀ hf₀ (X 0) * placeSeries K f₁ hf₁ (X 1) *
      placeSeries K f₂ hf₂ (X 2) := by
  classical
  unfold boxProd
  refine (Finset.noncommProd_congr (s₂ := [Sum.inl 0, Sum.inl 1, Sum.inl 2].toFinset)
    (g := boxTerm e X Empty.elim) (by decide) (fun _ _ => rfl) _).trans
      ((Finset.noncommProd_toFinset _ _ _ (by decide)).trans ?_)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (placeSeries_congr _ (funext h₀) _)
    (placeSeries_congr _ (funext h₁) _)) (placeSeries_congr _ (funext h₂) _)

end ArrowAlgebra

end Split

end WFoamB
