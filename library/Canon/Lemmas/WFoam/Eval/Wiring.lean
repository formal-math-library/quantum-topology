import Canon.Lemmas.WFoam.Eval.Boxes

/-!
# Boxes under disjoint unions, wiring diagrams and local changes

* `WFoamB.ArrowSpace.boxEval_local`: boxes whose images in merged slots agree may be exchanged.
* `WFoamB.ArrowSpace.boxEval_rewire`: when no slot stands at a tangle end, inserting boxes
  commutes with the action of wiring diagrams.
* `WFoamB.ArrowSpace.boxEval_juxt`: the disjoint union of two insertions inserts both families.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ τ : Type}

/-- The diagram in which every word is changed by `φ` and the words `h ε` are put at the ends
`ε` of the strands. -/
def wordEnds (h : End → List Mark) (φ : List Mark → List Mark) (cs : List τ) (d : Diagram σ) :
    Diagram τ :=
  mk d.ends d.vertices d.caps
    (d.strands.map fun s => (s.1, h s.1 ++ φ s.2.1 ++ h s.2.2, s.2.2)) (d.loops.map φ) cs

variable (h : End → List Mark) (φ : List Mark → List Mark) (cs : List τ)

theorem isOut_wordEnds (d : Diagram σ) (ε : End) : (d.wordEnds h φ cs).isOut ε = d.isOut ε := by
  have e : (d.wordEnds h φ cs).strandInto ε =
      (d.strandInto ε).map fun s => (s.1, h s.1 ++ φ s.2.1 ++ h s.2.2, s.2.2) := by
    unfold strandInto wordEnds
    rw [strands_mk, List.find?_map]
    rfl
  unfold isOut
  rw [e, Option.isSome_map]

theorem boundary_wordEnds (d : Diagram σ) : (d.wordEnds h φ cs).boundary = d.boundary :=
  List.map_congr_left fun _ _ => isOut_wordEnds h φ cs d _

/-- Renaming tangle ends commutes with words at the ends that ignore them. -/
theorem mapEnds_wordEnds (g : End → End) (hg : ∀ ε, h (g ε) = h ε) (d : Diagram σ) :
    (d.wordEnds h φ cs).mapEnds g = (d.mapEnds g).wordEnds h φ cs := by
  simp [mapEnds, wordEnds, setStrands, Function.comp_def, hg]

/-- Joining two strands at a bare end commutes with words at the ends. -/
theorem fuse_wordEnds (happ : ∀ u v, φ (u ++ v) = φ u ++ φ v) {ε : End} (hε : h ε = [])
    (d : Diagram σ) : fuse ε (d.wordEnds h φ cs) = (fuse ε d).wordEnds h φ cs := by
  let G : Strand → Strand := fun s => (s.1, h s.1 ++ φ s.2.1 ++ h s.2.2, s.2.2)
  have hI : (d.wordEnds h φ cs).strandInto ε = (d.strandInto ε).map G := by
    unfold strandInto wordEnds
    rw [strands_mk, List.find?_map]
    rfl
  have hF : (d.wordEnds h φ cs).strandFrom ε = (d.strandFrom ε).map G := by
    unfold strandFrom wordEnds
    rw [strands_mk, List.find?_map]
    rfl
  cases hx : d.strandInto ε with
  | none => rw [fuse_of_strandInto_eq_none hx, fuse_of_strandInto_eq_none (by rw [hI, hx]; rfl)]
  | some x =>
    cases hy : d.strandFrom ε with
    | none => rw [fuse_of_strandFrom_eq_none hy, fuse_of_strandFrom_eq_none (by rw [hF, hy]; rfl)]
    | some y =>
      have hx' : (d.wordEnds h φ cs).strandInto ε = some (G x) := by rw [hI, hx]; rfl
      have hy' : (d.wordEnds h φ cs).strandFrom ε = some (G y) := by rw [hF, hy]; rfl
      have hy1 : y.1 = ε := by simpa using List.find?_some hy
      have hx2 : x.2.2 = ε := by simpa using List.find?_some hx
      have ex : (d.strands.erase x).map G = (d.strands.map G).erase (G x) :=
        map_erase_of_find? G (fun s : Strand => decide (s.2.2 = ε)) d.strands x hx
      by_cases hxy : x = y
      · subst hxy
        rw [fuse_of_eq hx hy, fuse_of_eq hx' hy']
        unfold wordEnds setStrands setLoops
        simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, List.map_cons]
        refine congrArg₂ (fun a b => Diagram.mk _ _ _ a b _) ex.symm (congrArg₂ _ ?_ rfl)
        simp [G, hy1, hx2, hε]
      · have hne : G x ≠ G y := by
          intro e
          have e1 : x.1 = y.1 := (Prod.mk.inj e).1
          have e2 : x.2.2 = y.2.2 := (Prod.mk.inj (Prod.mk.inj e).2).2
          exact hxy (find?_eq_of_cross (fun s : Strand => decide (s.2.2 = ε))
            (fun s : Strand => decide (s.1 = ε)) d.strands x y hx hy
            (decide_eq_true (e1.trans hy1)) (decide_eq_true (e2 ▸ hx2)))
        have ey : ((d.strands.erase x).erase y).map G = ((d.strands.erase x).map G).erase (G y) :=
          map_erase_of_find? G (fun s : Strand => decide (s.1 = ε)) (d.strands.erase x) y
            (find?_erase_of_ne _ d.strands y x hy hxy)
        rw [fuse_of_ne hx hy hxy, fuse_of_ne hx' hy' hne]
        unfold wordEnds setStrands
        simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, List.map_cons]
        refine congrArg (fun a => Diagram.mk _ _ _ a _ _) (congrArg₂ _ ?_ ?_)
        · simp [G, hy1, hx2, hε, happ, List.append_assoc]
        · change ((d.strands.map G).erase (G x)).erase (G y) = _
          rw [← ex, ← ey]

/-- Gluing tangle ends commutes with words at the ends that see no tangle end. -/
theorem contractLast_wordEnds (happ : ∀ u v, φ (u ++ v) = φ u ++ φ v)
    (ht : ∀ i, h (End.tangle i) = []) (n : ℕ) : ∀ (m : ℕ) (d : Diagram σ),
    contractLast n m (d.wordEnds h φ cs) = (contractLast n m d).wordEnds h φ cs
  | 0, _ => rfl
  | m + 1, d => by
    have hm : ∀ (f : ℕ → ℕ) (ε : End), h (End.map f id id ε) = h ε := by
      rintro f (i | ⟨v, l⟩ | c)
      · exact (ht _).trans (ht i).symm
      · rfl
      · rfl
    have hc : ∀ i j, contract i j (d.wordEnds h φ cs) = (contract i j d).wordEnds h φ cs := by
      intro i j
      unfold contract
      rw [isOut_wordEnds, isOut_wordEnds]
      rw [show (d.wordEnds h φ cs).ends = d.ends from rfl]
      split_ifs
      · simp only []
        rw [mapEnds_wordEnds h φ cs _ (hm _), fuse_wordEnds h φ cs happ (ht _),
          mapEnds_wordEnds h φ cs _ (hm _)]
        rfl
      · rfl
    unfold contractLast
    rw [hc, contractLast_wordEnds happ ht n m]

/-- The action of a wiring diagram commutes with words at the ends that see no tangle end. -/
theorem rewire_wordEnds (hnil : φ [] = []) (happ : ∀ u v, φ (u ++ v) = φ u ++ φ v)
    (ht : ∀ i, h (End.tangle i) = []) {ins : List (List Bool)} {out : List Bool}
    (D : WiringDiagram ins out) (d : Diagram σ) :
    rewire D (d.wordEnds h φ cs) = (rewire D d).wordEnds h φ cs := by
  unfold rewire
  rw [boundary_wordEnds]
  split_ifs
  · rw [← contractLast_wordEnds h φ cs happ ht]
    congr 1
    have h1 : ∀ w : List Mark, w.map (Mark.map fun x => x + 0) = w := Mark.map_map_add_zero
    have h2 : ∀ (f : ℕ → ℕ) (ε : End), h (End.map f (· + 0) (· + 0) ε) = h ε := by
      rintro f (i | ⟨v, l⟩ | c)
      · exact (ht _).trans (ht i).symm
      · rfl
      · rfl
    unfold juxt ofWiring wordEnds
    simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, chords_mk, List.length_nil,
      List.map_append, List.map_map, List.nil_append, List.map_replicate, hnil, Function.comp_def,
      h1, h2, ht, List.append_nil]
  · rfl

/-- The frame of a labelling as a diagram with words at the ends. -/
theorem frameWith_eq_wordEnds {n : ℕ} (ψ : Site → List (Fin n)) (d : Diagram σ) :
    d.frameWith ψ = d.wordEnds (fun ε => siteWord ψ (Sum.inr ε))
      (fun w => (w.map Sum.inl).flatMap (siteWord ψ)) (List.replicate n ()) := by
  unfold frameWith wordEnds strandSites
  refine congrArg (fun a => Diagram.mk _ _ _ a _ _) (List.map_congr_left fun s _ => ?_)
  simp [List.flatMap_append, List.flatMap_cons]

/-- Wiring commutes with the frame of a labelling that puts no slot at a tangle end. -/
theorem rewire_frameWith {n : ℕ} {ψ : Site → List (Fin n)}
    (ht : ∀ i, ψ (Sum.inr (End.tangle i)) = []) {ins : List (List Bool)} {out : List Bool}
    (D : WiringDiagram ins out) (d : Diagram σ) :
    rewire D (d.frameWith ψ) = (rewire D d).frameWith ψ := by
  rw [frameWith_eq_wordEnds, frameWith_eq_wordEnds]
  exact rewire_wordEnds _ _ _ rfl (fun u v => by simp [List.flatMap_append])
    (fun i => by simp [siteWord, ht i]) D d

end Diagram

namespace ArrowSpace

open ArrowAlgebra

variable (K : Type*) [Field K] (o : Bool) {σ : Type}

/-- When no slot stands at a tangle end, inserting boxes commutes with wiring diagrams. -/
theorem boxEval_rewire {ι₂ ι₁ : Type} [Fintype ι₂] [Fintype ι₁] (X₂ : ι₂ → Series K 2)
    (X₁ : ι₁ → Series K 1) {ψ : Site → List (BoxSlot ι₂ ι₁)}
    (ht : ∀ i, ψ (Sum.inr (End.tangle i)) = []) {d : Diagram σ} (h : d.IsLabelling ψ)
    {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out) :
    boxEval K o X₂ X₁ ψ (Diagram.rewire D d) =
      fun m => rewire K o D (boxEval K o X₂ X₁ ψ d m) := by
  unfold boxEval
  rw [← rewire_frameWith (fun i => by rw [ht i]; rfl)]
  exact fillSeries_rewire K o (IsLabelling.isFrame (h.map _)) D _

/-- Boxes with the same image in merged slots may be exchanged. -/
theorem boxEval_local {L₂ L₁ M₂ M₁ R₂ R₁ : Type} [Fintype L₂] [Fintype L₁] [Fintype M₂]
    [Fintype M₁] [Fintype R₂] [Fintype R₁] {p l l' : ℕ}
    {X₂ : L₂ → Series K 2} {X₁ : L₁ → Series K 1} {X₂' : M₂ → Series K 2}
    {X₁' : M₁ → Series K 1} (Y₂ : R₂ → Series K 2) (Y₁ : R₁ → Series K 1)
    (e : BoxSlot L₂ L₁ ≃ Fin l) (e' : BoxSlot M₂ M₁ ≃ Fin l')
    {g : Fin p → List (BoxSlot L₂ L₁)} (hg : IsRewiring fun q => (g q).map e)
    {g' : Fin p → List (BoxSlot M₂ M₁)} (hg' : IsRewiring fun q => (g' q).map e')
    (h : rewordSeries K _ hg (boxProd e.toEmbedding X₂ X₁) =
      rewordSeries K _ hg' (boxProd e'.toEmbedding X₂' X₁'))
    {ψ₀ : Site → List (Fin p ⊕ BoxSlot R₂ R₁)} {d : Diagram σ} (hd : d.IsLabelling ψ₀) :
    boxEval K o (Sum.elim X₂ Y₂) (Sum.elim X₁ Y₁)
        (fun x => (ψ₀ x).flatMap (Sum.elim
          (fun q => (g q).map (Sum.map (Prod.map Sum.inl id) Sum.inl))
          fun s => [Sum.map (Prod.map Sum.inr id) Sum.inr s])) d =
      boxEval K o (Sum.elim X₂' Y₂) (Sum.elim X₁' Y₁)
        (fun x => (ψ₀ x).flatMap (Sum.elim
          (fun q => (g' q).map (Sum.map (Prod.map Sum.inl id) Sum.inl))
          fun s => [Sum.map (Prod.map Sum.inr id) Sum.inr s])) d := by
  classical
  set eR := Fintype.equivFin (BoxSlot R₂ R₁)
  have hd0 := (hd.map ((Equiv.sumCongr (Equiv.refl (Fin p)) eR).trans finSumFinEquiv))
  have hF := IsLabelling.isFrame hd0
  -- one side, for either family of local boxes
  have side : ∀ {N₂ N₁ : Type} [Fintype N₂] [Fintype N₁] {k : ℕ} (f : BoxSlot N₂ N₁ ≃ Fin k)
      (Z₂ : N₂ → Series K 2) (Z₁ : N₁ → Series K 1) {u : Fin p → List (BoxSlot N₂ N₁)}
      (hu : IsRewiring fun q => (u q).map f),
      boxEval K o (Sum.elim Z₂ Y₂) (Sum.elim Z₁ Y₁)
        (fun x => (ψ₀ x).flatMap (Sum.elim
          (fun q => (u q).map (Sum.map (Prod.map Sum.inl id) Sum.inl))
          fun s => [Sum.map (Prod.map Sum.inr id) Sum.inr s])) d =
      fillSeries K o ((d.frameWith fun x => (ψ₀ x).map
          ((Equiv.sumCongr (Equiv.refl (Fin p)) eR).trans finSumFinEquiv)).regroup
            (sumRewire (fun q => (u q).map f) fun i : Fin (Fintype.card (BoxSlot R₂ R₁)) => [i]))
        (tensorSeries (boxProd f.toEmbedding Z₂ Z₁) (boxProd eR.toEmbedding Y₂ Y₁)) := by
    intro N₂ N₁ _ _ k f Z₂ Z₁ u hu
    let E : BoxSlot (N₂ ⊕ R₂) (N₁ ⊕ R₁) ≃ Fin (k + Fintype.card (BoxSlot R₂ R₁)) :=
      ((Equiv.sumCongr (Equiv.sumProdDistrib N₂ R₂ (Fin 2)) (Equiv.refl _)).trans
        ((Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr f eR))).trans finSumFinEquiv
    have hψ : d.IsLabelling fun x => (ψ₀ x).flatMap (Sum.elim
        (fun q => (u q).map (Sum.map (Prod.map Sum.inl id) Sum.inl))
        fun s => [Sum.map (Prod.map Sum.inr id) (Sum.inr : R₁ → N₁ ⊕ R₁) s]) := by
      refine ⟨hd.1, ?_⟩
      rw [← List.flatMap_assoc, ← Multiset.coe_bind, hd.2]
      have key : ((List.finRange p).flatMap u).Perm ((List.finRange k).map f.symm) := by
        have := hu.map f.symm
        simpa [List.map_flatMap, List.map_map, Function.comp_def] using this
      have huniv : ((List.finRange k).map f.symm : Multiset (BoxSlot N₂ N₁)) =
          Finset.univ.val := by
        rw [← Finset.map_univ_equiv f.symm, Finset.map_val]
        rfl
      refine Multiset.ext.2 fun z => ?_
      have hnd : ((Finset.univ : Finset (Fin p ⊕ BoxSlot R₂ R₁)).val.bind fun a =>
          ((Sum.elim (fun q => (u q).map (Sum.map (Prod.map Sum.inl id) Sum.inl))
            (fun s => [Sum.map (Prod.map Sum.inr id) (Sum.inr : R₁ → N₁ ⊕ R₁) s]) a :
              List (BoxSlot (N₂ ⊕ R₂) (N₁ ⊕ R₁))) : Multiset _)) =
          (Multiset.ofList ((List.finRange p).flatMap u)).map
              (Sum.map (Prod.map Sum.inl id) Sum.inl) +
            (Finset.univ : Finset (BoxSlot R₂ R₁)).val.map
              (Sum.map (Prod.map Sum.inr id) Sum.inr) := by
        rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum, Multiset.add_bind,
          Multiset.bind_map, Multiset.bind_map]
        simp only [Sum.elim_inl, Sum.elim_inr, Multiset.coe_singleton, Multiset.bind_singleton]
        congr 1
        change (Multiset.ofList (List.finRange p)).bind _ = _
        rw [Multiset.coe_bind, Multiset.map_coe, List.map_flatMap]
      rw [hnd, Multiset.coe_eq_coe.2 key, huniv]
      have hall : ((Finset.univ : Finset (BoxSlot N₂ N₁)).val.map
            (Sum.map (Prod.map Sum.inl id) Sum.inl) +
          (Finset.univ : Finset (BoxSlot R₂ R₁)).val.map
            (Sum.map (Prod.map Sum.inr id) Sum.inr)) =
          (Finset.univ : Finset (BoxSlot (N₂ ⊕ R₂) (N₁ ⊕ R₁))).val := by
        conv_rhs => rw [← Finset.map_univ_equiv ((Equiv.sumSumSumComm _ _ _ _).trans
          (Equiv.sumCongr (Equiv.sumProdDistrib N₂ R₂ (Fin 2)).symm (Equiv.refl _))),
          Finset.map_val, ← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum,
          Multiset.map_add]
        rw [Multiset.map_map, Multiset.map_map]
        congr 1 <;> refine Multiset.map_congr ?_ fun a _ => ?_ <;>
          first | rfl | (rcases a with ⟨a, j⟩ | a <;> rfl)
      rw [hall]
    rw [boxEval_eq K o _ _ hψ E, regroup_frameWith]
    congr 1
    · congr 1
      funext x
      rw [List.map_flatMap, List.flatMap_map]
      refine List.flatMap_congr fun s _ => ?_
      rcases s with q | ⟨r, j⟩ | r <;>
        simp [sumRewire, E, List.map_map, Function.comp_def]
    · refine boxProd_sum f.toEmbedding eR.toEmbedding E.toEmbedding ?_ ?_ ?_ ?_ _ _ _ _ <;>
        intros <;> simp [E]
  rw [side e X₂ X₁ hg, side e' X₂' X₁' hg']
  exact fillSeries_local K o hF hg hg' h _

/-- Two insertions side by side insert both families of boxes. The labelling `ψ` of the
disjoint union restricts to the two labellings. -/
theorem boxEval_juxt {σ : Type} {L₂ L₁ R₂ R₁ : Type} [Fintype L₂] [Fintype L₁] [Fintype R₂]
    [Fintype R₁] (X₂ : L₂ → Series K 2) (X₁ : L₁ → Series K 1) (Y₂ : R₂ → Series K 2)
    (Y₁ : R₁ → Series K 1) {a b : Diagram σ} {ψa : Site → List (BoxSlot L₂ L₁)}
    (ha : a.IsLabelling ψa) {ψb : Site → List (BoxSlot R₂ R₁)} (hb : b.IsLabelling ψb)
    {ψ : Site → List (BoxSlot (L₂ ⊕ R₂) (L₁ ⊕ R₁))} (hψ : (Diagram.juxt a b).IsLabelling ψ)
    (hl : ∀ s ∈ a.strands, ∀ x ∈ strandSites s,
      ψ x = (ψa x).map (Sum.map (Prod.map Sum.inl id) Sum.inl))
    (hl' : ∀ w ∈ a.loops, ∀ x ∈ w,
      ψ (Sum.inl x) = (ψa (Sum.inl x)).map (Sum.map (Prod.map Sum.inl id) Sum.inl))
    (hr : ∀ s ∈ b.strands, ∀ x ∈ strandSites s,
      ψ (Sum.map (Mark.map (· + a.chords.length))
          (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps)) x) =
        (ψb x).map (Sum.map (Prod.map Sum.inr id) Sum.inr))
    (hr' : ∀ w ∈ b.loops, ∀ x ∈ w, ψ (Sum.inl (Mark.map (· + a.chords.length) x)) =
      (ψb (Sum.inl x)).map (Sum.map (Prod.map Sum.inr id) Sum.inr)) :
    boxEval K o (Sum.elim X₂ Y₂) (Sum.elim X₁ Y₁) ψ (Diagram.juxt a b) =
      juxtSeries K o (boxEval K o X₂ X₁ ψa a) (boxEval K o Y₂ Y₁ ψb b) := by
  classical
  set eL := Fintype.equivFin (BoxSlot L₂ L₁) with heL
  set eR := Fintype.equivFin (BoxSlot R₂ R₁) with heR
  let E : BoxSlot (L₂ ⊕ R₂) (L₁ ⊕ R₁) ≃
      Fin (Fintype.card (BoxSlot L₂ L₁) + Fintype.card (BoxSlot R₂ R₁)) :=
    ((Equiv.sumCongr (Equiv.sumProdDistrib L₂ R₂ (Fin 2)) (Equiv.refl _)).trans
      ((Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr eL eR))).trans finSumFinEquiv
  have hE : ∀ l : List (BoxSlot L₂ L₁),
      (l.map (Sum.map (Prod.map Sum.inl id) Sum.inl)).map E = l.map fun s =>
        Fin.castAdd _ (eL s) := fun l => by
    rw [List.map_map]
    exact List.map_congr_left fun s _ => by rcases s with ⟨i, j⟩ | i <;> simp [E]
  have hE' : ∀ l : List (BoxSlot R₂ R₁),
      (l.map (Sum.map (Prod.map Sum.inr id) Sum.inr)).map E = l.map fun s =>
        Fin.natAdd _ (eR s) := fun l => by
    rw [List.map_map]
    exact List.map_congr_left fun s _ => by rcases s with ⟨i, j⟩ | i <;> simp [E]
  rw [boxEval_eq K o _ _ hψ E]
  have hF : (Diagram.juxt a b).frameWith (fun x => (ψ x).map E) =
      Diagram.juxt (a.frameWith fun x => (ψa x).map eL) (b.frameWith fun x => (ψb x).map eR) := by
    have e1 : ∀ x : Site, ψ x = (ψa x).map (Sum.map (Prod.map Sum.inl id) Sum.inl) →
        siteWord (fun x => (ψ x).map E) x = siteWord (fun x => (ψa x).map eL) x := by
      rintro (x | ε) h <;> simp only [siteWord] <;> (try split_ifs with hx) <;>
        first | rfl | (rw [h, hE, List.map_map, List.map_map]; rfl)
    have e2 : ∀ x : Site,
        ψ (Sum.map (Mark.map (· + a.chords.length))
            (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps)) x) =
          (ψb x).map (Sum.map (Prod.map Sum.inr id) Sum.inr) →
        siteWord (fun x => (ψ x).map E) (Sum.map (Mark.map (· + a.chords.length))
            (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps)) x) =
          (siteWord (fun x => (ψb x).map eR) x).map
            (Mark.map (· + Fintype.card (BoxSlot L₂ L₁))) := by
      have hm : ∀ l : List (BoxSlot R₂ R₁),
          ((l.map fun s => Fin.natAdd (Fintype.card (BoxSlot L₂ L₁)) (eR s)).map
              fun i => Mark.over i.1) =
            ((l.map eR).map fun i => Mark.over i.1).map
              (Mark.map (· + Fintype.card (BoxSlot L₂ L₁))) := fun l => by
        simp only [List.map_map]
        exact List.map_congr_left fun s _ => by simp [Mark.map, Nat.add_comm]
      rintro (x | ε) h
      · simp only [Sum.map_inl, siteWord, Mark.map_eq_wen] at h ⊢
        split_ifs with hx
        · rfl
        · rw [h, hE', hm]
      · simp only [Sum.map_inr, siteWord] at h ⊢
        rw [h, hE', hm]
    unfold Diagram.juxt frameWith
    simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, List.map_append,
      List.map_map, List.replicate_add, List.length_replicate]
    refine congrArg₂ (fun u v => Diagram.mk _ _ _ u v _) (congrArg₂ _ ?_ ?_) (congrArg₂ _ ?_ ?_)
    · refine List.map_congr_left fun s hs => ?_
      exact Prod.ext rfl (Prod.ext (List.flatMap_congr fun x hx => e1 x (hl s hs x hx)) rfl)
    · refine List.map_congr_left fun s hs => ?_
      simp only [Function.comp_apply]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      rw [List.map_flatMap, show ∀ (e : End → End) (m : Mark → Mark),
        strandSites (e s.1, s.2.1.map m, e s.2.2) = (strandSites s).map (Sum.map m e) from
          fun e m => by simp [strandSites, List.map_map, Function.comp_def], List.flatMap_map]
      exact List.flatMap_congr fun x hx => e2 x (hr s hs x hx)
    · refine List.map_congr_left fun w hw => ?_
      simp only [List.flatMap_map]
      exact List.flatMap_congr fun x hx => e1 _ (hl' w hw x hx)
    · refine List.map_congr_left fun w hw => ?_
      simp only [Function.comp_apply, List.flatMap_map, List.map_flatMap]
      exact List.flatMap_congr fun x hx => e2 (Sum.inl x) (hr' w hw x hx)
  rw [hF, boxProd_sum eL.toEmbedding eR.toEmbedding E.toEmbedding
    (fun i j => by simp [E]) (fun i => by simp [E]) (fun i j => by simp [E])
    (fun i => by simp [E])]
  exact fillSeries_juxt K o (IsLabelling.isFrame (ha.map eL)) (IsLabelling.isFrame (hb.map eR)) _ _

end ArrowSpace

end WFoamB
