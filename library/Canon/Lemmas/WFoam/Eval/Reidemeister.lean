import Canon.Lemmas.WFoam.Eval.Restrict
import Canon.Lemmas.WFoam.Eval.CrossingEquations
import Canon.Lemmas.WFoam.Eval.Standard

/-!
# Invariance of the value under the Reidemeister moves

With the series `e^{±a}` at the crossings the value of a foam diagram does not change under the
spun first, the second and the third Reidemeister move and when overcrossings commute. In each
case the sites of the move are merged in pairs along the edges, and the two sides are compared
in the algebra of arrow diagrams on the merged slots.

## Main results

* `WFoamB.ArrowSpace.boxEval_congr_sites`, `boxEval_congr_at`.
* `WFoamB.ArrowSpace.value_moveR1s`, `value_moveR2`, `value_moveR3`, `value_moveOC`.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type} {α : Type*}

/-- Two sites that are neighbours, the first coming first exactly when `fst` holds, share their
slots at the first. -/
def mergeAt (a b : Site) (fst : Bool) (ψ : Site → List α) (x : Site) : List α :=
  if x = b then [] else if x = a then (if fst then ψ a ++ ψ b else ψ b ++ ψ a) else ψ x

theorem mergeAt_left {a b : Site} (hne : a ≠ b) (fst : Bool) (ψ : Site → List α) :
    mergeAt a b fst ψ a = if fst then ψ a ++ ψ b else ψ b ++ ψ a := by
  simp [mergeAt, hne]

theorem mergeAt_of_ne {a b x : Site} (ha : x ≠ a) (hb : x ≠ b) (fst : Bool)
    (ψ : Site → List α) : mergeAt a b fst ψ x = ψ x := by
  simp [mergeAt, ha, hb]

theorem map_mergeAt {β : Type*} (g : α → β) (a b : Site) (fst : Bool) (ψ : Site → List α) :
    (fun x => (mergeAt a b fst ψ x).map g) = mergeAt a b fst fun x => (ψ x).map g := by
  funext x
  unfold mergeAt
  split_ifs <;> simp

/-- Merging neighbours keeps the concatenations along every component. -/
theorem Valid.flatMap_mergeAt {d : Diagram σ} (hd : d.Valid) {x y : Mark} (hx : x ≠ Mark.wen)
    (hy : y ≠ Mark.wen) (hne : x ≠ y) {fst : Bool}
    (h : if fst then Before x y d else Before y x d) {β : Type*} (ψ : Site → List α)
    (T : (Site → List α) → Site → List β) (hT : ∀ φ φ' z, φ z = φ' z → T φ z = T φ' z)
    (hpair : ∀ a b, a ≠ Sum.inl Mark.wen → b ≠ Sum.inl Mark.wen → ∀ φ φ',
      φ' a ++ φ' b = φ a ++ φ b → T φ' a ++ T φ' b = T φ a ++ T φ b) :
    ∀ L ∈ d.siteLists,
      L.flatMap (T (mergeAt (Sum.inl x) (Sum.inl y) fst ψ)) = L.flatMap (T ψ) := by
  have hx' : (Sum.inl x : Site) ≠ Sum.inl Mark.wen := fun e => hx (Sum.inl.inj e)
  have hy' : (Sum.inl y : Site) ≠ Sum.inl Mark.wen := fun e => hy (Sum.inl.inj e)
  have hxy : (Sum.inl x : Site) ≠ Sum.inl y := fun e => hne (Sum.inl.inj e)
  cases fst
  · obtain ⟨L, hL, hi⟩ := exists_siteList_of_before h
    exact hd.flatMap_merge hL hi hy' hx'
      (fun z h1 h2 => hT _ _ _ (mergeAt_of_ne h2 h1 _ _))
      (hpair _ _ hy' hx' _ _ (by simp [mergeAt, hxy]))
  · obtain ⟨L, hL, hi⟩ := exists_siteList_of_before h
    exact hd.flatMap_merge hL hi hx' hy'
      (fun z h1 h2 => hT _ _ _ (mergeAt_of_ne h1 h2 _ _))
      (hpair _ _ hx' hy' _ _ (by simp [mergeAt, hxy]))

theorem Valid.frameWith_mergeAt {d : Diagram σ} (hd : d.Valid) {x y : Mark} (hx : x ≠ Mark.wen)
    (hy : y ≠ Mark.wen) (hne : x ≠ y) {fst : Bool}
    (h : if fst then Before x y d else Before y x d) {n : ℕ} (ψ : Site → List (Fin n)) :
    d.frameWith (mergeAt (Sum.inl x) (Sum.inl y) fst ψ) = d.frameWith ψ := by
  have hsw : ∀ (φ : Site → List (Fin n)) z, z ≠ Sum.inl Mark.wen →
      siteWord φ z = (φ z).map fun i => Mark.over i.1 := by
    rintro φ (m | ε) hz
    · simp only [siteWord, if_neg fun e => hz (congrArg Sum.inl e)]
    · rfl
  have key := hd.flatMap_mergeAt hx hy hne h ψ siteWord
    (fun φ φ' z e => by rcases z with m | ε <;> simp [siteWord, e])
    (fun a b ha hb φ φ' e => by
      rw [hsw _ _ ha, hsw _ _ hb, hsw _ _ ha, hsw _ _ hb, ← List.map_append, e, List.map_append])
  unfold frameWith
  refine congrArg₂ (fun u v => Diagram.mk _ _ _ u v _) ?_ ?_
  · exact List.map_congr_left fun s hs => by
      rw [key _ (List.mem_append_left _ (List.mem_map_of_mem hs))]
  · exact List.map_congr_left fun w hw => key _ (List.mem_append_right _ (List.mem_map_of_mem hw))

theorem IsLabelling.mergeAt [Fintype α] {d : Diagram σ} {ψ : Site → List α}
    (hψ : d.IsLabelling ψ) (hd : d.Valid) {x y : Mark} (hx : x ≠ Mark.wen)
    (hy : y ≠ Mark.wen) (hne : x ≠ y) {fst : Bool}
    (h : if fst then Before x y d else Before y x d) :
    d.IsLabelling (Diagram.mergeAt (Sum.inl x) (Sum.inl y) fst ψ) := by
  refine ⟨hψ.1, Eq.trans ?_ hψ.2⟩
  have key := hd.flatMap_mergeAt hx hy hne h ψ
    (fun φ z => if z = Sum.inl Mark.wen then [] else φ z)
    (fun φ φ' z e => by simp only [e]) (fun a b ha hb φ φ' e => by simp [ha, hb, e])
  have conv : ∀ φ : Site → List α, d.sites.flatMap φ =
      d.siteLists.flatten.flatMap fun z => if z = Sum.inl Mark.wen then [] else φ z := by
    intro φ
    rw [sites_eq_filter]
    induction d.siteLists.flatten with
    | nil => rfl
    | cons z l ih =>
      rw [List.filter_cons, List.flatMap_cons, ← ih]
      by_cases hz : z = Sum.inl Mark.wen <;> simp [hz]
  rw [conv, conv, ← List.flatMap_id, List.flatMap_assoc, List.flatMap_assoc]
  exact congrArg _ (List.flatMap_congr fun L hL => key L hL)

/-- A slot stands only at its site. -/
theorem eq_siteOf_of_mem_slotAt {d : Diagram σ} {x : Site}
    {s : BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps)}
    (hs : s ∈ d.slotAt x) : d.siteOf s = x :=
  (d.nodup_slotAt x).2 s hs

theorem slotAt_over {d : Diagram σ} {c : ℕ} (h : c < d.chords.length) :
    d.slotAt (Sum.inl (Mark.over c)) = [Sum.inl (Sum.inl ⟨c, h⟩, 0)] :=
  dif_pos h

theorem slotAt_under {d : Diagram σ} {c : ℕ} (h : c < d.chords.length) :
    d.slotAt (Sum.inl (Mark.under c)) = [Sum.inl (Sum.inl ⟨c, h⟩, 1)] :=
  dif_pos h

theorem swapMarks_eq_swap (x y : Mark) (d : Diagram σ) :
    d.swapMarks x y = d.mapMarks (Equiv.swap x y) := by
  unfold swapMarks
  congr 1

theorem swap_ne_wen {x y : Mark} (hx : x ≠ Mark.wen) (hy : y ≠ Mark.wen) :
    Equiv.swap x y Mark.wen = Mark.wen ∧ ∀ z, z ≠ Mark.wen → Equiv.swap x y z ≠ Mark.wen :=
  ⟨Equiv.swap_apply_of_ne_of_ne hx.symm hy.symm, fun _ hz e => hz ((Equiv.swap x y).injective
    (e.trans (Equiv.swap_apply_of_ne_of_ne hx.symm hy.symm).symm))⟩

end Diagram

namespace ArrowAlgebra

variable {K : Type*} [Field K]

/-- The numbering of the slots of `a` boxes with two slots. -/
def pairSlots (a : ℕ) : BoxSlot (Fin a) Empty ≃ Fin (a * 2) :=
  (Equiv.sumEmpty _ _).trans finProdFinEquiv

theorem boxProd_one' (X : Fin 1 → Series K 2) :
    boxProd (pairSlots 1).toEmbedding X Empty.elim = X 0 := by
  unfold boxProd
  simp only [show (Finset.univ : Finset (Fin 1 ⊕ Empty)) = {Sum.inl 0} by decide,
    Finset.noncommProd_singleton, boxTerm]
  exact (placeSeries_congr _ (by decide) _).trans (placeSeries_id (fun _ _ h => h) _)

theorem boxProd_two' (X : Fin 2 → Series K 2) :
    boxProd (pairSlots 2).toEmbedding X Empty.elim = tensorSeries (X 0) (X 1) := by
  unfold boxProd
  simp only [show (Finset.univ : Finset (Fin 2 ⊕ Empty)) = insert (Sum.inl 0) {Sum.inl 1} by decide]
  rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (by decide), Finset.noncommProd_singleton]
  simp only [boxTerm, tensorSeries]
  exact congrArg₂ (· * ·) (placeSeries_congr _ (by decide) _) (placeSeries_congr _ (by decide) _)

theorem boxProd_three' (X : Fin 3 → Series K 2) :
    boxProd (pairSlots 3).toEmbedding X Empty.elim =
      tensorSeries (tensorSeries (X 0) (X 1)) (X 2) := by
  unfold boxProd
  simp only [show (Finset.univ : Finset (Fin 3 ⊕ Empty)) =
    insert (Sum.inl 0) (insert (Sum.inl 1) {Sum.inl 2}) by decide]
  rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (by decide),
    Finset.noncommProd_insert_of_notMem _ _ _ _ (by decide), Finset.noncommProd_singleton]
  simp only [boxTerm, tensorSeries, map_mul, placeSeries_placeSeries, ← mul_assoc]
  exact congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (placeSeries_congr _ (by decide) _) (placeSeries_congr _ (by decide) _))
    (placeSeries_congr _ (by decide) _)

variable [CharZero K]

/-- The third move on merged slots: on every one of three strands the two passages change
their order. -/
theorem rewordSeries_r3 (S : Fin 3 → Bool) (s : Bool)
    {g g' : Fin 3 → List (Fin (3 * 2))} (hg : IsRewiring g) (hg' : IsRewiring g')
    (h : g = reverseLists S ![[0, 2], [1, 4], [3, 5]])
    (h' : g' = reverseLists S ![[2, 0], [4, 1], [5, 3]]) :
    rewordSeries K g hg (boxProd (pairSlots 3).toEmbedding
        (fun k => crossingSeries K (s != (![S 0 != S 1, S 0 != S 2, S 1 != S 2] k))) Empty.elim) =
      rewordSeries K g' hg' (boxProd (pairSlots 3).toEmbedding
        (fun k => crossingSeries K (s != (![S 0 != S 1, S 0 != S 2, S 1 != S 2] k)))
        Empty.elim) := by
  subst h h'
  have h1 : IsRewiring (![[0, 2], [1, 4], [3, 5]] : Fin 3 → List (Fin (3 * 2))) := by
    unfold IsRewiring; decide
  have h2 : IsRewiring (![[2, 0], [4, 1], [5, 3]] : Fin 3 → List (Fin (3 * 2))) := by
    unfold IsRewiring; decide
  let T : Fin (3 * 2) → Bool := fun i => S (![0, 1, 0, 2, 1, 2] i)
  have hsw : switchSeries K T (boxProd (pairSlots 3).toEmbedding
      (fun _ => crossingSeries K s) Empty.elim) = boxProd (pairSlots 3).toEmbedding
      (fun k => crossingSeries K (s != (![S 0 != S 1, S 0 != S 2, S 1 != S 2] k))) Empty.elim := by
    rw [switchSeries_boxProd]
    congr 1
    · funext k
      rw [switchSeries_crossingSeries]
      fin_cases k <;> rfl
    · funext i
      exact i.elim
  have hT : ∀ q, ∀ i ∈ (![[0, 2], [1, 4], [3, 5]] : Fin 3 → List (Fin (3 * 2))) q, T i = S q := by
    intro q i hi
    fin_cases q <;> simp at hi <;> rcases hi with rfl | rfl <;> rfl
  have hT' : ∀ q, ∀ i ∈ (![[2, 0], [4, 1], [5, 3]] : Fin 3 → List (Fin (3 * 2))) q, T i = S q := by
    intro q i hi
    fin_cases q <;> simp at hi <;> rcases hi with rfl | rfl <;> rfl
  rw [← hsw, ← switchSeries_rewordSeries h1 hT, ← switchSeries_rewordSeries h2 hT']
  congr 1
  rw [boxProd_three']
  have hswap : tensorSeries (tensorSeries (crossingSeries K s) (crossingSeries K s))
      (crossingSeries K s) = placeSeries K ![4, 5, 2, 3, 0, 1] (by decide)
        (tensorSeries (tensorSeries (crossingSeries K s) (crossingSeries K s))
          (crossingSeries K s)) := by
    set R := crossingSeries K s
    have c02 := commute_placeSeries (K := K) ![(0 : Fin 6), 1] (by decide) ![(4 : Fin 6), 5]
      (by decide) (by decide) R R
    have c01 := commute_placeSeries (K := K) ![(0 : Fin 6), 1] (by decide) ![(2 : Fin 6), 3]
      (by decide) (by decide) R R
    have c12 := commute_placeSeries (K := K) ![(2 : Fin 6), 3] (by decide) ![(4 : Fin 6), 5]
      (by decide) (by decide) R R
    have e1 : tensorSeries (tensorSeries R R) R =
        placeSeries K ![(0 : Fin 6), 1] (by decide) R *
          placeSeries K ![(2 : Fin 6), 3] (by decide) R *
            placeSeries K ![(4 : Fin 6), 5] (by decide) R := by
      simp only [tensorSeries, map_mul, placeSeries_placeSeries]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;>
        exact placeSeries_congr _ (by funext i; fin_cases i <;> rfl) _
    conv_rhs => rw [e1, map_mul, map_mul, placeSeries_placeSeries, placeSeries_placeSeries,
      placeSeries_placeSeries]
    refine e1.trans (Eq.trans ?_ (congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (placeSeries_congr (f' := ![(4 : Fin 6), 5]) _ (by decide) R).symm
      (placeSeries_congr (f' := ![(2 : Fin 6), 3]) _ (by decide) R).symm)
      (placeSeries_congr (f' := ![(0 : Fin 6), 1]) _ (by decide) R).symm))
    rw [(c02.mul_left c12).eq, c01.eq, ← mul_assoc]
  have hA := rewordSeries_tensor_three (K := K) ![(0 : Fin 3), 1] ![0, 2] ![1, 2] (by decide)
    (by decide) (by decide) (g₀₁ := ![[0, 2], [1], [3]]) (by unfold IsRewiring; decide) (by decide)
    h1 (by decide) (crossingSeries K s) (crossingSeries K s) (crossingSeries K s)
  have hB := rewordSeries_tensor_three (K := K) ![(1 : Fin 3), 2] ![0, 2] ![0, 1] (by decide)
    (by decide) (by decide) (g₀₁ := ![[2], [0], [1, 3]]) (by unfold IsRewiring; decide) (by decide)
    (g := ![[2, 4], [0, 5], [1, 3]]) (by unfold IsRewiring; decide) (by decide)
    (crossingSeries K s) (crossingSeries K s) (crossingSeries K s)
  refine hA.trans ((yangBaxter_crossing s).trans (hB.symm.trans ?_))
  conv_rhs => rw [hswap, placeSeries_eq_rewordSeries, rewordSeries_rewordSeries]
  congr 2
  decide

/-- The second move on merged slots. -/
theorem rewordSeries_r2 (S : Fin 2 → Bool) (s : Bool)
    {g : Fin 2 → List (Fin (2 * 2))} (hg : IsRewiring g)
    (h : g = reverseLists S ![[0, 2], [1, 3]]) :
    rewordSeries K g hg (boxProd (pairSlots 2).toEmbedding
        (fun k => crossingSeries K ((![s, !s] k) != (S 0 != S 1))) Empty.elim) = 1 := by
  subst h
  have h1 : IsRewiring (![[0, 2], [1, 3]] : Fin 2 → List (Fin (2 * 2))) := by
    unfold IsRewiring; decide
  let T : Fin (2 * 2) → Bool := fun i => S (![0, 1, 0, 1] i)
  have hsw : switchSeries K T (boxProd (pairSlots 2).toEmbedding
      (fun k => crossingSeries K (![s, !s] k)) Empty.elim) = boxProd (pairSlots 2).toEmbedding
      (fun k => crossingSeries K ((![s, !s] k) != (S 0 != S 1))) Empty.elim := by
    rw [switchSeries_boxProd]
    congr 1
    · funext k
      rw [switchSeries_crossingSeries]
      fin_cases k <;> rfl
    · funext i
      exact i.elim
  have hT : ∀ q, ∀ i ∈ (![[0, 2], [1, 3]] : Fin 2 → List (Fin (2 * 2))) q, T i = S q := by
    intro q i hi
    fin_cases q <;> simp at hi <;> rcases hi with rfl | rfl <;> rfl
  rw [← hsw, ← switchSeries_rewordSeries h1 hT, boxProd_two']
  refine (congrArg (switchSeries K S) ?_).trans (switchSeries_one S)
  refine (rewordSeries_tensor_two (fun i : Fin 2 => i) (fun _ _ h => h) (fun i : Fin 2 => i)
    (fun _ _ h => h) h1 (by decide) _ _).trans ?_
  exact (congrArg₂ (· * ·) (placeSeries_id _ _) (placeSeries_id _ _)).trans
    (crossing_mul_crossing_not s)

/-- Overcrossings commute on merged slots. -/
theorem rewordSeries_oc (s : Fin 2 → Bool) {g g' : Fin 3 → List (Fin (2 * 2))}
    (hg : IsRewiring g) (hg' : IsRewiring g') (h : g = ![[0, 2], [1], [3]])
    (h' : g' = ![[2, 0], [1], [3]]) :
    rewordSeries K g hg (boxProd (pairSlots 2).toEmbedding
        (fun k => crossingSeries K (s k)) Empty.elim) =
      rewordSeries K g' hg' (boxProd (pairSlots 2).toEmbedding
        (fun k => crossingSeries K (s k)) Empty.elim) := by
  subst h h'
  rw [boxProd_two']
  have hswap : tensorSeries (crossingSeries K (s 0)) (crossingSeries K (s 1)) =
      placeSeries K ![2, 3, 0, 1] (by decide)
        (tensorSeries (crossingSeries K (s 1)) (crossingSeries K (s 0))) := by
    simp only [tensorSeries, map_mul, placeSeries_placeSeries]
    have c := commute_placeSeries (K := K) ![(0 : Fin 4), 1] (by decide) ![(2 : Fin 4), 3]
      (by decide) (by decide) (crossingSeries K (s 0)) (crossingSeries K (s 1))
    refine (congrArg₂ (· * ·) (placeSeries_congr _ (by decide) _)
      (placeSeries_congr _ (by decide) _)).trans (c.eq.trans
        (congrArg₂ (· * ·) (placeSeries_congr _ (by decide) _)
          (placeSeries_congr _ (by decide) _)))
  have hA := rewordSeries_tensor_two (K := K) ![(0 : Fin 3), 1] (by decide) ![0, 2] (by decide)
    hg (by decide) (crossingSeries K (s 0)) (crossingSeries K (s 1))
  have hB := rewordSeries_tensor_two (K := K) ![(0 : Fin 3), 2] (by decide) ![0, 1] (by decide)
    (g := ![[0, 2], [3], [1]]) (by unfold IsRewiring; decide) (by decide)
    (crossingSeries K (s 1)) (crossingSeries K (s 0))
  refine hA.trans ((commute_crossing_overs (s 0) (s 1)).eq.trans (hB.symm.trans ?_))
  conv_rhs => rw [hswap, placeSeries_eq_rewordSeries, rewordSeries_rewordSeries]
  congr 2
  decide

end ArrowAlgebra

namespace ArrowSpace

open ArrowAlgebra

variable (K : Type*) [Field K] (o : Bool) {σ : Type}

theorem boxEval_mergeAt {ι₂ ι₁ : Type} [Fintype ι₂] [Fintype ι₁] (X₂ : ι₂ → Series K 2)
    (X₁ : ι₁ → Series K 1) {d : Diagram σ} (hd : d.Valid) {x y : Mark} (hx : x ≠ Mark.wen)
    (hy : y ≠ Mark.wen) (hne : x ≠ y) {fst : Bool}
    (h : if fst then Before x y d else Before y x d) (ψ : Site → List (BoxSlot ι₂ ι₁)) :
    boxEval K o X₂ X₁ ψ d =
      boxEval K o X₂ X₁ (mergeAt (Sum.inl x) (Sum.inl y) fst ψ) d :=
  boxEval_congr K o _ _ fun e => by
    rw [map_mergeAt]
    exact (hd.frameWith_mergeAt hx hy hne h _).symm

open Classical in
/-- Some boxes, whose slots stand at a few sites, may be exchanged for boxes with the same image
on the merged slots. -/
theorem boxEval_congr_sites {ι₂ ι₁ L₂ L₁ : Type} [Fintype ι₂] [Fintype ι₁] [Fintype L₂]
    [Fintype L₁] {p l : ℕ} {X₂ X₂' : ι₂ → Series K 2} {X₁ X₁' : ι₁ → Series K 1}
    (f₂ : L₂ ↪ ι₂) (f₁ : L₁ ↪ ι₁) (h₂ : ∀ i, (∀ k, f₂ k ≠ i) → X₂' i = X₂ i)
    (h₁ : ∀ i, (∀ k, f₁ k ≠ i) → X₁' i = X₁ i) (P : Fin p → Site) (e : BoxSlot L₂ L₁ ≃ Fin l)
    {g g' : Fin p → List (BoxSlot L₂ L₁)} {gn gn' : Fin p → List (Fin l)}
    (hg : IsRewiring gn) (hg' : IsRewiring gn') (hgn : ∀ q, gn q = (g q).map e)
    (hgn' : ∀ q, gn' q = (g' q).map e) (hne : ∀ q, g q ≠ [])
    (h : rewordSeries K gn hg
        (boxProd e.toEmbedding (fun k => X₂ (f₂ k)) fun k => X₁ (f₁ k)) =
      rewordSeries K gn' hg'
        (boxProd e.toEmbedding (fun k => X₂' (f₂ k)) fun k => X₁' (f₁ k)))
    {d : Diagram σ} {ψ ψ' : Site → List (BoxSlot ι₂ ι₁)} (hψ : d.IsLabelling ψ)
    (hP₁ : ∀ q, ψ (P q) = (g q).map (Sum.map (Prod.map f₂ id) f₁))
    (hP₂ : ∀ q, ψ' (P q) = (g' q).map (Sum.map (Prod.map f₂ id) f₁))
    (hout : ∀ x, (∀ q, P q ≠ x) → ψ' x = ψ x ∧ (∀ k j, Sum.inl (f₂ k, j) ∉ ψ x) ∧
      ∀ k, Sum.inr (f₁ k) ∉ ψ x) :
    boxEval K o X₂ X₁ ψ d = boxEval K o X₂' X₁' ψ' d := by
  let R₂ := {i : ι₂ // ¬ i ∈ Set.range f₂}
  let R₁ := {i : ι₁ // ¬ i ∈ Set.range f₁}
  let r₂ : L₂ ⊕ R₂ ≃ ι₂ := (Equiv.sumCongr (Equiv.ofInjective f₂ f₂.injective)
    (Equiv.refl R₂)).trans (Equiv.sumCompl fun i => i ∈ Set.range f₂)
  let r₁ : L₁ ⊕ R₁ ≃ ι₁ := (Equiv.sumCongr (Equiv.ofInjective f₁ f₁.injective)
    (Equiv.refl R₁)).trans (Equiv.sumCompl fun i => i ∈ Set.range f₁)
  have he : ∀ (u : Fin p → List (BoxSlot L₂ L₁)) (un : Fin p → List (Fin l)),
      (∀ q, un q = (u q).map e) → IsRewiring un → IsRewiring fun q => (u q).map e :=
    fun u un hu h => by rwa [← funext hu]
  let φ₀ : Site → List (Fin p ⊕ BoxSlot R₂ R₁) := fun x =>
    if hx : ∃ q, P q = x then [Sum.inl hx.choose] else
      (ψ x).filterMap fun s => match
        (Equiv.sumCongr (r₂.prodCongr (Equiv.refl (Fin 2))) r₁).symm s with
        | Sum.inl (Sum.inr i, j) => some (Sum.inr (Sum.inl (i, j)))
        | Sum.inr (Sum.inr i) => some (Sum.inr (Sum.inr i))
        | _ => none
  have hφ : ∀ (u : Fin p → List (BoxSlot L₂ L₁)) (χ : Site → List (BoxSlot ι₂ ι₁)),
      (∀ q, χ (P q) = (u q).map (Sum.map (Prod.map f₂ id) f₁)) →
      (∀ x, (∀ q, P q ≠ x) → χ x = ψ x) →
      ∀ x, χ x = ((φ₀ x).flatMap (Sum.elim
        (fun q => (u q).map (Sum.map (Prod.map Sum.inl id) Sum.inl))
        fun s => [Sum.map (Prod.map Sum.inr id) Sum.inr s])).map
          (Equiv.sumCongr (r₂.prodCongr (Equiv.refl _)) r₁) := by
    intro u χ h1 h2 x
    by_cases hx : ∃ q, P q = x
    · simp only [φ₀, dif_pos hx, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Sum.elim_inl]
      have hq := hx.choose_spec
      conv_lhs => rw [← hq, h1]
      rw [List.map_map]
      refine List.map_congr_left fun z _ => ?_
      rcases z with ⟨k, j⟩ | k <;> rfl
    · rw [h2 x fun q hq => hx ⟨q, hq⟩]
      simp only [φ₀, dif_neg hx]
      obtain ⟨-, hsel₂, hsel₁⟩ := hout x fun q hq => hx ⟨q, hq⟩
      have hiso : ∀ s ∈ ψ x, ∃ t : BoxSlot R₂ R₁,
          (Equiv.sumCongr (r₂.prodCongr (Equiv.refl (Fin 2))) r₁)
            (Sum.map (Prod.map Sum.inr id) Sum.inr t) = s := by
        intro s hs
        obtain ⟨t, rfl⟩ := (Equiv.sumCongr (r₂.prodCongr (Equiv.refl (Fin 2))) r₁).surjective s
        rcases t with ⟨k | i, j⟩ | k | i
        · exact absurd hs (hsel₂ k j)
        · exact ⟨Sum.inl (i, j), rfl⟩
        · exact absurd hs (hsel₁ k)
        · exact ⟨Sum.inr i, rfl⟩
      generalize ψ x = L at hiso ⊢
      induction L with
      | nil => rfl
      | cons s t ih =>
        obtain ⟨z, rfl⟩ := hiso s List.mem_cons_self
        rw [List.filterMap_cons]
        simp only [Equiv.symm_apply_apply]
        rcases z with ⟨i, j⟩ | i <;>
          simp only [Sum.map_inl, Sum.map_inr, Prod.map, id_eq, List.flatMap_cons,
            Sum.elim_inr, List.map_cons, List.cons_append, List.nil_append] <;>
          rw [← ih fun s hs => hiso s (List.mem_cons_of_mem _ hs)]
  refine boxEval_congr_local K o r₂ r₁ (fun i => h₂ _ fun k hk => i.2 ⟨k, hk⟩)
    (fun i => h₁ _ fun k hk => i.2 ⟨k, hk⟩) e (he g gn hgn hg) (he g' gn' hgn' hg') hne ?_ hψ
    (hφ g ψ hP₁ fun _ _ => rfl) (hφ g' ψ' hP₂ fun x hx => (hout x hx).1)
  have ee : ∀ {u u' : Fin p → List (Fin l)} (hu : IsRewiring u) (hu' : IsRewiring u')
      (Y : Series K l), u = u' → rewordSeries K u hu Y = rewordSeries K u' hu' Y := by
    rintro u _ hu hu' Y rfl
    rfl
  exact (ee _ hg _ (funext fun q => (hgn q).symm)).trans
    (h.trans (ee _ hg' _ (funext fun q => (hgn' q).symm)).symm)

/-- Some boxes with two slots, whose slots stand at a few sites, may be exchanged for boxes
with the same image on the merged slots. -/
theorem boxEval_congr_at {ι₂ ι₁ : Type} [Fintype ι₂] [Fintype ι₁] {a p : ℕ}
    {X₂ X₂' : ι₂ → Series K 2} {X₁ : ι₁ → Series K 1} (f₂ : Fin a ↪ ι₂)
    (hX : ∀ i, (∀ k, f₂ k ≠ i) → X₂' i = X₂ i) (P : Fin p → Site)
    {g g' : Fin p → List (Fin a × Fin 2)} {gn gn' : Fin p → List (Fin (a * 2))}
    (hg : IsRewiring gn) (hg' : IsRewiring gn')
    (hgn : ∀ q, gn q = (g q).map finProdFinEquiv)
    (hgn' : ∀ q, gn' q = (g' q).map finProdFinEquiv) (hne : ∀ q, g q ≠ [])
    (h : rewordSeries K gn hg (boxProd (pairSlots a).toEmbedding (fun k => X₂ (f₂ k)) Empty.elim) =
      rewordSeries K gn' hg'
        (boxProd (pairSlots a).toEmbedding (fun k => X₂' (f₂ k)) Empty.elim))
    {d : Diagram σ} {ψ ψ' : Site → List (BoxSlot ι₂ ι₁)} (hψ : d.IsLabelling ψ)
    (hP₁ : ∀ q, ψ (P q) = (g q).map fun s => Sum.inl (f₂ s.1, s.2))
    (hP₂ : ∀ q, ψ' (P q) = (g' q).map fun s => Sum.inl (f₂ s.1, s.2))
    (hout : ∀ x, (∀ q, P q ≠ x) → ψ' x = ψ x ∧ ∀ k j, Sum.inl (f₂ k, j) ∉ ψ x) :
    boxEval K o X₂ X₁ ψ d = boxEval K o X₂' X₁ ψ' d := by
  let f₁ : Empty ↪ ι₁ := ⟨Empty.elim, fun x => x.elim⟩
  have hE : (fun k => X₁ (f₁ k)) = Empty.elim := funext fun k => k.elim
  refine boxEval_congr_sites K o f₂ f₁ hX (fun _ _ => rfl) P (pairSlots a)
    (g := fun q => (g q).map Sum.inl) (g' := fun q => (g' q).map Sum.inl) hg hg'
    (fun q => by rw [hgn, List.map_map]; rfl) (fun q => by rw [hgn', List.map_map]; rfl)
    (fun q => by simpa using hne q) (by rw [hE]; exact h) hψ ?_ ?_
    fun x hx => ⟨(hout x hx).1, (hout x hx).2, fun k => k.elim⟩
  · intro q
    rw [hP₁, List.map_map]
    rfl
  · intro q
    rw [hP₂, List.map_map]
    rfl

variable [CharZero K]

/-- The spun first Reidemeister move keeps the value. -/
theorem value_moveR1s (X : BoxValues K) (hX : ∀ s, X.crossing s = crossingSeries K s)
    {d d' : Diagram Bool} (hd : d.Valid) (h : MoveR1s d d') :
    value K o X d' = value K o X d := by
  obtain ⟨c, hc, hadj, rfl⟩ := h
  rw [crossings, List.mem_range] at hc
  have hw := swap_ne_wen (x := Mark.over c) (y := Mark.under c) (over_ne_wen c) (under_ne_wen c)
  have hxy : Mark.over c ≠ Mark.under c := ArrowFlow.over_ne_under c c
  obtain ⟨B, hord⟩ : ∃ B : Bool,
      if B then Before (Mark.over c) (Mark.under c) d else Before (Mark.under c) (Mark.over c) d :=
    hadj.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  rw [swapMarks_eq_swap, value_mapMarks K o X hw.1 hw.2]
  unfold value
  rw [boxEval_mergeAt K o _ _ hd (over_ne_wen c) (under_ne_wen c) hxy hord,
    boxEval_mergeAt K o _ _ hd (over_ne_wen c) (under_ne_wen c) hxy hord d.slotAt]
  symm
  refine boxEval_congr_at K o (a := 1) (p := 1) (d := d)
    ⟨fun _ => Sum.inl ⟨c, hc⟩, fun i j _ => Subsingleton.elim i j⟩ (fun i _ => rfl)
    (fun _ => Sum.inl (Mark.over c))
    (g := fun _ => if B then [(0, 0), (0, 1)] else [(0, 1), (0, 0)])
    (g' := fun _ => if B then [(0, 1), (0, 0)] else [(0, 0), (0, 1)])
    (gn := fun _ => if B then [0, 1] else [1, 0])
    (gn' := fun _ => if B then [1, 0] else [0, 1])
    (by cases B <;> (unfold IsRewiring; decide)) (by cases B <;> (unfold IsRewiring; decide))
    (fun _ => by cases B <;> decide) (fun _ => by cases B <;> decide)
    (fun _ => by cases B <;> simp) ?_
    (hd.isLabelling_slotAt.mergeAt hd (over_ne_wen c) (under_ne_wen c) hxy hord) ?_ ?_ ?_
  · rw [boxProd_one']
    change rewordSeries K _ _ (X.crossing d.chords[c]) = rewordSeries K _ _ (X.crossing d.chords[c])
    rw [hX]
    cases B
    · exact (rewordSeries_crossing_kink _ _ _).symm
    · exact rewordSeries_crossing_kink _ _ _
  · intro q
    rw [mergeAt_left (fun e => hxy (Sum.inl.inj e)), slotAt_over hc, slotAt_under hc]
    cases B <;> rfl
  · intro q
    rw [mergeAt_left (fun e => hxy (Sum.inl.inj e))]
    simp only [Sum.map_inl, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [slotAt_over hc, slotAt_under hc]
    cases B <;> rfl
  · intro z hz
    by_cases hzy : z = Sum.inl (Mark.under c)
    · simp [mergeAt, hzy]
    · have hzx : z ≠ Sum.inl (Mark.over c) := fun e => hz 0 e.symm
      rw [mergeAt_of_ne hzx hzy, mergeAt_of_ne hzx hzy]
      refine ⟨?_, fun k j hk => ?_⟩
      · rcases z with m | ε
        · rw [Sum.map_inl, Equiv.swap_apply_of_ne_of_ne (fun e => hzx (congrArg Sum.inl e))
            (fun e => hzy (congrArg Sum.inl e))]
        · rfl
      · have he := eq_siteOf_of_mem_slotAt hk
        rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
        · exact hzx he.symm
        · exact hzy he.symm

/-- Overcrossings commute. -/
theorem value_moveOC (X : BoxValues K) (hX : ∀ s, X.crossing s = crossingSeries K s)
    {d d' : Diagram Bool} (hd : d.Valid) (h : MoveOC d d') :
    value K o X d' = value K o X d := by
  obtain ⟨a₀, ha₀, b₀, hb₀, hadj₀, rfl⟩ := h
  -- the crossing met first
  obtain ⟨a, ha, b, hb, hbef, hswap⟩ : ∃ a ∈ crossings d, ∃ b ∈ crossings d,
      Before (Mark.over a) (Mark.over b) d ∧
      d.swapMarks (Mark.over a₀) (Mark.over b₀) =
        d.mapMarks (Equiv.swap (Mark.over a) (Mark.over b)) := by
    rcases hadj₀ with h | h
    · exact ⟨a₀, ha₀, b₀, hb₀, h, swapMarks_eq_swap _ _ _⟩
    · exact ⟨b₀, hb₀, a₀, ha₀, h, by rw [swapMarks_eq_swap, Equiv.swap_comm]⟩
  rw [crossings, List.mem_range] at ha hb
  have hw := swap_ne_wen (x := Mark.over a) (y := Mark.over b) (over_ne_wen a) (over_ne_wen b)
  have hxy : Mark.over a ≠ Mark.over b := hd.ne_of_adjacent (over_ne_wen a) (Or.inl hbef)
  have hab : a ≠ b := fun e => hxy (congrArg Mark.over e)
  have hord : if true = true then Before (Mark.over a) (Mark.over b) d
      else Before (Mark.over b) (Mark.over a) d := hbef
  rw [hswap, value_mapMarks K o X hw.1 hw.2]
  unfold value
  rw [boxEval_mergeAt K o _ _ hd (over_ne_wen a) (over_ne_wen b) hxy hord,
    boxEval_mergeAt K o _ _ hd (over_ne_wen a) (over_ne_wen b) hxy hord d.slotAt]
  symm
  have hfix : ∀ c, Equiv.swap (Mark.over a) (Mark.over b) (Mark.under c) = Mark.under c := fun c =>
    Equiv.swap_apply_of_ne_of_ne (ArrowFlow.over_ne_under a c).symm
      (ArrowFlow.over_ne_under b c).symm
  have hu : ∀ c : ℕ, (Sum.inl (Mark.under c) : Site) ≠ Sum.inl (Mark.over a) ∧
      (Sum.inl (Mark.under c) : Site) ≠ Sum.inl (Mark.over b) := fun c =>
    ⟨fun e => (ArrowFlow.over_ne_under a c).symm (Sum.inl.inj e),
      fun e => (ArrowFlow.over_ne_under b c).symm (Sum.inl.inj e)⟩
  refine boxEval_congr_at K o (a := 2) (p := 3) (d := d)
    ⟨![Sum.inl ⟨a, ha⟩, Sum.inl ⟨b, hb⟩], by
      intro i j; fin_cases i <;> fin_cases j <;> simp [hab, Ne.symm hab]⟩
    (fun i _ => rfl)
    ![Sum.inl (Mark.over a), Sum.inl (Mark.under a), Sum.inl (Mark.under b)]
    (g := ![[(0, 0), (1, 0)], [(0, 1)], [(1, 1)]]) (g' := ![[(1, 0), (0, 0)], [(0, 1)], [(1, 1)]])
    (gn := ![[0, 2], [1], [3]]) (gn' := ![[2, 0], [1], [3]])
    (by unfold IsRewiring; decide) (by unfold IsRewiring; decide) (by decide) (by decide)
    (by decide) ?_ (hd.isLabelling_slotAt.mergeAt hd (over_ne_wen a) (over_ne_wen b) hxy hord)
    ?_ ?_ ?_
  · have e : (fun k => X.two d ((![Sum.inl ⟨a, ha⟩, Sum.inl ⟨b, hb⟩] :
        Fin 2 → Fin d.chords.length ⊕ Fin d.vertices.length) k)) =
        fun k => crossingSeries K (![d.chords[a], d.chords[b]] k) := by
      funext k
      fin_cases k <;> simp [BoxValues.two, hX]
    exact (congrArg _ (congrArg (fun Y => boxProd (pairSlots 2).toEmbedding Y Empty.elim) e)).trans
      ((rewordSeries_oc _ _ _ rfl rfl).trans
        (congrArg _ (congrArg (fun Y => boxProd (pairSlots 2).toEmbedding Y Empty.elim) e)).symm)
  · intro q
    fin_cases q
    · exact (mergeAt_left (fun e => hxy (Sum.inl.inj e)) _ _).trans
        (by rw [slotAt_over ha, slotAt_over hb]; rfl)
    · exact (mergeAt_of_ne (hu a).1 (hu a).2 _ _).trans (slotAt_under ha)
    · exact (mergeAt_of_ne (hu b).1 (hu b).2 _ _).trans (slotAt_under hb)
  · intro q
    fin_cases q
    · refine (mergeAt_left (fun e => hxy (Sum.inl.inj e)) _ _).trans ?_
      simp only [Sum.map_inl, Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [slotAt_over ha, slotAt_over hb]
      rfl
    · refine (mergeAt_of_ne (hu a).1 (hu a).2 _ _).trans ?_
      simp only [Sum.map_inl, hfix]
      exact slotAt_under ha
    · refine (mergeAt_of_ne (hu b).1 (hu b).2 _ _).trans ?_
      simp only [Sum.map_inl, hfix]
      exact slotAt_under hb
  · intro z hz
    by_cases hzy : z = Sum.inl (Mark.over b)
    · simp [mergeAt, hzy]
    · have hzx : z ≠ Sum.inl (Mark.over a) := fun e => hz 0 e.symm
      rw [mergeAt_of_ne hzx hzy, mergeAt_of_ne hzx hzy]
      refine ⟨?_, fun k j hk => ?_⟩
      · rcases z with m | ε
        · rw [Sum.map_inl, Equiv.swap_apply_of_ne_of_ne (fun e => hzx (congrArg Sum.inl e))
            (fun e => hzy (congrArg Sum.inl e))]
        · rfl
      · have he := eq_siteOf_of_mem_slotAt hk
        rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
        · exact hzx he.symm
        · exact hz 1 he
        · exact hzy he.symm
        · exact hz 2 he

/-- The third Reidemeister move keeps the value. -/
theorem value_moveR3 (X : BoxValues K) (hX : ∀ s, X.crossing s = crossingSeries K s)
    {d d' : Diagram Bool} (hd : d.Valid) (h : MoveR3 d d') :
    value K o X d' = value K o X d := by
  obtain ⟨a, ha, b, hb, c, hc, hac, hoo, huo, huu, hs₁, hs₂, rfl⟩ := h
  rw [crossings, List.mem_range] at ha hb hc
  have hab : a ≠ b := fun e => hd.ne_of_adjacent (over_ne_wen a) hoo (congrArg Mark.over e)
  have hbc : b ≠ c := fun e => hd.ne_of_adjacent (under_ne_wen b) huu (congrArg Mark.under e)
  simp only [sgn, List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb,
    List.getD_eq_getElem _ _ hc] at hs₁ hs₂
  have hord : ∀ {x y : Mark}, Adjacent x y d → ∃ B : Bool,
      (if B then Before x y d else Before y x d) ∧ (B = true ↔ Before x y d) := by
    intro x y hxy
    by_cases hb : Before x y d
    · exact ⟨true, hb, by simp [hb]⟩
    · exact ⟨false, hxy.resolve_left hb, by simp [hb]⟩
  obtain ⟨B₀, ho₀, hB₀⟩ := hord hoo
  obtain ⟨B₁, ho₁, hB₁⟩ := hord huo
  obtain ⟨B₂, ho₂, hB₂⟩ := hord huu
  rw [← hB₁, ← hB₂] at hs₁
  rw [← hB₀, ← hB₁] at hs₂
  have n₀ : Mark.over a ≠ Mark.over b := hd.ne_of_adjacent (over_ne_wen a) hoo
  have n₁ : Mark.under a ≠ Mark.over c := (ArrowFlow.over_ne_under c a).symm
  have n₂ : Mark.under b ≠ Mark.under c := hd.ne_of_adjacent (under_ne_wen b) huu
  have no : ∀ {i j : ℕ}, i ≠ j → Mark.over i ≠ Mark.over j := fun hij e =>
    hij (Sum.inl.inj (Sum.inl.inj e))
  have nu : ∀ {i j : ℕ}, i ≠ j → Mark.under i ≠ Mark.under j := fun hij e =>
    hij (Sum.inr.inj (Sum.inl.inj e))
  have nm : ∀ i j : ℕ, Mark.over i ≠ Mark.under j := ArrowFlow.over_ne_under
  have si : ∀ {x y : Mark}, x ≠ y → (Sum.inl x : Site) ≠ Sum.inl y := fun h e => h (Sum.inl.inj e)
  let M : (Site → List (BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps))) →
      Site → List (BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps)) := fun φ =>
    mergeAt (Sum.inl (Mark.under b)) (Sum.inl (Mark.under c)) B₂
      (mergeAt (Sum.inl (Mark.under a)) (Sum.inl (Mark.over c)) B₁
        (mergeAt (Sum.inl (Mark.over a)) (Sum.inl (Mark.over b)) B₀ φ))
  have hM : ∀ φ, boxEval K o (X.two d) (X.one d) φ d =
      boxEval K o (X.two d) (X.one d) (M φ) d := fun φ =>
    ((boxEval_mergeAt K o _ _ hd (over_ne_wen a) (over_ne_wen b) n₀ ho₀ φ).trans
      (boxEval_mergeAt K o _ _ hd (under_ne_wen a) (over_ne_wen c) n₁ ho₁ _)).trans
      (boxEval_mergeAt K o _ _ hd (under_ne_wen b) (under_ne_wen c) n₂ ho₂ _)
  -- the merged slots
  have hM₀ : ∀ φ, M φ (Sum.inl (Mark.over a)) = if B₀
      then φ (Sum.inl (Mark.over a)) ++ φ (Sum.inl (Mark.over b))
      else φ (Sum.inl (Mark.over b)) ++ φ (Sum.inl (Mark.over a)) := fun φ => by
    simp only [M]
    rw [mergeAt_of_ne (si (nm a b)) (si (nm a c)), mergeAt_of_ne (si (nm a a)) (si (no hac)),
      mergeAt_left (si n₀)]
  have hM₁ : ∀ φ, M φ (Sum.inl (Mark.under a)) = if B₁
      then φ (Sum.inl (Mark.under a)) ++ φ (Sum.inl (Mark.over c))
      else φ (Sum.inl (Mark.over c)) ++ φ (Sum.inl (Mark.under a)) := fun φ => by
    simp only [M]
    rw [mergeAt_of_ne (si (nu hab)) (si (nu hac)), mergeAt_left (si n₁),
      mergeAt_of_ne (si (nm a a).symm) (si (nm b a).symm),
      mergeAt_of_ne (si (no hac).symm) (si (no hbc.symm))]
  have hM₂ : ∀ φ, M φ (Sum.inl (Mark.under b)) = if B₂
      then φ (Sum.inl (Mark.under b)) ++ φ (Sum.inl (Mark.under c))
      else φ (Sum.inl (Mark.under c)) ++ φ (Sum.inl (Mark.under b)) := fun φ => by
    simp only [M]
    rw [mergeAt_left (si n₂),
      mergeAt_of_ne (si (nu hab).symm) (si (nm c b).symm),
      mergeAt_of_ne (si (nm a b).symm) (si (nm b b).symm),
      mergeAt_of_ne (si (nu hac).symm) (si (nm c c).symm),
      mergeAt_of_ne (si (nm a c).symm) (si (nm b c).symm)]
  -- the exchange of the passages
  let f : Mark → Mark := fun z => Equiv.swap (Mark.under b) (Mark.under c)
    (Equiv.swap (Mark.under a) (Mark.over c) (Equiv.swap (Mark.over a) (Mark.over b) z))
  have hmm : ∀ (g g' : Mark → Mark) (e : Diagram Bool),
      (e.mapMarks g).mapMarks g' = e.mapMarks (g' ∘ g) := fun g g' e => by
    unfold mapMarks setStrands setLoops
    simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, List.map_map,
      Function.comp_def]
  have hw₀ := swap_ne_wen (over_ne_wen a) (over_ne_wen b)
  have hw₁ := swap_ne_wen (under_ne_wen a) (over_ne_wen c)
  have hw₂ := swap_ne_wen (under_ne_wen b) (under_ne_wen c)
  have hd' : ((d.swapMarks (Mark.over a) (Mark.over b)).swapMarks (Mark.under a)
      (Mark.over c)).swapMarks (Mark.under b) (Mark.under c) = d.mapMarks f := by
    rw [swapMarks_eq_swap, swapMarks_eq_swap, swapMarks_eq_swap, hmm, hmm]
    rfl
  rw [hd', value_mapMarks K o X (f := f) (by simp only [f, hw₀.1, hw₁.1, hw₂.1])
    (fun z hz => hw₂.2 _ (hw₁.2 _ (hw₀.2 _ hz)))]
  unfold value
  rw [hM, hM d.slotAt]
  symm
  have fo₀ : f (Mark.over a) = Mark.over b ∧ f (Mark.over b) = Mark.over a := by
    refine ⟨?_, ?_⟩ <;> simp only [f, Equiv.swap_apply_left, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne (nm b a) (no hbc),
        Equiv.swap_apply_of_ne_of_ne (nm b b) (nm b c)]
    · rw [Equiv.swap_apply_of_ne_of_ne (nm a a) (no hac),
        Equiv.swap_apply_of_ne_of_ne (nm a b) (nm a c)]
  have fo₁ : f (Mark.under a) = Mark.over c ∧ f (Mark.over c) = Mark.under a := by
    refine ⟨?_, ?_⟩ <;> simp only [f]
    · rw [Equiv.swap_apply_of_ne_of_ne (nm a a).symm (nm b a).symm, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (nm c b) (nm c c)]
    · rw [Equiv.swap_apply_of_ne_of_ne (no hac).symm (no hbc.symm), Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (nu hab) (nu hac)]
  have fo₂ : f (Mark.under b) = Mark.under c ∧ f (Mark.under c) = Mark.under b := by
    refine ⟨?_, ?_⟩ <;> simp only [f]
    · rw [Equiv.swap_apply_of_ne_of_ne (nm a b).symm (nm b b).symm,
        Equiv.swap_apply_of_ne_of_ne (nu hab).symm (nm c b).symm, Equiv.swap_apply_left]
    · rw [Equiv.swap_apply_of_ne_of_ne (nm a c).symm (nm b c).symm,
        Equiv.swap_apply_of_ne_of_ne (nu hac).symm (nm c c).symm, Equiv.swap_apply_right]
  let B : Fin 3 → Bool := ![B₀, B₁, B₂]
  have hgn₁ : IsRewiring (reverseLists (fun q => !B q)
      (![[0, 2], [1, 4], [3, 5]] : Fin 3 → List (Fin (3 * 2)))) :=
    IsRewiring.reverseLists (by unfold IsRewiring; decide) _
  have hgn₂ : IsRewiring (reverseLists (fun q => !B q)
      (![[2, 0], [4, 1], [5, 3]] : Fin 3 → List (Fin (3 * 2)))) :=
    IsRewiring.reverseLists (by unfold IsRewiring; decide) _
  have hinj : Function.Injective (![Sum.inl ⟨a, ha⟩, Sum.inl ⟨b, hb⟩, Sum.inl ⟨c, hc⟩] :
      Fin 3 → Fin d.chords.length ⊕ Fin d.vertices.length) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  refine boxEval_congr_at K o (a := 3) (p := 3) (d := d)
    ⟨![Sum.inl ⟨a, ha⟩, Sum.inl ⟨b, hb⟩, Sum.inl ⟨c, hc⟩], hinj⟩
    (fun i _ => rfl)
    ![Sum.inl (Mark.over a), Sum.inl (Mark.under a), Sum.inl (Mark.under b)]
    (g := fun q => if B q then ![[(0, 0), (1, 0)], [(0, 1), (2, 0)], [(1, 1), (2, 1)]] q
      else (![[(0, 0), (1, 0)], [(0, 1), (2, 0)], [(1, 1), (2, 1)]] q).reverse)
    (g' := fun q => if B q then ![[(1, 0), (0, 0)], [(2, 0), (0, 1)], [(2, 1), (1, 1)]] q
      else (![[(1, 0), (0, 0)], [(2, 0), (0, 1)], [(2, 1), (1, 1)]] q).reverse)
    (gn := reverseLists (fun q => !B q) ![[0, 2], [1, 4], [3, 5]])
    (gn' := reverseLists (fun q => !B q) ![[2, 0], [4, 1], [5, 3]])
    hgn₁ hgn₂
    ?_ ?_ ?_ ?_
    (((hd.isLabelling_slotAt.mergeAt hd (over_ne_wen a) (over_ne_wen b) n₀ ho₀).mergeAt hd
      (under_ne_wen a) (over_ne_wen c) n₁ ho₁).mergeAt hd (under_ne_wen b) (under_ne_wen c) n₂ ho₂)
    ?_ ?_ ?_
  · intro q
    fin_cases q <;> simp only [B] <;> cases B₀ <;> cases B₁ <;> cases B₂ <;> decide
  · intro q
    fin_cases q <;> simp only [B] <;> cases B₀ <;> cases B₁ <;> cases B₂ <;> decide
  · intro q
    fin_cases q <;> simp only [B] <;> cases B₀ <;> cases B₁ <;> cases B₂ <;> decide
  · -- the algebra
    obtain ⟨s, hs⟩ : ∃ s : Bool, ∀ k : Fin 3, ![d.chords[a], d.chords[b], d.chords[c]] k =
        (s != (![(!B 0) != (!B 1), (!B 0) != (!B 2), (!B 1) != (!B 2)] k)) := by
      have key : ∀ b₀ b₁ b₂ s₀ s₁ s₂ : Bool, (s₀ = s₁ ↔ (b₁ = true ↔ b₂ = true)) →
          (s₁ = s₂ ↔ (b₀ = true ↔ b₁ = true)) → ∀ k : Fin 3, ![s₀, s₁, s₂] k =
            ((s₀ != ((!b₀) != (!b₁))) != 
              (![(!b₀) != (!b₁), (!b₀) != (!b₂), (!b₁) != (!b₂)] k)) := by
        decide
      exact ⟨_, key B₀ B₁ B₂ _ _ _ hs₁ hs₂⟩
    have e : (fun k => X.two d ((![Sum.inl ⟨a, ha⟩, Sum.inl ⟨b, hb⟩, Sum.inl ⟨c, hc⟩] :
        Fin 3 → Fin d.chords.length ⊕ Fin d.vertices.length) k)) =
        fun k => crossingSeries K (s !=
          (![(!B 0) != (!B 1), (!B 0) != (!B 2), (!B 1) != (!B 2)] k)) := by
      funext k
      rw [← hs]
      fin_cases k <;> simp [BoxValues.two, hX]
    simp only [Function.Embedding.coeFn_mk]
    rw [e]
    exact rewordSeries_r3 (K := K) (fun q => !B q) s hgn₁ hgn₂ rfl rfl
  · intro q
    fin_cases q <;> simp only [B]
    · exact (hM₀ _).trans (by rw [slotAt_over ha, slotAt_over hb]; cases B₀ <;> rfl)
    · exact (hM₁ _).trans (by rw [slotAt_under ha, slotAt_over hc]; cases B₁ <;> rfl)
    · exact (hM₂ _).trans (by rw [slotAt_under hb, slotAt_under hc]; cases B₂ <;> rfl)
  · intro q
    fin_cases q <;> simp only [B]
    · refine (hM₀ _).trans ?_
      simp only [Sum.map_inl, fo₀.1, fo₀.2]
      rw [slotAt_over ha, slotAt_over hb]
      cases B₀ <;> rfl
    · refine (hM₁ _).trans ?_
      simp only [Sum.map_inl, fo₁.1, fo₁.2]
      rw [slotAt_under ha, slotAt_over hc]
      cases B₁ <;> rfl
    · refine (hM₂ _).trans ?_
      simp only [Sum.map_inl, fo₂.1, fo₂.2]
      rw [slotAt_under hb, slotAt_under hc]
      cases B₂ <;> rfl
  · intro z hz
    by_cases h2 : z = Sum.inl (Mark.under c)
    · simp [M, mergeAt, h2]
    have z2 : z ≠ Sum.inl (Mark.under b) := fun e => hz 2 e.symm
    by_cases h1 : z = Sum.inl (Mark.over c)
    · subst h1
      simp only [M]
      rw [mergeAt_of_ne z2 h2, mergeAt_of_ne z2 h2]
      simp [mergeAt]
    have z1 : z ≠ Sum.inl (Mark.under a) := fun e => hz 1 e.symm
    by_cases h0 : z = Sum.inl (Mark.over b)
    · subst h0
      simp only [M]
      rw [mergeAt_of_ne z2 h2, mergeAt_of_ne z2 h2, mergeAt_of_ne z1 h1, mergeAt_of_ne z1 h1]
      simp [mergeAt]
    have z0 : z ≠ Sum.inl (Mark.over a) := fun e => hz 0 e.symm
    simp only [M]
    rw [mergeAt_of_ne z2 h2, mergeAt_of_ne z2 h2, mergeAt_of_ne z1 h1, mergeAt_of_ne z1 h1,
      mergeAt_of_ne z0 h0, mergeAt_of_ne z0 h0]
    refine ⟨?_, fun k j hk => ?_⟩
    · rcases z with m | ε
      · have w : ∀ x, (Sum.inl m : Site) ≠ Sum.inl x → m ≠ x := fun x h e => h (congrArg _ e)
        simp only [Sum.map_inl, f]
        rw [Equiv.swap_apply_of_ne_of_ne (w _ z0) (w _ h0),
          Equiv.swap_apply_of_ne_of_ne (w _ z1) (w _ h1),
          Equiv.swap_apply_of_ne_of_ne (w _ z2) (w _ h2)]
      · rfl
    · have he := eq_siteOf_of_mem_slotAt hk
      fin_cases k <;> rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
      · exact z0 he.symm
      · exact z1 he.symm
      · exact h0 he.symm
      · exact z2 he.symm
      · exact h1 he.symm
      · exact h2 he.symm

/-- The second Reidemeister move keeps the value. -/
theorem value_moveR2 (X : BoxValues K) (hX : ∀ s, X.crossing s = crossingSeries K s)
    {d d' : Diagram Bool} (hd : d.Valid) (h : MoveR2 d d') :
    value K o X d' = value K o X d := by
  obtain ⟨a, ha, b, hb, hs, hoo, huu, rfl⟩ := h
  rw [crossings, List.mem_range] at ha hb
  simp only [sgn, List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at hs
  have hord : ∀ {x y : Mark}, Adjacent x y d → ∃ B : Bool,
      if B then Before x y d else Before y x d :=
    fun hxy => hxy.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  obtain ⟨B₀, ho₀⟩ := hord hoo
  obtain ⟨B₁, ho₁⟩ := hord huu
  have n₀ : Mark.over a ≠ Mark.over b := hd.ne_of_adjacent (over_ne_wen a) hoo
  have n₁ : Mark.under a ≠ Mark.under b := hd.ne_of_adjacent (under_ne_wen a) huu
  have hab : a ≠ b := fun e => n₀ (congrArg Mark.over e)
  have si : ∀ {x y : Mark}, x ≠ y → (Sum.inl x : Site) ≠ Sum.inl y := fun h e => h (Sum.inl.inj e)
  have nm : ∀ i j : ℕ, Mark.over i ≠ Mark.under j := ArrowFlow.over_ne_under
  let M : Site → List (BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps)) :=
    mergeAt (Sum.inl (Mark.under a)) (Sum.inl (Mark.under b)) B₁
      (mergeAt (Sum.inl (Mark.over a)) (Sum.inl (Mark.over b)) B₀ d.slotAt)
  have hM : ∀ (Y : Fin d.chords.length ⊕ Fin d.vertices.length → Series K 2),
      boxEval K o Y (X.one d) d.slotAt d = boxEval K o Y (X.one d) M d := fun Y =>
    (boxEval_mergeAt K o _ _ hd (over_ne_wen a) (over_ne_wen b) n₀ ho₀ d.slotAt).trans
      (boxEval_mergeAt K o _ _ hd (under_ne_wen a) (under_ne_wen b) n₁ ho₁ _)
  rw [value_removeChords K o X hd]
  unfold value
  rw [hM, hM (X.two d)]
  let B : Fin 2 → Bool := ![B₀, B₁]
  have hgn₁ : IsRewiring (reverseLists (fun q => !B q)
      (![[0, 2], [1, 3]] : Fin 2 → List (Fin (2 * 2)))) :=
    IsRewiring.reverseLists (by unfold IsRewiring; decide) _
  have hgn₂ : IsRewiring (reverseLists (fun q => !B q)
      (![[0, 2], [1, 3]] : Fin 2 → List (Fin (2 * 2)))) :=
    IsRewiring.reverseLists (by unfold IsRewiring; decide) _
  have hinj : Function.Injective (![Sum.inl ⟨a, ha⟩, Sum.inl ⟨b, hb⟩] :
      Fin 2 → Fin d.chords.length ⊕ Fin d.vertices.length) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hab, Ne.symm hab]
  symm
  refine boxEval_congr_at K o (a := 2) (p := 2) (d := d)
    ⟨![Sum.inl ⟨a, ha⟩, Sum.inl ⟨b, hb⟩], hinj⟩
    ?_ ![Sum.inl (Mark.over a), Sum.inl (Mark.under a)]
    (g := fun q => if B q then ![[(0, 0), (1, 0)], [(0, 1), (1, 1)]] q
      else (![[(0, 0), (1, 0)], [(0, 1), (1, 1)]] q).reverse)
    (g' := fun q => if B q then ![[(0, 0), (1, 0)], [(0, 1), (1, 1)]] q
      else (![[(0, 0), (1, 0)], [(0, 1), (1, 1)]] q).reverse)
    (gn := reverseLists (fun q => !B q) ![[0, 2], [1, 3]])
    (gn' := reverseLists (fun q => !B q) ![[0, 2], [1, 3]])
    hgn₁ hgn₂
    ?_ ?_ ?_ ?_
    ((hd.isLabelling_slotAt.mergeAt hd (over_ne_wen a) (over_ne_wen b) n₀ ho₀).mergeAt hd
      (under_ne_wen a) (under_ne_wen b) n₁ ho₁) ?_ ?_ ?_
  · intro i hi
    rcases i with u | v
    · exact if_neg fun hu => by
        rcases List.mem_pair.1 hu with e | e
        · exact hi 0 (congrArg Sum.inl (Fin.ext e.symm))
        · exact hi 1 (congrArg Sum.inl (Fin.ext e.symm))
    · rfl
  · intro q
    fin_cases q <;> simp only [B] <;> cases B₀ <;> cases B₁ <;> decide
  · intro q
    fin_cases q <;> simp only [B] <;> cases B₀ <;> cases B₁ <;> decide
  · intro q
    fin_cases q <;> simp only [B] <;> cases B₀ <;> cases B₁ <;> decide
  · -- the algebra
    set s := d.chords[a] != ((!B 0) != (!B 1)) with hsdef
    have e : (fun k => X.two d ((![Sum.inl ⟨a, ha⟩, Sum.inl ⟨b, hb⟩] :
        Fin 2 → Fin d.chords.length ⊕ Fin d.vertices.length) k)) =
        fun k => crossingSeries K ((![s, !s] k) != ((!B 0) != (!B 1))) := by
      funext k
      have key : ∀ b₀ b₁ s₀ s₁ : Bool, s₀ ≠ s₁ → ∀ k : Fin 2,
          (![s₀ != ((!b₀) != (!b₁)), !(s₀ != ((!b₀) != (!b₁)))] k != ((!b₀) != (!b₁))) =
            ![s₀, s₁] k := by
        decide
      have hsk : (![s, !s] k != ((!B 0) != (!B 1))) = ![d.chords[a], d.chords[b]] k :=
        key B₀ B₁ _ _ hs k
      rw [hsk]
      fin_cases k <;> simp [BoxValues.two, hX]
    simp only [Function.Embedding.coeFn_mk]
    rw [e, rewordSeries_r2 (K := K) (fun q => !B q) s _ (by rfl)]
    symm
    refine (congrArg _ (?_ : _ = (1 : Series K (2 * 2)))).trans ?_
    · unfold boxProd
      refine (Finset.noncommProd_eq_pow_card _ _ _ 1 fun u _ => ?_).trans (one_pow _)
      rcases u with u | u
      · fin_cases u <;> simp [boxTerm]
      · exact u.elim
    · refine GradedCompletion.ext fun n => ?_
      rw [component_rewordSeries, GradedCompletion.component_one, GradedCompletion.component_one]
      split_ifs
      · exact reword_one _
      · exact map_zero _
  · intro q
    fin_cases q <;> simp only [B, M]
    · refine (mergeAt_of_ne (si (nm a a)) (si (nm a b)) _ _).trans ?_
      rw [mergeAt_left (si n₀), slotAt_over ha, slotAt_over hb]
      cases B₀ <;> rfl
    · refine (mergeAt_left (si n₁) _ _).trans ?_
      rw [mergeAt_of_ne (si (nm a a).symm) (si (nm b a).symm),
        mergeAt_of_ne (si (nm a b).symm) (si (nm b b).symm), slotAt_under ha, slotAt_under hb]
      cases B₁ <;> rfl
  · intro q
    fin_cases q <;> simp only [B, M]
    · refine (mergeAt_of_ne (si (nm a a)) (si (nm a b)) _ _).trans ?_
      rw [mergeAt_left (si n₀), slotAt_over ha, slotAt_over hb]
      cases B₀ <;> rfl
    · refine (mergeAt_left (si n₁) _ _).trans ?_
      rw [mergeAt_of_ne (si (nm a a).symm) (si (nm b a).symm),
        mergeAt_of_ne (si (nm a b).symm) (si (nm b b).symm), slotAt_under ha, slotAt_under hb]
      cases B₁ <;> rfl
  · intro z hz
    refine ⟨rfl, fun k j hk => ?_⟩
    simp only [M] at hk
    by_cases h1 : z = Sum.inl (Mark.under b)
    · simp [mergeAt, h1] at hk
    have z1 : z ≠ Sum.inl (Mark.under a) := fun e => hz 1 e.symm
    rw [mergeAt_of_ne z1 h1] at hk
    by_cases h0 : z = Sum.inl (Mark.over b)
    · simp [mergeAt, h0] at hk
    have z0 : z ≠ Sum.inl (Mark.over a) := fun e => hz 0 e.symm
    rw [mergeAt_of_ne z0 h0] at hk
    have he := eq_siteOf_of_mem_slotAt hk
    rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
    · exact z0 he.symm
    · exact z1 he.symm
    · exact h0 he.symm
    · exact h1 he.symm

end ArrowSpace

end WFoamB
