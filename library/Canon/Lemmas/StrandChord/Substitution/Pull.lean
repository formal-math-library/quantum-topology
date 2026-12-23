/-
The substitution for chords commutes with cabling.
-/
import Canon.Lemmas.StrandChord.Substitution.Map

/-!
# The substitution for chords and cabling

An element that can take the place of a chord lifts to parallel strands as a chord does, so
putting it in the place of the chords commutes with every cabling map
(`StrandChord.pull_subst`).  Its value at a chord is the element itself
(`StrandChord.subst_chord`).
-/

noncomputable section

namespace StrandChord

open CompletedChordAlgebra GradedCompletion Diagram

variable {R : Type*} [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
  {a : CompletedChordAlgebra R (Fin 2)}

/-- The points on the strands `κ` over the points of `Q`. -/
def pointsOver [Fintype κ] (f : κ → Option ι) (Q : Finset (ι × ℕ)) : Finset (κ × ℕ) :=
  ((Finset.univ : Finset κ) ×ˢ Q.image Prod.snd).filter
    fun w => (f w.1).any fun i => decide ((i, w.2) ∈ Q)

omit [DecidableEq κ] in
/-- A point lies over the points of `Q` when its strand lies over that of a point of `Q` of the
same height. -/
theorem mem_pointsOver [Fintype κ] {f : κ → Option ι} {Q : Finset (ι × ℕ)} {w : κ × ℕ} :
    w ∈ pointsOver f Q ↔ ∃ i, f w.1 = some i ∧ (i, w.2) ∈ Q := by
  unfold pointsOver
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image]
  rcases hf : f w.1 with _ | i
  · simp
  · simp only [Option.any_some, decide_eq_true_eq, Option.some.injEq, exists_eq_left']
    exact ⟨fun h => h.2, fun h => ⟨⟨(i, w.2), h, rfl⟩, h⟩⟩

/-- The map of short strands over a map of strands. -/
def liftMap [Fintype κ] (f : κ → Option ι) (Q : Finset (ι × ℕ)) (w : ↥(pointsOver f Q)) :
    Option ↥Q :=
  (f w.1.1).bind fun i => if h : (i, w.1.2) ∈ Q then some ⟨(i, w.1.2), h⟩ else none

omit [DecidableEq κ] in
/-- Which short strands lie over a given one. -/
theorem liftMap_eq_some [Fintype κ] {f : κ → Option ι} {Q : Finset (ι × ℕ)}
    (w : ↥(pointsOver f Q)) (z : ↥Q) :
    liftMap f Q w = some z ↔ f w.1.1 = some z.1.1 ∧ w.1.2 = z.1.2 := by
  unfold liftMap
  rcases hf : f w.1.1 with _ | i
  · simp
  · simp only [Option.bind_some, Option.some.injEq]
    by_cases h : (i, w.1.2) ∈ Q
    · rw [dif_pos h, Option.some_inj, Subtype.ext_iff, Prod.ext_iff]
    · rw [dif_neg h]
      exact iff_of_false (by simp) fun ⟨h1, h2⟩ => h (by rw [h1, h2]; exact z.2)

/-- Cabling the product of the copies gives the sum, over the raw chord sets lying over the
chords, of the products of the copies. -/
theorem pull_liftMap_substProd [Fintype κ] (h : IsChordValue a) (f : κ → Option ι)
    (Q : Finset (ι × ℕ)) {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T)
    (hQ : Raw.points T ⊆ Q) :
    pull R (liftMap f Q) (substProd a Q T) =
      ∑ T' ∈ rawLifts f T, substProd a (pointsOver f Q) T' := by
  induction T using Finset.induction_on with
  | empty => rw [substProd_empty, map_one, rawLifts_empty, Finset.sum_singleton, substProd_empty]
  | insert c T hc ih =>
    have hT' := hT.subset (Finset.subset_insert c T)
    rw [Raw.points_insert] at hQ
    obtain ⟨hcQ, hTQ⟩ := Finset.union_subset_iff.mp hQ
    induction c using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := fun e => hT.1 _ (Finset.mem_insert_self _ _) (Sym2.mk_isDiag_iff.mpr e)
      have hx : x ∈ Q := hcQ (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y))
      have hy : y ∈ Q := hcQ (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y))
      have hxT : ∀ z ∈ Raw.points T, z ≠ x ∧ z ≠ y := fun z hz => by
        obtain ⟨d, hd, hzd⟩ := Raw.mem_points.mp hz
        have hdis := hT.2 d (Finset.mem_insert_of_mem hd) _ (Finset.mem_insert_self _ _)
          (fun e => hc (e ▸ hd))
        have hnot := Finset.disjoint_left.mp hdis (Sym2.mem_toFinset.mpr hzd)
        exact ⟨fun e => hnot (Sym2.mem_toFinset.mpr (e ▸ Sym2.mem_mk_left x y)),
          fun e => hnot (Sym2.mem_toFinset.mpr (e ▸ Sym2.mem_mk_right x y))⟩
      let g : ↥(pointsOver f Q) → Option (Fin 2) := fun w =>
        if f w.1.1 = some x.1 ∧ w.1.2 = x.2 then some 0
        else if f w.1.1 = some y.1 ∧ w.1.2 = y.2 then some 1 else none
      have hg : (fun w => (liftMap f Q w).bind fun z : ↥Q => pairOn x y z.1) = g := by
        funext w
        rcases hw : liftMap f Q w with _ | z
        · have hn : ∀ u : ↥Q, ¬(f w.1.1 = some u.1.1 ∧ w.1.2 = u.1.2) := fun u hu => by
            simp [(liftMap_eq_some w u).mpr hu] at hw
          simp [g, hn ⟨x, hx⟩, hn ⟨y, hy⟩]
        · obtain ⟨h1, h2⟩ := (liftMap_eq_some w z).mp hw
          have hiff : ∀ v : ι × ℕ, z.1 = v ↔ (f w.1.1 = some v.1 ∧ w.1.2 = v.2) := fun v => by
            rw [h1, h2, Option.some_inj, Prod.ext_iff]
          simp [g, pairOn, hiff]
      have hm : ∀ {v : ι × ℕ}, v ∈ Q → ∀ {k : κ}, f k = some v.1 → (k, v.2) ∈ pointsOver f Q :=
        fun {v} hv {k} hk => mem_pointsOver.mpr ⟨v.1, hk, hv⟩
      have hsum : ∀ (v : ι × ℕ), v ∈ Q → ∀ (F : κ × ℕ → CompletedChordAlgebra R ↥(pointsOver f Q)),
          ∑ w ∈ Finset.univ.filter (fun w : ↥(pointsOver f Q) =>
              f w.1.1 = some v.1 ∧ w.1.2 = v.2), F w.1 =
            ∑ k ∈ Finset.univ.filter (fun k => f k = some v.1), F (k, v.2) := by
        intro v hv F
        refine Finset.sum_bij (fun w _ => w.1.1) ?_ ?_ ?_ ?_
        · intro w hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩
        · intro w hw w' hw' e
          exact Subtype.ext (Prod.ext e ((Finset.mem_filter.mp hw).2.2.trans
            (Finset.mem_filter.mp hw').2.2.symm))
        · intro k hk
          exact ⟨⟨(k, v.2), hm hv (Finset.mem_filter.mp hk).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2, rfl⟩, rfl⟩
        · intro w hw
          exact congrArg F (Prod.ext rfl (Finset.mem_filter.mp hw).2.2)
      have f0 : (Finset.univ.filter fun w => g w = some 0) =
          Finset.univ.filter fun w : ↥(pointsOver f Q) => f w.1.1 = some x.1 ∧ w.1.2 = x.2 := by
        ext w
        by_cases h1 : f w.1.1 = some x.1 ∧ w.1.2 = x.2
        · have hgw : g w = some 0 := if_pos h1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hgw]
          exact iff_of_true trivial h1
        · by_cases h2 : f w.1.1 = some y.1 ∧ w.1.2 = y.2 <;> simp [g, h1, h2]
      have f1 : (Finset.univ.filter fun w => g w = some 1) =
          Finset.univ.filter fun w : ↥(pointsOver f Q) => f w.1.1 = some y.1 ∧ w.1.2 = y.2 := by
        ext w
        by_cases h1 : f w.1.1 = some x.1 ∧ w.1.2 = x.2
        · have hne : ¬(f w.1.1 = some y.1 ∧ w.1.2 = y.2) := fun h2 => hxy (Prod.ext
            (Option.some_injective ι (h1.1.symm.trans h2.1)) (h1.2.symm.trans h2.2))
          have hgw : g w = some 0 := if_pos h1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hgw]
          exact iff_of_false (by decide) hne
        · by_cases h2 : f w.1.1 = some y.1 ∧ w.1.2 = y.2
          · have hgw : g w = some 1 := (if_neg h1).trans (if_pos h2)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hgw]
            exact iff_of_true trivial h2
          · simp [g, h1, h2]
      have hval : ∀ u v : ↥(pointsOver f Q),
          pull R (pairOn u v) a = place a (pointsOver f Q) s(u.1, v.1) := fun u v => by
        rw [place_mk h]
        refine congrArg (fun k => pull R k a) ?_
        funext z
        unfold pairOn
        simp only [Subtype.ext_iff]
      have hsingle : pull R (liftMap f Q) (place a Q s(x, y)) =
          ∑ T₁ ∈ rawLifts f {s(x, y)}, substProd a (pointsOver f Q) T₁ := by
        rw [place_mk h, pull_pull, hg, h.pull_eq_sum g, f0, f1, sum_rawLifts_singleton f hxy]
        simp only [hval]
        rw [hsum x hx fun u => ∑ v ∈ Finset.univ.filter (fun w : ↥(pointsOver f Q) =>
            f w.1.1 = some y.1 ∧ w.1.2 = y.2), place a (pointsOver f Q) s(u, v.1)]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hsum y hy fun v => place a (pointsOver f Q) s((k, x.2), v)]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hne : ((k, x.2) : κ × ℕ) ≠ (l, y.2) := fun e => hxy (Prod.ext
          (Option.some_injective ι (((Finset.mem_filter.mp hk).2.symm.trans
            (by rw [(Prod.mk.inj e).1])).trans (Finset.mem_filter.mp hl).2))
          (Prod.mk.inj e).2)
        rw [substProd_singleton _ hne]
      rw [substProd_insert Q hc hT, map_mul, hsingle, ih hT' hTQ,
        ← Finset.singleton_union, sum_rawLifts_union f (Finset.disjoint_singleton_left.mpr hc),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun T₁ h₁ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T₂ h₂ => ?_
      have hd : Disjoint (Raw.points T₁) (Raw.points T₂) := by
        rw [Finset.disjoint_left]
        intro z hz hz'
        obtain ⟨i, hi, hi'⟩ := exists_of_mem_points_rawLifts f h₁ hz
        obtain ⟨j, hj, hj'⟩ := exists_of_mem_points_rawLifts f h₂ hz'
        rw [Option.some_injective ι (hj.symm.trans hi)] at hj'
        rw [Raw.points_singleton] at hi'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
        rcases hi' with e | e
        · exact (hxT _ hj').1 e
        · exact (hxT _ hj').2 e
      have hv1 := isValid_of_mem_rawLifts f (Raw.isValid_singleton hxy) h₁
      have hv2 := isValid_of_mem_rawLifts f hT' h₂
      refine (substProd_union _ ?_ (hv1.union hv2 hd)).symm
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      induction d using Sym2.ind with
      | _ u v =>
        exact Finset.disjoint_left.mp hd (Raw.mem_points.mpr ⟨_, hd1, Sym2.mem_mk_left u v⟩)
          (Raw.mem_points.mpr ⟨_, hd2, Sym2.mem_mk_left u v⟩)

/-- **Cabling the value of a raw chord set** gives the sum of the values of the raw chord sets
lying over it. -/
theorem pull_substRaw [Fintype κ] (h : IsChordValue a) (f : κ → Option ι)
    {S : Finset (Sym2 (ι × ℕ))} (hS : Raw.IsValid S) :
    pull R f (substRaw a S) = ∑ S' ∈ rawLifts f S, substRaw a S' := by
  unfold substRaw
  rw [pull_glue R Subtype.val_injective
      (p' := fun w : ↥(pointsOver f (Raw.points S)) => w.1) Subtype.val_injective
      (r' := fun _ => false) (f := liftMap f (Raw.points S)) ?_ ?_,
    pull_liftMap_substProd h f _ hS Finset.Subset.rfl, map_sum]
  · refine Finset.sum_congr rfl fun S' hS' => glue_substProd h
      (isValid_of_mem_rawLifts f hS hS') fun z hz => ?_
    obtain ⟨i, hi, hi'⟩ := exists_of_mem_points_rawLifts f hS' hz
    exact mem_pointsOver.mpr ⟨i, hi, hi'⟩
  · intro w z hw
    obtain ⟨h1, h2⟩ := (liftMap_eq_some w z).mp hw
    exact ⟨h1, h2, rfl⟩
  · intro z k hk
    exact ⟨⟨(k, z.1.2), mem_pointsOver.mpr ⟨z.1.1, hk, z.2⟩⟩,
      (liftMap_eq_some _ z).mpr ⟨hk, rfl⟩, rfl⟩

/-- **The substitution commutes with cabling.** -/
theorem pull_subst [Fintype κ] (h : IsChordValue a) (f : κ → Option ι)
    (x : CompletedChordAlgebra R ι) : pull R f (subst h x) = subst h (pull R f x) := by
  have hlin : ∀ y : ChordAlgebra R ι,
      pull R f (substLin h y) = substLin h (ChordAlgebra.pull R f y) := by
    intro y
    have hy : y ∈ Submodule.span R (Set.range (ChordAlgebra.of R ι)) := by
      rw [ChordAlgebra.span_range_of]; exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, rfl⟩ := hy
      rw [substLin_of, pull_substRaw h f D.isValid_chords, ChordAlgebra.pull_of,
        sum_map_lifts, map_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [substLin_of, substRaw_ofRaw h (isValid_of_mem_rawLifts f D.isValid_chords hS)]
    | zero => simp
    | add u v _ _ hu hv => simp only [map_add, hu, hv]
    | smul c u _ hu => simp only [map_smul, hu]
  refine GradedCompletion.ext fun d => ?_
  rw [component_pull, component_subst, component_subst, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [component_pull, ← hlin, component_pull]

/-- **The substitution sends a chord to `a`.** -/
theorem subst_chord (h : IsChordValue a) :
    subst h (ofDiagram R (Diagram.chord (0 : Fin 2) 1)) = a := by
  have h01 : ((0 : Fin 2), 0) ≠ ((1 : Fin 2), 0) := by decide
  rw [subst_ofDiagram, Diagram.chords_chord (show (0 : Fin 2) ≠ 1 by decide)]
  set S : Finset (Sym2 (Fin 2 × ℕ)) := {s(((0 : Fin 2), 0), ((1 : Fin 2), 0))} with hSdef
  have hmem : ∀ i : Fin 2, (i, 0) ∈ Raw.points S := fun i => by
    rw [hSdef, Raw.points_singleton]
    fin_cases i <;> simp
  let e : Fin 2 → ↥(Raw.points S) := fun i => ⟨(i, 0), hmem i⟩
  have hf : ∀ w i, pairOn ((0 : Fin 2), 0) ((1 : Fin 2), 0) (w : ↥(Raw.points S)).1 = some i ↔
      e i = w := fun w i => by
    rw [pairOn_eq_some_iff h01]
    fin_cases i <;> simp [e, Subtype.ext_iff]
  unfold substRaw
  rw [substProd_singleton _ h01, place_mk h]
  rw [glue_pull_of_injective hf Subtype.val_injective]
  exact glue_self R (fun _ : Fin 2 => 0) a

/-- The substitution sends the chord of two strands to the copy of `a` on them. -/
theorem subst_chord_of_ne [Fintype ι] (h : IsChordValue a) {i j : ι} (hij : i ≠ j) :
    subst h (ofDiagram R (Diagram.chord i j)) = pull R (pairOn i j) a := by
  have e : pull R (pairOn i j) (ofDiagram R (Diagram.chord (0 : Fin 2) 1)) =
      ofDiagram R (Diagram.chord i j) := by
    refine GradedCompletion.ext fun d => ?_
    rw [component_pull, component_ofDiagram, component_ofDiagram, apply_ite
      (ChordAlgebra.pull R (pairOn i j)), map_zero, Diagram.degree_chord, Diagram.degree_chord]
    refine if_congr Iff.rfl ?_ rfl
    rw [ChordAlgebra.pull_of_chord R (pairOn i j) (show (0 : Fin 2) ≠ 1 by decide)]
    have f0 : (Finset.univ.filter fun b => pairOn i j b = some 0) = {i} := by
      ext b
      simp [pairOn_eq_some_iff hij, eq_comm]
    have f1 : (Finset.univ.filter fun b => pairOn i j b = some 1) = {j} := by
      ext b
      simp [pairOn_eq_some_iff hij, eq_comm]
    rw [f0, f1, Finset.sum_singleton, Finset.sum_singleton]
  rw [← e, ← pull_subst h, subst_chord h]

end StrandChord
