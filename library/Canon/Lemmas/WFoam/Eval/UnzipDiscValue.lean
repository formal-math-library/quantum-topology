import Canon.Lemmas.WFoam.Eval.UnzipDiscBoxes
import Canon.Lemmas.WFoam.Eval.UnzipUnitary
import Canon.Lemmas.WFoam.StrandMap.CableSwitch
import Canon.Lemmas.WFoam.Eval.Standard

/-!
# The value commutes with the unzip of a capped edge without marks

On a capped edge with nothing on it, the unzip of the value puts the series of the vertex below
the cabled series of the cap; by the cap equation this is the series of two caps, up to
combinations that die at the caps.

## Main results

* `WFoamB.ArrowAlgebra.IsCapSeries.equation_false`: the cap equation at a negative vertex.
* `WFoamB.ArrowSpace.value_discUnzipFrom`.
-/

namespace WFoamB

open Diagram

namespace ArrowAlgebra

variable {K : Type*} [Field K] {n : ℕ}

/-- The sign by tails keeps what caps kill. -/
theorem tailSign_mem_capKilled (S : Fin n → Bool) {x : ArrowAlgebra K n}
    (hx : x ∈ capKilled K n) : tailSign K S x ∈ capKilled K n := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  | mem x hx =>
    obtain ⟨D, j, u, a, hD, rfl⟩ := hx
    rw [tailSign_of]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, j, u, a, hD, rfl⟩)

/-- What caps kill is spanned by combinations with a head at the top of a strand. -/
theorem capKilled_le_iSup_headAt : capKilled K n ≤ ⨆ j, headAt K true j := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨D, j, u, a, hD, rfl⟩
  exact Submodule.mem_iSup_of_mem j (Submodule.subset_span ⟨D, a, by simp [hD], rfl⟩)

/-- Drawn next to other strands, what caps kill has heads at the tops of these strands. -/
theorem tensor_mem_iSup_headAt {q : ℕ} {x : ArrowAlgebra K n} (hx : x ∈ capKilled K n)
    (y : ArrowAlgebra K q) :
    tensor K x y ∈ ⨆ j : Fin n, headAt K true (Fin.castAdd q j) := by
  refine Submodule.iSup_induction _ (motive := fun x =>
    tensor K x y ∈ ⨆ j : Fin n, headAt K true (Fin.castAdd q j)) (capKilled_le_iSup_headAt hx)
    (fun j z hz => ?_) (by simp) fun a b ha hb => by simpa using add_mem ha hb
  rw [tensor_apply, (commute_placeHom (Fin.castAdd q) (Fin.castAdd_injective n q) (Fin.natAdd n)
    (Fin.natAdd_injective q n) (fun i k e => by simp [Fin.ext_iff] at e; omega) z y).eq]
  exact Submodule.mem_iSup_of_mem j (mul_mem_headAt (top := true) _ (placeHom_mem_headAt _ _ hz))

variable [CharZero K]

/-- The cap equation at a negative vertex: the series of the cap is then the one whose sign by
tails satisfies the equation with the series of the positive vertex. -/
theorem IsCapSeries.equation_false {V : Series K 2} {C : Series K 1}
    (h : IsCapSeries V (tailSignSeries K (fun _ => true) C)) (d : ℕ) :
    GradedCompletion.component (degreePart K 2) d
      (tailSignSeries K (fun _ => true) V * cableSeries K (fun _ : Fin 2 => (0 : Fin 1)) C -
        placeSeries K ![0] (by decide) C * placeSeries K ![1] (by decide) C) ∈ capKilled K 2 := by
  have e := tailSign_mem_capKilled (fun _ => true) (h.equation d)
  rw [← component_tailSignSeries, map_sub, map_mul, map_mul, cableSeries_tailSignSeries,
    tailSignSeries_tailSignSeries, tailSignSeries_placeSeries, tailSignSeries_placeSeries,
    show ((fun _ : Fin 2 => true) ∘ ![0]) = fun _ : Fin 1 => true from rfl,
    show ((fun _ : Fin 2 => true) ∘ ![1]) = fun _ : Fin 1 => true from rfl,
    tailSignSeries_tailSignSeries] at e
  exact e

end ArrowAlgebra

namespace ArrowSpace

open ArrowAlgebra StrandDiagram

variable {K : Type*} [Field K] (o : Bool) {σ : Type} {r : ℕ}

/-- Series on two slots that stop at caps may be changed by what caps kill. -/
theorem fillSeries_tensorSeries_congr {G : Diagram Unit} (hG : G.IsFrame (2 + r))
    (hcap : ∀ j : Fin 2, ∃ s ∈ G.strands, ∃ k, s.2.2 = End.cap k ∧
      s.2.1.getLast? = some (Mark.over (Fin.castAdd r j).1))
    {A B : Series K 2}
    (h : ∀ d, GradedCompletion.component (degreePart K 2) d (A - B) ∈ capKilled K 2)
    (R : Series K r) :
    fillSeries K o G (tensorSeries A R) = fillSeries K o G (tensorSeries B R) := by
  funext d
  rw [fillSeries, fillSeries, component_tensorSeries, component_tensorSeries, ← sub_eq_zero,
    ← map_sub, ← Finset.sum_sub_distrib, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  have hm := h p.1
  rw [map_sub] at hm
  rw [← LinearMap.sub_apply, ← map_sub]
  refine Submodule.iSup_induction _ (motive := fun x => fill K o G x = 0)
    (tensor_mem_iSup_headAt hm (GradedCompletion.component (degreePart K r) p.2 R))
    (fun j z hz => ?_) (map_zero _) fun a b ha hb => by rw [map_add, ha, hb, add_zero]
  obtain ⟨s, hs, k, hk, hlast⟩ := hcap j
  exact fill_eq_zero_of_mem_headAt K o (top := true) hG hs ⟨hk, hlast⟩ hz

/-- The copies of the slots of a vertex, its cap and the rest: the cap slot gets the slot `2` on
the outer and `3` on the inner edge. -/
private def discCopy (inner : Bool) : Fin (2 + 1 + r) → Fin (2 + 2 + r) :=
  Fin.addCases (fun i => Fin.castAdd r ((if inner then ![0, 1, 3] else ![0, 1, 2]) i))
    fun i => Fin.natAdd (2 + 2) i

private theorem discCopy_fibre (i : Fin (2 + 1 + r)) (j : Fin (2 + 2 + r)) :
    Fin.addCases (fun i => Fin.castAdd r
      ((Fin.addCases (fun j => Fin.castAdd 1 j) (fun _ => Fin.natAdd 2 0) :
        Fin (2 + 2) → Fin (2 + 1)) i)) (fun i => Fin.natAdd (2 + 1) i) j = i ↔
      j = discCopy true i ∨ j = discCopy false i := by
  have core : ∀ (i : Fin (2 + 1)) (j : Fin (2 + 2)),
      (Fin.addCases (fun j => Fin.castAdd 1 j) (fun _ => Fin.natAdd 2 0) :
        Fin (2 + 2) → Fin (2 + 1)) j = i ↔
      j = (![0, 1, 3] : Fin (2 + 1) → Fin (2 + 2)) i ∨
        j = (![0, 1, 2] : Fin (2 + 1) → Fin (2 + 2)) i := by decide
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [discCopy, Fin.addCases_left, Fin.addCases_right, Bool.false_eq_true, if_false,
      if_true]
  · simp only [Fin.castAdd_inj]
    exact core i j
  all_goals simp [Fin.ext_iff] <;> omega

/-- **The unzip of a capped edge joins the vertex to the cabled cap.** -/
theorem aux_discUnzip_cable {d : Diagram σ} (hd : d.HasSkeleton) {v c : ℕ}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, [], End.cap c))
    (hu : DiscUnzippable v c d) {φ : Site → List (Fin (2 + 1 + r))}
    {ψ : Site → List (Fin (2 + r))} {χ : Site → List (Fin r)}
    (hv2 : φ (Sum.inr (End.leg v 2)) = [Fin.castAdd r 0])
    (hv1 : φ (Sum.inr (End.leg v 1)) = [Fin.castAdd r 1])
    (hvc : φ (Sum.inr (End.cap c)) = [Fin.castAdd r 2])
    (hv0 : φ (Sum.inr (End.leg v 0)) = [])
    (hn : ψ (Sum.inr (End.cap d.caps)) = [Fin.castAdd r 0])
    (hc : ψ (Sum.inr (End.cap c)) = [Fin.castAdd r 1])
    (he : ∀ e, Away v c d.caps e → φ (Sum.inr e) = (χ (Sum.inr e)).map (Fin.natAdd (2 + 1)) ∧
      ψ (Sum.inr (End.map id (shiftDown [v]) id e)) = (χ (Sum.inr e)).map (Fin.natAdd 2))
    (hm : ∀ x, φ (Sum.inl x) = (χ (Sum.inl x)).map (Fin.natAdd (2 + 1)) ∧
      ψ (Sum.inl x) = (χ (Sum.inl x)).map (Fin.natAdd 2))
    (hF : (d.frameWith φ).IsFrame (2 + 1 + r))
    (hG : ((discUnzipWith v c [] [] d).frameWith ψ).IsFrame (2 + r))
    (V : Series K 2) (C : Series K 1) (R : Series K r) (m : ℕ) :
    aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg v 0))))
        (fillSeries K o (d.frameWith φ) (tensorSeries (tensorSeries V C) R) m) =
      fillSeries K o ((discUnzipWith v c [] [] d).frameWith ψ)
        (tensorSeries (V * cableSeries K (fun _ : Fin 2 => (0 : Fin 1)) C) R) m := by
  classical
  set g : Fin (2 + r) → List (Fin (2 + 2 + r)) := sumRewire (mergeRewire 2) fun i => [i]
  have hg : IsRewiring g := isRewiring_sumRewire (isRewiring_mergeRewire 2) (IsRewiring.refl r)
  have hFs : (d.frameWith φ).strandFrom (End.leg v 0) =
      some (End.leg v 0, [Mark.over (Fin.castAdd r (2 : Fin (2 + 1))).1], End.cap c) := by
    unfold strandFrom frameWith at *
    simp only [strands_mk, List.find?_map]
    rw [show d.strands.find? ((fun s : Strand => decide (s.1 = End.leg v 0)) ∘
        fun s : Strand => (s.1, (strandSites s).flatMap (siteWord φ), s.2.2)) =
      some (End.leg v 0, [], End.cap c) from hs]
    simp [strandSites, siteWord, hv0, hvc]
  have hFu : DiscUnzippable v c (d.frameWith φ) := by
    refine ⟨?_, ?_, _, hFs⟩
    · rw [isOut_iff, stops_frameWith]
      exact isOut_iff.1 hu.1
    · rw [isOut_iff, stops_frameWith]
      exact isOut_iff.1 hu.2.1
  have hne : ∀ i : Fin (2 + 1 + r),
      Mark.over i.1 ∈ [Mark.over (Fin.castAdd r (2 : Fin (2 + 1))).1] →
        discCopy true i ≠ discCopy false i := by
    intro i hi
    obtain rfl : i = Fin.castAdd r 2 :=
      Fin.ext (Sum.inl_injective (Sum.inl_injective (List.mem_singleton.1 hi)))
    simp only [discCopy, Fin.addCases_left, Bool.false_eq_true, if_false, if_true]
    exact fun e => absurd (Fin.castAdd_injective _ _ e) (by decide)
  have heq : ∀ i : Fin (2 + 1 + r),
      Mark.over i.1 ∉ [Mark.over (Fin.castAdd r (2 : Fin (2 + 1))).1] →
        discCopy true i = discCopy false i := by
    intro i hi
    have hi' : i ≠ Fin.castAdd r 2 := fun e => hi (by simp [e])
    refine Fin.addCases (fun i hi => ?_) (fun i _ => ?_) i hi'
    · have : i ≠ 2 := fun e => hi (by rw [e])
      simp only [discCopy, Fin.addCases_left, Bool.false_eq_true, if_false, if_true]
      fin_cases i <;> first | rfl | exact absurd rfl this
    · simp only [discCopy, Fin.addCases_right]
  have hR : (d.frameWith φ).reword
      (fun u => u.flatMap (renameSlots (discCopy (r := r) true))) (List.replicate (2 + 2 + r) ()) =
      d.frameWith fun x => (φ x).map (discCopy true) := by
    change (d.frameWith φ).regroup (fun q => [discCopy true q]) = _
    rw [regroup_frameWith]
    exact congrArg (fun u => d.frameWith u) (funext fun x => List.map_eq_flatMap.symm)
  have hmerge : discUnzipWith v c
      ([Mark.over (Fin.castAdd r (2 : Fin (2 + 1))).1].flatMap
        (renameSlots (discCopy (r := r) true)))
      ([Mark.over (Fin.castAdd r (2 : Fin (2 + 1))).1].flatMap
        (renameSlots (discCopy (r := r) false)))
      ((d.frameWith φ).reword (fun u => u.flatMap (renameSlots (discCopy (r := r) true)))
        (List.replicate (2 + 2 + r) ())) =
      ((discUnzipWith v c [] [] d).frameWith ψ).regroup g := by
    rw [hR, regroup_frameWith]
    refine discUnzipWith_frameWith hd hs hu (ψ' := fun x => (ψ x).flatMap g) ?_ ?_
      (fun e h => ?_) fun x => ?_
    · simp [renameSlots, siteWord, hv1, hc, discCopy, g, sumRewire, mergeRewire]
      exact (slotWord_over _ (Fin.castAdd r (2 : Fin (2 + 1)))).trans (by simp)
    · simp [renameSlots, siteWord, hv2, hn, discCopy, g, sumRewire, mergeRewire]
      exact (slotWord_over _ (Fin.castAdd r (2 : Fin (2 + 1)))).trans (by simp)
    · simp [(he e h).1, (he e h).2, discCopy, g, sumRewire, List.flatMap_map,
        ← List.map_eq_flatMap]
    · simp [(hm x).1, (hm x).2, discCopy, g, sumRewire, List.flatMap_map, ← List.map_eq_flatMap]
  unfold fillSeries
  rw [aux_discUnzip_fill K o hF hFs hFu (discCopy_fibre (r := r)) hne heq
    (hmerge ▸ hG.regroup hg), hmerge, ← component_cableSeries]
  change fillSeries K o _ (cableSeries K _ _) m = fillSeries K o _ _ m
  rw [cableSeries_tensorSeries _ (fun i => i), cableSeries_tensorSeries (fun i => i)
      (fun _ : Fin 2 => (0 : Fin 1)), cableSeries_id, cableSeries_id,
    fillSeries_regroup K o hG hg,
    rewordSeries_tensorSeries (isRewiring_mergeRewire 2) (IsRewiring.refl r), rewordSeries_id,
    ← mul_eq_rewordSeries_tensorSeries]

variable [CharZero K]

/-- **The value commutes with the unzip of a capped edge without marks.** At a positive vertex
the series `C` of the caps satisfies the cap equation with the series of the vertex, at a
negative one its sign by tails does. -/
theorem value_discUnzipFrom {W W' : ℕ → Series K 2} {C : Series K 1} {d : Diagram Bool}
    (hd : d.Valid) {v c : ℕ}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, [], End.cap c))
    (hu : DiscUnzippable v c d)
    (hcap : IsCapSeries (W v)
      (if d.vertices.getD v true then C else tailSignSeries K (fun _ => true) C))
    (hW' : ∀ u, u ≠ v → W' (shiftDown [v] u) = W u) :
    value K o (BoxValues.standard W' C) (discUnzipFrom v d) = fun m =>
      aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg v 0))))
        (value K o (BoxValues.standard W C) d m) := by
  obtain ⟨r, φ, ψ, χ, R, e2, e1, ec, e0, en, eo, he, hm, hF, hG, hX, hX'⟩ :=
    exists_discFrames o (BoxValues.standard W C) (BoxValues.standard W' C) hd
      (List.forall_mem_nil _) hs hu rfl rfl
      fun u ha => congrArg (vertexSeries K) (hW' u ha)
  funext m
  rw [hX, hX', aux_discUnzip_cable o hd.1 hs hu e2 e1 ec e0 en eo he hm hF hG]
  refine congrFun (fillSeries_tensorSeries_congr o hG (fun j => ?_) (fun k => ?_) R).symm m
  · obtain ⟨y1, y2, h⟩ := exists_discFrame hd.1 hs hu
    rw [h.discUnzipWith_eq]
    fin_cases j
    · refine ⟨_, List.mem_map_of_mem List.mem_cons_self, d.caps, rfl, ?_⟩
      simp [strandSites, siteWord, End.map, show ψ (Sum.inr (End.cap d.caps)) = _ from en]
    · refine ⟨_, List.mem_map_of_mem (List.mem_cons_of_mem _ List.mem_cons_self), c, rfl, ?_⟩
      simp [strandSites, siteWord, End.map, show ψ (Sum.inr (End.cap c)) = _ from eo]
  · have e1' : (BoxValues.standard W C).cap true = C := switchSeries_false C
    have e2' : ∀ t, (BoxValues.standard W C).vertex v t false false =
        if t then W v else tailSignSeries K (fun _ => true) (W v) := fun t => by
      change switchSeries K ![false, false] _ = _
      rw [show (![false, false] : Fin 2 → Bool) = fun _ => false from
        funext fun i => by fin_cases i <;> rfl, switchSeries_false]
    rw [e1', e2']
    have key : tensorSeries C C =
        placeSeries K ![0] (by decide) C * placeSeries K ![1] (by decide) C := by
      rw [tensorSeries]
      exact congrArg₂ (· * ·) (placeSeries_congr _ (by decide) _)
        (placeSeries_congr _ (by decide) _)
    rw [key]
    cases hb : d.vertices.getD v true
    · rw [hb, if_neg Bool.false_ne_true] at hcap
      exact hcap.equation_false k
    · rw [hb, if_pos rfl] at hcap
      exact hcap.equation k

end ArrowSpace

end WFoamB
