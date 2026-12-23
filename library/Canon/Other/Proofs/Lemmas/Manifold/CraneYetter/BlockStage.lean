import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.Waypoint
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockIsotopy

/-!
# Stages of the isotopy of the graph of centres of a block

A stage consists of charts round five points, the nodes, and along ten curves between them, the
tubes, which at both ends are the charts of their nodes in linear coordinates. One stage is carried
to another when an ambient isotopy of compact support takes all fifteen charts to those of the
other near their cores. A smooth family of stages gives this as soon as its cores are immersed and
meet only at the nodes.

## Main definitions

* `Canon.CraneYetter.legPoint`: the coordinates of a tube in those of its node;
* `Canon.CraneYetter.BlockStage`: fifteen charts;
* `Canon.CraneYetter.BlockStage.Carried`: the relation by isotopy.

## Main results

* `Canon.CraneYetter.BlockStage.Carried.trans`, `symm`;
* `Canon.CraneYetter.BlockStage.carried_of_family`.
-/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The place across a tube of a point of its chart. -/
def tubeAcross (p : E) : ℂ := ⟨p 1, p 2⟩

/-- The point of the axis of a tube chart at a time. -/
def tubeAxis (x : ℝ) : E := !₂[x, 0, 0]

/-- The length of a tube in the stages. -/
def stageLength : ℝ := 16

/-- The coordinates of the node of a point of a tube chart at a leg. -/
def legPoint (m : Fin 4) (p : E) : E := p 0 • legDir m + legSection m (tubeAcross p)

/-- The coordinates at a leg of a point of the chart of its node. -/
def legInv (m : Fin 4) (x : E) : E :=
  let f := strandFace true m
  let t := -2 / 3 * nodeCoord x f
  !₂[t, 3 / 2 * (nodeCoord x (f.succAbove 0) - t / 2),
    √3 / 2 * (nodeCoord x (f.succAbove 1) - nodeCoord x (f.succAbove 2))]

/-- The parameter along a tube counted from one of its ends. -/
def fromEnd (e : Bool) (p : E) : E := !₂[if e then stageLength - p 0 else p 0, p 1, p 2]

/-- The slot of the leg at an end of an arc, as seen at an upward node. -/
def endSlot (j : Fin 10) (e : Bool) : Fin 4 := upSlot (arcEnd true j e).1 (arcEnd true j e).2

/-- The domain of the chart of a tube. -/
def tubeDomain : Set E := {p | |p 0 - 8| < 17 / 2 ∧ ‖tubeAcross p‖ < 1 / 4}

/-- Charts of five nodes and ten tubes, the tubes linear in the charts of their nodes. -/
structure BlockStage where
  /-- The chart of a node. -/
  node : Fin 5 → E → E
  /-- The chart of a tube. -/
  tube : Fin 10 → E → E
  contDiffOn_node : ∀ k, ContDiffOn ℝ ∞ (node k) (ball 0 1)
  contDiffOn_tube : ∀ j, ContDiffOn ℝ ∞ (tube j) tubeDomain
  tube_eq_node : ∀ j e, ∀ᶠ p in 𝓝 (0 : E),
    tube j (fromEnd e p) = node (arcEnd true j e).1 (legPoint (endSlot j e) p)

theorem fromEnd_fromEnd (e : Bool) (p : E) : fromEnd e (fromEnd e p) = p := by
  ext i; fin_cases i <;> cases e <;> simp [fromEnd]

theorem continuous_fromEnd (e : Bool) : Continuous (fromEnd e) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> cases e <;> simp <;> fun_prop

theorem fromEnd_zero (e : Bool) : fromEnd e 0 = tubeAxis (if e then stageLength else 0) := by
  ext i; fin_cases i <;> cases e <;> simp [fromEnd, tubeAxis]

/-- The two ends are different points. -/
theorem fromEnd_zero_injective : Function.Injective fun e => fromEnd e 0 := by
  intro e e' h
  have := congrArg (fun p : E => p 0) h
  cases e <;> cases e' <;> simp [fromEnd, stageLength] at this ⊢

theorem legPoint_legInv (m : Fin 4) (x : E) : legPoint m (legInv m x) = x := by
  apply nodeCoord_injective
  funext i
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3' : √3 ≠ 0 := by positivity
  have hsum := sum_nodeCoord x
  rw [Fin.sum_univ_succAbove _ (strandFace true m), Fin.sum_univ_three] at hsum
  set p := legInv m x with hp
  have hlin : nodeCoord (legPoint m p) i =
      p 0 * nodeCoord (legDir m) i + nodeCoord (legSection m (tubeAcross p)) i := by
    fin_cases i <;> simp [legPoint, nodeCoord] <;> ring
  rw [hlin, nodeCoord_legDir, nodeCoord_legSection]
  rcases Fin.eq_self_or_eq_succAbove (strandFace true m) i with rfl | ⟨l, rfl⟩
  · simp [triangleLift, hp, legInv]
    ring
  · rw [if_neg (Fin.succAbove_ne _ l), triangleLift, Fin.insertNth_apply_succAbove]
    fin_cases l <;> simp [hp, legInv, tubeAcross] <;> field_simp <;> linarith

theorem legInv_legPoint (m : Fin 4) (p : E) : legInv m (legPoint m p) = p := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3' : √3 ≠ 0 := by positivity
  have hlin : ∀ i, nodeCoord (legPoint m p) i =
      p 0 * nodeCoord (legDir m) i + nodeCoord (legSection m (tubeAcross p)) i := fun i => by
    fin_cases i <;> simp [legPoint, nodeCoord] <;> ring
  ext i
  fin_cases i <;>
    simp [legInv, hlin, nodeCoord_legDir, nodeCoord_legSection, triangleLift, tubeAcross,
      Fin.succAbove_ne] <;> field_simp <;> linarith

theorem continuous_legPoint (m : Fin 4) : Continuous (legPoint m) := by
  have h : ∀ i, Continuous fun p : E => legSection m (tubeAcross p) i := fun i => by
    fin_cases i <;> fin_cases m <;>
      simp [legSection, nodeVector, triangleLift, tubeAcross, strandFace, Fin.insertNth,
        Fin.succAboveCases, Fin.castPred, Fin.castLT] <;> fun_prop
  have h' : Continuous fun p : E => legSection m (tubeAcross p) := by
    have := (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp (continuous_pi h)
    exact this
  exact ((show Continuous fun p : E => p 0 by fun_prop).smul continuous_const).add h'

theorem continuous_legInv (m : Fin 4) : Continuous (legInv m) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have h : ∀ l, Continuous fun x : E => nodeCoord x l := fun l => by
    fin_cases l <;> simp [nodeCoord] <;> fun_prop
  fin_cases i <;> simp <;> fun_prop

theorem legPoint_zero (m : Fin 4) : legPoint m 0 = 0 := by
  ext i
  fin_cases i <;> fin_cases m <;>
    simp [legPoint, legSection, tubeAcross, nodeVector, triangleLift, strandFace, Fin.insertNth,
      Fin.succAboveCases, Fin.castPred, Fin.castLT]

theorem legInv_zero (m : Fin 4) : legInv m 0 = 0 := by
  conv_lhs => rw [← legPoint_zero m]
  exact legInv_legPoint m 0

namespace BlockStage

/-- An isotopy of compact support takes the charts of the first stage to those of the second near
their cores. -/
def Carried (S T : BlockStage) : Prop :=
  ∃ (ψ : AmbientIsotopy) (C : Set E), IsCompact C ∧ (∀ t, ∀ y ∉ C, ψ.toFun t y = y) ∧
    (∀ k, ∀ᶠ x in 𝓝 (0 : E), ψ.toFun 1 (S.node k x) = T.node k x) ∧
    ∀ j, ∀ᶠ p in 𝓝ˢ (tubeAxis '' Icc 0 stageLength), ψ.toFun 1 (S.tube j p) = T.tube j p

theorem Carried.symm {S T : BlockStage} (h : S.Carried T) : T.Carried S := by
  obtain ⟨ψ, C, hC, hfix, hn, ht⟩ := h
  refine ⟨ψ.symm, C, hC, fun t y hy => ?_, fun k => (hn k).mono fun x hx => ?_,
    fun j => (ht j).mono fun x hx => ?_⟩
  · show ψ.invFun t y = y
    conv_lhs => rw [← hfix t y hy]
    exact ψ.left_inv t y
  · show ψ.invFun 1 _ = _
    rw [← hx, ψ.left_inv]
  · show ψ.invFun 1 _ = _
    rw [← hx, ψ.left_inv]

theorem Carried.trans {S T U : BlockStage} (h : S.Carried T) (h' : T.Carried U) : S.Carried U := by
  obtain ⟨ψ, C, hC, hfix, hn, ht⟩ := h
  obtain ⟨φ, D, hD, hfix', hn', ht'⟩ := h'
  refine ⟨ψ.trans φ, C ∪ D, hC.union hD, fun t y hy => ?_, fun k => ?_, fun j => ?_⟩
  · show φ.toFun t (ψ.toFun t y) = y
    rw [hfix t y fun h => hy (.inl h), hfix' t y fun h => hy (.inr h)]
  · filter_upwards [hn k, hn' k] with x h1 h2
    show φ.toFun 1 (ψ.toFun 1 _) = _
    rw [h1, h2]
  · filter_upwards [ht j, ht' j] with x h1 h2
    show φ.toFun 1 (ψ.toFun 1 _) = _
    rw [h1, h2]

/-- At an end of a tube its axis is the centre of the node. -/
theorem tube_end (S : BlockStage) (j : Fin 10) (e : Bool) :
    S.tube j (fromEnd e 0) = S.node (arcEnd true j e).1 0 := by
  have := (S.tube_eq_node j e).self_of_nhds
  rwa [legPoint_zero] at this

/-- Every node is an end of some tube. -/
theorem exists_arcEnd_eq (k : Fin 5) : ∃ j e, (arcEnd true j e).1 = k := by
  revert k; decide

/-- A smooth family of stages is realised by an isotopy when its cores are immersed and its axes
meet only at common nodes. -/
theorem carried_of_family (S : ℝ → BlockStage)
    (hsn : ∀ k, ContDiffOn ℝ ∞ (fun q : ℝ × E => (S q.1).node k q.2) (univ ×ˢ ball 0 1))
    (hst : ∀ j, ContDiffOn ℝ ∞ (fun q : ℝ × E => (S q.1).tube j q.2) (univ ×ˢ tubeDomain))
    (hgerm : ∀ j e, ∀ᶠ p in 𝓝 (0 : E), ∀ v ∈ Icc (0 : ℝ) 1, (S v).tube j (fromEnd e p) =
      (S v).node (arcEnd true j e).1 (legPoint (endSlot j e) p))
    (hnode : ∀ v ∈ Icc (0 : ℝ) 1, ∀ k, Function.Injective (fderiv ℝ ((S v).node k) 0))
    (htube : ∀ v ∈ Icc (0 : ℝ) 1, ∀ j, ∀ x ∈ Icc (0 : ℝ) stageLength,
      Function.Injective (fderiv ℝ ((S v).tube j) (tubeAxis x)))
    (hmeet : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ x ∈ Icc (0 : ℝ) stageLength,
      ∀ y ∈ Icc (0 : ℝ) stageLength, (S v).tube i (tubeAxis x) = (S v).tube j (tubeAxis y) →
        i = j ∧ x = y ∨ ∃ e e', (arcEnd true i e).1 = (arcEnd true j e').1 ∧
          tubeAxis x = fromEnd e 0 ∧ tubeAxis y = fromEnd e' 0) :
    (S 0).Carried (S 1) := by
  set f : Fin 5 ⊕ Fin 10 → ℝ → E → E :=
    Sum.elim (fun k v => (S v).node k) fun j v => (S v).tube j
  set Ω : Fin 5 ⊕ Fin 10 → Set E := Sum.elim (fun _ => ball 0 1) fun _ => tubeDomain
  set K : Fin 5 ⊕ Fin 10 → Set E :=
    Sum.elim (fun _ => {0}) fun _ => tubeAxis '' Icc 0 stageLength
  have hends : ∀ e, ∃ x ∈ Icc (0 : ℝ) stageLength, tubeAxis x = fromEnd e 0 := fun e =>
    ⟨if e then stageLength else 0, by cases e <;> simp [stageLength], (fromEnd_zero e).symm⟩
  -- a node seen in one of its legs, at all times
  have hback : ∀ j e, ∀ᶠ x in 𝓝 (0 : E), ∀ v ∈ Icc (0 : ℝ) 1, (S v).node (arcEnd true j e).1 x =
      (S v).tube j (fromEnd e (legInv (endSlot j e) x)) := fun j e =>
    (((continuous_legInv (endSlot j e)).tendsto' 0 0 (legInv_zero _)).eventually
      (hgerm j e)).mono fun x hx v hv => by rw [hx v hv, legPoint_legInv]
  -- a meeting only happens at a node, where the family has the transition through its chart
  have htrans : ∀ i j e e', (arcEnd true i e).1 = (arcEnd true j e').1 →
      ∃ φ : E → E, Tendsto φ (𝓝 (fromEnd e 0)) (𝓝 (fromEnd e' 0)) ∧
        ∀ᶠ p in 𝓝 (fromEnd e 0), ∀ v ∈ Icc (0 : ℝ) 1,
          (S v).tube i p = (S v).tube j (φ p) := by
    intro i j e e' hk
    refine ⟨fun p => fromEnd e' (legInv (endSlot j e') (legPoint (endSlot i e) (fromEnd e p))),
      ?_, ?_⟩
    · exact ((continuous_fromEnd e').comp ((continuous_legInv _).comp
        ((continuous_legPoint _).comp (continuous_fromEnd e)))).tendsto' _ _ (by
          simp [fromEnd_fromEnd, legPoint_zero, legInv_zero])
    · have h0 := (continuous_fromEnd e).tendsto' (fromEnd e 0) 0 (fromEnd_fromEnd e 0)
      have h1 := h0.eventually (hgerm i e)
      have h2 := (((continuous_legPoint (endSlot i e)).tendsto' 0 0 (legPoint_zero _)).comp
        h0).eventually (hback j e')
      filter_upwards [h1, h2] with p hp hq v hv
      have := hp v hv
      rw [fromEnd_fromEnd] at this
      exact this.trans (hk ▸ hq v hv)
  obtain ⟨ψ, C, hC, hfix, hψ⟩ := exists_ambientIsotopy_of_chartFamilies
    (f := f) (Ω := Ω) (K := K)
    (fun i => by
      cases i with
      | inl k => exact isOpen_ball
      | inr j =>
        have h0 : Continuous fun p : E => |p 0 - 8| := by fun_prop
        have h1 : Continuous fun p : E => ‖tubeAcross p‖ := by
          have : tubeAcross = fun p : E => (p 1 : ℂ) + (p 2 : ℂ) * Complex.I := funext fun p => by
            simp [tubeAcross, Complex.ext_iff]
          rw [this]; fun_prop
        exact (isOpen_lt h0 continuous_const).inter (isOpen_lt h1 continuous_const))
    (fun i => by
      cases i with
      | inl k => exact hsn k
      | inr j => exact hst j)
    (fun i => by
      cases i with
      | inl k => exact isCompact_singleton
      | inr j =>
        refine isCompact_Icc.image ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_))
        fin_cases l <;> simp <;> fun_prop)
    (fun i => by
      cases i with
      | inl k => simp [K, Ω]
      | inr j =>
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨?_, ?_⟩
        · simp only [tubeAxis, stageLength, mem_Icc] at hx ⊢
          simp
          rw [abs_lt]
          constructor <;> linarith
        · simp [tubeAcross, tubeAxis, Complex.norm_def, Complex.normSq])
    (fun v hv i p hp => by
      cases i with
      | inl k => obtain rfl : p = 0 := hp; exact hnode v hv k
      | inr j => obtain ⟨x, hx, rfl⟩ := hp; exact htube v hv j x hx)
    (fun v hv i j p hp q hq he hne => by
      -- a node seen in one of its legs
      have node_to : ∀ k, ∃ l e, (arcEnd true l e).1 = k := exists_arcEnd_eq
      cases i with
      | inl k =>
        obtain rfl : p = 0 := hp
        obtain ⟨l, e, rfl⟩ := node_to k
        cases j with
        | inl k' =>
          obtain rfl : q = 0 := hq
          obtain ⟨l', e', rfl⟩ := node_to k'
          obtain ⟨x, hx, hxe⟩ := hends e
          obtain ⟨y, hy, hye⟩ := hends e'
          simp only [f, Sum.elim_inl, ← tube_end] at he
          rw [← hxe, ← hye] at he
          rcases hmeet v hv l l' x hx y hy he with ⟨rfl, rfl⟩ | ⟨d, d', hd, hx', hy'⟩
          · have : e = e' := fromEnd_zero_injective (hxe.symm.trans hye)
            subst this
            exact absurd rfl (hne rfl)
          · have he1 : e = d := fromEnd_zero_injective (hxe.symm.trans hx')
            have he2 : e' = d' := fromEnd_zero_injective (hye.symm.trans hy')
            subst he1; subst he2
            exact absurd rfl (hne (congrArg Sum.inl hd))
        | inr j =>
          obtain ⟨y, hy, rfl⟩ := hq
          obtain ⟨x, hx, hxe⟩ := hends e
          simp only [f, Sum.elim_inl, Sum.elim_inr, ← tube_end] at he ⊢
          rw [← hxe] at he
          have key : ∃ e', (arcEnd true l e).1 = (arcEnd true j e').1 ∧
              tubeAxis y = fromEnd e' 0 := by
            rcases hmeet v hv l j x hx y hy he with ⟨rfl, rfl⟩ | ⟨d, d', hd, hx', hy'⟩
            · exact ⟨e, rfl, hxe⟩
            · have he1 : e = d := fromEnd_zero_injective (hxe.symm.trans hx')
              exact ⟨d', he1 ▸ hd, hy'⟩
          obtain ⟨e', hk, hy'⟩ := key
          rw [hy', hk]
          refine ⟨fun x => fromEnd e' (legInv (endSlot j e') x),
            ((continuous_fromEnd e').comp (continuous_legInv _)).tendsto' _ _ (by
              simp [legInv_zero]), ?_⟩
          exact hback j e'
      | inr i =>
        obtain ⟨x, hx, rfl⟩ := hp
        cases j with
        | inl k =>
          obtain rfl : q = 0 := hq
          obtain ⟨l, d, rfl⟩ := node_to k
          obtain ⟨y, hy, hye⟩ := hends d
          simp only [f, Sum.elim_inl, Sum.elim_inr, ← tube_end] at he ⊢
          rw [← hye] at he
          have key : ∃ e, (arcEnd true i e).1 = (arcEnd true l d).1 ∧
              tubeAxis x = fromEnd e 0 := by
            rcases hmeet v hv i l x hx y hy he with ⟨rfl, rfl⟩ | ⟨e, d', hd, hx', hy'⟩
            · exact ⟨d, rfl, hye⟩
            · have he1 : d = d' := fromEnd_zero_injective (hye.symm.trans hy')
              exact ⟨e, he1 ▸ hd, hx'⟩
          obtain ⟨e, hk, hx'⟩ := key
          rw [hx', ← hk]
          refine ⟨fun p => legPoint (endSlot i e) (fromEnd e p),
            ((continuous_legPoint _).comp (continuous_fromEnd e)).tendsto' _ _ (by
              simp [fromEnd_fromEnd, legPoint_zero]), ?_⟩
          filter_upwards [((continuous_fromEnd e).tendsto' (fromEnd e 0) 0
            (fromEnd_fromEnd e 0)).eventually (hgerm i e)] with p hp v hv
          have := hp v hv
          rwa [fromEnd_fromEnd] at this
        | inr j =>
          obtain ⟨y, hy, rfl⟩ := hq
          rcases hmeet v hv i j x hx y hy he with ⟨rfl, rfl⟩ | ⟨e, e', hk, hx', hy'⟩
          · exact absurd rfl (hne rfl)
          · rw [hx', hy']
            exact htrans i j e e' hk)
  refine ⟨ψ, C, hC, hfix, fun k => ?_, fun j => hψ (.inr j)⟩
  have := hψ (.inl k)
  simpa [K, f, nhdsSet_singleton] using this

end BlockStage

end Canon.CraneYetter

end
