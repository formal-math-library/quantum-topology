import Canon.Other.Proofs.Lemmas.Knot.Tangle.PictureMerge
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ProjectionPicture
import Canon.Other.Proofs.Lemmas.Knot.Tangle.StackedCode

/-!
# Codes of tangles cut at the middle level

A tangle in the slab whose points are those of one tangle in the lower half and of another in the
upper half has the stack of their codes as its code.

## Main definitions

* `Canon.slabHalf`: the affine maps of the slab onto its halves.

## Main results

* `Canon.VirtualTangleDiagram.IsProjectionOf.exists_isStack`
-/

noncomputable section

open Set Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The affine map of the slab onto its lower half (`i = 0`) or its upper half (`i = 1`). -/
def slabHalf (i : Fin 2) (x : E) : E := !₂[x 0, x 1, (x 2 + (i : ℕ)) / 2]

/-- The differential of the maps onto the halves, in coordinates with the eye above. -/
def frontHalfLinear : E →L[ℝ] E :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight !₂[(1 : ℝ), 0, 0] +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight !₂[(0 : ℝ), 1 / 2, 0] +
      (EuclideanSpace.proj (2 : Fin 3)).smulRight !₂[(0 : ℝ), 0, 1]

/-- The maps onto the halves, in coordinates with the eye above. -/
def frontHalf (i : Fin 2) (q : E) : E := frontHalfLinear q + !₂[0, ((i : ℕ) : ℝ) / 2, 0]

@[simp] lemma frontHalfLinear_apply (v : E) : frontHalfLinear v = !₂[v 0, v 1 / 2, v 2] := by
  ext j
  fin_cases j <;> simp [frontHalfLinear, div_eq_mul_inv]

@[simp] lemma frontHalf_zero (i : Fin 2) (q : E) : frontHalf i q 0 = q 0 := by simp [frontHalf]

@[simp] lemma frontHalf_one (i : Fin 2) (q : E) :
    frontHalf i q 1 = (q 1 + (i : ℕ)) / 2 := by
  simp [frontHalf]
  ring

@[simp] lemma frontHalf_two (i : Fin 2) (q : E) : frontHalf i q 2 = q 2 := by simp [frontHalf]

lemma frontToVertical_slabHalf (i : Fin 2) (x : E) :
    frontToVertical (slabHalf i x) = frontHalf i (frontToVertical x) := by
  ext j
  fin_cases j <;> simp [slabHalf]

lemma frontHalf_injective (i : Fin 2) : Injective (frontHalf i) := fun v w h => by
  have h0 := congrArg (fun q : E => q 0) h
  have h1 := congrArg (fun q : E => q 1) h
  have h2 := congrArg (fun q : E => q 2) h
  simp at h0 h1 h2
  ext j
  fin_cases j <;> assumption

lemma continuous_frontHalf (i : Fin 2) : Continuous (frontHalf i) :=
  frontHalfLinear.continuous.add continuous_const

lemma hasFDerivAt_frontHalf (i : Fin 2) (q : E) :
    HasFDerivAt (frontHalf i) frontHalfLinear q :=
  frontHalfLinear.hasFDerivAt.add_const _

namespace Tangle

variable {n m : ℕ} (T : Tangle n m)

/-- A point of a tangle is inside the slab or at a standard boundary point. -/
lemma mem_frontImage_cases {q : E} (hq : q ∈ T.frontImage) :
    q 1 ∈ Ioo (0 : ℝ) 1 ∨
    ∃ p : Fin n ⊕ Fin m, q = frontToVertical (tangleBoundaryPoint p) := by
  obtain ⟨⟨c, t⟩, ht, rfl⟩ := exists_frontPoint_eq hq
  rcases c with i | i
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (show t ∈ Icc (0 : ℝ) 1 from ht) with rfl | rfl | h
    · refine .inr ⟨T.endpoint (i, 0), ?_⟩
      rw [← T.arc_endpoint i 0]
      simp [frontPoint, Tangle.curve]
    · refine .inr ⟨T.endpoint (i, 1), ?_⟩
      rw [← T.arc_endpoint i 1]
      simp [frontPoint, Tangle.curve]
    · exact .inl (by simpa [frontPoint, Tangle.curve] using T.arc_mem_slab i t h)
  · exact .inl (by simpa [frontPoint, Tangle.curve] using T.circle_mem_slab i t)

lemma frontImage_level {q : E} (hq : q ∈ T.frontImage) : q 1 ∈ Icc (0 : ℝ) 1 := by
  rcases T.mem_frontImage_cases hq with h | ⟨p | p, rfl⟩
  exacts [Ioo_subset_Icc_self h, by simp [tangleBoundaryPoint], by simp [tangleBoundaryPoint]]

end Tangle

namespace VirtualTangleDiagram

open Tangle UnorientedVirtualTangleDiagram

variable {n m k : ℕ} {D : VirtualTangleDiagram (n + m)} {D' : VirtualTangleDiagram (m + k)}
  {U : VirtualTangleDiagram (n + k)} {B : Tangle n m} {T : Tangle m k} {G : Tangle n k}

/-- **The code of a cut tangle.** If a tangle consists of the points of `B` in the lower half of the
slab and those of `T` in the upper half, its code is the code of `T` stacked on that of `B`. -/
theorem IsProjectionOf.exists_isStack (hD : D.IsProjectionOf B) (hD' : D'.IsProjectionOf T)
    (hU : U.IsProjectionOf G)
    (himage : G.image = slabHalf 0 '' B.image ∪ slabHalf 1 '' T.image) :
    ∃ X : UnorientedVirtualTangleDiagram (n + k),
      X.IsIso U.toUnorientedVirtualTangleDiagram ∧
        ∃ e, IsStack D.toUnorientedVirtualTangleDiagram D'.toUnorientedVirtualTangleDiagram
          X e := by
  classical
  obtain ⟨A₀, P, f₀, hP, hf₀, hA₀, hP0⟩ := hD.exists_picture
  obtain ⟨A₁, Q, f₁, hQ, hf₁, hA₁, hQ0⟩ := hD'.exists_picture
  obtain ⟨A, R, g, hR, hg, hA, hR0⟩ := hU.exists_picture
  let DB := D.toUnorientedVirtualTangleDiagram
  let DT := D'.toUnorientedVirtualTangleDiagram
  have hfront : G.frontImage = frontHalf 0 '' B.frontImage ∪ frontHalf 1 '' T.frontImage := by
    simp only [frontImage, himage, image_union, image_image, frontToVertical_slabHalf]
  -- the levels of the points
  have hlevB : ∀ q ∈ B.frontImage, (∀ i, q ≠ P.pos (.inr i)) → q 1 ∈ Ioo (0 : ℝ) 1 := by
    intro q hq hne
    rcases B.mem_frontImage_cases hq with h | ⟨p, hp⟩
    exacts [h, absurd (hp.trans ((hP0 (stripBoundaryEquiv n m p)).trans
      (by rw [Equiv.symm_apply_apply])).symm) (hne _)]
  have hlevT : ∀ q ∈ T.frontImage, (∀ i, q ≠ Q.pos (.inr i)) → q 1 ∈ Ioo (0 : ℝ) 1 := by
    intro q hq hne
    rcases T.mem_frontImage_cases hq with h | ⟨p, hp⟩
    exacts [h, absurd (hp.trans ((hQ0 (stripBoundaryEquiv m k p)).trans
      (by rw [Equiv.symm_apply_apply])).symm) (hne _)]
  have hB₀ : A₀ ⊆ B.frontImage := hA₀ ▸ subset_union_left
  have hT₁ : A₁ ⊆ T.frontImage := hA₁ ▸ subset_union_left
  have hdB : ∀ q ∈ branchPoints B.frontImage, q 1 ∈ Ioo (0 : ℝ) 1 := fun q hq =>
    hlevB q hq.1 fun i e => P.end_notMem i (e ▸ hq)
  have hdT : ∀ q ∈ branchPoints T.frontImage, q 1 ∈ Ioo (0 : ℝ) 1 := fun q hq =>
    hlevT q hq.1 fun i e => Q.end_notMem i (e ▸ hq)
  have hinB : ∀ x, ∀ t ∈ Ioo (0 : ℝ) 1, P.arc x t 1 ∈ Ioo (0 : ℝ) 1 := fun x t ht =>
    hlevB _ (hB₀ (P.arc_mem (Ioo_subset_Icc_self ht))) fun i => hP.notMem_end x i t ht
  have hinT : ∀ x, ∀ t ∈ Ioo (0 : ℝ) 1, Q.arc x t 1 ∈ Ioo (0 : ℝ) 1 := fun x t ht =>
    hlevT _ (hT₁ (Q.arc_mem (Ioo_subset_Icc_self ht))) fun i => hQ.notMem_end x i t ht
  have hsep : ∀ {q q' : E}, q 1 ∈ Icc (0 : ℝ) 1 → q' 1 ∈ Icc (0 : ℝ) 1 →
      (q 1 < 1 ∨ 0 < q' 1) → frontHalf 0 q ≠ frontHalf 1 q' := fun {q q'} hq hq' hl e => by
    have := congrArg (fun z : E => z 1) e
    simp  at this
    rcases hl with hl | hl <;> linarith [hq.2, hq'.1]
  -- the branch points of the whole
  let dbl := branchPoints G.frontImage
  have hdbl : dbl =
      frontHalf 0 '' branchPoints B.frontImage ∪ frontHalf 1 '' branchPoints T.frontImage := by
    refine subset_antisymm ?_ (union_subset ?_ ?_)
    · rintro z ⟨hz, z', hz', hne, e0, e1⟩
      rw [hfront] at hz hz'
      rcases hz with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;> rcases hz' with ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
      · exact .inl ⟨q, ⟨hq, q', hq', fun e => hne (e ▸ rfl), by simpa using e0,
          by simpa using e1⟩, rfl⟩
      · -- two standard points at one place of the middle line
        exfalso
        simp  at e0 e1
        have l := B.frontImage_level hq
        have l' := T.frontImage_level hq'
        refine hne ?_
        rcases B.mem_frontImage_cases hq with h | ⟨p, rfl⟩
        · linarith [h.2, l'.1]
        rcases T.mem_frontImage_cases hq' with h | ⟨p', rfl⟩
        · linarith [h.1, l.2]
        ext j
        fin_cases j <;> simp  at e0 e1 ⊢ <;>
          first | linarith | (rcases p with p | p <;> rcases p' with p' | p' <;>
            simp [tangleBoundaryPoint] at *)
      · exfalso
        simp  at e0 e1
        have l := T.frontImage_level hq
        have l' := B.frontImage_level hq'
        refine hne ?_
        rcases T.mem_frontImage_cases hq with h | ⟨p, rfl⟩
        · linarith [h.1, l'.2]
        rcases B.mem_frontImage_cases hq' with h | ⟨p', rfl⟩
        · linarith [h.2, l.1]
        ext j
        fin_cases j <;> simp  at e0 e1 ⊢ <;>
          first | linarith | (rcases p with p | p <;> rcases p' with p' | p' <;>
            simp [tangleBoundaryPoint] at *)
      · exact .inr ⟨q, ⟨hq, q', hq', fun e => hne (e ▸ rfl), by simpa using e0,
          by simpa using e1⟩, rfl⟩
    · rintro _ ⟨q, ⟨hq, q', hq', hne, e0, e1⟩, rfl⟩
      exact ⟨hfront.superset (.inl ⟨q, hq, rfl⟩), frontHalf 0 q',
        hfront.superset (.inl ⟨q', hq', rfl⟩),
        fun e => hne (frontHalf_injective _ e), by simp [e0], by simp [e1]⟩
    · rintro _ ⟨q, ⟨hq, q', hq', hne, e0, e1⟩, rfl⟩
      exact ⟨hfront.superset (.inr ⟨q, hq, rfl⟩), frontHalf 1 q',
        hfront.superset (.inr ⟨q', hq', rfl⟩),
        fun e => hne (frontHalf_injective _ e), by simp [e0], by simp [e1]⟩
  have hd₀ : ∀ {q}, q 1 ∈ Icc (0 : ℝ) 1 →
      (frontHalf 0 q ∈ dbl ↔ q ∈ branchPoints B.frontImage) := by
    intro q hq
    rw [hdbl, mem_union, (frontHalf_injective 0).mem_set_image, or_iff_left]
    rintro ⟨q', hq', e⟩
    exact hsep hq (Ioo_subset_Icc_self (hdT q' hq')) (.inr (hdT q' hq').1) e.symm
  have hd₁ : ∀ {q}, q 1 ∈ Icc (0 : ℝ) 1 →
      (frontHalf 1 q ∈ dbl ↔ q ∈ branchPoints T.frontImage) := by
    intro q hq
    rw [hdbl, mem_union, (frontHalf_injective 1).mem_set_image, or_iff_right]
    rintro ⟨q', hq', e⟩
    exact hsep (Ioo_subset_Icc_self (hdB q' hq')) hq (.inl (hdB q' hq').2) e
  have hlP : ∀ x {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → P.arc x t 1 ∈ Icc (0 : ℝ) 1 := fun x t ht =>
    B.frontImage_level (hB₀ (P.arc_mem ht))
  have hlQ : ∀ x {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → Q.arc x t 1 ∈ Icc (0 : ℝ) 1 := fun x t ht =>
    T.frontImage_level (hT₁ (Q.arc_mem ht))
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hpP : ∀ x, P.pos x 1 ∈ Icc (0 : ℝ) 1 := fun x => P.arc_zero x ▸ hlP x h01
  have hpQ : ∀ x, Q.pos x 1 ∈ Icc (0 : ℝ) 1 := fun x => Q.arc_zero x ▸ hlQ x h01
  -- the net of the two pictures and the middle line
  let arc : StackPlace DB DT → ℝ → E :=
    Sum.elim (fun x t => frontHalf 0 (P.arc x t)) fun x t => frontHalf 1 (Q.arc x t)
  let pos : StackPlace DB DT → E :=
    Sum.elim (fun x => frontHalf 0 (P.pos x)) fun x => frontHalf 1 (Q.pos x)
  have harc0 : ∀ x, arc x 0 = pos x := by
    rintro (x | x) <;> simp [arc, pos, P.arc_zero, Q.arc_zero]
  have hmid : ∀ j : Fin m, pos (.inl (.inr (stripBoundaryEquiv n m (.inr j)))) =
      pos (.inr (.inr (stripBoundaryEquiv m k (.inl j)))) := fun j => by
    ext i
    fin_cases i <;> simp [pos, hP0, hQ0, tangleBoundaryPoint]
  have hwire : ∀ x, pos (stackWire DB DT x) = pos x := by
    rintro ((y | i) | (y | i))
    · rfl
    · obtain ⟨a | j, rfl⟩ := (stripBoundaryEquiv n m).surjective i
      · simp [stackWire, endPlace, endWire]
      · simpa [stackWire, endPlace, endWire] using (hmid j).symm
    · rfl
    · obtain ⟨j | l, rfl⟩ := (stripBoundaryEquiv m k).surjective i
      · simpa [stackWire, endPlace, endWire] using hmid j
      · simp [stackWire, endPlace, endWire]
  have hstart : ∀ x y, arc x 0 = arc y 0 → arc x 0 ∉ dbl → y = x ∨ y = stackWire DB DT x := by
    intro x y
    rw [harc0, harc0]
    intro e hd
    have key : ∀ z z', frontHalf 0 (P.pos z) = frontHalf 1 (Q.pos z') →
        Sum.inr z' = stackWire DB DT (.inl z) := by
      rintro (y | i) z' e
      · exact absurd e (hsep (hpP _) (hpQ _) (.inl (hdB _ (P.pos_mem y)).2))
      rcases z' with y | i'
      · exact absurd e (hsep (hpP _) (hpQ _) (.inr (hdT _ (Q.pos_mem y)).1))
      obtain ⟨a | j, rfl⟩ := (stripBoundaryEquiv n m).surjective i
      · exact absurd e (hsep (hpP _) (hpQ _) (.inl (by simp [hP0, tangleBoundaryPoint])))
      obtain ⟨j' | l, rfl⟩ := (stripBoundaryEquiv m k).surjective i'
      · have := congrArg (fun q : E => q 0) e
        simp [hP0, hQ0, tangleBoundaryPoint] at this
        obtain rfl : j = j' := Fin.ext this
        simp [stackWire, endPlace, endWire]
      · exact absurd e (hsep (hpP _) (hpQ _) (.inr (by simp [hQ0, tangleBoundaryPoint])))
    rcases x with x | x <;> rcases y with y | y
    · have he := frontHalf_injective 0 e
      refine .inl ?_
      rcases x with x | i
      · exact absurd ((hd₀ (hpP _)).2 (P.pos_mem x)) hd
      rcases y with y | i'
      exacts [absurd (he ▸ P.pos_mem y) (P.end_notMem i),
        congrArg (fun i => Sum.inl (Sum.inr i)) (hP.end_injective he.symm)]
    · exact .inr (key x y e)
    · have := congrArg (stackWire DB DT) (key y x e.symm)
      rw [stackWire_involutive] at this
      exact .inr this.symm
    · have he := frontHalf_injective 1 e
      refine .inl ?_
      rcases x with x | i
      · exact absurd ((hd₁ (hpQ _)).2 (Q.pos_mem x)) hd
      rcases y with y | i'
      exacts [absurd (he ▸ Q.pos_mem y) (Q.end_notMem i),
        congrArg (fun i => Sum.inr (Sum.inr i)) (hQ.end_injective he.symm)]
  have hnet : IsArcNet (Sum.map DB.edge DT.edge) (stackWire DB DT) arc dbl := by
    refine
    { edge_edge := fun x => ?_
      arc_edge := fun x t ht => ?_
      continuousOn_arc := fun x => ?_
      zero_wire := fun x => by rw [harc0, harc0, hwire]
      notMem_start := fun x y t ht e => ?_
      notMem_dbl := fun x t ht => ?_
      wire_eq_self := fun x hx => ?_
      eq_start := hstart
      disjoint := fun x y hne => ?_ }
    · rcases x with x | x
      exacts [congrArg Sum.inl (DB.edge_edge x), congrArg Sum.inr (DT.edge_edge x)]
    · rcases x with x | x
      exacts [congrArg (frontHalf 0) (P.arc_edge x t ht),
          congrArg (frontHalf 1) (Q.arc_edge x t ht)]
    · rcases x with x | x
      exacts [(continuous_frontHalf 0).comp_continuousOn (P.continuousOn_arc x),
        (continuous_frontHalf 1).comp_continuousOn (Q.continuousOn_arc x)]
    · rw [harc0] at e
      rcases x with x | x <;> rcases y with y | y
      · have he := frontHalf_injective 0 e
        rcases y with y | i
        exacts [P.arc_notMem x t ht (he ▸ P.pos_mem y), hP.notMem_end x i t ht he]
      · exact hsep (hlP x (Ioo_subset_Icc_self ht)) (hpQ y) (.inl (hinB x t ht).2) e
      · exact hsep (hpP y) (hlQ x (Ioo_subset_Icc_self ht)) (.inr (hinT x t ht).1) e.symm
      · have he := frontHalf_injective 1 e
        rcases y with y | i
        exacts [Q.arc_notMem x t ht (he ▸ Q.pos_mem y), hQ.notMem_end x i t ht he]
    · rcases x with x | x
      exacts [fun h => P.arc_notMem x t ht ((hd₀ (hlP x (Ioo_subset_Icc_self ht))).1 h),
        fun h => Q.arc_notMem x t ht ((hd₁ (hlQ x (Ioo_subset_Icc_self ht))).1 h)]
    · rw [harc0] at hx
      rcases x with (y | i) | (y | i)
      exacts [rfl, absurd ((hd₀ (hpP _)).1 hx) (P.end_notMem i), rfl,
        absurd ((hd₁ (hpQ _)).1 hx) (Q.end_notMem i)]
    · obtain ⟨q, ⟨s, hs, hsq⟩, t, ht, htq⟩ := hne
      rw [← htq] at hsq
      rcases x with x | x <;> rcases y with y | y
      · refine (hP.disjoint x y ⟨_, ⟨s, hs, rfl⟩, t, ht, (frontHalf_injective 0 hsq).symm⟩).imp
          (congrArg Sum.inl) (congrArg Sum.inl)
      · exact absurd hsq (hsep (hlP x (Ioo_subset_Icc_self hs)) (hlQ y (Ioo_subset_Icc_self ht))
          (.inl (hinB x s hs).2))
      · exact absurd hsq.symm (hsep (hlP y (Ioo_subset_Icc_self ht))
          (hlQ x (Ioo_subset_Icc_self hs)) (.inl (hinB y t ht).2))
      · refine (hQ.disjoint x y ⟨_, ⟨s, hs, rfl⟩, t, ht, (frontHalf_injective 1 hsq).symm⟩).imp
          (congrArg Sum.inr) (congrArg Sum.inr)
  -- its slots and ends
  let slot : Fin (DB.numCrossings + DT.numCrossings) × Fin 4 → StackPlace DB DT := fun y =>
    (finSumFinEquiv.symm y.1).map (fun c => .inl (c, y.2)) fun c => .inl (c, y.2)
  let vel : Fin (DB.numCrossings + DT.numCrossings) × Fin 4 → E := fun y =>
    frontHalfLinear (Sum.elim (fun c => P.vel (c, y.2)) (fun c => Q.vel (c, y.2))
      (finSumFinEquiv.symm y.1))
  let o : Fin (n + k) → StackPlace DB DT := fun i =>
    endPlace DB DT (((stripBoundaryEquiv n k).symm i).map
      (fun a => stripBoundaryEquiv n m (.inl a)) fun l => stripBoundaryEquiv m k (.inr l))
  have hkept : ∀ x, stackWire DB DT x = x ↔ x ∈ range slot ∪ range o := by
    intro x
    refine ⟨fun h => ?_, ?_⟩
    · rcases x with (⟨c, s⟩ | i) | (⟨c, s⟩ | i)
      · exact .inl ⟨(finSumFinEquiv (.inl c), s), by simp [slot]⟩
      · obtain ⟨a | j, rfl⟩ := (stripBoundaryEquiv n m).surjective i
        · exact .inr ⟨stripBoundaryEquiv n k (.inl a), by simp [o, endPlace]⟩
        · simp [stackWire, endWire, endPlace] at h
      · exact .inl ⟨(finSumFinEquiv (.inr c), s), by simp [slot]⟩
      · obtain ⟨j | l, rfl⟩ := (stripBoundaryEquiv m k).surjective i
        · simp [stackWire, endWire, endPlace] at h
        · exact .inr ⟨stripBoundaryEquiv n k (.inr l), by simp [o, endPlace]⟩
    · rintro (⟨⟨c, s⟩, rfl⟩ | ⟨i, rfl⟩)
      · obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective c <;> simp [slot, stackWire]
      · obtain ⟨a | l, rfl⟩ := (stripBoundaryEquiv n k).surjective i <;>
          simp [o, endPlace, stackWire, endWire]
  have hslotdbl : ∀ y, arc (slot y) 0 ∈ dbl := by
    rintro ⟨c, s⟩
    rw [harc0]
    obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective c
    · simpa [slot, pos] using (hd₀ (hpP _)).2 (P.pos_mem (c, s))
    · simpa [slot, pos] using (hd₁ (hpQ _)).2 (Q.pos_mem (c, s))
  have hslotA : ∀ y, arc (slot y) 0 ∈ A := by
    intro y
    have hd := hslotdbl y
    have hG : arc (slot y) 0 ∈ A ∪ ⋃ i, g i := hA.symm ▸ hd.1
    rcases hG with h | h
    · exact h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact absurd hd (disjoint_left.1 (hg.disjoint_dbl i) hi)
  have hgerm : ∀ y, ∃ r : ℝ, 0 < r ∧
      HasDerivWithinAt (arc (slot y)) (r • vel y) (Ici 0) 0 := by
    rintro ⟨c, s⟩
    obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective c
    · obtain ⟨r, hr, hd⟩ := P.germ (c, s)
      refine ⟨r, hr, ?_⟩
      have := (hasFDerivAt_frontHalf 0 (P.arc (.inl (c, s)) 0)).comp_hasDerivWithinAt 0 hd
      rw [map_smul] at this
      simp only [slot, vel, Equiv.symm_apply_apply, Sum.map_inl, Sum.elim_inl]
      exact this
    · obtain ⟨r, hr, hd⟩ := Q.germ (c, s)
      refine ⟨r, hr, ?_⟩
      have := (hasFDerivAt_frontHalf 1 (Q.arc (.inl (c, s)) 0)).comp_hasDerivWithinAt 0 hd
      rw [map_smul] at this
      simp only [slot, vel, Equiv.symm_apply_apply, Sum.map_inr, Sum.elim_inr]
      exact this
  have hcross : ∀ c s, 0 < Link.planeCross (vel (c, s) 0, vel (c, s) 1)
      (vel (c, s + 1) 0, vel (c, s + 1) 1) := by
    intro c s
    obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective c
    · have := P.cross_pos c s
      simp only [vel, Equiv.symm_apply_apply, Sum.elim_inl]
      simp [Link.planeCross] at this ⊢
      linarith
    · have := Q.cross_pos c s
      simp only [vel, Equiv.symm_apply_apply, Sum.elim_inr]
      simp [Link.planeCross] at this ⊢
      linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin (DB.numCrossings + DT.numCrossings) ≃ Fin U.numCrossings,
      ∀ c s, R.pos (.inl (κ c, s)) = arc (slot (c, s)) 0 := by
    refine hR.exists_equiv_points (p := fun y => arc (slot y) 0) (fun c s => ?_)
      (fun y => ⟨hslotA y, hslotdbl y⟩) (fun c => ?_) (fun c => ?_) (fun x y e => ?_)
      fun q hq hd => ?_
    all_goals simp only [harc0] at *
    · obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective c <;>
        simp [slot, pos, P.pos_add_two, Q.pos_add_two]
    · obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective c
      · obtain ⟨e0, e1⟩ := Prod.ext_iff.1 (P.shadow_eq c)
        simp only at e0 e1
        simp [slot, pos, e0, e1]
      · obtain ⟨e0, e1⟩ := Prod.ext_iff.1 (Q.shadow_eq c)
        simp only at e0 e1
        simp [slot, pos, e0, e1]
    · obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective c
      · simpa [slot, pos] using P.height_lt c
      · simpa [slot, pos] using Q.height_lt c
    · obtain ⟨x, s⟩ := x
      obtain ⟨y, s'⟩ := y
      obtain ⟨x | x, rfl⟩ := finSumFinEquiv.surjective x <;>
        obtain ⟨y | y, rfl⟩ := finSumFinEquiv.surjective y <;>
        simp [slot, pos] at e ⊢
      · exact P.pos_inj (x, s) (y, s') (frontHalf_injective 0 e)
      · exact (hsep (hpP _) (hpQ _) (.inl (hdB _ (P.pos_mem (x, s))).2) e).elim
      · exact (hsep (hpP _) (hpQ _) (.inl (hdB _ (P.pos_mem (y, s'))).2) e.symm).elim
      · exact Q.pos_inj (x, s) (y, s') (frontHalf_injective 1 e)
    · rcases hdbl.subset hd with ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
      · have : q' ∈ A₀ := (hA₀.superset hq'.1).resolve_right fun h => by
          obtain ⟨i, hi⟩ := mem_iUnion.1 h
          exact disjoint_left.1 (hf₀.disjoint_dbl i) hi hq'
        obtain ⟨⟨c, s⟩, hc⟩ := P.exists_pos_of_mem this hq'
        exact ⟨(finSumFinEquiv (.inl c), s), by simp [slot, pos, hc]⟩
      · have : q' ∈ A₁ := (hA₁.superset hq'.1).resolve_right fun h => by
          obtain ⟨i, hi⟩ := mem_iUnion.1 h
          exact disjoint_left.1 (hf₁.disjoint_dbl i) hi hq'
        obtain ⟨⟨c, s⟩, hc⟩ := Q.exists_pos_of_mem this hq'
        exact ⟨(finSumFinEquiv (.inr c), s), by simp [slot, pos, hc]⟩
  have hend : ∀ i, R.pos (.inr i) = arc (o i) 0 := by
    intro i
    rw [harc0, hR0]
    obtain ⟨a | l, rfl⟩ := (stripBoundaryEquiv n k).surjective i <;>
      ext j <;> fin_cases j <;>
        simp [o, endPlace, pos, hP0, hQ0, tangleBoundaryPoint]
  -- the circles beside
  set V : Set E := ⋃ x, arc x '' Icc (0 : ℝ) 1 with hV
  have hVeq : V = frontHalf 0 '' A₀ ∪ frontHalf 1 '' A₁ := by
    rw [hV, iUnion_sum]
    refine congrArg₂ (· ∪ ·)
      (Eq.trans ?_ (congrArg (image (frontHalf 0)) P.carrier_eq.symm))
      (Eq.trans ?_ (congrArg (image (frontHalf 1)) Q.carrier_eq.symm)) <;>
      simp only [image_iUnion, image_image, arc, Sum.elim_inl, Sum.elim_inr] <;> rfl
  let free : Fin (D.numFreeCircles + D'.numFreeCircles) → Set E := fun i =>
    Sum.elim (fun j => frontHalf 0 '' f₀ j) (fun j => frontHalf 1 '' f₁ j) (finSumFinEquiv.symm i)
  have hlf₀ : ∀ j, ∀ q ∈ f₀ j, q 1 ∈ Ioo (0 : ℝ) 1 := fun j q hq =>
    hlevB q (hA₀ ▸ .inr (mem_iUnion.2 ⟨j, hq⟩)) fun i e =>
      disjoint_left.1 (hf₀.disjoint_picture j) hq (e ▸ P.pos_mem_carrier _)
  have hlf₁ : ∀ j, ∀ q ∈ f₁ j, q 1 ∈ Ioo (0 : ℝ) 1 := fun j q hq =>
    hlevT q (hA₁ ▸ .inr (mem_iUnion.2 ⟨j, hq⟩)) fun i e =>
      disjoint_left.1 (hf₁.disjoint_picture j) hq (e ▸ Q.pos_mem_carrier _)
  have hclosed : ∀ i, Topology.IsClosedEmbedding (frontHalf i) := fun i => by
    refine (Homeomorph.isClosedEmbedding
      ⟨⟨frontHalf i, fun q => !₂[q 0, 2 * q 1 - (i : ℕ), q 2], fun q => ?_, fun q => ?_⟩,
        continuous_frontHalf i, by fun_prop⟩ :) <;>
      (ext j; fin_cases j <;> simp <;> ring)
  have hfree : IsLoopFamily V dbl free := by
    refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_, fun i => ?_⟩
    · dsimp only [free]
      rcases finSumFinEquiv.symm i with j | j
      exacts [(hf₀.isConnected j).image _ (continuous_frontHalf 0).continuousOn,
        (hf₁.isConnected j).image _ (continuous_frontHalf 1).continuousOn]
    · dsimp only [free]
      rcases finSumFinEquiv.symm i with j | j
      exacts [(hclosed 0).isClosedMap _ (hf₀.isClosed j),
        (hclosed 1).isClosedMap _ (hf₁.isClosed j)]
    · have hne := finSumFinEquiv.symm.injective.ne hij
      show Disjoint (free i) (free j)
      dsimp only [free]
      revert hne
      rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;>
        intro hne
      · exact (disjoint_image_iff (frontHalf_injective 0)).2
          (hf₀.disjoint fun e => hne (congrArg _ e))
      · refine disjoint_left.2 ?_
        rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
        exact hsep (Ioo_subset_Icc_self (hlf₀ a q hq)) (Ioo_subset_Icc_self (hlf₁ b q' hq'))
          (.inl (hlf₀ a q hq).2) e.symm
      · refine disjoint_left.2 ?_
        rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
        exact hsep (Ioo_subset_Icc_self (hlf₀ b q' hq')) (Ioo_subset_Icc_self (hlf₁ a q hq))
          (.inl (hlf₀ b q' hq').2) e
      · exact (disjoint_image_iff (frontHalf_injective 1)).2
          (hf₁.disjoint fun e => hne (congrArg _ e))
    · show Disjoint (free i) V
      rw [hVeq]
      dsimp only [free]
      rcases finSumFinEquiv.symm i with a | a <;> refine disjoint_union_right.2 ⟨?_, ?_⟩
      · exact (disjoint_image_iff (frontHalf_injective 0)).2 (hf₀.disjoint_picture a)
      · refine disjoint_left.2 ?_
        rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
        exact hsep (Ioo_subset_Icc_self (hlf₀ a q hq)) (T.frontImage_level (hT₁ hq'))
          (.inl (hlf₀ a q hq).2) e.symm
      · refine disjoint_left.2 ?_
        rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
        exact hsep (B.frontImage_level (hB₀ hq')) (Ioo_subset_Icc_self (hlf₁ a q hq))
          (.inr (hlf₁ a q hq).1) e
      · exact (disjoint_image_iff (frontHalf_injective 1)).2 (hf₁.disjoint_picture a)
    · dsimp only [free]
      rcases finSumFinEquiv.symm i with a | a <;> refine disjoint_left.2 ?_ <;>
        rintro _ ⟨q, hq, rfl⟩ hd
      exacts [disjoint_left.1 (hf₀.disjoint_dbl a) hq
          ((hd₀ (Ioo_subset_Icc_self (hlf₀ a q hq))).1 hd),
        disjoint_left.1 (hf₁.disjoint_dbl a) hq ((hd₁ (Ioo_subset_Icc_self (hlf₁ a q hq))).1 hd)]
  have htotal : A ∪ ⋃ i, g i = V ∪ ⋃ i, free i := by
    have hfe : (⋃ i, free i) = ( frontHalf 0 '' ⋃ j, f₀ j) ∪ frontHalf 1 '' ⋃ j, f₁ j := by
      rw [image_iUnion, image_iUnion]
      exact ((finSumFinEquiv.symm).iSup_congr fun _ => rfl).trans iSup_sum
    rw [hA, hfront, hVeq, hfe, union_union_union_comm, ← image_union, ← image_union, hA₀, hA₁]
  obtain ⟨X, hX, e, hedge, hnum⟩ :=
    hnet.exists_isIso hkept hgerm hcross R hg κ hκ hend hfree htotal
  refine ⟨X, hX, finSumFinEquiv.trans e, fun z => ?_, hnum⟩
  have hplace : ∀ z, stackPlace DB DT (finSumFinEquiv.trans e) z =
      Sum.elim (fun y => slot (e.symm y.1, y.2)) o z := by
    rintro (y | i) <;> rfl
  rw [hplace, hplace]
  exact hedge z

end VirtualTangleDiagram

end Canon
