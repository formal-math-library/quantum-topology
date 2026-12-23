/-
The odd chain groups of the two codes of a turned pair have equal ranks.
-/
import Canon.Lemmas.Khovanov.Mutation.TurnedPairCodes
import Canon.Lemmas.Khovanov.Odd.ChainBasis
import Canon.Lemmas.Khovanov.Odd.GradedBasis
import Canon.Lemmas.StandardForms.OddMutation.WallCircles

/-!
# Ranks of the chains of a turned pair

The map of the sides carries stretches to stretches and smoothings to smoothings, so corresponding
states of the two codes have equally many circles and the chains of each bidegree have one rank.
Crossings between meetings with the wall are not needed, only a crossing on every component.

* `StandardForms.OddMutation.card_circle_transfer`: circles of corresponding states.
* `StandardForms.OddMutation.finrank_chainPiece_eq`: ranks of the chains.
-/

open Set Filter Diagram
open scoped Manifold Topology

noncomputable section

namespace StandardForms.OddMutation

variable {n n' : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
  (hM : Knot.TurnedPair L L') {D : PlaneDiagram n} {D' : PlaneDiagram n'}
  {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} {comp : P.Dart → Fin n}
  {par : P.Dart → ℝ} {comp' : P'.Dart → Fin n'} {par' : P'.Dart → ℝ}
  (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L')
  (h : P.IsMarking o D comp par) (h' : P'.IsMarking o' D' comp' par')

/-- A half turn moves each of the four points. -/
theorem axisPerm_ne (a : Fin 3) (k : ZMod 4) : Knot.axisPerm a k ≠ k := by
  revert a k
  decide

/-- Turning the inner points on the wall. -/
def turnWall : ZMod 4 × Bool ≃ ZMod 4 × Bool where
  toFun w := (if w.2 then Knot.axisPerm hM.axis w.1 else w.1, w.2)
  invFun w := (if w.2 then Knot.axisPerm hM.axis w.1 else w.1, w.2)
  left_inv := by rintro ⟨k, _ | _⟩ <;> simp [Knot.TurnedPair.axisPerm_axisPerm]
  right_inv := by rintro ⟨k, _ | _⟩ <;> simp [Knot.TurnedPair.axisPerm_axisPerm]

/-- The corresponding nodes of the two codes. -/
def turnNode (f : P.Dart ≃ P'.Dart) : Node P ≃ Node P' :=
  Equiv.sumCongr f (turnWall hM)

variable {f : P.Dart ≃ P'.Dart} (hf : hM.IsTransfer o o' comp par comp' par' f)

include hM hD hD' h hf in
/-- A stretch goes to a stretch. -/
theorem Stretch.transfer {x y : Node P} (hs : Stretch L o D comp par x y) :
    Stretch L' o' D' comp' par' (turnNode hM f x) (turnNode hM f y) := by
  obtain ⟨i, a, b, hne, hx, hy, hfree⟩ := hs
  have hlt : min a b < max a b := min_lt_max.2 hne
  set σ := nodeSide L comp par x with hσ
  have hall : ∀ t ∈ uIoo a b, sideAt L i t = σ := fun t ht =>
    Starts.sideAt_eq_nodeSide hM hD h hx hfree ht
  obtain ⟨i', ψ, hψ, hval, hmono⟩ := hM.exists_lift hlt (fun t ht =>
    (⟨fun h1 => hfree t ht (Or.inr h1), hall t ht⟩ :
      ‖vertProj (L i t)‖ ≠ 1 ∧ sideAt L i t = σ))
  have hA : a ∈ Icc (min a b) (max a b) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hB : b ∈ Icc (min a b) (max a b) := ⟨min_le_right _ _, le_max_right _ _⟩
  have hne' : ψ a ≠ ψ b := fun he => hne (by
    split_ifs at hmono <;> exact hmono.injOn hA hB he)
  have hnl : ∀ u v : ℝ, u ∉ uIoo u v := fun u v hu => by
    rcases le_total u v with h2 | h2 <;> simp [uIoo, h2] at hu
  have himg : ∀ u ∈ uIoo (ψ a) (ψ b), ∃ t ∈ uIoo a b, ψ t = u := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ :=
      intermediate_value_uIcc (a := a) (b := b) hψ.continuousOn (uIoo_subset_uIcc_self hu)
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun he => ?_, lt_of_le_of_ne ht.2 fun he => ?_⟩, rfl⟩
    · rcases min_choice a b with e | e <;> rw [e] at he <;> rw [← he] at hu
      exacts [hnl _ _ hu, hnl _ _ (uIoo_comm (ψ a) (ψ b) ▸ hu)]
    · rcases max_choice a b with e | e <;> rw [e] at he <;> rw [he] at hu
      exacts [hnl _ _ hu, hnl _ _ (uIoo_comm (ψ a) (ψ b) ▸ hu)]
  have hclean : ∀ u ∈ uIoo (ψ a) (ψ b), ¬ IsEvent L' D' i' u ∧ sideAt L' i' u = σ := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := himg u hu
    have hv := hval t (Ioo_subset_Icc_self ht)
    have hn : ‖vertProj (L' i' (ψ t))‖ = ‖vertProj (L i t)‖ := by
      rw [hv, Knot.TurnedPair.norm_vertProj_sideTurn]
    have hmv : L i t = hM.move (L' i' (ψ t)) := by
      have := hall t ht
      unfold sideAt at this
      rw [hv, Knot.TurnedPair.move, Knot.TurnedPair.norm_vertProj_sideTurn, this,
        Knot.TurnedPair.sideTurn_sideTurn]
    refine ⟨fun he => hfree t ht (he.imp (hM.mem_crossings_iff hD hD' hmv).1
      fun h1 => hn.symm.trans h1), ?_⟩
    rw [sideAt, hn]
    exact hall t ht
  have hend : ∀ {z : Node P} {u v : ℝ}, Starts L o comp par z i u v →
      u ∈ Icc (min a b) (max a b) → v ∈ Icc (min a b) (max a b) → u ≠ v →
      (∀ t ∈ uIoo u v, t ∈ uIoo a b) →
      (∀ w ∈ uIoo (ψ u) (ψ v), w ∈ uIoo (ψ a) (ψ b)) →
      Starts L' o' comp' par' (turnNode hM f z) i' (ψ u) (ψ v) := by
    intro z u v hz hu hv huv hsub hsub'
    rcases z with d | ⟨k, τ⟩
    · have hside : sideAt L (comp d) (par d) = σ := by
        obtain ⟨t, ht⟩ := exists_mem_uIoo huv
        rw [← hall t (hsub t ht)]
        exact (Starts.sideAt_eq_nodeSide hM hD h (x := Sum.inl d) hz
          (fun t ht => hfree t (hsub t ht)) ht).symm
      have hpu : L (comp d) (par d) = L i u := PlaneDiagram.link_apply_eq_of_sameParam L hz.1
      refine ⟨L'.injective ?_, ?_⟩
      · show L' (comp' (f d)) (par' (f d)) = _
        rw [(hf d).1, hval u hu, Knot.TurnedPair.move,
          show decide (‖vertProj (L (comp d) (par d))‖ < 1) = σ from hside, hpu]
      · show o'.out (f d) = true ↔ _
        rw [(hf d).2, show decide (‖vertProj (L (comp d) (par d))‖ < 1) = σ from hside]
        rcases huv.lt_or_gt with h2 | h2
        · have ho : o.out d = true := hz.2.2 h2
          cases hr : σ && hM.insideReversed <;>
            simp only [hr, Bool.false_eq_true, if_false, if_true] at hmono
          · simp [ho, hmono hu hv h2]
          · simp [ho, (hmono hu hv h2).le]
        · have ho : o.out d = false := by
            rw [← Bool.not_eq_true, hz.2]
            exact h2.asymm
          cases hr : σ && hM.insideReversed <;>
            simp only [hr, Bool.false_eq_true, if_false, if_true] at hmono
          · simp [ho, (hmono hv hu h2).le]
          · simp [ho, hmono hv hu h2]
    · have hτ : σ = τ := by
        obtain ⟨t, ht⟩ := exists_mem_uIoo huv
        exact (hall t (hsub t ht)).symm.trans (hz.2 t ht)
      refine ⟨?_, fun w hw => ((hclean w (hsub' w hw)).2).trans hτ⟩
      rw [hval u hu, hz.1, Knot.TurnedPair.sideTurn_wallPoint, hτ]
      rfl
  exact ⟨i', ψ a, ψ b, hne', hend hx hA hB hne (fun t ht => ht) (fun t ht => ht),
    hend hy hB hA hne.symm (fun t ht => uIoo_comm a b ▸ ht)
      (fun t ht => uIoo_comm (ψ a) (ψ b) ▸ ht), fun u hu => (hclean u hu).1⟩

include hM hD hD' h h' hf in
/-- The other end of a stretch goes to the other end. -/
theorem arc_turnNode (x : Node P) :
    arc hM.symm hD' h' (turnNode hM f x) = turnNode hM f (arc hM hD h x) :=
  (((stretch_arc hM hD h x).transfer hM hD hD' h hf).eq_arc hM.symm hD' h').symm

variable (crossing : P.Crossing ≃ P'.Crossing) (hfst : ∀ d, (f d).1 = crossing d.1)

include hM hD hD' h h' hf hfst in
/-- Smoothings correspond. -/
theorem smooth_transfer (s : P.State) (d : P.Dart) :
    P'.smooth (s ∘ crossing.symm) (f d) = f (P.smooth s d) := by
  have hfst' : ∀ u v : P.Dart, u.1 = v.1 → (f u).1 = (f v).1 := fun u v he => by
    rw [hfst, hfst, he]
  set q : P.Dart := (d.1, d.2 - 1) with hqd
  have hq : P.rot q = d := Prod.ext rfl (sub_add_cancel d.2 1)
  have hrot := hf.map_rot hfst' hD hD' h h' d
  have hrot' := hf.map_rot hfst' hD hD' h h' q
  rw [hq] at hrot'
  have hside : decide (‖vertProj (L (comp q) (par q))‖ < 1) =
      decide (‖vertProj (L (comp d) (par d))‖ < 1) := by
    rw [Knot.TurnedPair.norm_eq_of_fst_eq hD h (d := q) (e := d) rfl]
  rw [hside] at hrot'
  have hs : (s ∘ crossing.symm) (f d).1 = s d.1 := by simp [hfst]
  simp only [PD.smooth, hs, hf.map_isOver hD hD' h h' d]
  cases hr : decide (‖vertProj (L (comp d) (par d))‖ < 1) && hM.reverses <;>
    simp only [hr, Bool.false_eq_true, if_false, if_true] at hrot hrot'
  · simp only [Bool.bne_false]
    have e : f q = ((f d).1, (f d).2 - 1) := by
      rw [hrot']
      simp [PD.rot]
    split_ifs
    · exact hrot.symm
    · exact e.symm
  · have e : f q = ((f d).1, (f d).2 + 1) := by
      rw [hrot']
      simp
    cases P.isOver d <;> cases s d.1 <;> simp
    exacts [hrot.symm, e.symm, e.symm, hrot.symm]

include hM hD hD' h h' hf hfst in
/-- **Corresponding states have equally many circles.** -/
theorem card_circle_transfer (hcomp : ∀ i, ∃ t, D i t ∈ D.crossings)
    (hcomp' : ∀ i, ∃ t, D' i t ∈ D'.crossings) (s : P.State) :
    Nat.card (P'.Circle (s ∘ crossing.symm)) = Nat.card (P.Circle s) := by
  rw [card_circle_eq hM hD h hcomp s, card_circle_eq hM.symm hD' h' hcomp']
  set C := markers hM hD h s with hC
  set C' := markers hM.symm hD' h' (s ∘ crossing.symm) with hC'
  set g := turnNode hM f with hg
  set π := Knot.axisPerm hM.axis with hπ
  rw [← C.card_glued_eq (π := π) (Knot.TurnedPair.axisPerm_axisPerm hM.axis)
    (axisPerm_ne hM.axis)]
  have harc : ∀ x, C'.arc (g x) = g (C.arc x) := fun x => arc_turnNode hM hD hD' h h' hf x
  have hbend : ∀ x, C'.bend (g x) = g (C.bend x) := by
    rintro (d | w)
    exacts [congrArg Sum.inl (smooth_transfer hM hD hD' h h' hf crossing hfst s d), rfl]
  have hππ : ∀ k, π (π k) = k := Knot.TurnedPair.axisPerm_axisPerm hM.axis
  have hin : ∀ k, g (C.mark k true) = C'.mark (π k) true := fun k => rfl
  have hout : ∀ k, g (C.mark k false) = C'.mark k false := fun k => rfl
  refine Nat.card_congr (Quotient.congr g fun x y => ?_).symm
  have h1 : C.glued π ≤ (C'.glued id).comap g := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl | ⟨k, rfl, rfl⟩)
    · exact Relation.EqvGen.rel _ _ (Or.inl (harc x).symm)
    · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl (hbend x).symm))
    · refine Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨k, ?_, hout k⟩))
      rw [hin, hππ]
      rfl
  have h2 : C'.glued id ≤ (C.glued π).comap g.symm := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl | ⟨k, rfl, rfl⟩)
    · refine Relation.EqvGen.rel _ _ (Or.inl ?_)
      rw [Equiv.symm_apply_eq, ← harc, Equiv.apply_symm_apply]
    · refine Relation.EqvGen.rel _ _ (Or.inr (Or.inl ?_))
      rw [Equiv.symm_apply_eq, ← hbend, Equiv.apply_symm_apply]
    · refine Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨k, ?_, ?_⟩))
      · rw [Equiv.symm_apply_eq, hin, hππ]
        rfl
      · rw [Equiv.symm_apply_eq, hout]
  refine ⟨fun hxy => h1 hxy, fun hxy => ?_⟩
  have := h2 hxy
  rw [Setoid.comap_rel, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
  exact this

omit hM in
/-- A relabelling of circles keeps the number of labels of one value. -/
theorem card_filter_comp {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (l : B → Bool)
    (b : Bool) :
    (Finset.univ.filter fun x => l (e x) = b).card = (Finset.univ.filter fun y => l y = b).card :=
  Finset.card_equiv e (by simp)

include hM hD hD' in
/-- **The chains of each bidegree have equal ranks** for codes of the two projections of a turned
pair, if every component has a crossing. -/
theorem finrank_chainPiece_eq (hP : P.Presents o D) (hP' : P'.Presents o' D')
    (hcomp : ∀ i, ∃ t, D i t ∈ D.crossings) (hcomp' : ∀ i, ∃ t, D' i t ∈ D'.crossings) (i j : ℤ) :
    Module.finrank ℤ (OddKhovanov.chainPiece ℤ P o i j) =
      Module.finrank ℤ (OddKhovanov.chainPiece ℤ P' o' i j) := by
  obtain ⟨comp, par, h⟩ := hP
  obtain ⟨comp', par', h'⟩ := hP'
  obtain ⟨crossing, f, hfst, hf⟩ := hM.exists_isTransfer hD hD' h h'
  have hsign : ∀ c, P'.sign o' (crossing c) = P.sign o c := fun c => by
    have := hf.sign_eq (fun u v he => by rw [hfst, hfst, he]) hD hD' h h' (c, 0)
    rwa [hfst] at this
  have hcount : ∀ v : ℤ, (Finset.univ.filter fun c => P'.sign o' c = v).card =
      (Finset.univ.filter fun c => P.sign o c = v).card := fun v =>
    (Finset.card_equiv crossing fun c => by simp [hsign]).symm
  let S : P.State ≃ P'.State := Equiv.arrowCongr crossing (Equiv.refl Bool)
  have hcard : ∀ s : P.State, Fintype.card (P.Circle s) = Fintype.card (P'.Circle (S s)) :=
    fun s => by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact (card_circle_transfer hM hD hD' h h' hf crossing hfst hcomp hcomp' s).symm
  let circ : ∀ s : P.State, P.Circle s ≃ P'.Circle (S s) := fun s => Fintype.equivOfCardEq (hcard s)
  let E : KhovanovB.EnhancedState P ≃ KhovanovB.EnhancedState P' :=
    (KhovanovB.EnhancedState.equivSigma P).trans
      ((Equiv.sigmaCongr S fun s => Equiv.arrowCongr (circ s) (Equiv.refl Bool)).trans
        (KhovanovB.EnhancedState.equivSigma P').symm)
  have hlab : ∀ x, (E x).label = fun Z => x.label ((circ x.state).symm Z) := fun x => rfl
  have hheight : ∀ x, (E x).height = x.height := fun x => by
    show ((Finset.univ.filter fun c => S x.state c = true).card : ℤ) = _
    rw [KhovanovB.EnhancedState.height,
      (Finset.card_equiv crossing fun c => by simp [S] :
        (Finset.univ.filter fun c => x.state c = true).card =
          (Finset.univ.filter fun c => S x.state c = true).card)]
  have hdeg : ∀ x, (E x).qDegree = x.qDegree := fun x => by
    unfold KhovanovB.EnhancedState.qDegree
    rw [hheight x, hlab x]
    exact congrArg₂ (· + ·) (congrArg₂ (fun u v : ℕ => (u : ℤ) - (v : ℤ))
      (card_filter_comp (circ x.state).symm x.label false)
      (card_filter_comp (circ x.state).symm x.label true)) rfl
  have hrk : ∀ (Q : PD) (q : Q.Orientation),
      Module.finrank ℤ (OddKhovanov.chainPiece ℤ Q q i j) = Nat.card {x // _} := fun Q q =>
    KhovanovOdd.finrank_of_mem_iff_repr (KhovanovOdd.chainBasis ℤ Q) _ _
      (KhovanovOdd.mem_chainPiece_iff q i j)
  rw [hrk, hrk]
  refine Nat.card_congr (E.subtypeEquiv fun x => ?_)
  simp only [hheight x, hdeg x]
  have e1 := hcount (-1)
  have e2 := hcount 1
  simp only [PD.Crossing] at e1 e2 ⊢
  rw [e1, e2]

end StandardForms.OddMutation
