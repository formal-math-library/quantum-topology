/-
Heights and cell functions on one collapsed group.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.PlateGroups
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.ProductEnds

/-!
# The heights of a collapsed group

A group that passes its test takes any two values at the ends of its chain, equal ones when its
plate has a lake side, by a height without jumps; and a function of cells that is kept across its
inner glued regions is one on its chain.

## Main results

* `PatternedComplex.glue_quad`: the regions glued to a four-sided one.
* `PatternedComplex.IsCollapsible.exists_nodeHeight`,
  `PatternedComplex.IsCollapsible.eq_of_invariant`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex}

/-- **The rim glued to a four-sided one runs backwards.** -/
theorem glue_quad {c : Fin C.size} (hg : C.kind c = .glued)
    (hrim : C.next (C.next (C.next (C.next c))) = c) :
    C.glue (C.next c) = C.next (C.next (C.next (C.glue c))) ∧
      C.glue (C.next (C.next c)) = C.next (C.next (C.glue c)) ∧
      C.glue (C.next (C.next (C.next c))) = C.next (C.glue c) ∧
      C.next (C.next (C.next (C.next (C.glue c)))) = C.glue c := by
  have step : ∀ y, C.kind y = .glued → C.next (C.glue (C.next y)) = C.glue y :=
    fun y hy => C.next_glue_next y hy
  have h₁ : C.kind (C.next c) = .glued := (C.kind_next c).trans hg
  have h₂ : C.kind (C.next (C.next c)) = .glued := (C.kind_next _).trans h₁
  have h₃ : C.kind (C.next (C.next (C.next c))) = .glued := (C.kind_next _).trans h₂
  have e₃ : C.next (C.glue c) = C.glue (C.next (C.next (C.next c))) := by
    have := step _ h₃
    rwa [hrim] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e₃, step _ h₂, step _ h₁]
  · rw [e₃, step _ h₂]
  · exact e₃.symm
  · rw [e₃, step _ h₂, step _ h₁, step _ hg]

/-- Lists related member by member have related members. -/
private theorem exists_of_forall₂ {α β : Type*} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) : (∀ a ∈ l, ∃ b ∈ m, R a b) ∧ ∀ b ∈ m, ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp
  | cons he _ ih =>
    exact ⟨List.forall_mem_cons.2 ⟨⟨_, List.mem_cons_self, he⟩,
        fun a ha => (ih.1 a ha).imp fun b hb => ⟨List.mem_cons_of_mem _ hb.1, hb.2⟩⟩,
      List.forall_mem_cons.2 ⟨⟨_, List.mem_cons_self, he⟩,
        fun b hb => (ih.2 b hb).imp fun a ha => ⟨List.mem_cons_of_mem _ ha.1, ha.2⟩⟩⟩

variable {r : C.CapRecord} {V : Finset (Fin C.size)}

namespace IsCollapsible

/-- The darts of a tested group are closed under the rotation and the flip. -/
theorem closed (h : C.IsCollapsible V r) :
    (∀ d ∈ r.node, C.rot d ∈ r.node) ∧ ∀ d ∈ r.node, C.flip d ∈ r.node := by
  obtain ⟨hQ, D, out, hD, -, -⟩ := h
  exact ⟨fun d hd => hD.kept_eq ▸ D.rot_mem d (hD.kept_eq.symm ▸ hd),
    fun d hd => hD.kept_eq ▸ D.flip_mem d (hD.kept_eq.symm ▸ hd)⟩

/-- The darts of a tested group are closed along rims. -/
theorem next_mem (h : C.IsCollapsible V r) {d : Fin C.size} (hd : d ∈ r.node) :
    C.next d ∈ r.node :=
  h.closed.1 _ (h.closed.2 d hd)

/-- **A tested group takes any values at the ends of its chain without jumps.** -/
theorem exists_nodeHeight {A : Type*} (h : C.IsCollapsible V r) (hs : C.HasSteadyBridges)
    (hcap : C.IsVertexCapped) (hV : C.IsProductSet V)
    {a b : A} (hab : (r.lakes : ℕ) ≠ 0 → a = b) :
    ∃ (hQ : C.IsUngluable (C.chainDarts r.out)) (D : (C.unglue hQ).PlateData)
      (G : D.PlateDart → A), D.IsPlateOf r.node [] ∧
      (∀ u, G (D.plateNext (D.plateFlip u)) = G u) ∧
      (∀ u, D.plateKind u = .glued → G (D.plateNext (D.plateGlue u)) = G u) ∧
      (∀ u, D.plateKind u ≠ .glued → (∀ d, u = .old d → C.kind d.1 ≠ .glued) →
        G (D.plateNext u) = G u) ∧
      ∀ o ∈ r.out, ∀ (h₀ : o ∈ D.kept) (h₁ : C.next o ∈ D.kept)
        (h₂ : C.next (C.next o) ∈ D.kept) (h₃ : C.next (C.next (C.next o)) ∈ D.kept),
        G (.old ⟨o, h₀⟩) = a ∧ G (.old ⟨_, h₁⟩) = a ∧ G (.old ⟨_, h₂⟩) = b ∧
          G (.old ⟨_, h₃⟩) = b := by
  classical
  obtain ⟨hQ, D, out, hD, hout, htest⟩ := h
  by_cases hl : (r.lakes : ℕ) ≠ 0
  · obtain rfl := hab hl
    exact ⟨hQ, D, fun _ => a, hD, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  have hl' : r.lakes = 0 := Fin.ext (not_not.1 hl)
  have hglu : ∀ x ∈ C.chainDarts r.out, C.kind x = .glued := hQ.kind
  have hmem := (exists_of_forall₂ hout).2
  have hmem' : ∀ o ∈ r.out, ∀ hm : o ∈ D.kept, D.dartNumber (.old ⟨o, hm⟩) ∈ out :=
    fun o ho hm => by
      obtain ⟨u, hu, _, rfl⟩ := (exists_of_forall₂ hout).1 o ho
      exact hu
  have hend : ∀ i d, D.side i = some d → (C.unglue hQ).kind ((C.unglue hQ).flip d) ≠ .glued ∧
      (C.unglue hQ).kind ((C.unglue hQ).flip ((C.unglue hQ).next ((C.unglue hQ).next d))) ≠
        .glued := by
    intro i d hd
    obtain ⟨p, hp, -⟩ := hD.exists_plate i
    simp at hp
  have hcapQ : ((C.unglue hQ).plated D).IsVertexCapped :=
    PlateData.isVertexCapped_plated (hcap.unglue hQ)
  obtain ⟨g, hg⟩ : ∃ g, ((C.unglue hQ).plated D).IsEndHeight out g := by
    rcases htest with htest | ⟨hP, hall, hch, hconn, -, hχ, hmarks, -⟩
    · rw [hl'] at htest
      exact htest.exists_isEndHeight hcapQ
        (PlateData.hasOpenSideEdges_plated ((hs.hasOpenSideEdges hcap).unglue hQ) hend)
    · rw [hl'] at hch hmarks
      refine hP.exists_isEndHeight hall hconn hχ hmarks hch fun u hu v hv => ?_
      obtain ⟨o, ho, hm, rfl⟩ := hmem u hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
      rw [Equiv.coe_toEmbedding, PlateData.plated_next_apply, PlateData.plated_flip_apply]
      refine fun e => ?_
      have e' := D.dartNumber.injective e
      rcases w with ⟨d, hd⟩ | ⟨i, j⟩ | ⟨i, c⟩
      · have hdV : (d : Fin C.size) ∈ V := by
          simp only [PlateData.verticals, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact hw
        have := congrArg (fun u => match u with
          | .old x => C.kind x.1
          | _ => RegionKind.lake) e'
        simp only [PlateData.plateNext, PlateData.plateFlip] at this
        have hk := hglu o (Finset.mem_union_left _
          (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨o, ho, List.mem_cons_self⟩)))
        have he : C.kind (C.flip (C.next d)) = .lake := hV.kind_end d hdV
        exact absurd (he.symm.trans (this.trans hk)) (by decide)
      · have hj : j = 1 ∨ j = 3 := by
          simp [PlateData.verticals] at hw
          exact hw.1
        rcases hj with rfl | rfl <;> simp [PlateData.plateNext, PlateData.plateFlip] at e'
      · simp [PlateData.verticals] at hw
  refine ⟨hQ, D, fun u => if g (D.dartNumber u) then b else a, hD,
    fun u => ?_, fun u hu => ?_, fun u hu hold => ?_, fun o ho h₀ h₁ h₂ h₃ => ?_⟩
  · beta_reduce
    rw [← PlateData.plated_rot_apply, hg.apply_rot]
  · beta_reduce
    rw [← PlateData.plated_next_apply, ← PlateData.plated_glue_apply, hg.apply_next_glue _
      ((PlateData.plated_kind_apply u).trans hu)]
  · beta_reduce
    rw [← PlateData.plated_next_apply, hg.apply_next _
      ((PlateData.plated_kind_apply u).trans_ne hu)]
    intro hq
    obtain ⟨x, hx, e⟩ := mem_quadDarts.1 hq
    obtain ⟨o, ho, hm, rfl⟩ := hmem x hx
    have key : ∀ y : D.kept, u = .old y → y.1 = o ∨ y.1 = C.next o ∨ y.1 = C.next (C.next o) ∨
        y.1 = C.next (C.next (C.next o)) → False := fun y hy hy' => by
      refine hold y hy (hglu y.1 (Finset.mem_union_left _ (List.mem_toFinset.2
        (List.mem_flatMap.2 ⟨o, ho, ?_⟩))))
      exact List.mem_cons.2 (hy'.imp id fun e => List.mem_cons.2 (e.imp id fun e =>
        List.mem_cons.2 (e.imp id fun e => List.mem_singleton.2 e)))
    simp only [PlateData.plated_next_apply, D.dartNumber.apply_eq_iff_eq,
      PlateData.plateNext] at e
    rcases e with e | e | e | e
    exacts [key _ e (.inl rfl), key _ e (.inr (.inl rfl)), key _ e (.inr (.inr (.inl rfl))),
      key _ e (.inr (.inr (.inr rfl)))]
  · have hn : ∀ y : D.kept, ((C.unglue hQ).plated D).next (D.dartNumber (.old y)) =
        D.dartNumber (.old ⟨C.next y.1, D.next_mem y.2⟩) := fun y =>
      PlateData.plated_next_apply _
    obtain ⟨e₀, e₁⟩ := hg.near _ (hmem' o ho h₀)
    obtain ⟨e₂, e₃⟩ := hg.far _ (hmem' o ho h₀)
    rw [hn, hn] at e₂
    rw [hn, hn, hn] at e₃
    rw [hn] at e₁
    let pick : Bool → A := fun t => if t = true then b else a
    exact ⟨congrArg pick e₀, congrArg pick e₁, congrArg pick e₂, congrArg pick e₃⟩

/-- **A function kept across the inner regions of a tested group is one on its chain.** -/
theorem eq_of_invariant {B : Type*} [Nonempty B] (h : C.IsCollapsible V r)
    {φ : Fin C.size → B} (hφ : C.IsCellFunction φ)
    (hglue : ∀ d ∈ r.node, C.glue d ∈ r.node → φ (C.glue d) = φ d)
    {o p : Fin C.size} (ho : o ∈ r.out) (hp : p ∈ r.out) : φ o = φ p := by
  classical
  obtain ⟨hQ, D, out, hD, hout, htest⟩ := h
  have hchain : ((C.unglue hQ).plated D).IsOuterChain out (decide (r.lakes = 0)) :=
    htest.elim (fun h => h.chain) fun ⟨_, h⟩ => h.2.1
  have hmem' : ∀ o ∈ r.out, ∃ hm : o ∈ D.kept, D.dartNumber (.old ⟨o, hm⟩) ∈ out := fun o ho => by
    obtain ⟨u, hu, hm, rfl⟩ := (exists_of_forall₂ hout).1 o ho
    exact ⟨hm, hu⟩
  have hφn : ∀ d, φ (C.next d) = φ d := fun d => (hφ (C.flip d)).1.trans (hφ d).2
  have hside : ∀ i, False := fun i : Fin D.sides => by
    obtain ⟨p, hp, -⟩ := hD.exists_plate i
    simp at hp
  obtain ⟨ψ, hψold, hψrf, -⟩ := D.exists_cellFunction (φ := φ) hφ fun i => (hside i).elim
  let f := fun z => ψ (D.dartNumber.symm z)
  have hf : ∀ u, f (D.dartNumber u) = ψ u := fun u => congrArg ψ (D.dartNumber.symm_apply_apply u)
  have hfflip : ∀ z, f (((C.unglue hQ).plated D).flip z) = f z := fun z => by
    obtain ⟨u, rfl⟩ := D.dartNumber.surjective z
    rw [PlateData.plated_flip_apply, hf, hf, (hψrf u).2]
  have hfnext : ∀ z, f (((C.unglue hQ).plated D).next z) = f z := fun z => by
    obtain ⟨u, rfl⟩ := D.dartNumber.surjective z
    rw [PlateData.plated_next_apply, hf, hf]
    have e := (hψrf (D.plateFlip u)).1
    rw [D.plateFlip_plateFlip] at e
    rw [e, (hψrf u).2]
  have hfglue : ∀ z, f (((C.unglue hQ).plated D).glue z) = f z := fun z => by
    obtain ⟨u, rfl⟩ := D.dartNumber.surjective z
    rw [PlateData.plated_glue_apply, hf, hf]
    rcases u with ⟨d, hd⟩ | x | ⟨i, b⟩
    · by_cases hx : ∃ x, D.IsCorner x d
      · exact (hside hx.choose.1).elim
      · rw [D.plateGlue_old hd hx, hψold, hψold]
        have hg' := D.glue_mem d hd fun i e j he hc => hx ⟨(i, j), e, he, hc⟩
        show φ ((C.unglue hQ).glue d) = φ d
        by_cases hW : (d : Fin C.size) ∈ C.chainDarts r.out
        · exact congrArg φ ((glue_unglue hQ d).trans (if_pos hW))
        · have eg : (C.unglue hQ).glue d = C.glue d := (glue_unglue hQ d).trans (if_neg hW)
          exact (congrArg φ eg).trans (hglue d (hD.kept_eq ▸ hd) (eg ▸ hD.kept_eq ▸ hg'))
    · exact (hside x.1).elim
    · rfl
  obtain ⟨ho', hou⟩ := hmem' o ho
  obtain ⟨hp', hpu⟩ := hmem' p hp
  have := hchain.eq_of_invariant hfnext (fun z => ?_) hou hpu
  · rwa [hf, hf, hψold, hψold] at this
  · exact (StateCircles.circleSetoid_le (r := Setoid.ker f) (fun x => (hfflip x).symm)
      (fun x => (hfglue x).symm) (circleSetoid_boundaryMate z)).symm

end IsCollapsible

end NormalSurfaces.Knottedness.PatternedComplex
