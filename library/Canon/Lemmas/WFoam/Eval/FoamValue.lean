import Canon.Lemmas.WFoam.Eval.Congruence
import Canon.Lemmas.WFoam.Eval.GroupLikeStandard
import Canon.Lemmas.WFoam.Eval.Filtration
import Canon.Lemmas.WFoam.Unique.Value
import Canon.WFoam.Expansion

/-!
# The evaluation as a map of orientable foams to arrow diagrams

A member of a family of boxes (`WFoamB.ArrowSpace.IsValueFamily`) gives a map from the orientable
w-tangled foams of every skeleton to the sequences of arrow diagrams on that skeleton. It
commutes with the wiring diagrams when the boxes do not depend on the numbers of the vertices,
with an auxiliary operation where the value of diagrams does, it respects the filtrations, and
its values are group-like when the boxes are.

## Main definitions

* `WFoamB.ArrowSpace.foamValue`.

## Main results

* `WFoamB.ArrowSpace.IsValueFamily.foamValue_wire`,
  `WFoamB.ArrowSpace.IsValueFamily.foamValue_aux`,
  `WFoamB.ArrowSpace.IsValueFamily.extend_foamValue_eq_zero`,
  `WFoamB.ArrowSpace.IsValueFamily.extend_foamValue_resolution`,
  `WFoamB.ArrowSpace.IsValueFamily.isGroupLike_foamValue`.
-/

namespace WFoamB

open Diagram AlgStructure

namespace Diagram

/-- The disjoint union of valid diagrams is valid. -/
theorem valid_juxtAll {σ : Type} (l : List (Diagram σ)) (h : ∀ d ∈ l, d.Valid) :
    (Diagram.juxtAll l).Valid := by
  induction l with
  | nil => exact valid_empty
  | cons d l ih =>
    exact (h d (List.mem_cons_self ..)).juxt (ih fun e he => h e (List.mem_cons_of_mem _ he))

/-- The disjoint union of valid diagrams without wens is one. -/
theorem valid_wenFree_juxtAll {σ : Type} (l : List (Diagram σ))
    (h : ∀ d ∈ l, d.Valid ∧ d.WenFree) :
    (Diagram.juxtAll l).Valid ∧ (Diagram.juxtAll l).WenFree := by
  refine ⟨valid_juxtAll l fun d hd => (h d hd).1, ?_⟩
  induction l with
  | nil => exact List.not_mem_nil
  | cons d l ih =>
    exact (wenFree_juxt _ _).2
      ⟨(h d (List.mem_cons_self ..)).2, ih fun e he => h e (List.mem_cons_of_mem _ he)⟩

end Diagram

/-- Every object of `wTFo` is the class of a valid diagram without wens on its skeleton. -/
theorem exists_wenFree_rep_wTFo (α : oSkeletonSig.Kind) (x : wTFo.Obj α) :
    ∃ d : Diagram Bool, d.Valid ∧ d.WenFree ∧ classOf ORel ofoamAux d = x.1 ∧
      ArrowSpace.IsOnSkeleton true α d.skeleton := by
  obtain ⟨d, hd, hw, hx⟩ := isFoamData_wTFo.exists_rep x.2.1
  refine ⟨d, hd, hw, hx, ?_⟩
  change Quot.mk _ _ = α.1
  rw [ArrowSpace.skeleton_unit_skeleton]
  exact (ArrowSpace.mk_skeleton_eq_mk d hd).trans
    ((congrArg FoamClass.skeleton hx).trans x.2.2)

namespace ArrowSpace

open ArrowAlgebra

variable {K : Type*} [Field K]

/-- The value of a member of a family on the orientable foams of every skeleton. -/
noncomputable def foamValue (X : BoxValues K) :
    ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m :=
  fun α x m => ⟨classValue X x.1 m, by
    obtain ⟨d, hd, hw, hx, -⟩ := exists_wenFree_rep_wTFo α x
    have he : ∃ d : Diagram Bool, d.Valid ∧ d.WenFree ∧ classOf ORel ofoamAux d = x.1 :=
      ⟨d, hd, hw, hx⟩
    unfold classValue
    rw [dif_pos he]
    obtain ⟨h1, h2, h3⟩ := he.choose_spec
    refine value_mem_part true X h1 (Or.inr h2) ?_ m
    change Quot.mk _ _ = α.1
    rw [skeleton_unit_skeleton]
    exact (mk_skeleton_eq_mk _ h1).trans ((congrArg FoamClass.skeleton h3).trans x.2.2)⟩

/-- The value of the empty diagram. -/
theorem value_empty (o : Bool) (X : BoxValues K) :
    value K o X Diagram.empty = fun m => if m = 0 then of K o Diagram.empty else 0 := by
  have : IsEmpty (Fin (Diagram.empty : Diagram Bool).chords.length ⊕
      Fin (Diagram.empty : Diagram Bool).vertices.length) :=
    ⟨fun x => x.elim Fin.elim0 Fin.elim0⟩
  have : IsEmpty (Fin (Diagram.empty : Diagram Bool).caps) := ⟨Fin.elim0⟩
  let e : BoxSlot (Fin (Diagram.empty : Diagram Bool).chords.length ⊕
      Fin (Diagram.empty : Diagram Bool).vertices.length)
        (Fin (Diagram.empty : Diagram Bool).caps) ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
  rw [value, boxEval_eq K o _ _ valid_empty.isLabelling_slotAt e]
  have hF : (Diagram.frameWith (fun x => ((Diagram.empty : Diagram Bool).slotAt x).map e)
      (Diagram.empty : Diagram Bool)) = (Diagram.empty : Diagram Unit) := rfl
  rw [hF]
  funext m
  have h1 : boxProd (n := 0) e.toEmbedding (X.two Diagram.empty) (X.one Diagram.empty) = 1 := by
    unfold boxProd
    simp [Finset.univ_eq_empty]
  unfold fillSeries
  rw [h1, GradedCompletion.component_one]
  split_ifs with hm
  · have hid : fill K o (Diagram.empty : Diagram Unit) (1 : ArrowAlgebra K 0) =
        of K o ((1 : StrandDiagram 0).fillIn Diagram.empty) := by
      have hfr := (valid_empty.isLabelling_slotAt.map e).isFrame
      rw [hF] at hfr
      rw [← fill_of K o hfr]
      rfl
    rw [hid]
    rfl
  · exact map_zero _

/-- The value of a disjoint union, for boxes that do not depend on the numbers of the
vertices. -/
theorem value_juxtAll_ofFn (o : Bool) (X : BoxValues K) (hX : ∀ k, X.shift k = X) :
    ∀ {n : ℕ} (d : Fin n → Diagram Bool), (∀ i, (d i).Valid) → ∀ m,
      value K o X (Diagram.juxtAll (List.ofFn d)) m =
        ∑ t ∈ Finset.Nat.antidiagonalTuple n m,
          juxtAll K o (List.ofFn fun i => value K o X (d i) (t i))
  | 0, d, _, m => by
    rw [show Diagram.juxtAll (List.ofFn d) = Diagram.empty from rfl, value_empty]
    dsimp only
    cases m with
    | zero =>
      rw [Finset.Nat.antidiagonalTuple_zero_zero, Finset.sum_singleton, if_pos rfl]
      rfl
    | succ m =>
      rw [Finset.Nat.antidiagonalTuple_zero_succ, Finset.sum_empty, if_neg (Nat.succ_ne_zero m)]
  | n + 1, d, hd, m => by
    have h1 : Diagram.juxtAll (List.ofFn d) =
        Diagram.juxt (d 0) (Diagram.juxtAll (List.ofFn fun i => d i.succ)) := by
      rw [List.ofFn_succ]
      rfl
    have h2 := Diagram.valid_juxtAll (List.ofFn fun i => d i.succ) fun e he => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
      exact hd i.succ
    rw [h1, value_juxt K o X (hd 0) h2, hX, sum_antidiagonalTuple_succ]
    unfold juxtSeries
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [value_juxtAll_ofFn o X hX (fun i => d i.succ) (fun i => hd i.succ), map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [List.ofFn_succ]
    rfl

variable {𝒳 : Set (BoxValues K)} (h : IsValueFamily 𝒳) {X : BoxValues K} (hX : X ∈ 𝒳)

include h hX

/-- The value on a foam is the value on each of its diagrams without wens. -/
theorem IsValueFamily.coe_foamValue {α : oSkeletonSig.Kind} (x : wTFo.Obj α) {d : Diagram Bool}
    (hd : d.Valid) (hw : d.WenFree) (hx : classOf ORel ofoamAux d = x.1) (m : ℕ) :
    (foamValue X α x m).1 = value K true X d m := by
  change classValue X x.1 m = _
  rw [← hx, h.classValue_classOf hX hd hw]

/-- The value commutes with the wiring diagrams. -/
theorem IsValueFamily.foamValue_wire (hs : ∀ k, X.shift k = X)
    (D : (Σ (ins : List (List Bool)) (out : List Bool), WiringDiagram ins out) ×
      List oSkeletonSig.Kind) (a : ∀ i : Fin D.2.length, wTFo.Obj (D.2.get i)) :
    foamValue X (oSkeletonSig.cod (Sum.inl D)) (wTFo.op (Sum.inl D) a) =
      (Aswo K).op (Sum.inl D) fun i => foamValue X _ (a i) := by
  funext m
  choose d hd hw hx _ using fun i => exists_wenFree_rep_wTFo _ (a i)
  obtain ⟨hJ, hJw⟩ := Diagram.valid_wenFree_juxtAll (List.ofFn d) fun e he => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
    exact ⟨hd i, hw i⟩
  have hcls : classOf ORel ofoamAux (Diagram.rewire D.1.2.2 (Diagram.juxtAll (List.ofFn d))) =
      (wTFo.op (Sum.inl D) a).1 := by
    rw [classOf_rewire _ hJ]
    change _ = FoamClass.rewire _ (FoamClass.juxtAll (List.ofFn fun i => (a i).1))
    congr 1
    rw [show (fun i => (a i).1) = fun i => classOf ORel ofoamAux (d i) from
      funext fun i => (hx i).symm]
    have : ∀ l : List (Diagram Bool), (∀ e ∈ l, e.Valid ∧ e.WenFree) →
        classOf ORel ofoamAux (Diagram.juxtAll l) =
          FoamClass.juxtAll (l.map (classOf ORel ofoamAux)) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons e l ih =>
        refine (classOf_juxt (hl e (List.mem_cons_self ..)).1 (Diagram.valid_wenFree_juxtAll l
          fun e' he' => hl e' (List.mem_cons_of_mem _ he')).1).trans ?_
        rw [ih fun e' he' => hl e' (List.mem_cons_of_mem _ he')]
        rfl
    rw [this _ fun e he => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
      exact ⟨hd i, hw i⟩, List.map_ofFn]
    rfl
  refine Subtype.ext ?_
  rw [h.coe_foamValue hX _ (hJ.rewire _) ((wenFree_rewire _ _).2 hJw) hcls]
  change _ = wire K true D.1.2.2 (fun i m => (foamValue X _ (a i) m).1) m
  rw [value_rewire K true X hJ]
  dsimp only
  rw [value_juxtAll_ofFn true X hs d hd, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [h.coe_foamValue hX (a _) (hd _) (hw _) (hx _)]

/-- The value commutes with an auxiliary operation where the values of diagrams without wens
do. -/
theorem IsValueFamily.foamValue_aux (i : ((End ⊕ End ⊕ End) ⊕ Unit) × oSkeletonSig.Kind)
    (hi : ∀ d : Diagram Bool, d.Valid → d.WenFree → IsOnSkeleton true i.2 d.skeleton →
      value K true X (ofoamAux i.1 d) = fun m => ArrowSpace.aux K true i.1 (value K true X d m))
    (a : ∀ j : Fin (oSkeletonSig.dom (Sum.inr i)).length,
      wTFo.Obj ((oSkeletonSig.dom (Sum.inr i)).get j)) :
    foamValue X (oSkeletonSig.cod (Sum.inr i)) (wTFo.op (Sum.inr i) a) =
      (Aswo K).op (Sum.inr i) fun j => foamValue X _ (a j) := by
  funext m
  obtain ⟨d, hd, hw, hx, hs⟩ := exists_wenFree_rep_wTFo i.2 (a ⟨0, Nat.zero_lt_one⟩)
  have hcls : classOf ORel ofoamAux (ofoamAux i.1 d) = (wTFo.op (Sum.inr i) a).1 := by
    rw [classOf_aux i.1 hd (valid_ofoamAux hd i.1), hx]
    rfl
  refine Subtype.ext ?_
  rw [h.coe_foamValue hX _ (valid_ofoamAux hd i.1) (wenFree_ofoamAux hw i.1) hcls, hi d hd hw hs]
  exact congrArg (ArrowSpace.aux K true i.1) (h.coe_foamValue hX _ hd hw hx m).symm

/-- The value maps the powers of the augmentation ideal to sequences that vanish below their
exponent. -/
theorem IsValueFamily.extend_foamValue_eq_zero
    (h0 : ∀ s, GradedCompletion.component (degreePart K 2) 0 (X.crossing s) = 1) {m : ℕ}
    {α : oSkeletonSig.Kind} (f : wTFo.augSubmodule K m α) {j : ℕ} (hj : j < m) :
    wTFo.extend K (foamValue X) α f.1 j = 0 :=
  extend_eq_zero_of_augPow (classValue X) (foamValue X) isFoamData_wTFo
    (fun d hd hw => ⟨X, h0, fun S =>
      h.classValue_classOf hX (hd.kept S) (isFoamData_wTFo.adm_kept d S hw)⟩)
    (fun _ _ _ => rfl) f.2 hj

/-- The value sends the combination of foams of an arrow diagram to that arrow diagram. -/
theorem IsValueFamily.extend_foamValue_resolution
    (h0 : GradedCompletion.component (degreePart K 2) 0 (X.crossing true) = 1)
    (h1 : GradedCompletion.component (degreePart K 2) 1 (X.crossing true) =
      ArrowAlgebra.of K (StrandDiagram.arrow 0 1))
    (hV : ∀ v t b c, GradedCompletion.component (degreePart K 2) 0 (X.vertex v t b c) = 1)
    (hC : ∀ w, GradedCompletion.component (degreePart K 1) 0 (X.cap w) = 1)
    {m : ℕ} {α : oSkeletonSig.Kind}
    (g : IsHomomorphicExpansion.ArrowGen ORel ofoamAux (fun g => foamGen (Sum.inl g)) m α.1)
    (hw : g.1.WenFree) :
    (wTFo.extend K (foamValue X) α (IsHomomorphicExpansion.resolution ORel ofoamAux
      (fun g => foamGen (Sum.inl g)) K m α.1 g) m).1 = of K true g.1 :=
  extend_resolution (classValue X) (foamValue X) (fun _ _ _ => rfl) g X h0 h1 hV hC fun S => by
    have hd : (g.1.mapChords fun _ => true).Valid := by
      refine ⟨g.2.1.1, ?_⟩
      rw [show (g.1.mapChords fun _ => true).chords.length = g.1.chords.length from
        List.length_map _]
      exact g.2.1.2
    exact h.classValue_classOf hX (hd.kept S) (isFoamData_wTFo.adm_kept _ S hw)

variable [CharZero K]

/-- The values are group-like when the boxes are group-like with leading term `1`. -/
theorem IsValueFamily.isGroupLike_foamValue
    (h₂ : ∀ s, StrandWords.IsGroupLike (X.crossing s))
    (h₂0 : ∀ s, GradedCompletion.component (degreePart K 2) 0 (X.crossing s) = 1)
    (hV : ∀ v t b c, StrandWords.IsGroupLike (X.vertex v t b c))
    (hV0 : ∀ v t b c, GradedCompletion.component (degreePart K 2) 0 (X.vertex v t b c) = 1)
    (h₁ : ∀ w, StrandWords.IsGroupLike (X.cap w))
    (h₁0 : ∀ w, GradedCompletion.component (degreePart K 1) 0 (X.cap w) = 1)
    (α : oSkeletonSig.Kind) (x : wTFo.Obj α) : IsGroupLike K true (foamValue X α x) := by
  obtain ⟨d, hd, hw, hx, hs⟩ := exists_wenFree_rep_wTFo α x
  refine isGroupLike_of_value true X hd ?_ (fun _ => h₁ _) ?_ (fun _ => h₁0 _) hs
    (h.coe_foamValue hX x hd hw hx)
  · rintro (c | v)
    · exact h₂ _
    · exact hV _ _ _ _
  · rintro (c | v)
    · exact h₂0 _
    · exact hV0 _ _ _ _

end ArrowSpace

end WFoamB
