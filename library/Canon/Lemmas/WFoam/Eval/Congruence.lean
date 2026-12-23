import Canon.Lemmas.WFoam.Eval.ValuePart
import Canon.Lemmas.WFoam.Eval.Restrict
import Canon.Lemmas.WFoam.WenfulSpan
import Canon.Lemmas.WFoam.Symbol.AugSpan

/-!
# The evaluation on classes of orientable foams

The congruence of `WFoamB.wTFo` ranges over diagrams with wens, and it is generated also by
unzips and by wenjugation, which carry the boxes of one evaluation to the boxes of another one.
So a family of boxes is considered at once: if every relation of orientable foams changes the
values only by diagrams with a wen and an arrow end on one word and every auxiliary operation
carries the values for some member of the family to the values for another one, then congruent
diagrams have the same values modulo these diagrams, and congruent diagrams without wens have
the same values.

## Main definitions

* `WFoamB.ArrowSpace.IsValueFamily`: the hypotheses on a family of boxes.
* `WFoamB.ArrowSpace.classValue`: the value on a class, through a diagram without wens.

## Main results

* `WFoamB.ArrowSpace.IsValueFamily.value_sub_mem_of_cong`,
  `WFoamB.ArrowSpace.IsValueFamily.value_eq_of_cong`,
  `WFoamB.ArrowSpace.IsValueFamily.classValue_classOf`.
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

open ArrowAlgebra

variable {K : Type*} [Field K]

/-- A family of boxes that is closed under shifting the numbers of the vertices and in which,
modulo the diagrams with a wen and an arrow end on one word, the relations of orientable foams
keep the values and every auxiliary operation carries the values of a member to those of a
member that depends only on the skeleton. -/
structure IsValueFamily (𝒳 : Set (BoxValues K)) : Prop where
  /-- The family is closed under shifting the numbers of the vertices. -/
  shift : ∀ X ∈ 𝒳, ∀ n, X.shift n ∈ 𝒳
  /-- The relations keep the values. -/
  rel : ∀ X ∈ 𝒳, ∀ d d' : Diagram Bool, ORel d d' → ∀ m,
    value K true X d m - value K true X d' m ∈ wenfulSpan K true
  /-- The auxiliary operations carry values to values. -/
  aux : ∀ X ∈ 𝒳, ∀ (i : (End ⊕ End ⊕ End) ⊕ Unit) (d : Diagram Bool), d.Valid →
    ∃ X' ∈ 𝒳, ∀ d' : Diagram Bool, d'.Valid → Same (d.skeleton : Diagram Bool) d'.skeleton →
      ∀ m, value K true X (ofoamAux i d') m - aux K true i (value K true X' d' m) ∈
        wenfulSpan K true

/-- **Congruent diagrams have the same values** modulo the diagrams with a wen and an arrow end
on one word, for every member of a family. -/
theorem IsValueFamily.value_sub_mem_of_cong {𝒳 : Set (BoxValues K)} (h : IsValueFamily 𝒳)
    {a b : Diagram Bool} (hab : Cong ORel ofoamAux a b) :
    ∀ X ∈ 𝒳, ∀ m,
      value K true X a.proper m - value K true X b.proper m ∈ wenfulSpan K true := by
  have hskel : ∀ {x y : Diagram Bool}, Cong ORel ofoamAux x y →
      Same (x.proper.skeleton : Diagram Bool) y.proper.skeleton := fun hxy =>
    (hxy.mono (M' := fun d d' => ORel d d' ∨ Forget d d') _ _
      fun _ _ e => Or.inl e).same_skeleton_orientable
  refine (hab (fun x y => Cong ORel ofoamAux x y ∧ ∀ X ∈ 𝒳, ∀ m,
      value K true X x.proper m - value K true X y.proper m ∈ wenfulSpan K true)
    ⟨fun x => ⟨Cong.refl _ _ x, fun X _ m => by rw [sub_self]; exact Submodule.zero_mem _⟩,
      fun e => ⟨e.1.symm, fun X hX m => ?_⟩, fun e e' => ⟨e.1.trans _ _ e'.1, fun X hX m => ?_⟩⟩
    ?_ ?_ ?_ ?_).2
  · rw [← neg_sub]
    exact Submodule.neg_mem _ (e.2 X hX m)
  · rw [← sub_add_sub_cancel]
    exact Submodule.add_mem _ (e.2 X hX m) (e'.2 X hX m)
  · intro x y e
    refine ⟨Cong.of _ _ e, fun X hX m => ?_⟩
    rw [proper_of_valid e.1, proper_of_valid e.2.1]
    exact h.rel X hX x y e m
  · intro x x' y y' ex ey
    refine ⟨Cong.juxt _ _ ex.1 ey.1, fun X hX m => ?_⟩
    have hv : x'.proper.vertices.length = x.proper.vertices.length :=
      congrArg List.length (hskel ex.1).2.1
    rw [proper_of_valid (valid_properJuxt x y), proper_of_valid (valid_properJuxt x' y'),
      properJuxt, properJuxt, value_juxt K true X (valid_proper x) (valid_proper y),
      value_juxt K true X (valid_proper x') (valid_proper y'), hv]
    unfold juxtSeries
    rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun p _ => ?_
    have e : ∀ u u' w w' : Raw K true, juxt K true u w - juxt K true u' w' =
        juxt K true (u - u') w + juxt K true u' (w - w') := fun u u' w w' => by
      rw [map_sub, LinearMap.sub_apply, map_sub]
      abel
    rw [e]
    exact Submodule.add_mem _ (juxt_mem_wenfulSpan_left (ex.2 X hX _) _)
      (juxt_mem_wenfulSpan_right _ (ey.2 _ (h.shift X hX _) _))
  · intro ins out D x y e
    refine ⟨Cong.rewire _ _ D e.1, fun X hX m => ?_⟩
    rw [proper_of_valid (valid_properOp _ x), proper_of_valid (valid_properOp _ y),
      ← properOp_proper _ x, ← properOp_proper _ y,
      properOp_of_valid (valid_proper x) ((valid_proper x).rewire D),
      properOp_of_valid (valid_proper y) ((valid_proper y).rewire D),
      value_rewire K true X (valid_proper x) D, value_rewire K true X (valid_proper y) D,
      ← map_sub]
    exact rewire_mem_wenfulSpan D (e.2 X hX m)
  · intro i x y e
    refine ⟨Cong.aux _ _ i e.1, fun X hX m => ?_⟩
    rw [proper_of_valid (valid_properOp _ x), proper_of_valid (valid_properOp _ y),
      ← properOp_proper _ x, ← properOp_proper _ y,
      properOp_of_valid (valid_proper x) (valid_ofoamAux (valid_proper x) i),
      properOp_of_valid (valid_proper y) (valid_ofoamAux (valid_proper y) i)]
    obtain ⟨X', hX', hval⟩ := h.aux X hX i x.proper (valid_proper x)
    have h1 := hval x.proper (valid_proper x) (Same.of_eq rfl) m
    have h2 := hval y.proper (valid_proper y) (hskel e.1) m
    have h3 := aux_mem_wenfulSpan i (e.2 X' hX' m)
    rw [map_sub] at h3
    have h4 := Submodule.sub_mem _ (Submodule.add_mem _ h1 h3) h2
    convert h4 using 1
    abel

/-- The skeleton of the skeleton, with any chord attributes, is the skeleton. -/
theorem skeleton_unit_skeleton (d : Diagram Bool) :
    ((d.skeleton : Diagram Unit).skeleton : Diagram Bool) = d.skeleton := by
  simp [Diagram.skeleton, List.map_map, List.filter_filter, Function.comp_def]

/-- The class of the skeleton of a valid diagram without wens is a skeleton of orientable
foams. -/
theorem exists_skeleton_of_wenFree {d : Diagram Bool} (hd : d.Valid) (hw : d.WenFree) :
    ∃ s : oSkeletonSig.Kind, IsOnSkeleton true s d.skeleton := by
  refine ⟨⟨Quot.mk _ d, classOf ORel ofoamAux d, isGenerated_classOf_wTFo hd hw, rfl⟩, ?_⟩
  change Quot.mk _ _ = Quot.mk _ d
  rw [skeleton_unit_skeleton]
  exact mk_skeleton_eq_mk d hd

/-- **Congruent diagrams without wens have the same values.** -/
theorem IsValueFamily.value_eq_of_cong {𝒳 : Set (BoxValues K)} (h : IsValueFamily 𝒳)
    {a b : Diagram Bool} (ha : a.Valid) (haw : a.WenFree) (hb : b.Valid) (hbw : b.WenFree)
    (hab : Cong ORel ofoamAux a b) {X : BoxValues K} (hX : X ∈ 𝒳) :
    value K true X a = value K true X b := by
  funext m
  obtain ⟨s, hs⟩ := exists_skeleton_of_wenFree ha haw
  have hs' : IsOnSkeleton true s b.skeleton := by
    change Quot.mk _ _ = s.1
    rw [← (hs : Quot.mk _ _ = s.1), skeleton_unit_skeleton,
      skeleton_unit_skeleton, mk_skeleton_eq_mk b hb,
      mk_skeleton_eq_mk a ha]
    exact Quot.sound ((Cong.symm _ _ hab).mono _ _ fun _ _ e => Or.inl e)
  have h0 := h.value_sub_mem_of_cong hab X hX m
  rw [proper_of_valid ha, proper_of_valid hb] at h0
  exact sub_eq_zero.1 (eq_zero_of_mem_part_of_mem_wenfulSpan K s m (Submodule.sub_mem _
    (value_mem_part true X ha (Or.inr haw) hs m)
      (value_mem_part true X hb (Or.inr hbw) hs' m)) h0)

open Classical in
/-- The value on a class of orientable foams: the value on a valid diagram of the class without
wens, and zero if there is none. For the members of a family (`IsValueFamily`) it does not
depend on that diagram. -/
noncomputable def classValue (X : BoxValues K) (x : FoamClass ORel ofoamAux) : ℕ → Raw K true :=
  if h : ∃ d : Diagram Bool, d.Valid ∧ d.WenFree ∧ classOf ORel ofoamAux d = x then
    value K true X h.choose
  else 0

/-- The value on the class of a diagram without wens is the value of the diagram. -/
theorem IsValueFamily.classValue_classOf {𝒳 : Set (BoxValues K)} (h : IsValueFamily 𝒳)
    {X : BoxValues K} (hX : X ∈ 𝒳) {d : Diagram Bool} (hd : d.Valid) (hw : d.WenFree) :
    classValue X (classOf ORel ofoamAux d) = value K true X d := by
  have he : ∃ d' : Diagram Bool, d'.Valid ∧ d'.WenFree ∧
      classOf ORel ofoamAux d' = classOf ORel ofoamAux d := ⟨d, hd, hw, rfl⟩
  unfold classValue
  rw [dif_pos he]
  exact h.value_eq_of_cong he.choose_spec.1 he.choose_spec.2.1 hd hw
    ((Cong.equivalence _ _).eqvGen_iff.1 (Quot.eqvGen_exact he.choose_spec.2.2)) hX

end ArrowSpace

end WFoamB
