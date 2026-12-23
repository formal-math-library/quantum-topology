import Canon.Lemmas.WFoam.Eval.GeneratorValue
import Canon.Lemmas.WFoam.Symbol.ArrowsToGraded
import Canon.Lemmas.WFoam.WenCancel

/-!
# The evaluation as an expansion of the w-tangled foams with wens

A wen carries no box, so the value of a foam diagram makes sense on skeleta with wens. When it
is kept by the relations of w-tangled foams and the auxiliary operations carry it to the value
(`WFoamB.ArrowSpace.IsWenInvariant`), congruent diagrams have equal values, and the value is a
map of `wTF` to arrow diagrams that commutes with all the operations, is an expansion, and, for
standard boxes with a self-conjugate cap series, commutes with wenjugation.

## Main definitions

* `WFoamB.ArrowSpace.IsWenInvariant`, `WFoamB.ArrowSpace.wenFoamValue`.

## Main results

* `WFoamB.ArrowSpace.IsWenInvariant.isHom_wenFoamValue`,
  `WFoamB.ArrowSpace.IsWenInvariant.isHomomorphicExpansion`.
* `WFoamB.ArrowSpace.IsWenInvariant.isGroupLike_wenFoamValue`,
  `WFoamB.ArrowSpace.IsWenInvariant.isVertexValue_wenFoamValue`,
  `WFoamB.ArrowSpace.IsWenInvariant.isPlacedOnStrands_capValue_wenFoamValue`,
  `WFoamB.ArrowSpace.IsWenInvariant.isWenValue_wenFoamValue`.
-/

namespace WFoamB

open Diagram AlgStructure

/-- A valid arrow diagram gives combinations of w-tangled foams on its skeleton. -/
def IsHomomorphicExpansion.arrowGenOfValid {m : ℕ} {α : skeletonSig.Kind} {d : Diagram Unit}
    (hd : d.Valid) (hm : d.chords.length = m) (hs : ArrowSpace.IsOnSkeleton false α d) :
    ArrowGen WRel foamAux foamGen m α.1 :=
  ⟨d, hd, hm, fun S => by
    have hd' : (d.mapChords fun _ => true).Valid := by
      refine ⟨hd.1, ?_⟩
      rw [show (d.mapChords fun _ => true).chords.length = d.chords.length from
        List.length_map _]
      exact hd.2
    have e : resolve d S = resolve d (S ∩ Finset.range d.chords.length) := by
      unfold resolve
      congr 1
      exact List.filter_congr fun c hc => by simp [List.mem_range.1 hc]
    rw [e, resolve_eq_kept hd' Finset.inter_subset_right]
    refine ⟨isGenerated_classOf_wTF (hd'.kept _), ?_⟩
    refine (skeleton_classOf_kept (M := WRel) (u := foamAux) hd' _).trans ?_
    exact hs⟩

/-- Every object of `wTF` is the class of a valid diagram on its skeleton. -/
theorem exists_rep_wTF (α : skeletonSig.Kind) (x : wTF.Obj α) :
    ∃ d : Diagram Bool, d.Valid ∧ classOf WRel foamAux d = x.1 ∧
      ArrowSpace.IsOnSkeleton false α d.skeleton := by
  obtain ⟨d, hd, -, hx⟩ := isFoamData_wTF.exists_rep x.2.1
  refine ⟨d, hd, hx, ?_⟩
  change Quot.mk _ _ = α.1
  rw [ArrowSpace.skeleton_unit_skeleton]
  exact (ArrowSpace.mk_skeleton_eq_mk d hd).trans
    ((congrArg FoamClass.skeleton hx).trans x.2.2)

namespace ArrowSpace

open ArrowAlgebra

variable {K : Type*} [Field K]

/-- Boxes that do not depend on the numbers of the vertices, whose values on skeleta with wens
are kept by the relations of w-tangled foams and carried to values by the auxiliary
operations. -/
structure IsWenInvariant (X : BoxValues K) : Prop where
  /-- The boxes do not depend on the numbers of the vertices. -/
  shift : ∀ n, X.shift n = X
  /-- The relations keep the values. -/
  rel : ∀ a b : Diagram Bool, WRel a b → value K false X a = value K false X b
  /-- The auxiliary operations carry values to values. -/
  op : ∀ (i : End ⊕ End ⊕ End) (d : Diagram Bool), d.Valid →
    value K false X (foamAux i d) =
      fun m => aux K false (Sum.inl i) (value K false X d m)

variable {X : BoxValues K}

/-- **Congruent diagrams have the same values.** -/
theorem IsWenInvariant.value_proper_eq_of_cong (h : IsWenInvariant X) {a b : Diagram Bool}
    (hab : Cong WRel foamAux a b) : value K false X a.proper = value K false X b.proper := by
  refine hab (fun x y => value K false X x.proper = value K false X y.proper)
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ ?_ ?_ ?_ ?_
  · intro x y e
    have hv : x.Valid ∧ y.Valid := e.elim (fun e => ⟨e.1, e.2.1⟩) fun e => ⟨e.1, e.2.1⟩
    rw [proper_of_valid hv.1, proper_of_valid hv.2]
    exact h.rel x y e
  · intro x x' y y' ex ey
    rw [proper_of_valid (valid_properJuxt x y), proper_of_valid (valid_properJuxt x' y'),
      properJuxt, properJuxt, value_juxt K false X (valid_proper x) (valid_proper y),
      value_juxt K false X (valid_proper x') (valid_proper y'), h.shift, h.shift, ex, ey]
  · intro ins out D x y e
    rw [proper_of_valid (valid_properOp _ x), proper_of_valid (valid_properOp _ y),
      ← properOp_proper _ x, ← properOp_proper _ y,
      properOp_of_valid (valid_proper x) ((valid_proper x).rewire D),
      properOp_of_valid (valid_proper y) ((valid_proper y).rewire D),
      value_rewire K false X (valid_proper x) D, value_rewire K false X (valid_proper y) D, e]
  · intro i x y e
    rw [proper_of_valid (valid_properOp _ x), proper_of_valid (valid_properOp _ y),
      ← properOp_proper _ x, ← properOp_proper _ y,
      properOp_of_valid (valid_proper x) (valid_foamAux (valid_proper x) i),
      properOp_of_valid (valid_proper y) (valid_foamAux (valid_proper y) i),
      h.op i _ (valid_proper x), h.op i _ (valid_proper y), e]

/-- The value on a class of w-tangled foams. -/
noncomputable def IsWenInvariant.classValue (h : IsWenInvariant X) :
    FoamClass WRel foamAux → ℕ → Raw K false :=
  Quot.lift (fun d => value K false X d.proper) fun _ _ e => h.value_proper_eq_of_cong e

/-- The value on the class of a valid diagram is the value of the diagram. -/
theorem IsWenInvariant.classValue_classOf (h : IsWenInvariant X) {d : Diagram Bool}
    (hd : d.Valid) : h.classValue (classOf WRel foamAux d) = value K false X d :=
  congrArg (value K false X) (proper_of_valid hd)

/-- The value on the w-tangled foams of every skeleton. -/
noncomputable def wenFoamValue (h : IsWenInvariant X) :
    ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m :=
  fun α x m => ⟨h.classValue x.1 m, by
    obtain ⟨d, hd, hx, hs⟩ := exists_rep_wTF α x
    rw [← hx, h.classValue_classOf hd]
    exact value_mem_part false X hd (Or.inl rfl) hs m⟩

section General

variable (h : IsWenInvariant X)

/-- The value on a foam is the value on each of its diagrams. -/
theorem IsWenInvariant.coe_wenFoamValue {α : skeletonSig.Kind} (x : wTF.Obj α)
    {d : Diagram Bool} (hd : d.Valid) (hx : classOf WRel foamAux d = x.1) (m : ℕ) :
    (wenFoamValue h α x m).1 = value K false X d m := by
  change h.classValue x.1 m = _
  rw [← hx, h.classValue_classOf hd]

/-- **The value commutes with all the operations of w-tangled foams.** -/
theorem IsWenInvariant.isHom_wenFoamValue : IsHom wTF (Asw K) (wenFoamValue h) := by
  rintro (D | i) a
  · funext m
    choose d hd hx _ using fun i => exists_rep_wTF _ (a i)
    have hJ := Diagram.valid_juxtAll (List.ofFn d) fun e he => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
      exact hd i
    have hall : ∀ l : List (Diagram Bool), (∀ e ∈ l, e.Valid) →
        classOf WRel foamAux (Diagram.juxtAll l) =
          FoamClass.juxtAll (l.map (classOf WRel foamAux)) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons e l ih =>
        refine (classOf_juxt (hl e (List.mem_cons_self ..)) (Diagram.valid_juxtAll l
          fun e' he' => hl e' (List.mem_cons_of_mem _ he'))).trans ?_
        rw [ih fun e' he' => hl e' (List.mem_cons_of_mem _ he')]
        rfl
    have hcls : classOf WRel foamAux (Diagram.rewire D.1.2.2 (Diagram.juxtAll (List.ofFn d))) =
        (wTF.op (Sum.inl D) a).1 := by
      rw [classOf_rewire _ hJ]
      change _ = FoamClass.rewire _ (FoamClass.juxtAll (List.ofFn fun i => (a i).1))
      congr 1
      rw [show (fun i => (a i).1) = fun i => classOf WRel foamAux (d i) from
        funext fun i => (hx i).symm, hall _ fun e he => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
          exact hd i, List.map_ofFn]
      rfl
    refine Subtype.ext ?_
    rw [h.coe_wenFoamValue _ (hJ.rewire _) hcls]
    change _ = wire K false D.1.2.2 (fun i m => (wenFoamValue h _ (a i) m).1) m
    rw [value_rewire K false X hJ]
    dsimp only
    rw [value_juxtAll_ofFn false X h.shift d hd, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [h.coe_wenFoamValue (a _) (hd _) (hx _)]
  · funext m
    obtain ⟨d, hd, hx, -⟩ := exists_rep_wTF i.2 (a ⟨0, Nat.zero_lt_one⟩)
    have hcls : classOf WRel foamAux (foamAux i.1 d) = (wTF.op (Sum.inr i) a).1 := by
      rw [classOf_aux i.1 hd (valid_foamAux hd i.1), hx]
      rfl
    refine Subtype.ext ?_
    rw [h.coe_wenFoamValue _ (valid_foamAux hd i.1) hcls, h.op i.1 d hd]
    exact congrArg (aux K false (Sum.inl i.1)) (h.coe_wenFoamValue _ hd hx m).symm

/-- The linear extension maps the powers of the augmentation ideal to sequences that vanish
below their exponent. -/
theorem IsWenInvariant.extend_wenFoamValue_eq_zero
    (h0 : ∀ s, GradedCompletion.component (degreePart K 2) 0 (X.crossing s) = 1) {m : ℕ}
    {α : skeletonSig.Kind} (f : wTF.augSubmodule K m α) {j : ℕ} (hj : j < m) :
    wTF.extend K (wenFoamValue h) α f.1 j = 0 :=
  extend_eq_zero_of_augPow h.classValue (wenFoamValue h) isFoamData_wTF
    (fun _ hd _ => ⟨X, h0, fun S => h.classValue_classOf (hd.kept S)⟩)
    (fun _ _ _ => rfl) f.2 hj

/-- The value is an expansion for every projection that sends an arrow diagram to the class of
its resolution. -/
theorem IsWenInvariant.isAExpansion_wenFoamValue
    (h0 : ∀ s, GradedCompletion.component (degreePart K 2) 0 (X.crossing s) = 1)
    (h1 : GradedCompletion.component (degreePart K 2) 1 (X.crossing true) =
      ArrowAlgebra.of K (StrandDiagram.arrow 0 1))
    (hV : ∀ v t b c, GradedCompletion.component (degreePart K 2) 0 (X.vertex v t b c) = 1)
    (hC : ∀ w, GradedCompletion.component (degreePart K 1) 0 (X.cap w) = 1)
    (π : ∀ m α, ArrowSpace K false α m →ₗ[K] wTF.GradPiece K m α)
    (hπ : ∀ m α (g : IsHomomorphicExpansion.ArrowGen WRel foamAux foamGen m α.1)
        (hg : ArrowSpace.of K false g.1 ∈ ArrowSpace.part K false α m),
      ∃ hr : IsHomomorphicExpansion.resolution WRel foamAux foamGen K m α.1 g ∈
          wTF.augSubmodule K m α,
        π m α (⟨ArrowSpace.of K false g.1, hg⟩ : ArrowSpace K false α m) =
          wTF.gradMk K m α ⟨_, hr⟩)
    (hsurj : ∀ m α, Function.Surjective (π m α)) :
    IsAExpansion wTF K π (wenFoamValue h) := by
  refine ⟨hsurj, fun m α f =>
    ⟨fun j hj => h.extend_wenFoamValue_eq_zero h0 f hj, fun a ha => ?_⟩⟩
  let L : (wTF.Obj α →₀ K) →ₗ[K] ArrowSpace K false α m :=
    Finsupp.linearCombination K fun x => wenFoamValue h α x m
  have hL : ∀ p, wTF.extend K (wenFoamValue h) α p m = L p := fun p =>
    (Finsupp.linearCombination_apply K p).symm
  let P : Submodule K (ArrowSpace K false α m) :=
    { carrier := {b | ∃ q : wTF.augSubmodule K m α,
        π m α b = wTF.gradMk K m α q ∧ L q.1 = b}
      zero_mem' := ⟨0, by rw [map_zero, map_zero], map_zero L⟩
      add_mem' := by
        rintro b b' ⟨q, hq, hqb⟩ ⟨q', hq', hqb'⟩
        exact ⟨q + q', by rw [map_add, map_add, hq, hq'],
          (map_add L _ _).trans (congrArg₂ (· + ·) hqb hqb')⟩
      smul_mem' := by
        rintro c b ⟨q, hq, hqb⟩
        exact ⟨c • q, by rw [map_smul, map_smul, hq], (map_smul L c _).trans (congrArg _ hqb)⟩ }
  suffices key : a ∈ P by
    obtain ⟨q, hq, hqa⟩ := key
    have h2 : f.1 - q.1 ∈ wTF.augSubmodule K (m + 1) α := by
      have := (Submodule.Quotient.eq _).1 (ha.symm.trans hq)
      exact this
    have h3 : L (f.1 - q.1) = 0 := by
      rw [← hL]
      exact h.extend_wenFoamValue_eq_zero h0 ⟨_, h2⟩ (Nat.lt_succ_self m)
    rw [map_sub, sub_eq_zero, hqa] at h3
    exact (hL f.1).trans h3
  obtain ⟨y, hy, hys⟩ := exists_mk_eq_of_mem_part_false K α m a.2
  clear ha
  have hmem : ∀ d ∈ y.support, of K false d ∈ part K false α m := fun d hd => by
    obtain ⟨hv, hm, hs⟩ := hys d hd
    rw [← hm]
    exact (onPart_of_valid hv (Or.inl rfl)).mem_part hs
  have hgen : ∀ d : y.support, (⟨of K false d.1, hmem d.1 d.2⟩ : ArrowSpace K false α m) ∈ P := by
    rintro ⟨d, hd⟩
    obtain ⟨hv, hm, hs⟩ := hys d hd
    let g := IsHomomorphicExpansion.arrowGenOfValid hv hm hs
    obtain ⟨hr, hπr⟩ := hπ m α g (hmem d hd)
    refine ⟨⟨_, hr⟩, hπr, Subtype.ext ((congrArg Subtype.val (hL _)).symm.trans ?_)⟩
    exact extend_resolution h.classValue (wenFoamValue h) (fun _ _ _ => rfl) g X (h0 true) h1 hV
      hC fun S => h.classValue_classOf (Valid.kept (by
        refine ⟨hv.1, ?_⟩
        rw [show (g.1.mapChords fun _ => true).chords.length = g.1.chords.length from
          List.length_map _]
        exact hv.2) S)
  have hsum : a = ∑ d : y.support, y d.1 • (⟨of K false d.1, hmem d.1 d.2⟩ :
      ArrowSpace K false α m) := by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    rw [← hy, Finset.sum_coe_sort y.support fun d => y d • of K false d]
    conv_lhs => rw [← y.sum_single]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [of, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsum]
  exact Submodule.sum_mem P fun d _ => Submodule.smul_mem P _ (hgen d)

end General

variable [CharZero K] {V : Series K 2} {C : Series K 1}

/-- Standard boxes are invariant when the relations keep their values and the unzips carry
them to values. -/
theorem isWenInvariant_standard
    (hrel : ∀ a b : Diagram Bool, WRel a b →
      value K false (BoxValues.standard (fun _ => V) C) a =
        value K false (BoxValues.standard (fun _ => V) C) b)
    (hu : ∀ (ε : End) (d : Diagram Bool), d.Valid →
      value K false (BoxValues.standard (fun _ => V) C) (unzipAt ε d) = fun m =>
        aux K false (Sum.inl (Sum.inr (Sum.inl ε)))
          (value K false (BoxValues.standard (fun _ => V) C) d m)) :
    IsWenInvariant (BoxValues.standard (fun _ => V) C) where
  shift n := BoxValues.shift_standard (fun _ => V) C n
  rel := hrel
  op := by
    rintro (ε | ε | ε) d hd
    · exact value_switchEdge K false (fun _ => V) C hd ε
    · exact hu ε d hd
    · exact value_delete K false (fun _ => V) C hd ε

variable (h : IsWenInvariant (BoxValues.standard (fun _ => V) C))

include h in
/-- With a self-conjugate cap series, a diagram without wens composed with a wen at every
tangle end has the wenjugate value. -/
theorem IsWenInvariant.value_withEndWens (hself : tailSignSeries K (fun _ => true) C = C)
    {d : Diagram Bool} (hd : d.Valid) (hw : Mark.wen ∉ d.marks) (m : ℕ) :
    value K false (BoxValues.standard (fun _ => V) C)
        (IsHomomorphicExpansion.withEndWens d).proper m =
      aux K false (Sum.inr ()) (value K false (BoxValues.standard (fun _ => V) C) d m) := by
  have he : IsHomomorphicExpansion.withEndWens d = twist (potOf true [] []) d := by
    have h1 : ∀ e : End, IsHomomorphicExpansion.endWens e =
        if potOf true [] [] e then [Mark.wen] else [] := by
      intro e
      induction e using End.cases' <;> simp [IsHomomorphicExpansion.endWens, potOf, End.tangle,
        End.leg, End.cap]
    unfold IsHomomorphicExpansion.withEndWens twist twistEnds twistTypes
    simp [h1, potOf]
  have h2 := h.value_proper_eq_of_cong
    (Cong.of_eqvGen (u := foamAux) (eqvGen_twist_wenjugate hd hw))
  have hv : (WFoamB.wenjugate d).Valid := valid_ofoamAux hd (Sum.inr ())
  rw [proper_of_valid hv, value_wenjugate K false (fun _ => V) C hd, hself] at h2
  rw [he, h2]

/-- **With a self-conjugate cap series the value is a homomorphic expansion of w-tangled
foams.** -/
theorem IsWenInvariant.isHomomorphicExpansion
    (hV0 : GradedCompletion.component (degreePart K 2) 0 V = 1)
    (hC0 : GradedCompletion.component (degreePart K 1) 0 C = 1)
    (hself : tailSignSeries K (fun _ => true) C = C) :
    IsHomomorphicExpansion K (wenFoamValue h) := by
  obtain ⟨π, hres, hsurj⟩ := exists_resolutionProjection_wTF K
  refine ⟨⟨π, hres, h.isAExpansion_wenFoamValue (fun _ => GradedCompletion.component_zero_exp _)
    (by
      change GradedCompletion.component _ 1 (crossingSeries K true) = _
      rw [component_crossingSeries]
      simp)
    (fun v t b c => component_zero_switchSeries _ (by
      split_ifs
      · exact hV0
      · rw [component_tailSignSeries, hV0, map_one]))
    (fun w => component_zero_switchSeries _ hC0) π hres hsurj⟩, h.isHom_wenFoamValue, ?_⟩
  intro β y d hd hw _ α α' x x' hx hx' m
  change (wenFoamValue h α' x' m).1 = aux K false (Sum.inr ()) (wenFoamValue h α x m).1
  change h.classValue x'.1 m = aux K false (Sum.inr ()) (h.classValue x.1 m)
  rw [hx', hx, ← classOf, ← classOf, h.classValue_classOf hd]
  exact h.value_withEndWens hself hd hw m

/-- The values are group-like when the vertex and cap series are group-like with leading
term `1`. -/
theorem IsWenInvariant.isGroupLike_wenFoamValue
    (hV : StrandWords.IsGroupLike V) (hV0 : GradedCompletion.component (degreePart K 2) 0 V = 1)
    (hC : StrandWords.IsGroupLike C) (hC0 : GradedCompletion.component (degreePart K 1) 0 C = 1)
    (α : skeletonSig.Kind) (x : wTF.Obj α) : IsGroupLike K false (wenFoamValue h α x) := by
  obtain ⟨d, hd, hx, hs⟩ := exists_rep_wTF α x
  exact isGroupLike_of_value_standard false (fun _ => hV) (fun _ => hV0) hC hC0 hd hs
    (h.coe_wenFoamValue x hd hx)

/-- The value on the vertex is the vertex series. -/
theorem IsWenInvariant.isVertexValue_wenFoamValue :
    IsVertexValue K false (wenFoamValue h) V := by
  intro m
  obtain ⟨x, hx⟩ := Ideal.Quotient.mkₐ_surjective K _
    (GradedCompletion.component (degreePart K 2) m V)
  refine ⟨x, hx, ?_⟩
  rw [h.coe_wenFoamValue _ (show (WFoamB.vertex true : Diagram Bool).Valid by decide) rfl m,
    value_vertex]
  exact Eq.trans (by rfl) (congrArg (placeMap K false _ _ _ _ _) hx)

/-- The value on the cap is the cap series. -/
theorem IsWenInvariant.isPlacedOnStrands_capValue_wenFoamValue :
    IsPlacedOnStrands K false true (Function.Embedding.refl (Fin 1)) C
      (capValue K false (wenFoamValue h)) := by
  intro m
  change (wenFoamValue h _ (capGen false).2 m).1 = _
  rw [h.coe_wenFoamValue _ (show (WFoamB.cap : Diagram Bool).Valid by decide) rfl m, value_cap]

omit [CharZero K] in
/-- A wen has no boxes: its value is the wen without arrows. -/
theorem value_wen (X : BoxValues K) :
    value K false X WFoamB.wen = fun m => if m = 0 then of K false WFoamB.wen else 0 := by
  have : IsEmpty (Fin (WFoamB.wen : Diagram Bool).chords.length ⊕
      Fin (WFoamB.wen : Diagram Bool).vertices.length) :=
    ⟨fun x => x.elim Fin.elim0 Fin.elim0⟩
  have : IsEmpty (Fin (WFoamB.wen : Diagram Bool).caps) := ⟨Fin.elim0⟩
  let e : BoxSlot (Fin (WFoamB.wen : Diagram Bool).chords.length ⊕
      Fin (WFoamB.wen : Diagram Bool).vertices.length)
        (Fin (WFoamB.wen : Diagram Bool).caps) ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
  have hd : (WFoamB.wen : Diagram Bool).Valid := by decide
  rw [value, boxEval_eq K false _ _ hd.isLabelling_slotAt e]
  have hF : (Diagram.frameWith (fun x => ((WFoamB.wen : Diagram Bool).slotAt x).map e)
      (WFoamB.wen : Diagram Bool)) = (WFoamB.wen : Diagram Unit) := rfl
  rw [hF]
  funext m
  have h1 : boxProd (n := 0) e.toEmbedding (X.two WFoamB.wen) (X.one WFoamB.wen) = 1 := by
    unfold boxProd
    simp [Finset.univ_eq_empty]
  unfold fillSeries
  rw [h1, GradedCompletion.component_one]
  split_ifs with hm
  · have hid : fill K false (WFoamB.wen : Diagram Unit) (1 : ArrowAlgebra K 0) =
        of K false ((1 : StrandDiagram 0).fillIn WFoamB.wen) := by
      have hfr := (hd.isLabelling_slotAt.map e).isFrame
      rw [hF] at hfr
      rw [← fill_of K false hfr]
      rfl
    rw [hid]
    rfl
  · exact map_zero _

/-- The value on the wen is the empty diagram. -/
theorem IsWenInvariant.isWenValue_wenFoamValue : IsWenValue K (wenFoamValue h) 1 := by
  intro m
  refine ⟨if m = 0 then MonoidAlgebra.single 1 1 else 0, ?_, ?_⟩
  · rw [GradedCompletion.component_one]
    split_ifs
    · rw [← MonoidAlgebra.one_def]
      exact map_one _
    · exact map_zero _
  refine Eq.trans ?_
    (h.coe_wenFoamValue _ (show (WFoamB.wen : Diagram Bool).Valid by decide) rfl m).symm
  rw [value_wen]
  dsimp only
  split_ifs with hm
  · subst hm
    rw [MonoidAlgebra.coeff_single, Finsupp.mapDomain_single]
    rfl
  · simp

end ArrowSpace

end WFoamB
