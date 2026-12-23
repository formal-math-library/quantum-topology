/-
Cylinders between based data with models in one extension with central structure.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Classify.Cylinder
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyNormalise

/-!
# Data with models in one extension are joined by a cylinder

Frames of invertible module categories in an extension with central structure, with comparisons
on commutative triangles, are data of the Picard 2-group.  Based data with normalised models in
one extension are in this way the ends of data on the cylinder constant on the line over the base
object.

* `TensorCat.GradedExtension.CentralStructure.Piece.nerveData`: the data of pieces and links.
* `TensorCat.ModuleGluingData.exists_cylinder_of_normalised`,
  `TensorCat.ModuleGluingData.exists_cylinder`: the cylinder.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory SemisimpleModuleCat Published5 FurtherTheory.PicardClosure

universe w t v' u'

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G] {E : GradedExtension C G}

namespace GradedExtension.CentralStructure.Piece

section Basic

variable [IsSemisimple C.carrier] {κ : E.CentralStructure}

/-- A piece with module category `C` and the unit frame is the unit piece. -/
theorem eq_of_unitFrame {P U : κ.Piece} (hU : U.obj = self C) (h : P.obj = self C)
    (hU' : HEq U.comp κ.unitFrame) (h' : HEq P.comp κ.unitFrame) : P = U := by
  obtain ⟨M, q, _, _, _, _⟩ := P
  obtain ⟨N, r, _, _, _, _⟩ := U
  subst hU h
  obtain rfl := eq_of_heq hU'
  obtain rfl := eq_of_heq h'
  rfl

/-- Links between pieces equal to the unit piece are equal when their composites and their
comparisons are. -/
theorem link_heq {P Q R U : κ.Piece} (hP : P = U) (hQ : Q = U) (hR : R = U) {l : Link P Q R}
    {u : Link U U U} (hc : HEq l.1 u.1) (hk : HEq l.2 u.2) : HEq l u := by
  subst hP hQ hR
  obtain ⟨c, K⟩ := l
  obtain ⟨c', K'⟩ := u
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hk
  rfl

/-- The composites of equal links are equal. -/
theorem fst_heq {P Q R P' Q' R' : κ.Piece} (hP : P = P') (hQ : Q = Q') (hR : R = R')
    {l : Link P Q R} {l' : Link P' Q' R'} (h : HEq l l') : HEq l.1 l'.1 := by
  subst hP hQ hR
  exact heq_of_eq (congrArg Sigma.fst (eq_of_heq h))

theorem assoc_congr {P Q S PQ QS X : κ.Piece} {a a' : Link P Q PQ} {b b' : Link PQ S X}
    {c c' : Link Q S QS} {d d' : Link P QS X} (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') : HEq (Piece.assoc a b c d) (Piece.assoc a' b' c' d') := by
  subst ha hb hc hd
  rfl

end Basic

variable [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier] {κ : E.CentralStructure}

/-- Pieces on morphisms and links on commutative triangles are data of the Picard 2-group: the
factors are exchanged. -/
def nerveData {I : Type u'} [Category.{v'} I] (P : ∀ {a b : I}, (a ⟶ b) → κ.Piece)
    (L : ∀ {a b c : I} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c}, f ≫ g = h → Link (P g) (P f) (P h)) :
    (picardTwoGroup k C).NerveData I where
  obj f := ⟨(P f).obj, isInvertible_reverse_iff_of_fusion.1 (P f).isInvertible⟩
  comp p := @swapComposite k _ C (reverseBraiding C.carrier) _ _ _ (L p).1
  isComposite {_ _ _ f g h} p :=
    haveI := (P h).faithful
    @isModuleComposite_swapComposite k _ C (reverseBraiding C.carrier) _ _ _ _
      (isModuleComposite_of_comparison (P g).isFrame (P f).isFrame (P h).isFrame (L p).2)
  assoc p q p' q' := @swapAssocIso k _ C (reverseBraiding C.carrier) _ _ _ _ _ _ _ _ _ _
    (Piece.assoc (L q) (L q') (L p) (L p'))
  pentagon {_ _ _ _ _ _ _ _ _ _ _ ln fgl gln m} p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₀ x y z u :=
    @swap_pentagon k _ C (reverseBraiding C.carrier) _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun x y z u =>
        haveI := (P ln).full; haveI := (P ln).faithful
        haveI := (P gln).full; haveI := (P gln).faithful
        haveI := (P fgl).full; haveI := (P fgl).faithful
        haveI := (P m).full; haveI := (P m).faithful
        Comparison.assocIso_pentagon (L p₃).2 (L p₂).2 (L p₁).2 (L p₇).2 (L p₆).2 (L p₅).2
          (L p₄).2 (L p₀).2 (L p₉).2 (L p₈).2 x y z u) x y z u

end GradedExtension.CentralStructure.Piece

namespace ModuleGluingData

open GradedExtension CentralStructure

variable {G : Type (w + 2)} [Group G] {E : GradedExtension C G} [IsAlgClosed k] [CharZero k]
  [IsFusion k C.carrier]

/-- Based data with normalised models in one extension with central structure are joined by a
cylinder constant on the line over the base object. -/
theorem exists_cylinder_of_normalised {κ : E.CentralStructure}
    {D : Fin 2 → (picardTwoGroup k C).NerveData (SingleObj G)}
    (hD : ∀ i, (D i).IsPicardBased (SingleObj.star G)) (m : ∀ i, (ofNerveData (D i)).ModelIn κ)
    (hm : ∀ i, HEq ((m i).comp 1) κ.unitFrame ∧
      HEq ((m i).comparison (one_mul (1 : G))) κ.unitComparison) :
    ∃ D₂ : (picardTwoGroup k C).NerveData (SingleObj G × Fin 2),
      (D₂.comap (Prod.sectR (SingleObj.star G) (Fin 2))).IsTrivial ∧
        ∀ i, D₂.comap (Prod.sectL _ i) = D i := by
  classical
  let P : Fin 2 → G → κ.Piece := fun i g => ⟨(ofNerveData (D i)).module g, (m i).comp g,
    (ofNerveData (D i)).isInvertible g, (m i).comp_full g, (m i).comp_faithful g,
    (m i).isFrame g⟩
  let U : κ.Piece := ⟨self C, κ.unitFrame, @isInvertible_self k _ C (reverseBraiding C.carrier) _,
    inferInstance, inferInstance, κ.isFrame_unitFrame⟩
  have hU : ∀ i, P i 1 = U := fun i => Piece.eq_of_unitFrame rfl
    (congrArg Subtype.val (hD i).obj_id) HEq.rfl (hm i).1
  have hex : ∀ (i i' : Fin 2) {g h f : G} (_ : g * h = f),
      ∃ l : Piece.Link (P i' g) (P i h) (P i f),
        (∀ e : g * h = f, i = i' → HEq l (⟨_, (m i).comparison e⟩ :
          Piece.Link (P i g) (P i h) (P i f))) ∧
        (g = 1 → h = 1 → HEq l (⟨_, κ.unitComparison⟩ : Piece.Link U U U)) := by
    intro i i' g h f e
    by_cases hi : i = i'
    · subst hi
      refine ⟨⟨_, (m i).comparison e⟩, fun _ _ => HEq.rfl, ?_⟩
      rintro rfl rfl
      obtain rfl : (1 : G) = f := (one_mul 1).symm.trans e
      exact Piece.link_heq (hU i) (hU i) (hU i) (eq_of_isPicardBased (hD i)).2.1 (hm i).2
    · by_cases hu : g = 1 ∧ h = 1
      · obtain ⟨rfl, rfl⟩ := hu
        obtain rfl : (1 : G) = f := (one_mul 1).symm.trans e
        have key : ∀ A B A' : κ.Piece, A = U → B = U → A' = U → ∃ l : Piece.Link A B A',
            HEq l (⟨_, κ.unitComparison⟩ : Piece.Link U U U) := by
          rintro _ _ _ rfl rfl rfl
          exact ⟨_, HEq.rfl⟩
        obtain ⟨l, hl⟩ := key _ _ _ (hU i') (hU i) (hU i)
        exact ⟨l, fun _ h => absurd h hi, fun _ _ => hl⟩
      · have := fun j x => (P j x).full
        have := fun j x => (P j x).faithful
        obtain ⟨c, ⟨K⟩⟩ := exists_composite_comparison_of_essImage e (P i' g).comp (P i h).comp
          (P i f).comp ((m i').comp_essImage g) ((m i).comp_essImage h) ((m i).comp_essImage f)
        exact ⟨⟨c, K⟩, fun _ h => absurd h hi, fun hg hh => absurd ⟨hg, hh⟩ hu⟩
  choose L hend hline using @hex
  refine ⟨Piece.nerveData (I := SingleObj G × Fin 2) (fun {a _} f => P a.2 f.1)
    (fun {a b _ f g h} p => L a.2 b.2 (g := g.1) (h := f.1) (f := h.1) (congrArg Prod.fst p)),
    ⟨fun {a b} f => ?_, fun {a b c f g h} p => ?_,
      fun {a b c d f g l fg gl n} p q p' q' => ?_⟩,
    fun i => ?_⟩
  · exact Subtype.ext (congrArg Piece.obj (hU a))
  · exact swapComposite_heq (congrArg Piece.obj (hU b)) (congrArg Piece.obj (hU a))
      (congrArg Piece.obj (hU a))
      (Piece.fst_heq (hU b) (hU a) (hU a) (hline a b (g := 1) (h := 1) (f := 1) (one_mul 1)
        rfl rfl))
  · have h := fun x y => hline x y (g := (1 : G)) (h := 1) (f := 1) (one_mul 1) rfl rfl
    have hobj := fun x => congrArg Piece.obj (hU x)
    refine swapAssocIso_heq (hobj c) (hobj b) (hobj a) (hobj b) (hobj a) (hobj a)
      (Piece.fst_heq (hU c) (hU b) (hU b) (h b c)) (Piece.fst_heq (hU b) (hU a) (hU a) (h a b))
      (Piece.fst_heq (hU b) (hU a) (hU a) (h a b)) (Piece.fst_heq (hU c) (hU a) (hU a) (h a c))
      (Piece.assoc_heq_of_unit κ (hinv := U.isInvertible) ?_ (h b c)
        ((h a b).trans (h b c).symm) ((h a b).trans (h b c).symm) ((h a c).trans (h b c).symm))
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro Y (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact hU _
  · have hl : ∀ {g h f : G} (e : g * h = f),
        L i i e = (⟨_, (m i).comparison e⟩ : Piece.Link (P i g) (P i h) (P i f)) := fun e =>
      eq_of_heq (hend i i e e rfl)
    refine BimodClass.NerveData.ext' (D' := D i) (fun _ => rfl) (fun p => ?_)
      fun {a b c d f g l fg gl n} p q p' q' => ?_
    · exact swapComposite_heq rfl rfl rfl
        (heq_of_eq (congrArg Sigma.fst (hl (g := _) (h := _) (f := _) p)))
    · refine swapAssocIso_heq (a' := (ofNerveData (D i)).assoc q p q' p') rfl rfl rfl rfl rfl rfl
        (heq_of_eq (congrArg Sigma.fst (hl _))) (heq_of_eq (congrArg Sigma.fst (hl _)))
        (heq_of_eq (congrArg Sigma.fst (hl _))) (heq_of_eq (congrArg Sigma.fst (hl _)))
        ((Piece.assoc_congr (hl _) (hl _) (hl _) (hl _)).trans (heq_of_eq ?_))
      exact BimodClass.AssocIso.ext' fun u v x => (m i).assocMap_eq q p q' p' u v x

/-- **Based data with models in one extension with central structure are joined by a cylinder
constant on the line over the base object.** -/
theorem exists_cylinder {κ : E.CentralStructure}
    {D₀ D₁ : (picardTwoGroup k C).NerveData (SingleObj G)}
    (h₀ : D₀.IsPicardBased (SingleObj.star G)) (h₁ : D₁.IsPicardBased (SingleObj.star G))
    (m₀ : (ofNerveData D₀).ModelIn κ) (m₁ : (ofNerveData D₁).ModelIn κ) :
    ∃ D : (picardTwoGroup k C).NerveData (SingleObj G × Fin 2),
      (D.comap (Prod.sectR (SingleObj.star G) (Fin 2))).IsTrivial ∧
        D.comap (Prod.sectL _ 0) = D₀ ∧ D.comap (Prod.sectL _ 1) = D₁ := by
  have hD : ∀ i, (![D₀, D₁] i).IsPicardBased (SingleObj.star G) :=
    Fin.forall_fin_two.2 ⟨h₀, h₁⟩
  have hm : ∀ i, Nonempty ((ofNerveData (![D₀, D₁] i)).ModelIn κ) :=
    Fin.forall_fin_two.2 ⟨⟨m₀⟩, ⟨m₁⟩⟩
  choose m hm' using fun i => (hm i).some.exists_normalised (hD i)
  obtain ⟨D, hline, hend⟩ := exists_cylinder_of_normalised hD m hm'
  exact ⟨D, hline, hend 0, hend 1⟩

end ModuleGluingData

end TensorCat

end
