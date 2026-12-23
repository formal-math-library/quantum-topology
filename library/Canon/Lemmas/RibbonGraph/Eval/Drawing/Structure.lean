/-
The values of the drawings of composites, juxtapositions, rebracketings, crossings and twists.
-/
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Rows
import Canon.Lemmas.RibbonGraph.Eval.Monoidal
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi

/-!
# Evaluations of diagrams on drawn expressions: the structural graphs

Let `ev` be an evaluation of the ribbon diagrams over the square between centred objects
(`RibbonGraphB.IsCentredEvaluation`). It takes on a drawing of an expression in elementary graphs
the value of the expression under the functor of Reshetikhin and Turaev, between the comparisons
`RibbonDiagramB.rowEval`, when the expression is an identity, a rebracketing, a crossing or a
twist, or the inverse of a crossing or of a twist; and this property is inherited by composites
and by juxtapositions.

* `RibbonDiagramB.HasValue`: the drawings of an expression have its value.
* `RibbonDiagramB.hasValue_id`, `hasValue_struct`, `hasValue_crossing`, `hasValue_crossingInv`,
  `hasValue_twist`, `hasValue_twistInv`: the elementary graphs without arcs and coupons.
* `RibbonDiagramB.HasValue.comp`, `RibbonDiagramB.HasValue.tensor`: composites, juxtapositions.
-/

universe w v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace RibbonGraphB.Block

/-- The path along three segments, run backwards, runs along the segments in the other
order. -/
theorem slide3_one_sub (m₀ m₁ m₂ m₃ : Block) (t : ℝ) :
    slide3 m₀ m₁ m₂ m₃ (1 - t) = slide3 m₃ m₂ m₁ m₀ t := by
  have h1 := smoothStep_one_sub (show (1 / 9 : ℝ) < 2 / 9 by norm_num) (1 - t)
  have h2 := smoothStep_one_sub (show (4 / 9 : ℝ) < 5 / 9 by norm_num) (1 - t)
  have h3 := smoothStep_one_sub (show (7 / 9 : ℝ) < 8 / 9 by norm_num) (1 - t)
  norm_num at h1 h2 h3
  rw [slide3, slide3, h1, h2, h3]
  module

/-- A crossing run backwards is the crossing between the two blocks in the other order. -/
private theorem cross_one_sub (h m m' : Block) (t : ℝ) : cross h m m' (1 - t) = cross h m' m t :=
  slide3_one_sub _ _ _ _ t

end RibbonGraphB.Block

namespace RibbonDiagramB

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  [RightRigidCategory V]

/-- The evaluation `ev` takes on every drawing of the expression `D` the value of `D` under the
functor of Reshetikhin and Turaev, between the comparisons of the rows. -/
def HasValue (θ : 𝟭 V ≅ 𝟭 V)
    (ev : ∀ {A B : Boundary V}, A.IsCentred → B.IsCentred → Diagram A B →
      (A.evalObj ⟶ B.evalObj))
    {X Y : FreeMonoidalCategory (V × Bool)} (D : RibbonDiagramB V X Y) : Prop :=
  ∀ E : Diagram (boundary X) (boundary Y), E.figure = D.figure →
    ev (isCentred_boundary X) (isCentred_boundary Y) E =
      (rowEval X).hom ≫ eval θ D ≫ (rowEval Y).inv

omit [MonoidalCategory V] [BraidedCategory V] [RightRigidCategory V] in
/-- A square whose vertical sides are compared with isomorphisms to two further objects: if the
upper side is a morphism `v` between these objects, up to the comparisons, so is the lower. -/
theorem eq_of_square {a a' a'' b b' b'' : V} (e : a ⟶ a') (e' : b ⟶ b') (S : a ≅ a'')
    (T : b ≅ b'') (m : a ⟶ b) (x : a' ⟶ b') (P : a' ≅ a'') (Q : b' ≅ b'') (v : a'' ⟶ b'')
    (he : IsIso e) (hm : m ≫ e' = e ≫ x) (hP : e ≫ P.hom = S.hom) (hQ : e' ≫ Q.hom = T.hom)
    (hv : m = S.hom ≫ v ≫ T.inv) : x = P.hom ≫ v ≫ Q.inv := by
  rw [← cancel_epi e, ← hm, hv]
  have hQ' : T.inv ≫ e' = Q.inv := by
    rw [← cancel_mono Q.hom, Category.assoc, hQ, Iso.inv_hom_id, Iso.inv_hom_id]
  rw [Category.assoc, Category.assoc, hQ', ← reassoc_of% hP]

variable {θ : 𝟭 V ≅ 𝟭 V}
  {ev : ∀ {A B : Boundary V}, A.IsCentred → B.IsCentred → Diagram A B →
    (A.evalObj ⟶ B.evalObj)}
  (hev : IsCentredEvaluation θ ev) {X Y Z X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (V × Bool)}

include hev

/-- Parallel strands have the identity as value. -/
theorem hasValue_id (X : FreeMonoidalCategory (V × Bool)) :
    HasValue θ ev (RibbonDiagramB.id X : RibbonDiagramB V X X) := by
  intro E hE
  show ev (isCentred_boundary _) (isCentred_boundary _) E = _
  rw [hev.vertical (isCentred_boundary X) hE, eval_id, Category.id_comp, Iso.hom_inv_id]

/-- The value of a composite is the composite of the values. -/
theorem HasValue.comp {f : RibbonDiagramB V X Y} {g : RibbonDiagramB V Y Z}
    (hf : HasValue θ ev f) (hg : HasValue θ ev g) : HasValue θ ev (f.comp g) := by
  intro E hE
  show ev (isCentred_boundary _) (isCentred_boundary _) E = _
  obtain ⟨F, hF⟩ := isDrawn f
  obtain ⟨G, hG⟩ := isDrawn g
  have hS : F.IsStack G E := by
    refine ⟨?_, ?_⟩ <;>
    · rw [hE, hF, hG]
      rfl
  rw [hev.stack (isCentred_boundary X) (isCentred_boundary Y) (isCentred_boundary Z) hS,
    show ev (isCentred_boundary X) (isCentred_boundary Y) F = _ from hf F hF,
    show ev (isCentred_boundary Y) (isCentred_boundary Z) G = _ from hg G hG, eval_comp]
  simp

/-- A rebracketing has the rebracketing of the objects as value. -/
theorem hasValue_struct (s : X ⟶ Y) :
    HasValue θ ev (RibbonDiagramB.struct s : RibbonDiagramB V X Y) := by
  intro E hE
  show ev (isCentred_boundary _) (isCentred_boundary _) E = _
  have hw : (boundary X).pointList.map Boundary.ptObj =
      (boundary Y).pointList.map Boundary.ptObj := by
    rw [map_ptObj_pointList_boundary, map_ptObj_pointList_boundary, endObjs_eq_of_hom s]
  have hrect : ∀ (W : FreeMonoidalCategory (V × Bool)) (m : Block), m ∈ places W →
      ∀ p : ℝ × ℝ, (m.app p).1 = p.1 := fun W m hm p => by
    obtain ⟨h1, h2⟩ := fst_of_mem_places W m hm
    obtain ⟨-, h4, -⟩ := isRect_of_mem_places W m hm
    rw [Block.app_fst, h1, h2, h4]
    ring
  have h0 : E.figure.2 = ∅ := by
    rw [hE]
    simp only [figure, Prod.snd_iSup, Set.iSup_eq_iUnion, RibbonGraphB.Boundary.tubeFigure_snd,
      iUnion_empty]
  have hup : ∀ z ∈ E.figure.1, z.1.1 = 1 / 2 ∧ z.2.1.2.2 ≠ 0 ∧ 0 < z.2.2.1.1 := by
    intro z hz
    rw [hE] at hz
    simp only [figure, Prod.fst_iSup, Set.iSup_eq_iUnion, mem_iUnion] at hz
    obtain ⟨⟨⟨m, m'⟩, a⟩, hm, hz⟩ := hz
    have hmm := (List.of_mem_zip hm).1
    exact Boundary.IsCentred.upright_tubeFigure
      (isCentred_boundary (FreeMonoidalCategory.of a)) (Block.contDiff_slide m m')
      (Block.app_fst_slide (hrect X m (List.of_mem_zip hmm).1)
        (hrect Y m' (List.of_mem_zip hmm).2)) z hz
  rw [hev.upright (isCentred_boundary X) (isCentred_boundary Y) E (congrArg tensorList hw) hw h0
    hup, eval_struct]
  have h : eqToHom (congrArg tensorList hw) ≫ (rowEval Y).hom =
      (rowEval X).hom ≫ rowMap s := by
    simp [rowEval, rowIso_hom_comp_rowMap s]
  refine ((Iso.eq_comp_inv _).2 h).trans ?_
  rw [Category.assoc]
  rfl

section Functor

variable [Preadditive V] [MonoidalPreadditive V]

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory
  IsCentredEvaluation.functorBraided

open Functor.LaxMonoidal in
/-- The value of a juxtaposition is the tensor product of the values. -/
theorem HasValue.tensor (k : Type w) [CommRing k] [Linear k V] [MonoidalLinear k V]
    {f : RibbonDiagramB V X₁ Y₁} {g : RibbonDiagramB V X₂ Y₂}
    (hf : HasValue θ ev f) (hg : HasValue θ ev g) : HasValue θ ev (f.tensor g) := by
  intro E hE
  show ev (isCentred_boundary _) (isCentred_boundary _) E = _
  obtain ⟨F, hF⟩ := isDrawn f
  obtain ⟨G, hG⟩ := isDrawn g
  have hT : F.IsTensor G E := by
    show E.figure = _
    rw [hE, hF, hG]
    rfl
  let A₁ : (RibbonCat.centred k V).FullSubcategory := ⟨boundary X₁, isCentred_boundary X₁⟩
  let B₁ : (RibbonCat.centred k V).FullSubcategory := ⟨boundary Y₁, isCentred_boundary Y₁⟩
  let A₂ : (RibbonCat.centred k V).FullSubcategory := ⟨boundary X₂, isCentred_boundary X₂⟩
  let B₂ : (RibbonCat.centred k V).FullSubcategory := ⟨boundary Y₂, isCentred_boundary Y₂⟩
  let u : A₁ ⟶ B₁ := ObjectProperty.homMk (F.toHom k)
  let w : A₂ ⟶ B₂ := ObjectProperty.homMk (G.toHom k)
  have h := μ_natural (hev.functor k) u w
  have hu : (hev.functor k).map u = (rowEval X₁).hom ≫ eval θ f ≫ (rowEval Y₁).inv :=
    (hev.evalHom_toHom k _ _ F).trans (hf F hF)
  have hw : (hev.functor k).map w = (rowEval X₂).hom ≫ eval θ g ≫ (rowEval Y₂).inv :=
    (hev.evalHom_toHom k _ _ G).trans (hg G hG)
  have huw : (hev.functor k).map (u ⊗ₘ w) =
      ev (isCentred_boundary (X₁.tensor X₂)) (isCentred_boundary (Y₁.tensor Y₂)) E :=
    (congrArg (hev.evalHom k _ _) (RibbonCat.tensorHom_toHom k hT)).trans
      (hev.evalHom_toHom k _ _ E)
  rw [hu, hw, huw] at h
  have h1 := evalObjTensor_comp_rowEval X₁ X₂
  have h2 := evalObjTensor_comp_rowEval Y₁ Y₂
  refine eq_of_square (μ (hev.functor k) A₁ A₂) (μ (hev.functor k) B₁ B₂)
    (rowEval X₁ ⊗ᵢ rowEval X₂) (rowEval Y₁ ⊗ᵢ rowEval Y₂) _ _ _ _ (eval θ f ⊗ₘ eval θ g)
    inferInstance h h1 h2 ?_
  exact (tensorHom_comp_tensorHom _ _ _ _).symm.trans
    (congrArg (_ ≫ ·) (tensorHom_comp_tensorHom _ _ _ _).symm)

open Functor.LaxMonoidal in
/-- A crossing has the braiding as value. -/
theorem hasValue_crossing (k : Type w) [CommRing k] [Linear k V] [MonoidalLinear k V]
    (X Y : FreeMonoidalCategory (V × Bool)) :
    HasValue θ ev (RibbonDiagramB.crossing X Y) := by
  intro E hE
  show ev (isCentred_boundary _) (isCentred_boundary _) E = _
  let A : (RibbonCat.centred k V).FullSubcategory := ⟨boundary X, isCentred_boundary X⟩
  let B : (RibbonCat.centred k V).FullSubcategory := ⟨boundary Y, isCentred_boundary Y⟩
  have h := hev.functor_braidedAt k A B
  have he : (hev.functor k).map (β_ A B).hom =
      ev (isCentred_boundary (X.tensor Y)) (isCentred_boundary (Y.tensor X)) E :=
    (congrArg (hev.evalHom k _ _) (RibbonCat.braidHom_eq k (boundary X) (boundary Y) hE)).trans
      (hev.evalHom_toHom k _ _ E)
  rw [he] at h
  have h1 := evalObjTensor_comp_rowEval X Y
  have h2 := evalObjTensor_comp_rowEval Y X
  refine eq_of_square (μ (hev.functor k) A B) (μ (hev.functor k) B A)
    (rowEval X ⊗ᵢ rowEval Y) (rowEval Y ⊗ᵢ rowEval X) _ _ _ _ (β_ (obj X) (obj Y)).hom
    inferInstance h.symm h1 h2 ?_
  have key : ∀ {P P' Q Q' : V} (e : P ≅ Q) (e' : P' ≅ Q'),
      (β_ P P').hom = (e ⊗ᵢ e').hom ≫ (β_ Q Q').hom ≫ (e' ⊗ᵢ e).inv := by
    intros
    simp
  exact key (rowEval X) (rowEval Y)

open Functor.LaxMonoidal in
/-- An inverse crossing has the inverse of the braiding as value. -/
theorem hasValue_crossingInv (k : Type w) [CommRing k] [Linear k V] [MonoidalLinear k V]
    (X Y : FreeMonoidalCategory (V × Bool)) :
    HasValue θ ev (RibbonDiagramB.crossingInv X Y) := by
  intro E hE
  show ev (isCentred_boundary _) (isCentred_boundary _) E = _
  let A : (RibbonCat.centred k V).FullSubcategory := ⟨boundary X, isCentred_boundary X⟩
  let B : (RibbonCat.centred k V).FullSubcategory := ⟨boundary Y, isCentred_boundary Y⟩
  obtain ⟨E', hE'⟩ := isDrawn (RibbonDiagramB.crossing X Y)
  have hc : ev (isCentred_boundary (X.tensor Y)) (isCentred_boundary (Y.tensor X)) E' =
      (rowEval (X.tensor Y)).hom ≫ (β_ (obj X) (obj Y)).hom ≫ (rowEval (Y.tensor X)).inv :=
    hasValue_crossing hev k X Y E' hE'
  have hinv : RibbonCat.braidInvHom k (boundary X) (boundary Y) = E.toHom k := by
    refine RibbonCat.pathHom_eq k _ _ _ (hE.trans ?_)
    rw [iSup_fin_two, sup_comm]
    simp only [Block.rev, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    simp only [figure, Block.cross_one_sub]
  have h : ev (isCentred_boundary (Y.tensor X)) (isCentred_boundary (X.tensor Y)) E ≫
      ev (isCentred_boundary (X.tensor Y)) (isCentred_boundary (Y.tensor X)) E' = 𝟙 _ := by
    have h0 := RibbonCat.stackHom_braidInvHom_braidHom k (boundary X) (boundary Y)
    rw [hinv, RibbonCat.braidHom_eq k (boundary X) (boundary Y) hE'] at h0
    exact ((hev.evalHom_stackHom k (isCentred_boundary (Y.tensor X))
      (isCentred_boundary (X.tensor Y)) (isCentred_boundary (Y.tensor X)) (E.toHom k)
      (E'.toHom k)).trans (congrArg₂ (· ≫ ·) (hev.evalHom_toHom k _ _ E)
        (hev.evalHom_toHom k _ _ E'))).symm.trans
      ((congrArg (hev.evalHom k (isCentred_boundary (Y.tensor X))
        (isCentred_boundary (Y.tensor X))) h0).trans (hev.evalHom_idHom k _))
  rw [hc] at h
  rw [eval_crossingInv]
  have key : ∀ {P Q R S : V} (f : S ⟶ P) (p : P ≅ Q) (b : Q ≅ R) (q : S ≅ R),
      f ≫ p.hom ≫ b.hom ≫ q.inv = 𝟙 S → f = q.hom ≫ b.inv ≫ p.inv := fun f p b q h => by
    simpa using (Iso.comp_hom_eq_id (p ≪≫ b ≪≫ q.symm)).1 h
  exact key _ (rowEval (X.tensor Y)) (β_ (obj X) (obj Y)) (rowEval (Y.tensor X)) h

/-- A full twist has the twist as value. -/
theorem hasValue_twist (k : Type w) [CommRing k] [Linear k V] [MonoidalLinear k V]
    (hθ : TensorCat.IsTwist θ) (X : FreeMonoidalCategory (V × Bool)) :
    HasValue θ ev (RibbonDiagramB.twist X) := by
  intro E hE
  show ev (isCentred_boundary _) (isCentred_boundary _) E = _
  let A : (RibbonCat.centred k V).FullSubcategory := ⟨boundary X, isCentred_boundary X⟩
  have h := hev.functor_map_twist k hθ A
  have he : (hev.functor k).map ((RibbonCat.centredTwist k V).hom.app A) =
      ev (isCentred_boundary X) (isCentred_boundary X) E :=
    (congrArg (hev.evalHom k _ _) (RibbonCat.twistHom_eq k (boundary X) hE)).trans
      (hev.evalHom_toHom k _ _ E)
  rw [← he, h, eval_twist]
  have key : ∀ {P Q : V} (e : P ≅ Q), θ.hom.app P = e.hom ≫ θ.hom.app Q ≫ e.inv := fun e => by
    have hn : e.hom ≫ θ.hom.app _ = θ.hom.app _ ≫ e.hom := θ.hom.naturality e.hom
    rw [reassoc_of% hn, Iso.hom_inv_id]
    exact (Category.comp_id _).symm
  exact key (rowEval X)

/-- An inverse full twist has the inverse of the twist as value. -/
theorem hasValue_twistInv (k : Type w) [CommRing k] [Linear k V] [MonoidalLinear k V]
    (hθ : TensorCat.IsTwist θ) (X : FreeMonoidalCategory (V × Bool)) :
    HasValue θ ev (RibbonDiagramB.twistInv X) := by
  intro E hE
  show ev (isCentred_boundary _) (isCentred_boundary _) E = _
  obtain ⟨E', hE'⟩ := isDrawn (RibbonDiagramB.twist X)
  have hinv : RibbonCat.twistInvHom k (boundary X) = E.toHom k :=
    RibbonCat.pathHom_eq k _ _ _ (hE.trans iSup_const.symm)
  have h := congrArg (hev.evalHom k (isCentred_boundary X) (isCentred_boundary X))
    (RibbonCat.stackHom_twistInvHom_twistHom k (boundary X))
  rw [hinv, RibbonCat.twistHom_eq k (boundary X) hE', hev.evalHom_stackHom k _
    (isCentred_boundary X) _, hev.evalHom_toHom, hev.evalHom_toHom,
    hev.evalHom_idHom, show ev (isCentred_boundary X) (isCentred_boundary X) E' = _ from
      hasValue_twist hev k hθ X E' hE', eval_twist] at h
  rw [eval_twistInv, ← cancel_mono ((rowEval X).hom ≫ θ.hom.app (obj X) ≫ (rowEval X).inv), h]
  simp

end Functor

end RibbonDiagramB

end
