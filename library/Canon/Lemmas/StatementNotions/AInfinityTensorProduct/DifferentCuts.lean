/-
The pieces of different cuts in the tensor product over an A∞ category.
-/
import Canon.Lemmas.StatementNotions.AInfinityTensorProduct.OneCut

/-!
# The pieces of different cuts

The tensor product is a homotopy colimit: a piece between two cuts may be glued to either side only
up to homotopy.  Nothing is identified, so the sum of the pieces over all labelled cuts is a
subcomplex.

## Main results

* `ChainFactorization.hocolim.exists_vertex_comp`: maps on the objects of a diagram extend to the
  homotopy colimit in each degree.
* `PLBlob.AInfinityCategory.mono_desc_cut`: the sum over all labelled cuts is a subcomplex.
-/

open CategoryTheory Limits MonoidalCategory

universe w v u

noncomputable section

namespace ChainFactorization.hocolim

variable {P : Type} [Preorder P] {C : Type u} [Category.{v} C] [Preadditive C]
  [∀ J : Type, HasColimitsOfShape (Discrete J) C] (F : P ⥤ ChainComplex C ℕ)

/-- Maps on the objects of a diagram **extend** to the homotopy colimit in each degree. -/
theorem exists_vertex_comp {n : ℕ} {Z : C} (f : ∀ x, (F.obj x).X n ⟶ Z) :
    ∃ p : (hocolim F).X n ⟶ Z, ∀ x, (vertex F x).f n ≫ p = f x := by
  obtain ⟨p, hp, -⟩ := existsUnique_desc F (n := n) (Z := Z) fun q m h σ =>
    if hm : q = n then hm ▸ f (σ 0) else 0
  exact ⟨p, fun x => (hp n 0 rfl (point x)).trans (dif_pos rfl)⟩

end ChainFactorization.hocolim

namespace PLBlob.CutDiagram

variable {C Obj : Type} [LinearOrder C] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [HasZeroMorphisms V] [HasCoproductsOfShape (C × Obj) V]
  (H : ∀ u v : C × Obj, u.1 < v.1 → V) (E S : C × Obj → V)

/-- The projection to the pieces of single cuts. -/
def toOneCut : ∀ (l : List (C × Obj)) (h : l.Pairwise (·.1 < ·.1)),
    pieces H E S l h ⟶ ∐ fun u => S u ⊗ E u
  | [u], _ => Sigma.ι (fun u => S u ⊗ E u) u
  | [], _ => 0
  | _ :: _ :: _, _ => 0

variable [∀ x : Finset C, HasCoproductsOfShape (x → Obj) V] {x : Finset C} {β : x → Obj}
  {l : List (C × Obj)}

theorem incl_desc_toOneCut (hl : labelled x β = l) (h : l.Pairwise (·.1 < ·.1)) :
    incl H E S hl h ≫ Sigma.desc (fun β => toOneCut H E S _ (pairwise_labelled x β)) =
      toOneCut H E S l h := by
  subst hl
  rw [incl, eqToHom_refl, Category.id_comp, Sigma.ι_desc]

end PLBlob.CutDiagram

namespace PLBlob.AInfinityCategory

open Set CutDiagram ChainFactorization

variable {K : Type w} [CommRing K] {Obj : Type}
  {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} {A : AInfinityCategory hom}
  {right left : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} (M : A.RightModule right)
  (N : A.LeftModule left)

/-- The projection of a permissible decomposition to the pieces of single cuts. -/
def toCuts (x : {x : Finset (Ioo (0 : ℝ) 1) // x.Nonempty}ᵒᵈ) : (decompositionDiagram M N).obj x ⟶
    ∐ fun u : Ioo (0 : ℝ) 1 × Obj =>
      (right u.2).obj (.mk u.1.2.1) ⊗ (left u.2).obj (.mk u.1.2.2) :=
  Sigma.desc fun β => toOneCut (fun u v h => (hom u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
    (fun u => (left u.2).obj (.mk u.1.2.2)) (fun u => (right u.2).obj (.mk u.1.2.1)) _
      (pairwise_labelled x.ofDual.1 β)

/-- The pieces of different cuts are **not identified** in the tensor product. -/
instance mono_desc_cut : Mono (Sigma.desc (cut M N)) := by
  refine HomologicalComplex.mono_of_mono_f _ fun n => ?_
  obtain ⟨p, hp⟩ := hocolim.exists_vertex_comp (decompositionDiagram M N) (n := n)
    fun x => (toCuts M N x).f n
  have key : (Sigma.desc (cut M N)).f n ≫ p = 𝟙 _ := by
    refine Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit
      (HomologicalComplex.eval _ _ n) _ _ (coproductIsCoproduct fun u : Ioo (0 : ℝ) 1 × Obj =>
      (right u.2).obj (.mk u.1.2.1) ⊗ (left u.2).obj (.mk u.1.2.2))) _ _ fun u => ?_
    have h₁ : (Sigma.ι _ u ≫ Sigma.desc (cut M N)).f n ≫ p = (cut M N u).f n ≫ p :=
      congrArg (fun f => HomologicalComplex.Hom.f f n ≫ p) (Sigma.ι_desc _ _)
    have h₂ : (cut M N u).f n ≫ p = _ :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hp _))
    refine (Category.assoc _ _ _).symm.trans (h₁.trans (h₂.trans ?_))
    refine .trans ?_ (Category.comp_id _).symm
    exact congrArg (fun f => HomologicalComplex.Hom.f f n) (incl_desc_toOneCut
      (fun u v h => (hom u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
      (fun u => (left u.2).obj (.mk u.1.2.2)) (fun u => (right u.2).obj (.mk u.1.2.1))
      (labelled_singleton u.1 fun _ => u.2) (List.pairwise_singleton _ _))
  exact mono_of_mono_fac key

end PLBlob.AInfinityCategory

end
