import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Extension
import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# Spaces of families of sections

For a simplicial set `X` over the nerve of `I` and a property of its sections, a family of sections
over a simplicial set `B` is a section over `X × B` which has the property at every vertex of `B`
and carries the edges at a vertex of `X` to equivalences. The families over standard simplices form
a simplicial set, and lifting problems between two such sets are extension problems for sections.

## Main results

* `Canon.NerveSection.familySpace`
* `Canon.NerveSection.exists_lift_familyMap`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

/-- The subcomplex of a small standard simplex with the simplices of one of a larger copy. -/
def lowerSubcomplex {q : SimplexCategory} (Q : (SSet.stdSimplex.{u}.obj q).Subcomplex) :
    (SSet.stdSimplex.{0}.obj q).Subcomplex where
  obj m := {s | SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv s) ∈ Q.obj m}
  map g _ hs := Q.map g hs

namespace NerveSection

variable {I : Type} [SmallCategory I] {X X' : SSet.{0}} {B B' : SSet.{0}} {p : X ⟶ nerve I}
  {F : I ⥤ SSet.{u}}

/-- Restriction of a section along a map of the parameters. -/
abbrev along (t : NerveSection (fst X B ≫ p) F) (ψ : B' ⟶ B) : NerveSection (fst X B' ≫ p) F :=
  t.pullback (X ◁ ψ)

/-- The section at a vertex of the parameters. -/
abbrev atParam (t : NerveSection (fst X B ≫ p) F) (b : B _⦋0⦌) : NerveSection p F :=
  t.pullback (lift (𝟙 X) (SSet.const b))

/-- Restriction of a family along a map over the base. -/
abbrev restrictBase (t : NerveSection (fst X B ≫ p) F) (φ : X' ⟶ X) :
    NerveSection (fst X' B ≫ φ ≫ p) F :=
  t.pullback (φ ▷ B)

/-- A family of sections: at every vertex of the parameters it has the given property and the
edges at a vertex of the base go to equivalences. -/
def IsFamily (P : NerveSection p F → Prop) (t : NerveSection (fst X B ≫ p) F) : Prop :=
  (∀ b : B _⦋0⦌, P (t.atParam b)) ∧
    ∀ e : (X ⊗ B) _⦋1⦌, (∃ a, e.1 = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app (m := op ⦋1⦌) e))

variable {P : NerveSection p F → Prop} {t : NerveSection (fst X B ≫ p) F}

theorem IsFamily.along (ht : IsFamily P t) (ψ : B' ⟶ B) : IsFamily P (t.along ψ) := by
  refine ⟨fun b ↦ ?_, fun e he ↦ ht.2 ((X ◁ ψ).app _ e) he⟩
  have e : t.atParam (ψ.app _ b) = (t.along ψ).atParam b := by
    refine NerveSection.ext (funext fun k ↦ funext fun x ↦ eq_of_heq
      (app_congr_heq t (Prod.ext rfl ?_)))
    exact (NatTrans.naturality_apply ψ (SimplexCategory.const k.unop ⦋0⦌ 0).op b).symm
  exact e ▸ ht.1 (ψ.app _ b)

theorem IsFamily.restrictBase (ht : IsFamily P t) (φ : X' ⟶ X)
    {P' : NerveSection (φ ≫ p) F → Prop} (hP : ∀ s, P s → P' (s.pullback φ)) :
    IsFamily P' (t.restrictBase φ) :=
  ⟨fun b ↦ hP _ (ht.1 b), fun e ⟨a, ha⟩ ↦ ht.2 ((φ ▷ B).app _ e) ⟨φ.app _ a,
    (congrArg (φ.app _) ha).trans (NatTrans.naturality_apply φ _ a)⟩⟩

variable (p F) in
/-- The simplicial set of families of sections over standard simplices. -/
def familySpace (P : NerveSection p F → Prop) : SSet.{u} where
  obj q := {t : NerveSection (fst X (SSet.stdSimplex.obj q.unop) ≫ p) F // IsFamily P t}
  map h := ↾fun t ↦ ⟨t.1.along (SSet.stdSimplex.map h.unop), t.2.along _⟩
  map_id q := by
    refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
    refine Subtype.ext (NerveSection.ext (funext fun k ↦
      funext fun x ↦ eq_of_heq (app_congr_heq t.1 (Prod.ext rfl ?_))))
    exact SSet.stdSimplex.objEquiv.injective (Category.comp_id (SSet.stdSimplex.objEquiv x.2))
  map_comp h h' := by
    refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
    refine Subtype.ext (NerveSection.ext (funext fun k ↦
      funext fun x ↦ eq_of_heq (app_congr_heq t.1 (Prod.ext rfl ?_))))
    exact SSet.stdSimplex.objEquiv.injective
      (Category.assoc (SSet.stdSimplex.objEquiv x.2) h'.unop h.unop).symm

/-- Restriction along a map over the base. -/
def familyMap (φ : X' ⟶ X) {P' : NerveSection (φ ≫ p) F → Prop}
    (hP : ∀ s, P s → P' (s.pullback φ)) : familySpace p F P ⟶ familySpace (φ ≫ p) F P' where
  app _ := ↾fun t ↦ ⟨t.1.restrictBase φ, t.2.restrictBase φ hP⟩

section

variable {q : SimplexCategory} {Q : (SSet.stdSimplex.{u}.obj q).Subcomplex}
  (f : (Q : SSet.{u}) ⟶ familySpace p F P)

/-- The simplex of a small subcomplex in the large one. -/
abbrev raiseSimplex {k : SimplexCategoryᵒᵖ} (s : (lowerSubcomplex Q : SSet.{0}).obj k) :
    (Q : SSet.{u}).obj k :=
  ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv s.1), s.2⟩

/-- The value of a map to the space of families at a simplex of the product. -/
theorem app_map_eq {k k' : SimplexCategoryᵒᵖ} (g : k ⟶ k')
    (s : (lowerSubcomplex Q : SSet.{0}).obj k) :
    f.app k' (raiseSimplex ((lowerSubcomplex Q : SSet.{0}).map g s)) =
      (familySpace p F P).map g (f.app k (raiseSimplex s)) :=
  NatTrans.naturality_apply f g (raiseSimplex s)

/-- The section on the product of the base with a subcomplex given by a map into the space of
families. -/
def uncurryFamily : NerveSection (fst X (lowerSubcomplex Q : SSet.{0}) ≫ p) F where
  app {k} x := (f.app k (raiseSimplex x.2)).1.app
    ((x.1, SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)) :
      (X ⊗ SSet.stdSimplex.obj k.unop).obj k)
  compat {k k'} g x := by
    let y : (X ⊗ SSet.stdSimplex.obj k.unop).obj k :=
      (x.1, SSet.stdSimplex.objEquiv.symm (𝟙 k.unop))
    refine Eq.trans (congrArg ((F.map _).app k') (eq_of_heq ?_))
      ((f.app k (raiseSimplex x.2)).1.compat g y)
    rw [show raiseSimplex (((X ⊗ (lowerSubcomplex Q : SSet.{0})).map g x).2) =
      raiseSimplex ((lowerSubcomplex Q : SSet.{0}).map g x.2) from rfl, app_map_eq f g x.2]
    exact app_congr_heq (f.app k (raiseSimplex x.2)).1 (Prod.ext rfl
      (SSet.stdSimplex.objEquiv.injective ((Category.id_comp g.unop).trans
        (Category.comp_id g.unop).symm)))

/-- A map into the space of families is recovered from its section. -/
theorem app_eq_uncurryFamily {k l : SimplexCategoryᵒᵖ} (s : (lowerSubcomplex Q : SSet.{0}).obj k)
    (x : X.obj l) (θ : l.unop ⟶ k.unop) :
    (f.app k (raiseSimplex s)).1.app
        ((x, SSet.stdSimplex.objEquiv.symm θ) : (X ⊗ SSet.stdSimplex.obj k.unop).obj l) =
      (uncurryFamily f).app
        ((x, (lowerSubcomplex Q : SSet.{0}).map θ.op s) :
          (X ⊗ (lowerSubcomplex Q : SSet.{0})).obj l) := by
  refine eq_of_heq ?_
  show HEq _ ((f.app l (raiseSimplex ((lowerSubcomplex Q : SSet.{0}).map θ.op s))).1.app _)
  rw [app_map_eq f θ.op s]
  exact app_congr_heq (f.app k (raiseSimplex s)).1 (Prod.ext rfl
    (SSet.stdSimplex.objEquiv.injective (Category.id_comp _).symm))

/-- The section of a map into the space of families is a family. -/
theorem isFamily_uncurryFamily : IsFamily P (uncurryFamily f) := by
  refine ⟨fun b ↦ ?_, fun e ⟨a, ha⟩ ↦ ?_⟩
  · have h : (f.app (op ⦋0⦌) (raiseSimplex b)).1.atParam
        (SSet.stdSimplex.objEquiv.symm (𝟙 _)) = (uncurryFamily f).atParam b := by
      refine NerveSection.ext (funext fun k ↦ funext fun x ↦ ?_)
      refine eq_of_heq ((app_congr_heq (f.app (op ⦋0⦌) (raiseSimplex b)).1
        (y := (x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const k.unop ⦋0⦌ 0)))
        (Prod.ext rfl ?_)).trans
          (heq_of_eq (app_eq_uncurryFamily f b x (SimplexCategory.const k.unop ⦋0⦌ 0))))
      exact SSet.stdSimplex.objEquiv.injective
        (Category.comp_id (SimplexCategory.const k.unop ⦋0⦌ 0))
    exact h ▸ (f.app (op ⦋0⦌) (raiseSimplex b)).2.1 _
  · exact (f.app (op ⦋1⦌) (raiseSimplex e.2)).2.2
      ((e.1, SSet.stdSimplex.objEquiv.symm (𝟙 _)) : (X ⊗ SSet.stdSimplex.obj ⦋1⦌) _⦋1⦌)
      ⟨a, ha⟩

end

/-- A map into the space of families on a subcomplex of a simplex lifts against a restriction of
families when the section it gives extends, together with the given family on the smaller base. -/
theorem exists_lift_familyMap {q : SimplexCategory}
    {Q : (SSet.stdSimplex.{u}.obj q).Subcomplex} {φ : X' ⟶ X}
    {P' : NerveSection (φ ≫ p) F → Prop} (hP : ∀ s, P s → P' (s.pullback φ))
    (f : (Q : SSet.{u}) ⟶ familySpace p F P) (v : SSet.stdSimplex.obj q ⟶ familySpace (φ ≫ p) F P')
    (w : f ≫ familyMap φ hP = Q.ι ≫ v)
    (hext : ∀ (u : NerveSection (fst X (lowerSubcomplex Q : SSet.{0}) ≫ p) F)
      (v : NerveSection (fst X' (SSet.stdSimplex.obj q) ≫ φ ≫ p) F),
      IsFamily P u → IsFamily P' v →
      (∀ {k} (x : X'.obj k) (b : (lowerSubcomplex Q : SSet.{0}).obj k),
        u.app ((φ.app k x, b) : (X ⊗ (lowerSubcomplex Q : SSet.{0})).obj k) =
          v.app ((x, b.1) : (X' ⊗ SSet.stdSimplex.obj q).obj k)) →
      ∃ t : NerveSection (fst X (SSet.stdSimplex.obj q) ≫ p) F, IsFamily P t ∧
        t.along (lowerSubcomplex Q).ι = u ∧ t.restrictBase φ = v) :
    ∃ g : SSet.stdSimplex.obj q ⟶ familySpace p F P, Q.ι ≫ g = f ∧ g ≫ familyMap φ hP = v := by
  let v₀ := SSet.yonedaEquiv v
  obtain ⟨t, ht, htu, htv⟩ := hext (uncurryFamily f) v₀.1 (isFamily_uncurryFamily f) v₀.2
    fun {k} x b ↦ by
    have e := congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app w k)
      (raiseSimplex b))
    have e' : v.app k (raiseSimplex b).1 =
        (familySpace (φ ≫ p) F P').map (SSet.stdSimplex.objEquiv b.1).op v₀ := by
      conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply v]
      rfl
    have e'' : (f.app k (raiseSimplex b)).1.restrictBase φ = (v.app k (raiseSimplex b).1).1 := e
    rw [e'] at e''
    refine (congrArg (fun s : NerveSection (fst X' (SSet.stdSimplex.obj k.unop) ≫ φ ≫ p) F ↦
      s.app ((x, SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)) :
        (X' ⊗ SSet.stdSimplex.obj k.unop).obj k)) e'').trans ?_
    exact eq_of_heq (app_congr_heq v₀.1 (Prod.ext rfl
      (SSet.stdSimplex.objEquiv.injective (Category.id_comp (SSet.stdSimplex.objEquiv b.1)))))
  refine ⟨SSet.yonedaEquiv.symm (show (familySpace p F P).obj (op q) from ⟨t, ht⟩), ?_, ?_⟩
  · refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext ?_
    refine NerveSection.ext (funext fun l ↦ funext fun x ↦ ?_)
    obtain ⟨x, θ⟩ := x
    obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective θ
    refine Eq.trans ?_ (app_eq_uncurryFamily f
      ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv s.1), s.2⟩ x θ).symm
    rw [← htu]
    rfl
  · refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    exact (congrArg ((familyMap φ hP).app _) (Equiv.apply_symm_apply _ _)).trans
      (Subtype.ext htv)

/-- A family on the whole base over a subcomplex and one on the part agreeing with it give a
section on their union. -/
theorem exists_section_unionProd {φ : X' ⟶ X} [Mono φ] {K : B.Subcomplex}
    (u : NerveSection (fst X (K : SSet.{0}) ≫ p) F) (v : NerveSection (fst X' B ≫ φ ≫ p) F)
    (h : ∀ {k} (x : X'.obj k) (b : (K : SSet.{0}).obj k),
      u.app ((φ.app k x, b) : (X ⊗ (K : SSet.{0})).obj k) =
        v.app ((x, b.1) : (X' ⊗ B).obj k)) :
    ∃ s : NerveSection (((SSet.Subcomplex.range φ).unionProd K).ι ≫ fst X B ≫ p) F,
      (∀ {k} (y : (X ⊗ (K : SSet.{0})).obj k),
        s.app ⟨(y.1, y.2.1), Or.inl ⟨trivial, y.2.2⟩⟩ = u.app y) ∧
      (∀ {k} (y : (X' ⊗ B).obj k),
        s.app ⟨(φ.app k y.1, y.2), Or.inr ⟨⟨y.1, rfl⟩, trivial⟩⟩ = v.app y) ∧
      ∀ t : NerveSection (fst X B ≫ p) F,
        (∀ {k} (z : ((SSet.Subcomplex.range φ).unionProd K : SSet).obj k), t.app z.1 = s.app z) →
          t.along K.ι = u ∧ t.restrictBase φ = v := by
  let Y : Bool → SSet.{0} := fun o ↦ Bool.rec (X' ⊗ B) (X ⊗ (K : SSet.{0})) o
  let ψ : ∀ o, Y o ⟶ X ⊗ B := fun o ↦ Bool.rec (φ ▷ B) (X ◁ K.ι) o
  let r : ∀ o, NerveSection (ψ o ≫ fst X B ≫ p) F := fun o ↦ Bool.rec v u o
  have mixed : ∀ {m} (y : (X ⊗ (K : SSet.{0})).obj m) (y' : (X' ⊗ B).obj m),
      y.1 = φ.app m y'.1 → y.2.1 = y'.2 → HEq (u.app y) (v.app y') := fun y y' e₁ e₂ ↦
    (app_congr_heq u (y := (φ.app _ y'.1, y.2)) (Prod.ext e₁ rfl)).trans
      ((heq_of_eq (h y'.1 y.2)).trans (app_congr_heq v (y := y') (Prod.ext rfl e₂)))
  obtain ⟨s, hs⟩ := exists_of_cover (p := fst X B ≫ p) (F := F) ψ
    (Q := (SSet.Subcomplex.range φ).unionProd K)
    (fun o {m} y ↦ match o, y with
      | true, y => Or.inl ⟨trivial, y.2.2⟩
      | false, y => Or.inr ⟨⟨y.1, rfl⟩, trivial⟩)
    (fun {m} z hz ↦ hz.elim (fun h ↦ ⟨true, (z.1, ⟨z.2, h.2⟩), rfl⟩)
      fun ⟨⟨x, hx⟩, _⟩ ↦ ⟨false, (x, z.2), Prod.ext hx rfl⟩)
    r fun o o' {m} y y' e ↦ match o, o', y, y', e with
      | true, true, y, y', e => app_congr_heq u (Prod.ext (congrArg Prod.fst e :)
          (Subtype.ext (congrArg Prod.snd e :)))
      | false, false, y, y', e => app_congr_heq v (Prod.ext
          ((mono_iff_injective (φ.app m)).1 inferInstance (congrArg Prod.fst e :))
          (congrArg Prod.snd e :))
      | true, false, y, y', e => mixed y y' (congrArg Prod.fst e :) (congrArg Prod.snd e :)
      | false, true, y, y', e =>
        (mixed y' y (congrArg Prod.fst e.symm :) (congrArg Prod.snd e.symm :)).symm
  refine ⟨s, fun y ↦ hs true y, fun y ↦ hs false y,
    fun t ht ↦ ⟨NerveSection.ext (funext fun k ↦ funext fun y ↦ ?_),
    NerveSection.ext (funext fun k ↦ funext fun y ↦ ?_)⟩⟩
  · exact (ht ⟨(y.1, y.2.1), Or.inl ⟨trivial, y.2.2⟩⟩).trans (hs true y)
  · exact (ht ⟨(φ.app k y.1, y.2), Or.inr ⟨⟨y.1, rfl⟩, trivial⟩⟩).trans (hs false y)

end NerveSection

end Canon
