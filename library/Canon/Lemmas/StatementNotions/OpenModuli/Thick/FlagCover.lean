/-
The moduli spaces of thick surfaces with filling systems as quotients by mapping class groups.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.FillingCategories
import Canon.Lemmas.StatementNotions.OpenModuli.NerveCells
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Cover
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.Order.ULift

/-!
# Moduli of thick surfaces with filling systems

The families of thick surfaces with chains of filling systems are, up to isomorphism, the disjoint
union of quotients by the mapping class groups. The groups act on the products of the Teichmüller
spaces with the nerves of the posets of filling systems.

## Main definitions

* `StatementNotions.OpenModuli.thickFlags`: the oriented families of thick surfaces with chains of
  filling systems.
* `StatementNotions.OpenModuli.coverThickFlags`: their cover.
-/

open CategoryTheory Simplicial ChainFactorization Opposite MonoidalCategory
open scoped Manifold

universe u

noncomputable section

namespace StatementNotions.OpenModuli

attribute [local instance] inhabitedExtendedSimplex

open SurfaceFamily

variable {L : Type u} {T : OrientationTheory L} {α β : OpenBoundary L} {n : ℕ}

variable (T) in
/-- The families of oriented surfaces with chains of filling systems. -/
abbrev flaggedSystem : GluingSystem SimplexCategory L :=
  (flagSystem T).restrict ((𝟭 _).prod' simplexPreord)

variable (T α β) in
/-- The oriented families of thick surfaces with chains of filling systems. -/
abbrev thickFlags : OrientedSimplicialSet.{u} :=
  ((flaggedSystem T).hom α β).restrict
    ((flaggedSystem T).part (P := fun _ x => x.surface.IsThick)
      fun θ _ h => h.comap θ.toOrderHom) (by
      rintro n _ ⟨x, hx, rfl⟩
      exact ⟨(flaggedSystem T).reverse x, hx, ((flaggedSystem T).reverse_cls x).symm⟩)

/-- The class of an oriented family with a chain of filling systems. -/
abbrev thickFlagClass (x : FlaggedFamily T α.1 β.1 n (Fin (n + 1))) (hx : x.surface.IsThick) :
    (thickFlags T α β).simplices _⦋n⦌ :=
  ⟨(flaggedSystem T).cls (α := α) (β := β) (n := n) x, x, hx, rfl⟩

theorem turn_thickFlagClass (k : ℤ) {x : FlaggedFamily T α.1 β.1 n (Fin (n + 1))}
    (hx : x.surface.IsThick) : (thickFlags T α β).turn k (thickFlagClass x hx) =
      thickFlagClass { x with
        orientation := if Even k then x.orientation else T.neg x.orientation } hx := by
  unfold OrientedSimplicialSet.turn
  split_ifs
  · rfl
  · exact Subtype.ext ((flaggedSystem T).reverse_cls (α := α) (β := β) (n := n) x)

theorem thickFlagClass_eq {x y : FlaggedFamily T α.1 β.1 n (Fin (n + 1))}
    {hx : x.surface.IsThick} {hy : y.surface.IsThick} :
    thickFlagClass x hx = thickFlagClass y hy ↔ ∃ φ, FlaggedFamily.IsIso x y φ :=
  Subtype.ext_iff.trans (flaggedSystem T).cls_eq_cls

section Families

variable {α β : OpenClosedBoundary L} {Y : SurfaceFamily α β 0}

/-- The action of the mapping class group on the nerve of the poset of filling systems. -/
abbrev SurfaceFamily.fillingsAction (Y : SurfaceFamily α β 0) :
    Action SSet.{u} Y.MappingClassGroup :=
  nerveAction (P := ULift.{u} Y.Fillings) fun g _ _ h => monotone_smul g h

variable (hT : T.IsSmooth) (o : T.Or Y)

omit hT in
/-- The filling systems do not depend on the complex structures. -/
theorem SurfaceFamily.isFilling_family_iff (J : Y.Structures n)
    {A : Set (ArcClass ((𝓡∂ 2).boundary Y.carrier))} : (family J).IsFilling A ↔ Y.IsFilling A :=
  ⟨fun h b => Subsingleton.elim default b ▸ h (Classical.arbitrary _), fun h _ => h default⟩

/-- The family of complex structures on an oriented surface with a chain of filling systems. -/
def OrientationTheory.IsSmooth.flagged (J : Y.Structures n)
    (A : ComposableArrows (ULift.{u} Y.Fillings) n) : FlaggedFamily T α β n (Fin (n + 1)) where
  surface := family J
  orientation := hT.orient o J
  flag k := (A.obj k).down.1
  isFilling_flag k := (isFilling_family_iff J).2 (A.obj k).down.2
  monotone_flag _ _ h := A.monotone h

end Families

variable (hT : T.IsSmooth) (o : ∀ i : ThickType α.1 β.1, T.Or i.surface)

/-- The class of the family given by a point of the Teichmüller space and a chain of filling
systems. -/
def flagProj (i : ThickType α.1 β.1) (x : i.surface.teichmuller _⦋n⦌)
    (A : ComposableArrows (ULift.{u} i.surface.Fillings) n) : (thickFlags T α β).simplices _⦋n⦌ :=
  Quotient.lift (fun J => thickFlagClass (hT.flagged (o i) J A) (i.isThick_surface.family J))
    (fun _ _ h => thickFlagClass_eq.2 (by
      obtain ⟨ψ, h, ho⟩ := hT.exists_isIso_of_teichmuller (o i) h
      refine ⟨_, h, ho, fun k => ?_⟩
      have e : h.isEmbeddingFamily.arcs = id := funext fun a =>
        mapArcs_eq_self (ψ _).2 (h.isEmbeddingFamily.isLocalDiffeomorph_apply _) a
      exact ((congrArg (· '' (A.obj k).down.1) e).trans (Set.image_id _)).symm)) x

theorem exists_isIso_of_flagProj {i j : ThickType α.1 β.1} {J : i.surface.Structures n}
    {J' : j.surface.Structures n} {A A'} {k : ℤ} (h : flagProj hT o j (Quotient.mk _ J') A' =
      (thickFlags T α β).turn k (flagProj hT o i (Quotient.mk _ J) A)) :
    ∃ (φ : _) (h : IsIso (family J) (family J') φ), T.Carries (X := family J) (Y := family J') φ
      (if Even k then hT.orient (o i) J else T.neg (hT.orient (o i) J)) (hT.orient (o j) J') ∧
        ∀ k, (A'.obj k).down.1 = h.isEmbeddingFamily.arcs '' (A.obj k).down.1 :=
  (thickFlagClass_eq (hy := j.isThick_surface.family J')).1
    ((turn_thickFlagClass k (i.isThick_surface.family J)).symm.trans h.symm)

/-- **The moduli of thick surfaces with filling systems** are covered by the products of the
Teichmüller spaces with the nerves of the posets of filling systems. -/
def coverThickFlags : (thickFlags T α β).Cover
    (fun (i : ThickType α.1 β.1) (g : i.surface.MappingClassGroup) => T.parity g)
    fun i => i.surface.teichmullerLift ⊗ i.surface.fillingsAction :=
  .ofProj (fun i n x => flagProj hT o i x.1.down x.2)
    (fun {i m n} θ ⟨⟨x⟩, A⟩ => by
      induction x using Quotient.inductionOn with
      | h J =>
        refine Subtype.ext (((flaggedSystem T).map_cls θ _).trans ?_)
        exact congrArg (fun a => (flaggedSystem T).cls (α := α) (β := β) (n := m)
          { hT.flagged (o i) (J.comap θ.toOrderHom) ((nerve _).map θ.op A) with orientation := a })
          (hT.comap_orient (o i) θ.toOrderHom J))
    (fun {n} ⟨σ, x, hX, h⟩ => by
      obtain ⟨i, J, k, φ, hφ, ho⟩ := hT.exists_isIso o hX x.orientation
      obtain ⟨ψ, hψ, -, h'⟩ := hφ.exists_symm
      have hA : Monotone fun j : Fin (n + 1) => (ULift.up ⟨hψ.isEmbeddingFamily.arcs '' x.flag j,
        (isFilling_family_iff J).1 (hψ.isFilling (x.isFilling_flag j))⟩ :
          ULift.{u} i.surface.Fillings) := fun _ _ h => Set.image_mono (x.monotone_flag h)
      refine ⟨i, ⟨⟨Quotient.mk _ J⟩, hA.functor⟩, k,
        (turn_thickFlagClass k (i.isThick_surface.family J)).trans
          (((thickFlagClass_eq (hy := hX)).2 ⟨φ, hφ, ho, fun j => ?_⟩).trans (Subtype.ext h))⟩
      exact ((hψ.isEmbeddingFamily.image_arcs_comp hφ.isEmbeddingFamily (.refl _)
        (fun b y => (h' b y).symm) (x.flag j)).trans
          (IsEmbeddingFamily.image_arcs_eq_self _ (fun _ _ => rfl) _)).symm)
    (fun {i n} g ⟨⟨x⟩, A⟩ => by
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
      induction x using Quotient.inductionOn with
      | h J =>
        refine OrientedSimplicialSet.eq_turn_of_turn_eq ?_
        refine (turn_thickFlagClass _ (i.isThick_surface.family (J.map γ))).trans ?_
        exact ((thickFlagClass_eq (hx := i.isThick_surface.family J)).2 ⟨fun _ => γ.1,
          isIso_map γ J, hT.carries_orient_const (o i) γ J _, fun _ => rfl⟩).symm)
    (fun {i j n} ⟨⟨x⟩, A⟩ ⟨⟨y⟩, B⟩ k h => by
      induction x using Quotient.inductionOn with
      | h J =>
        induction y using Quotient.inductionOn with
        | h J' =>
          obtain ⟨φ, hφ, -⟩ := exists_isIso_of_flagProj hT o h
          exact ThickType.eq_of_isSmoothIso (hφ.isSmoothIso.member (Classical.arbitrary _)))
    fun {i n} ⟨⟨x⟩, A⟩ ⟨⟨y⟩, B⟩ k h => by
      induction x using Quotient.inductionOn with
      | h J =>
        induction y using Quotient.inductionOn with
        | h J' =>
          obtain ⟨φ, hφ, ho, hB⟩ := exists_isIso_of_flagProj hT o h
          obtain ⟨γ, hγ, hk, hA⟩ := hT.exists_map (o i) hφ ho
          refine ⟨γ, Prod.ext (congrArg ULift.up (Quotient.sound hγ)) (nerve.ext_of_isThin ?_), hk⟩
          refine funext fun k => ULift.ext _ _ (Subtype.ext ?_)
          exact ((hB k).trans (Set.image_congr fun a _ => hA a)).symm

end StatementNotions.OpenModuli

end
