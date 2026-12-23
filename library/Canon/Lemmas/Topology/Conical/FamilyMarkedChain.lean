/-
The markings of families of singular manifolds as markings of pointed finite sets.
-/
import Canon.Lemmas.InfinityCat.CoproductOperad
import Canon.Lemmas.InfinityCat.NFinOperad
import Canon.Lemmas.Topology.Conical.FamilyThreads

/-!
# Markings of families of singular manifolds

A marking of a simplex of families of singular manifolds is a marking of its chain of pointed
finite sets.

## Main definitions and results

* `Topology.snglrMark`: the marking of the chain.
* `Topology.isPullback_snglrMark`: the markings of a simplex are those of its chain.
-/

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat SSet.coproductOperad

noncomputable section

namespace Topology

/-- The marked pointed finite set of a family with a chosen member. -/
def SnglrFamPt.markFunctor : SnglrFamPt ⥤ FinPointed.Marked where
  obj X := ⟨X.fam.card, X.idx⟩
  map f := ⟨FinPointed.ofPartial f.1.index, f.2⟩
  map_id X := Subtype.ext (FinPtd.toFinPointed.{1}.map_id (FinPtd.of X.fam.card))
  map_comp f g := Subtype.ext (FinPtd.toFinPointed.{1}.map_comp
    (SnglrFam.indexFunctor.map f.1) (SnglrFam.indexFunctor.map g.1))

theorem SnglrFamPt.isConstantOnEdges_markFunctor :
    CoherentNerve.IsConstantOnEdges SnglrFamPt.markFunctor :=
  fun _ _ _ => rfl

/-- The marked chain of pointed finite sets of a marked simplex. -/
def snglrMark : snglrMarkedNerve ⟶ Marks.{1} where
  app d := ↾fun S => ULift.up
    (CoherentNerve.toNerveApp SnglrFamPt.isConstantOnEdges_markFunctor d.unop.len S)
  naturality _ _ θ := by
    ext S
    exact congrArg ULift.up
      (CoherentNerve.toNerveApp_naturality SnglrFamPt.isConstantOnEdges_markFunctor θ.unop S)

theorem snglrMark_comp : snglrMark ≫ markedNerveProj =
    snglrMarkedNerve.forget ≫ snglrTensorNerve.proj ≫ nfinIso.hom := by
  ext d S
  refine ULift.ext _ _ (CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_)
  rfl

/-- A marked chain is determined by its chain and its marks. -/
theorem markedChain_ext {n : ℕ} {x y : ComposableArrows FinPointed.Marked n}
    (h : x ⋙ FinPointed.markedProj = y ⋙ FinPointed.markedProj) (h' : ∀ i, x.obj i = y.obj i) :
    x = y := by
  have key {a b a' b' : FinPointed.Marked} (ha : a = a') (hb : b = b') (f : a ⟶ b) (f' : a' ⟶ b')
      (hf : HEq f.1 f'.1) : HEq f f' := by
    subst ha hb
    exact heq_of_eq (Subtype.ext (eq_of_heq hf))
  exact CategoryTheory.Functor.hext h' fun i j f => key (h' i) (h' j) _ _ (Functor.hcongr_hom h f)

/-- The marks of a marked chain. -/
theorem exists_marks {n : ℕ} (x : ComposableArrows FinPointed.Marked n)
    {G : ComposableArrows FinPointed n} (h : x ⋙ FinPointed.markedProj = G) :
    ∃ o : ∀ i, Fin (G.obj i), (∀ ⦃i j⦄ (f : i ⟶ j), (G.map f).hom.toFun (some (o i)) =
      some (o j)) ∧ ∀ i, x.obj i = ⟨G.obj i, o i⟩ := by
  subst h
  exact ⟨fun i => (x.obj i).pt, fun _ _ f => (x.map f).2, fun _ => rfl⟩

/-- **The markings of a simplex of families** are those of its chain of pointed finite sets. -/
theorem isPullback_snglrMark : IsPullback snglrMark snglrMarkedNerve.forget markedNerveProj
    (snglrTensorNerve.proj ≫ nfinIso.hom) := by
  refine IsPullback.of_forall_isPullback_app fun d => (Types.isPullback_iff _ _ _ _).2
    ⟨congr_app snglrMark_comp d, fun S S' h => ?_, fun x σ h => ?_⟩
  · refine SnglrFam.marked_ext (fun v => Sigma.ext (congrArg (fun σ => σ.obj v) h.2) ?_) h.2
    exact (FinPointed.Marked.mk.inj (congrArg (fun x => x.down.obj v.as.down) h.1)).2
  · obtain ⟨o, ho, hx⟩ := exists_marks x.down (congrArg ULift.down h)
    refine ⟨SnglrFam.markThread (σ := σ) (fun a => o a.down) fun a b hab => ho (homOfLE hab), ?_,
      SnglrFam.forget_markThread _ _⟩
    refine ULift.ext _ _ (markedChain_ext (congrArg ULift.down ?_) fun i => (hx i).symm)
    refine (ConcreteCategory.congr_hom (congr_app snglrMark_comp d) _).trans (Eq.trans ?_ h.symm)
    exact congrArg ((snglrTensorNerve.proj ≫ nfinIso.hom).app d) (SnglrFam.forget_markThread _ _)

end Topology
