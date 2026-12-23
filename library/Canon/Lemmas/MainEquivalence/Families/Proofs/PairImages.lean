import Canon.Lemmas.LanglandsTheory.Tori.DeRhamProducts
import Canon.Lemmas.MainEquivalence.Families.Proofs.PlacedImages
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ChainEnds

/-!
# Images of the chains of pairs at their ends

A group acts on the chains of a family of pairs of bundles.  Then these chains have images over all
operations of the action such that at operations by which no Hecke colour acts, with the module as
output, the images are the chains of the first bundles of the pairs if the operation starts where
the chains start, and those of their second bundles if it starts where the chains end.

## Main definitions and results

* `SatakeTheory.MainEquivalence.PairLabels.startTuples`,
  `SatakeTheory.MainEquivalence.PairLabels.finishTuples`: the bundles of the pairs are those at the
  ends of their chains.
* `SatakeTheory.MainEquivalence.exists_pairImages`: the images.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral InfinityCat
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd prodLift
  FiberProductPoint)
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre LanglandsTheory.Hecke

namespace SatakeTheory.MainEquivalence

/-- Squares with inverses. -/
theorem comp_inverse_eq {C : Type*} [Category* C] {a b c d : C} {f : a ⟶ b} {i : b ⟶ a}
    {f' : c ⟶ d} {i' : d ⟶ c} {g : b ⟶ d} {m : a ⟶ c} (h : i ≫ f = 𝟙 b) (h' : f' ≫ i' = 𝟙 c)
    (e : f ≫ g = m ≫ f') : g ≫ i' = i ≫ m := by
  rw [← Category.id_comp g, ← h, Category.assoc, Category.assoc, reassoc_of% e, h',
    Category.comp_id]

/-- The inverse of a transformation of two components. -/
theorem fst_invTransformation_prodLiftMap {k : Type u} [CommRing k] {W Y Z : ClassicalPrestack k}
    {F F' : W.toBasedCategory ⥤ᵇ Y.toBasedCategory} {G G' : W.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    (α : F ⟶ F') (β : G ⟶ G') (w : W.obj) :
    FiberProductPoint.Hom.fst ((CoarseFunctor.invTransformation (prodLiftMap α β)).app w) =
      (CoarseFunctor.invTransformation α).app w := by
  have := CoarseFunctor.isIso_transformation_app α w
  have := CoarseFunctor.isIso_transformation_app (prodLiftMap α β) w
  refine IsIso.eq_inv_of_hom_inv_id ?_
  exact congrArg FiberProductPoint.Hom.fst (IsIso.hom_inv_id ((prodLiftMap α β).app w))

section

variable {k : Type u} [CommRing k] {T V W Z : ClassicalPrestack k}
  {φ : T.toBasedCategory ⥤ᵇ W.toBasedCategory} {π : V.toBasedCategory ⥤ᵇ W.toBasedCategory}
  {a b : (fiberProduct φ π).obj} (h : a = b)

private theorem map_fst_eqToHom (A : T.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (h' : A.obj a.fst = A.obj b.fst) :
    A.map (FiberProductPoint.Hom.fst (eqToHom h)) = eqToHom h' := by
  subst h
  exact A.map_id _

private theorem map_snd_eqToHom (A : V.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (h' : A.obj a.snd = A.obj b.snd) :
    A.map (FiberProductPoint.Hom.snd (eqToHom h)) = eqToHom h' := by
  subst h
  exact A.map_id _

end

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} [Mono (lift v p)] {ι : Type u} [Fintype ι]
  {D : ClassicalPrestack k} {β : D.toBasedCategory ⥤ᵇ (rootedPairsOff L p v).toBasedCategory}

namespace PairLabels

variable {ρ : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size} {z : PairLabels β l}
  {t : D.toBasedCategory ⥤ᵇ (pointsStack X (ULift.{u} (Fin ρ.tgt.size))).toBasedCategory}
  (τ : t ⟶ z.tuples) (h : IsStep l) {w : ρ ⟶ ρ} (s : z.Move z w) (hk : KeepsStep l l w)

/-- The first bundles of a family of pairs, with their points, are those of the chains. -/
def startTuples : (z.chains h).comp (cutTuple L (GlobalCut.start ρ)) ⟶
    prodLift (β.comp ((fiberProductFst _ _).comp (rootOver L))) t :=
  CoarseFunctor.invTransformation (prodLiftMap (z.chainsStart h) (τ ≫ z.chainsTuples h))

/-- The second bundles of a family of pairs, with their points, are those of the chains. -/
def finishTuples : (z.chains h).comp (cutTuple L (finish ρ)) ⟶
    prodLift (β.comp ((fiberProductSnd _ _).comp (rootOver L))) t :=
  CoarseFunctor.invTransformation (prodLiftMap (z.chainsFinish h) (τ ≫ z.chainsTuples h))

/-- **Moves of chains on their first bundles.** -/
theorem Move.root_startTuples (a : D.obj) (e) {q : ULift.{u} (Fin ρ.tgt.size) → ULift.{u} (Fin _)}
    (e' : (prodLift (β.comp ((fiberProductFst _ _).comp (rootOver L))) t).obj (s.map.obj a) =
      (relabel L q).obj ((prodLift (β.comp ((fiberProductFst _ _).comp (rootOver L))) t).obj a)) :
    (s.hom h h hk a).root
        (D := cutAt ((forgetCurveRoots L ρ).obj ((z.chains h).obj a)) (GlobalCut.start ρ))
        (c := cutAt ((forgetCurveRoots L ρ).obj ((z.chains h).obj (s.map.obj a)))
          (GlobalCut.start ρ)) e ≫ ((startTuples τ h).app (s.map.obj a)).fst =
      ((startTuples τ h).app a).fst ≫ (eqToHom e'.symm).fst := by
  have := CoarseFunctor.isIso_transformation_app (z.chainsStart h) a
  have := CoarseFunctor.isIso_transformation_app (z.chainsStart h) (s.map.obj a)
  have h₁ := fst_invTransformation_prodLiftMap (z.chainsStart h) (τ ≫ z.chainsTuples h)
  refine (congrArg (_ ≫ ·) (h₁ (s.map.obj a))).trans (Eq.trans ?_ (congrArg (· ≫ _) (h₁ a)).symm)
  refine comp_inverse_eq (IsIso.inv_hom_id ((z.chainsStart h).app a))
    (IsIso.hom_inv_id ((z.chainsStart h).app (s.map.obj a))) ?_
  refine ((s.isFittedHom_hom h h hk a).first e).trans (congrArg (· ≫ (z.fitted h _).first) ?_)
  exact (map_fst_eqToHom (s.comp_eq a) (rootOver L) _).trans (fst_eqToHom e'.symm).symm

/-- **Moves of chains on their last bundles.** -/
theorem Move.root_finishTuples (a : D.obj) (e) {q : ULift.{u} (Fin ρ.tgt.size) → ULift.{u} (Fin _)}
    (e' : (prodLift (β.comp ((fiberProductSnd _ _).comp (rootOver L))) t).obj (s.map.obj a) =
      (relabel L q).obj ((prodLift (β.comp ((fiberProductSnd _ _).comp (rootOver L))) t).obj a)) :
    (s.hom h h hk a).root
        (D := cutAt ((forgetCurveRoots L ρ).obj ((z.chains h).obj a)) (finish ρ))
        (c := cutAt ((forgetCurveRoots L ρ).obj ((z.chains h).obj (s.map.obj a))) (finish ρ)) e ≫
      ((finishTuples τ h).app (s.map.obj a)).fst =
      ((finishTuples τ h).app a).fst ≫ (eqToHom e'.symm).fst := by
  have := CoarseFunctor.isIso_transformation_app (z.chainsFinish h) a
  have := CoarseFunctor.isIso_transformation_app (z.chainsFinish h) (s.map.obj a)
  have h₁ := fst_invTransformation_prodLiftMap (z.chainsFinish h) (τ ≫ z.chainsTuples h)
  refine (congrArg (_ ≫ ·) (h₁ (s.map.obj a))).trans (Eq.trans ?_ (congrArg (· ≫ _) (h₁ a)).symm)
  refine comp_inverse_eq (IsIso.inv_hom_id ((z.chainsFinish h).app a))
    (IsIso.hom_inv_id ((z.chainsFinish h).app (s.map.obj a))) ?_
  refine ((s.isFittedHom_hom h h hk a).second e).trans (congrArg (· ≫ (z.fitted h _).second) ?_)
  exact (map_snd_eqToHom (s.comp_eq a) (rootOver L) _).trans (fst_eqToHom e'.symm).symm

end PairLabels

variable [Algebra.FiniteType k H] {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {G : Type} [Group G] {S₀ : Type (u + 1)} [Category.{0} S₀] {F : S₀ ⥤ HeckeActionOperad.{u + 1}}
  {h : Deck.Action G F} {e₀ e₁ : S₀} {he₀ : IsInitial e₀} {he₁ : IsTerminal e₁}
  {hr : ∀ (σ : G) (e : S₀) (r : Fin (HeckeActionOperad.toFinPtd.obj (F.obj e)).card),
    positionMap HeckeActionOperad.toFinPtd ((h.act σ).app e ≫ F.map (he₁.from e)) r =
      some (ModuleOperation.modulePosition (F.obj e₁))}
  {l : ι → Fin (F.obj e₁).size} {z : PairLabels (ρ := moduleWhole F e₁ he₀) β l}
  {hl : IsStep (ρ := moduleWhole F e₁ he₀) l}
  {hk : ∀ σ, KeepsStep l l (moduleMove h he₀ he₁ hr σ)}
  {m : ∀ σ, z.Move z (moduleMove h he₀ he₁ hr σ)}
  {hm : ∀ σ τ, (m σ).map.comp (m τ).map = (m (σ * τ)).map}
  (hp : ∀ {a b : HeckeChain χ hχ} (φ : a ⟶ b),
    (HeckeChain.toBase χ hχ).IsStronglyCocartesian ((HeckeChain.toBase χ hχ).map φ) φ)
  {t : D.toBasedCategory ⥤ᵇ (pointsStack X (ULift.{u} (Fin (F.obj e₁).size))).toBasedCategory}
  (τ : t ⟶ z.tuples)
  (ht : ∀ σ x, t.obj ((m σ).map.obj x) =
    (pointsStackMap X (labels (moduleMove h he₀ he₁ hr σ))).obj (t.obj x))

include ht in
/-- **Images of the chains of pairs at a cut.** -/
theorem exists_pairImages_cut {c : GlobalCut (moduleWhole F e₁ he₀)}
    (hc : ∀ σ, c = c.lift (moduleMove h he₀ he₁ hr σ))
    {A : (rootedPairsOff L p v).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
    (α : (z.chains hl).comp (cutTuple L c) ⟶ prodLift (β.comp A) t)
    (hα : ∀ σ x (e) (e' : (prodLift (β.comp A) t).obj ((m σ).map.obj x) =
        (relabel L (labels (moduleMove h he₀ he₁ hr σ))).obj ((prodLift (β.comp A) t).obj x)),
      ((m σ).hom hl hl (hk σ) x).root
          (D := cutAt ((forgetCurveRoots L _).obj ((z.chains hl).obj x)) c)
          (c := cutAt ((forgetCurveRoots L _).obj ((z.chains hl).obj ((m σ).map.obj x))) c) e ≫
        (α.app ((m σ).map.obj x)).fst = (α.app x).fst ≫ (eqToHom e'.symm).fst)
    (E₀ : Deck.BaseImages (actedPairs χ hχ h he₀ he₁ hr hl hk m hm)) :
    ∃ E : Deck.BaseImages (actedPairs χ hχ h he₀ he₁ hr hl hk m hm),
      (∀ b x, ¬ IsPlaced he₀ he₁ hr c b →
        ∃ e : E.obj b x = E₀.obj b x, E.hom b x ≫ eqToHom e = E₀.hom b x) ∧
      ∀ {I : Type (u + 1)} [Category.{0} I]
        (T : I ⥤ Operation (Deck.functor h ⋙ HeckeActionOperad.toFinPtd))
        (hT : ∀ i, IsPlaced he₀ he₁ hr c (Deck.toBase (T.obj i))),
        T.prod (𝟭 D.obj) ⋙ E.acted.functor hp (pairChains_comp χ hχ z hl) =
          (𝟭 I).prod (prodLift (β.comp A) t).toFunctor ⋙
            (IdleLabels.ofCone (fun i => (hT i).isIdle)
              (placedCone h he₀ he₁ hr T)).chains χ hχ := by
  let C := actedPairs χ hχ h he₀ he₁ hr hl hk m hm
  let s (σ x) : ((z.chains hl).obj x).1 ⟶ ((z.chains hl).obj ((C.point σ).obj x)).1 :=
    (m σ).hom hl hl (hk σ) x
  have hY (σ x) : (prodLift (β.comp A) t).obj ((C.point σ).obj x) =
      (relabel L (labels (moduleMove h he₀ he₁ hr σ))).obj ((prodLift (β.comp A) t).obj x) :=
    LanglandsTheory.prodPoint_ext (congrArg A.obj ((m σ).comp_eq x).symm) (ht σ x)
  have hs (σ x) : (C.move σ).app x = eqToHom rfl ≫ Collage.inclLeft.map (s σ x) ≫ eqToHom rfl :=
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hα' (σ x) (e) : (s σ x).root
      (D := cutAt ((forgetCurveRoots L _).obj ((z.chains hl).obj x)) c)
      (c := cutAt ((forgetCurveRoots L _).obj ((z.chains hl).obj ((C.point σ).obj x))) c) e ≫
        (α.app ((C.point σ).obj x)).fst = (α.app x).fst ≫ (eqToHom (hY σ x).symm).fst :=
    hα σ x e (hY σ x)
  exact exists_placedImages (c := C) (K := z.chains hl) α (s := s) rfl hs hY hc hα' hp E₀

include τ ht in
/-- **Images of the chains of pairs at their ends.** -/
theorem exists_pairImages (E₀ : Deck.BaseImages (actedPairs χ hχ h he₀ he₁ hr hl hk m hm)) :
    ∃ E : Deck.BaseImages (actedPairs χ hχ h he₀ he₁ hr hl hk m hm),
      (∀ {I : Type (u + 1)} [Category.{0} I]
        (T : I ⥤ Operation (Deck.functor h ⋙ HeckeActionOperad.toFinPtd))
        (hT : ∀ i, IsPlaced he₀ he₁ hr (GlobalCut.start _) (Deck.toBase (T.obj i))),
        T.prod (𝟭 D.obj) ⋙ E.acted.functor hp (pairChains_comp χ hχ z hl) =
          (𝟭 I).prod (prodLift (β.comp ((fiberProductFst _ _).comp (rootOver L))) t).toFunctor ⋙
            (IdleLabels.ofCone (fun i => (hT i).isIdle)
              (placedCone h he₀ he₁ hr T)).chains χ hχ) ∧
      ∀ {I : Type (u + 1)} [Category.{0} I]
        (T : I ⥤ Operation (Deck.functor h ⋙ HeckeActionOperad.toFinPtd))
        (hT : ∀ i, IsPlaced he₀ he₁ hr (finish _) (Deck.toBase (T.obj i))),
        T.prod (𝟭 D.obj) ⋙ E.acted.functor hp (pairChains_comp χ hχ z hl) =
          (𝟭 I).prod (prodLift (β.comp ((fiberProductSnd _ _).comp (rootOver L))) t).toFunctor ⋙
            (IdleLabels.ofCone (fun i => (hT i).isIdle)
              (placedCone h he₀ he₁ hr T)).chains χ hχ := by
  have a₁ := fun σ => (m σ).root_startTuples τ hl (hk σ)
  have a₂ := fun σ => (m σ).root_finishTuples τ hl (hk σ)
  obtain ⟨E₁, -, h₁⟩ := exists_pairImages_cut (c := GlobalCut.start (moduleWhole F e₁ he₀)) (m := m)
    (hk := hk) (hm := hm) (A := (fiberProductFst _ _).comp (rootOver L)) hp ht
    (fun σ => (hk σ).start_lift.symm) (z.startTuples τ hl) (fun σ x e e' => a₁ σ x e e') E₀
  obtain ⟨E₂, h₂, h₃⟩ := exists_pairImages_cut (c := finish (moduleWhole F e₁ he₀)) (m := m)
    (hk := hk) (hm := hm) (A := (fiberProductSnd _ _).comp (rootOver L)) hp ht
    (fun σ => (hk σ).finish_lift.symm) (z.finishTuples τ hl) (fun σ x e e' => a₂ σ x e e') E₁
  refine ⟨E₂, fun T hT => ?_, fun T hT => h₃ T hT⟩
  exact (Deck.BaseImages.comp_functor_congr hp T fun i x => h₂ _ x fun hb =>
    hl.finish_ne_start (hb.cut.trans (hT i).cut.symm)).trans (h₁ T hT)

end SatakeTheory.MainEquivalence

end
