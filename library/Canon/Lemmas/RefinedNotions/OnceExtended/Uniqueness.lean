import Canon.Lemmas.CircleCore.Uniqueness.Braided
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.NaturalFamily
import Canon.Lemmas.RefinedNotions.OnceExtended.LoopModels
import Canon.Lemmas.RefinedNotions.OnceExtended.PullProducts
import Canon.Lemmas.RefinedNotions.OnceExtended.PushModels
import Canon.Lemmas.RefinedNotions.OnceExtended.ReflectsClosed

/-!
# The value at the bounding circle is unique

Let `g` and `f` be strict framed theories whose restrictions to closed bordisms are models of one
theory. Then a braided category of states of `f` on the bounding circle is one of `g` as well. So
the braided category depends on the restriction alone.

## Main results

* `RefinedNotions.OnceExtended.nonempty_comparisons`
* `RefinedNotions.OnceExtended.exists_braided_of_loops`: two theories with the same restriction to
  loops have equivalent braided categories of states.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion
open AdditionalLemmas AdditionalLemmas.CircleCore AdditionalLemmas.Discs
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace RefinedNotions.OnceExtended

variable {Q R R' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {F : (symmMonoidalFun (strictLoops (PBordFrGamma 3 3)) D).Obj} {i : D ⟶ strictLoops Q}
  {j : D ⟶ strictLoops R} {j' : D ⟶ strictLoops R'} {g : PBordFrGamma 3 3 ⟶ Q}
  {f : PBordFrGamma 3 3 ⟶ R} {f' : PBordFrGamma 3 3 ⟶ R'}
  {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
  {B' : Type*} [Category* B'] [MonoidalCategory B'] [BraidedCategory B']
  (h₀ : ∀ K L, Nonempty (Unique (((Q.obj (0 : ℕ)).obj K).obj L)))
  (hQ : IsInjectivelyFibrant (Functor.uncurry.obj Q)) (hQ' : IsSymmetricMonoidal Q)
  (hg : ∀ {m K L} (x y : (((PBordFrGamma 3 3).obj m).obj K).obj L),
    ((g.app m).app K).app L x = ((g.app m).app K).app L y →
      x = y ∨ IsUnitCell _ x ∧ IsUnitCell _ y)
  (h : IsStrictModel F i (strictLoopsMap g))

include h₀ hQ hQ' hg h in
/-- **Theories with the same closed bordisms have the same states on the circle**: a braided
category of states of `f` is one of `g`, if `g` identifies no cells but those of the unit. -/
theorem nonempty_comparisons (hf : IsStrictModel F j (strictLoopsMap f))
    (V : hoCat (Fill f circle) ⥤ B) [V.IsEquivalence]
    (P : Products f (fun r => V.obj (hoCat.mk r)) fun r => V.map r.hom) :
    Nonempty (Comparisons g B) := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_push h hf hg emptyBord
  let W : hoCat (Fill g circle) ⥤ hoCat (Fill f circle) := hoCat.map (pushFill φ hφ isClosed_circle)
  have : W.IsEquivalence :=
    hφ' (bordLoop boundingCircle hasEmptyEnds_boundingCircle) isClosed_circle
  have hg' : ReflectsClosed g := reflectsClosed (fun K L => (h₀ K L).some.instSubsingleton) hg
  obtain ⟨T⟩ := DiscFamily.nonempty_states (f := g) h₀ hQ hQ'
  exact ⟨.ofValue h₀ hQ hQ' T (W ⋙ V) (pullProducts φ hφ hg' P)⟩

include h₀ hQ hQ' hg h in
/-- **The braided category of states is determined by closed bordisms**: two such categories, for
strict theories with the same values on closed bordisms, are equivalent. -/
theorem exists_braided (hf : IsStrictModel F j (strictLoopsMap f))
    (V : hoCat (Fill f circle) ⥤ B) [V.IsEquivalence]
    (P : Products f (fun r => V.obj (hoCat.mk r)) fun r => V.map r.hom)
    (hf' : IsStrictModel F j' (strictLoopsMap f')) (V' : hoCat (Fill f' circle) ⥤ B')
    [V'.IsEquivalence] (P' : Products f' (fun r => V'.obj (hoCat.mk r)) fun r => V'.map r.hom) :
    ∃ (H : B ⥤ B') (_ : H.Braided), H.IsEquivalence := by
  obtain ⟨c⟩ := nonempty_comparisons h₀ hQ hQ' hg h hf V P
  obtain ⟨c'⟩ := nonempty_comparisons h₀ hQ hQ' hg h hf' V' P'
  obtain ⟨H, hH, hH', -⟩ := CircleCore.exists_braided h₀ hQ hQ' c c'
  exact ⟨H, hH, hH'⟩

section Loops

variable {R R' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {f' : PBordFrGamma 3 3 ⟶ R'} {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {F : (symmMonoidalFun (loopGamma 1 (PBordFrGamma 3 3) emptyBord) D).Obj}

/-- Over a strict theory there is one that identifies no cells but those of the unit, and that is a
model of the same theory on closed bordisms. -/
theorem exists_injective_model {F : (symmMonoidalFun (strictLoops (PBordFrGamma 3 3)) D).Obj}
    {j : D ⟶ strictLoops R} (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
    (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) (hR' : IsSymmetricMonoidal R)
    (hf : IsStrictModel F j (strictLoopsMap f)) :
    ∃ (Q : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (i : D ⟶ strictLoops Q)
      (g : PBordFrGamma 3 3 ⟶ Q), (∀ K L, Nonempty (Unique (((Q.obj (0 : ℕ)).obj K).obj L))) ∧
        IsInjectivelyFibrant (Functor.uncurry.obj Q) ∧ IsSymmetricMonoidal Q ∧
          (∀ {m K L} (x y : (((PBordFrGamma 3 3).obj m).obj K).obj L),
            ((g.app m).app K).app L x = ((g.app m).app K).app L y →
              x = y ∨ IsUnitCell _ x ∧ IsUnitCell _ y) ∧ IsStrictModel F i (strictLoopsMap g) := by
  have hf' : IsStrictModel (symmMonoidalFun.ofNatTrans f) (𝟙 R) f :=
    ⟨hR, h₀, fun _ _ => isWeakEquivalence_id _, congrArg SSet.π₀.mk
      ((FurtherTheory.postcompObj_ofNatTrans f (𝟙 R)).trans (congrArg _ (Category.comp_id f)))⟩
  obtain ⟨Q, i, g, p, hg, hi, hp, hg'⟩ := exists_injective_strictModel hf'
  refine ⟨Q, j ≫ strictLoopsMap i, g, hg.point, hg.fibrant, ?_, hg', ?_⟩
  · exact (FurtherTheory.FusionLoops.HigherCat.isSymmetricMonoidal_iff_of_levelwise i
      (fun m K => kanComplex_obj hR (m, K)) hg.kanComplex hg.weakEquivalence).1 hR'
  · have hQ K L := (hg.point K L).some.instSubsingleton
    have hR₀ K L := (h₀ K L).some.instSubsingleton
    have hp' (m K) : IsWeakEquivalence ((p.app m).app K) := (hg.weakEquivalence m K).of_comp_left
      (by rw [← NatTrans.comp_app, ← NatTrans.comp_app, hi]; exact isWeakEquivalence_id _)
    refine hf.of_comp (p := strictLoopsMap p) (isInjectivelyFibrant_strictLoops hg.point hg.fibrant)
      (nonempty_unique_strictLoops hg.point) (isWeakEquivalence_strictLoopsMap hQ hR₀ hg.fibrant hR
        hp' (hg.point _ _).some.default) ?_ (congrArg strictLoopsMap hp)
    exact (Category.assoc _ _ _).trans ((congrArg (fun t => j ≫ strictLoopsMap t) hi).trans
      (Category.comp_id j))

variable {k : D ⟶ loopGamma 1 R (objMap (f.app (0 : ℕ)) emptyBord)}
  {k' : D ⟶ loopGamma 1 R' (objMap (f'.app (0 : ℕ)) emptyBord)}
  {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
  {B' : Type*} [Category* B'] [MonoidalCategory B'] [BraidedCategory B']

/-- **The value at the bounding circle is unique**: if two strict theories restrict to one theory
`F` on closed curves and on what lies between them, then their braided categories of states on the
circle are equivalent. -/
theorem exists_braided_of_loops (c : Comparisons f B) (c' : Comparisons f' B')
    (h : IsSymmetricMonoidal R ∧ IsInjectivelyFibrant (Functor.uncurry.obj R) ∧
      (∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) ∧
        (∀ m K, IsWeakEquivalence ((k.app m).app K)) ∧
          SSet.π₀.mk ((symmMonoidalFun.postcomp _ k).app (op ⦋0⦌) F) =
            SSet.π₀.mk (symmMonoidalFun.ofNatTrans (loopGammaMap 1 f rfl)))
    (h' : IsSymmetricMonoidal R' ∧ IsInjectivelyFibrant (Functor.uncurry.obj R') ∧
      (∀ K L, Nonempty (Unique (((R'.obj (0 : ℕ)).obj K).obj L))) ∧
        (∀ m K, IsWeakEquivalence ((k'.app m).app K)) ∧
          SSet.π₀.mk ((symmMonoidalFun.postcomp _ k').app (op ⦋0⦌) F) =
            SSet.π₀.mk (symmMonoidalFun.ofNatTrans (loopGammaMap 1 f' rfl))) :
    ∃ (H : B ⥤ B') (_ : H.Braided), H.IsEquivalence := by
  obtain ⟨hR, hR', h₀, hk, hF⟩ := h
  obtain ⟨hR₁, hR₁', h₁, hk', hF'⟩ := h'
  obtain ⟨j, hj⟩ := exists_isStrictModel_slide h₀ hR' hk hF
  obtain ⟨j', hj'⟩ := exists_isStrictModel_slide h₁ hR₁' hk' hF'
  obtain ⟨Q, i, g, hQ, hQ', hQ'', hg, hi⟩ := exists_injective_model h₀ hR' hR hj
  obtain ⟨T⟩ := DiscFamily.nonempty_states (f := f) h₀ hR' hR
  obtain ⟨T'⟩ := DiscFamily.nonempty_states (f := f') h₁ hR₁' hR₁
  have := c.isEquivalence_value h₀ hR' hR T
  have := c'.isEquivalence_value h₁ hR₁' hR₁ T'
  exact exists_braided hQ hQ' hQ'' hg hi hj c.value c.products hj' c'.value c'.products

end Loops

end RefinedNotions.OnceExtended

end
