import Canon.Lemmas.LanglandsSpectral.HK.HeckeOutputs
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.ScalarExtension

/-!
# Points of the automorphic spaces over scalar outputs

Over an operation with a scalar output there is one chain for every algebra.  So the points of the
automorphic spaces over such operations are those of the scalars.

## Main results

* `SatakeTheory.exists_keptScalarDgPoints_eq`: points over scalar outputs come from the scalars.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- A chain over an operation with a scalar output is given by its algebra. -/
theorem exists_eq_scalarPoint {y : HeckeChain χ hχ} {s : ScalarOperation.{u + 1}}
    (h : ((HeckeChain.toBase χ hχ).obj y).1 = s.whole) :
    y = Collage.right (Sum.inr (s, ((HeckeChain.toBase χ hχ).obj y).2)) := by
  obtain A | B | ⟨t, R⟩ := y
  · exact ((isEmpty_scalar_to_module s A.chain.operation).false (eqToHom h.symm)).elim
  · exact ((isEmpty_scalar_to_colour s B.operation).false (eqToHom h.symm)).elim
  · obtain ⟨a, b, f, r⟩ := t
    obtain ⟨a', b', f', r'⟩ := s
    change Operation.mk a b f _ = Operation.mk a' b' f' _ at h
    obtain ⟨rfl, rfl, h₁, h₂⟩ := (Operation.mk.injEq ..).mp h
    obtain rfl := eq_of_heq h₁
    obtain rfl := (scalarEmbedding.strictMono _).injective (eq_of_heq h₂)
    rfl

/-- Chains over operations with scalar outputs are given by the operations and the algebras. -/
theorem chains_eq_of_scalar {n : ℕ} {c c' : ComposableArrows (HeckeChain χ hχ) n}
    (h : c ⋙ HeckeChain.toBase χ hχ = c' ⋙ HeckeChain.toBase χ hχ)
    (hs : ∀ i, ∃ s : ScalarOperation.{u + 1},
      ((HeckeChain.toBase χ hχ).obj (c.obj i)).1 = s.whole) : c = c' := by
  have hobj : ∀ i, c.obj i = c'.obj i := fun i => by
    obtain ⟨s, hs⟩ := hs i
    have e := Functor.congr_obj h i
    change (HeckeChain.toBase χ hχ).obj _ = (HeckeChain.toBase χ hχ).obj _ at e
    rw [exists_eq_scalarPoint χ hχ hs, e]
    exact (exists_eq_scalarPoint χ hχ ((congrArg Prod.fst e).symm.trans hs)).symm
  refine CategoryTheory.Functor.ext hobj fun i j f => ?_
  obtain ⟨s, hs⟩ := hs j
  have key : ∀ {x y : HeckeChain χ hχ} (_ : y = Collage.right (Sum.inr (s,
      ((HeckeChain.toBase χ hχ).obj y).2))) {f g : x ⟶ y},
      (HeckeChain.toBase χ hχ).map f = (HeckeChain.toBase χ hχ).map g → f = g := by
    intro x y hy
    rw [hy]
    exact fun e => (bijective_toBase_map_scalar χ hχ _ x).1 e
  refine key (exists_eq_scalarPoint χ hχ hs) ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h f

/-- A point of an iterated pullback is given by two of its parts if the third is unique. -/
theorem app_ext_of_isPullback_of_unique {W P D A Q C O : SSet.{u + 1}} {q : W ⟶ P} {r : W ⟶ D}
    {a : P ⟶ A} {t : D ⟶ A} (hP : IsPullback q r a t) {h : P ⟶ Q} {c : P ⟶ C} {R : Q ⟶ O}
    {B : C ⟶ O} (hc : IsPullback h c R B) {d : SimplexCategoryᵒᵖ} {v w : W.obj d}
    (hh : h.app d (q.app d v) = h.app d (q.app d w)) (hr : r.app d v = r.app d w)
    (hu : ∀ x y : C.obj d, B.app d x = B.app d y → R.app d (h.app d (q.app d w)) = B.app d y →
      x = y) : v = w := by
  have hb := fun v => ConcreteCategory.congr_hom (NatTrans.congr_app hc.w d) v
  exact app_ext_of_isPullback hP (app_ext_of_isPullback hc hh (hu _ _
    ((hb _).symm.trans ((congrArg (R.app d) hh).trans (hb _))) (hb _))) hr

/-- **Points over operations with scalar outputs come from the scalars.** -/
theorem exists_keptScalarDgPoints_eq (d : SimplexCategoryᵒᵖ)
    (w : (dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)).obj d)
    (τ : ComposableArrows ScalarOperation.{u + 1} d.unop.len)
    (h : (globalOperations χ hχ).app d w = τ ⋙ KeptOperation.toWhole _) :
    ∃ a, (keptScalarDgPoints χ hχ).app d a = w := by
  let q := pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)
  let r := pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)
  have P : IsPullback q r _ _ := IsPullback.of_hasPullback _ _
  have hc : IsPullback (globalAutomorphicPoints χ hχ).hom (globalAutomorphicPoints.toChains χ hχ)
    (reducedHeckeChains (k := k)) (nerveMap (HeckeChain.toBase χ hχ)) :=
      IsPullback.of_hasPullback _ _
  obtain ⟨y, hy₁, hy₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k)) (toAnimated k))
    (τ ⋙ KeptOperation.toKept _, (toAnimated k).app d (r.app d w)) (r.app d w) rfl
  obtain ⟨a, ha₁, ha₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    (nerveMap (KeptOperation.toKept scalarEmbedding.{u + 1}))
    (pullback.fst (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k))
      (toAnimated k) ≫ fst _ _)) τ y (congrArg Prod.fst hy₁).symm
  have ho : (globalOperations χ hχ).app d ((keptScalarDgPoints χ hχ).app d a) =
      (globalOperations χ hχ).app d w :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (keptScalarDgPoints_operations χ hχ) d) a).trans
      ((congrArg ((nerveMap (KeptOperation.toWhole scalarEmbedding.{u + 1})).app d) ha₁).trans
        h.symm)
  have hr : keptScalarDgPoints χ hχ ≫ r = pullback.snd _ _ ≫ pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  have hR : r.app d ((keptScalarDgPoints χ hχ).app d a) = r.app d w :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hr d) a).trans
      ((congrArg ((pullback.snd _ (toAnimated k)).app d) ha₂).trans hy₂)
  have hA : ∀ v, (globalAutomorphicPoints.toAlgebras χ hχ).app d (q.app d v) =
      (toAnimated k).app d (r.app d v) :=
    fun v => ConcreteCategory.congr_hom (NatTrans.congr_app P.w d) v
  have hh : (globalAutomorphicPoints χ hχ).hom.app d
      (q.app d ((keptScalarDgPoints χ hχ).app d a)) =
        (globalAutomorphicPoints χ hχ).hom.app d (q.app d w) :=
    Prod.ext ho ((hA _).trans ((congrArg _ hR).trans (hA _).symm))
  have hQ : ∀ (v : (nerve HeckeOperation.{u} ⊗ animatedAlgebras k).obj d) i,
      (((reducedHeckeChains (k := k)).app d v).obj i).1 = v.1.obj i := fun _ _ => rfl
  refine ⟨a, app_ext_of_isPullback_of_unique P hc hh hR fun x y e e' =>
    chains_eq_of_scalar χ hχ e fun i => ⟨τ.obj i, ?_⟩⟩
  have e₁ := congrArg (fun T : ComposableArrows (HeckeOperationWithAlgebra k) _ => (T.obj i).1)
    (e.trans e'.symm)
  exact e₁.trans ((hQ _ i).trans
    (congrArg (fun T : ComposableArrows HeckeOperation.{u} _ => T.obj i) h))

end SatakeTheory

end
