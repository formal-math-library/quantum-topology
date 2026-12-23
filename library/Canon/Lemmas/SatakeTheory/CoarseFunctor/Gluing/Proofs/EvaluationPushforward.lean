import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ClassifyingFibresAffine
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanCouniversal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.EqualArrows
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.LineBaseChange
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.KeptArrows

/-!
# Pushforward along evaluation, read on the powers of a curve

A sheaf on the local systems of a curve gives one on the bundles near finite subsets of the curve:
its pullback to local systems with a finite subset, pushed forward along evaluation.  This sheaf
restricts to the powers of the curve as the pushforward along restriction to tuples.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.CoarseFunctor.exists_couniversal_of_isPullback`: base change of pushforwards.
* `SatakeTheory.CoarseFunctor.exists_couniversal_of_perfect`: pushforward between perfect stacks.
* `SatakeTheory.CoarseFunctor.exists_evaluationPushforward`: pushforward along evaluation.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite InfinityCat DerivedGeometry
  DerivedGeometry.Prestack SSet LanglandsStatement LanglandsSpectral SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- **Base change of pushforwards** along a map with perfect fibres. -/
theorem exists_couniversal_of_isPullback {Y W W₀ Y₀ : Prestack k} {f : Y ⟶ W}
    (hf : HasPerfectFibres f) {s : W₀ ⟶ W} (hs : SSet.leftFibrations s.hom.left) {f₀ : Y₀ ⟶ W₀}
    {t : Y₀ ⟶ Y} (h : IsPullback f₀.hom.left t.hom.left s.hom.left f.hom.left)
    (w : f₀ ≫ s = t ≫ f) {M : qcohHo.obj (op W)} {N : qcohHo.obj (op Y)}
    {q : (sheafPullback f).obj M ⟶ N}
    (hq : ∀ Z, Function.Bijective fun g : Z ⟶ M => (sheafPullback f).map g ≫ q)
    {N₀ : qcohHo.obj (op Y₀)} (hN : (sheafPullback t).obj N = N₀) :
    ∃ v : (sheafPullback f₀).obj ((sheafPullback s).obj M) ⟶ N₀,
      Arrow.mk v = Arrow.mk ((sheafPullback t).map q) ∧
        ∀ Z, Function.Bijective fun g : Z ⟶ _ => (sheafPullback f₀).map g ≫ v := by
  subst hN
  exact ⟨_, mk_eqToHom_comp _ _,
    couniversal_of_isPullback hf hs h w rfl rfl (sheafPullback_square w.symm) q hq⟩

/-- Pushforwards of sheaves between perfect stacks. -/
theorem exists_couniversal_of_perfect {S Y : Prestack k} (hS : IsPerfectArtinStack S)
    (hY : IsPerfectArtinStack Y) (f : S ⟶ Y) (N : qcohHo.obj (op S)) :
    ∃ (d : qcohHo.obj (op Y)) (u : (sheafPullback f).obj d ⟶ N),
      ∀ Z, Function.Bijective fun g : Z ⟶ d => (sheafPullback f).map g ≫ u := by
  have := quasicategory_qcoh S
  have := quasicategory_qcoh Y
  have : (sheafPullback f).IsLeftAdjoint := isLeftAdjoint_hoFunctor_map hY.2.1.isPresentable
    hS.2.1.isPresentable (preservesSmallColimits_underlyingPullback_field f)
  let adj := Adjunction.ofIsLeftAdjoint (sheafPullback f)
  exact ⟨_, adj.counit.app N, fun Z => (adj.homEquiv Z N).symm.bijective⟩

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u}
  [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H] {B : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  (hL : IsPerfectArtinStack (localSystems X B))

include hη hL

/-- **Pushforward along evaluation** of a sheaf that comes from local systems restricts to the
powers of the curve. -/
theorem exists_evaluationPushforward (d : qcohHo.obj (op (localSystems X B))) :
    ∃ (K : qcohHo.obj (op (ranSpread X B)))
      (θ : (sheafPullback (ranEvaluation X B)).obj K ⟶
        (sheafPullback (prod.fst (localSystems X B) (ranSpace X))).obj d),
      (∀ Z, Function.Bijective fun g : Z ⟶ K => (sheafPullback (ranEvaluation X B)).map g ≫ θ) ∧
        ∀ (ι : Type u) [Finite ι] [Nonempty ι],
          ∃ v : (sheafPullback (restrictToTuple X B ι)).obj
              ((sheafPullback (spreadRange X B ι)).obj K) ⟶
                (sheafPullback (forgetTuple X B ι)).obj d,
            Arrow.mk v = Arrow.mk ((sheafPullback (withTuplesRange X B ι)).map θ) ∧
              ∀ Z, Function.Bijective fun g : Z ⟶ _ =>
                (sheafPullback (restrictToTuple X B ι)).map g ≫ v := by
  have := quasicategory_dgAlgebra k
  have haff := fun (I : SurjectionIndex.{u}) (U : Prestack k)
      (u₀ : U ⟶ spreadPrestack X B (ULift.down I).carrier)
      (_ : ∃ y : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) =>
    isAffineMorphism_fibreToProd_classifyingStack X B η hη (ULift.down I).carrier U u₀
  have hev := qcoh_perfect_fibres_of_affine (prod.fst _ _) _ hL
    (isAffineMorphism_points_fibreToProd_ranEvaluation X B haff)
  obtain ⟨G, ⟨adj⟩, -⟩ := exists_cocontinuous_pushforward_of_perfect_fibres (ranEvaluation X B) hev
    (quasicategory_qcoh _) (quasicategory_qcoh _)
  let a : sheafPullback (ranEvaluation X B) ⊣ _ := adj.homotopyCategoryAdjunction
  let y := (sheafPullback (prod.fst (localSystems X B) (ranSpace X))).obj d
  have ha : ∀ Z, Function.Bijective fun g : Z ⟶ _ =>
      (sheafPullback (ranEvaluation X B)).map g ≫ a.counit.app y :=
    fun Z => (a.homEquiv Z y).symm.bijective
  exact ⟨_, a.counit.app y, ha, fun ι _ _ => exists_couniversal_of_isPullback hev
    (leftFibrations_spreadRange X B ι) (isPullback_restrictToTuple_spreadRange X B ι)
      (restrictToTuple_spreadRange X B ι) ha (Functor.congr_obj ((sheafPullback_comp _ _).symm.trans
        (congrArg sheafPullback (withTuplesRange_fst X B ι))) d)⟩

end SatakeTheory.CoarseFunctor

end
