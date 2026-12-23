/-
Oriented smooth manifolds among the manifolds glued from disks.
-/
import Canon.AlgebraicTopology.FactorizationHomology.Basic.FramedEnAlgebra
import Canon.FactorizationHomology.GluedManifold
import Canon.Lemmas.SharedLemmasB.SurfaceDiscs.Functor
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctor
import Canon.Lemmas.FactorizationHomology.OrientedUnion
import Canon.Lemmas.FurtherTheory.GluedHomology.GoodCover
import Canon.Lemmas.FurtherTheory.GluedHomology.Inclusion
import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Class

/-!
# Forgetting orientations and smooth structures

The objects of `OrientedMfld.mfldOp n` are oriented smooth manifolds, those of
`FurtherTheory.GluedMfldOp n` topological manifolds glued from disks.  Forgetting the orientation
and the smooth structure sends the part of the first on the manifolds that are glued from disks to
the second, over the nerve of pointed finite sets, and it sends the discs to the disks.

## Main definitions and results

* `SharedLemmasB.ForgottenOrientation.forgetMap n`: the map to the ∞-category of all topological
  manifolds.
* `SharedLemmasB.ForgottenOrientation.gluedPart n`: the oriented manifolds glued from disks.
* `SharedLemmasB.ForgottenOrientation.existsUnique_gluedMap`: the map from this part to
  `FurtherTheory.GluedMfldOp n`.
* `SharedLemmasB.ForgottenOrientation.discOp_le`: the discs lie in this part, and go to the disks.
* `SharedLemmasB.ForgottenOrientation.exists_isDiscUnion_iff`: every disk comes from oriented discs.
-/

open CategoryTheory Topology MonoidalCategory Simplicial Opposite FurtherTheory
open FurtherTheory.GluedHomology ChainFactorization InfinityCat

noncomputable section

namespace SharedLemmasB.ForgottenOrientation

variable {n : ℕ}

/-- An oriented manifold is a topological manifold. -/
theorem mem_allManifolds (M : OrientedMfld n) : (allManifolds.{0} n).Mem M.carrier := by
  refine ⟨M.t2, fun x => ?_⟩
  obtain ⟨k, j, hj⟩ := SmoothMfld.exists_cover M.toSmoothMfld
  obtain ⟨a, y, hy⟩ := Set.mem_iUnion.1 (hj ▸ Set.mem_univ x)
  exact ⟨j a, (j a).2.1, y, hy⟩

/-- The functor that forgets the orientation and the smooth structure. -/
def forgetFunctor (n : ℕ) : OrientedMfld n ⥤ Mfld (allManifolds.{0} n) where
  obj M := ⟨TopCat.of M.carrier, mem_allManifolds M⟩
  map f := ⟨⟨f.1, f.1.2.1.continuous⟩, f.1.2.1.isEmbedding⟩

/-- The smooth compact-open topology is finer than the compact-open topology. -/
theorem continuous_forgetFunctor_map (M N : OrientedMfld n) :
    Continuous fun f : M ⟶ N => (forgetFunctor n).map f :=
  Mfld.continuous_iff.2 (ContinuousMap.continuous_of_continuous_uncurry _
    (SurfaceDiscs.continuous_apply_prod M N))

/-- The map of symmetric monoidal ∞-categories that forgets orientations and smooth structures. -/
def forgetMap (n : ℕ) : (OrientedMfld.mfldOp n).1 ⟶ MfldOp (allManifolds.{0} n) :=
  operadicNerveMap (U := OrientedMfld.points n) (U' := Mfld.forget (allManifolds.{0} n))
    (G := forgetFunctor n) (hC := OrientedMfld.continuous_comp) (hC' := Mfld.continuous_comp)
    ⟨fun _ h => h, fun _ _ h => h⟩ continuous_forgetFunctor_map

/-- The map lies over the nerve of pointed finite sets. -/
theorem forgetMap_comp_proj :
    forgetMap n ≫ MfldOp.proj (allManifolds n) = (OrientedMfld.mfldOp n).2 :=
  operadicNerveMap_comp_proj _ _

variable (n) in
/-- The oriented manifolds that are glued from disks. -/
def gluedPart : (OrientedMfld.mfldOp n).1.Subcomplex :=
  InfinityCat.fullSubcomplex (OrientedMfld.mfldOp n).1
    {S | ∀ i, IsGluedManifold n ((OperadicNerve.family S).2 i).carrier}

variable (n) in
/-- The manifolds glued from disks among all topological manifolds. -/
def gluedIncl : (GluedMfldOp.{0} n).1 ⟶ MfldOp (allManifolds.{0} n) :=
  MfldOp.incl (P := gluedClass n) allManifolds_of_mem

/-- **Forgetting the orientation and the smooth structure** sends the oriented manifolds glued from
disks to the topological manifolds glued from disks, in exactly one way that agrees with forgetting
them among all manifolds; this is over the nerve of pointed finite sets. -/
theorem existsUnique_gluedMap :
    ∃! φ : (gluedPart n : SSet.{1}) ⟶ (GluedMfldOp.{0} n).1,
      φ ≫ gluedIncl n = (gluedPart n).ι ≫ forgetMap n ∧
        φ ≫ (GluedMfldOp n).2 = (gluedPart n).ι ≫ (OrientedMfld.mfldOp n).2 := by
  have hm : Mono (gluedIncl n) :=
    inferInstanceAs (Mono (MfldOp.incl (P := gluedClass n) allManifolds_of_mem))
  have hi : ∀ d, Function.Injective ((gluedIncl n).app d) := fun d =>
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hm d)
  have hex : ∀ d (x : (gluedPart n : SSet.{1}).obj d), ∃ y, (gluedIncl n).app d y =
      ((gluedPart n).ι ≫ forgetMap n).app d x := fun d x =>
    MfldOp.exists_incl_eq (P := gluedClass n) _ _ fun v i => x.2 v i
  choose y hy using hex
  let φ : (gluedPart n : SSet.{1}) ⟶ (GluedMfldOp.{0} n).1 :=
    { app := fun d => ↾(y d)
      naturality := fun d d' f => by
        ext x
        refine hi d' ((hy d' _).trans ?_)
        refine (NatTrans.naturality_apply ((gluedPart n).ι ≫ forgetMap n) f x).trans ?_
        rw [← hy d x]
        exact (NatTrans.naturality_apply (gluedIncl n) f (y d x)).symm }
  have hφ : φ ≫ gluedIncl n = (gluedPart n).ι ≫ forgetMap n := by
    ext d x
    exact hy d x
  refine ⟨φ, ⟨hφ, ?_⟩, fun ψ hψ => (cancel_mono (gluedIncl n)).1 (hψ.1.trans hφ.symm)⟩
  have hp : gluedIncl n ≫ MfldOp.proj (allManifolds n) = (GluedMfldOp.{0} n).2 :=
    MfldOp.incl_comp_proj (P := gluedClass n) _
  rw [← hp, ← Category.assoc, hφ, Category.assoc, forgetMap_comp_proj]

/-- A disjoint union of oriented discs is homeomorphic to one of copies of `ℝ^n`. -/
theorem exists_homeomorph_of_isDiscUnion {M : OrientedMfld n} (h : OrientedMfld.IsDiscUnion M) :
    ∃ k : ℕ, Nonempty (M.carrier ≃ₜ Fin k × EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨k, ι, hd, hc⟩ := h
  let f : Fin k × EuclideanSpace ℝ (Fin n) → M.carrier := fun p => (ι p.1).1 p.2
  have hf : IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact continuous_prod_of_discrete_left.2 fun a => (ι a).1.2.1.continuous
    · rintro ⟨a, x⟩ ⟨b, y⟩ hxy
      have hab : a = b := by
        by_contra hne
        exact Set.disjoint_left.1 (hd hne) ⟨x, rfl⟩ ⟨y, hxy.symm⟩
      subst hab
      exact congrArg (Prod.mk a) ((ι a).1.2.1.injective hxy)
    · intro U hU
      have : f '' U = ⋃ a, (ι a).1 '' (Prod.mk a ⁻¹' U) := by
        ext z
        simp only [Set.mem_image, Set.mem_iUnion, Prod.exists]
        rfl
      rw [this]
      exact isOpen_iUnion fun a => (ι a).1.2.1.isOpenMap _ (hU.preimage (by fun_prop))
  refine ⟨k, ⟨(hf.isEmbedding.toHomeomorphOfSurjective fun z => ?_).symm⟩⟩
  obtain ⟨a, x, hx⟩ := Set.mem_iUnion.1 (hc ▸ Set.mem_univ z)
  exact ⟨(a, x), hx⟩

/-- **The disks are the spaces of the disjoint unions of oriented discs.** -/
theorem exists_isDiscUnion_iff {X : Type} [TopologicalSpace X] :
    (∃ M : OrientedMfld n, OrientedMfld.IsDiscUnion M ∧ Nonempty (M.carrier ≃ₜ X)) ↔
      ∃ k : ℕ, Nonempty (X ≃ₜ Fin k × EuclideanSpace ℝ (Fin n)) := by
  constructor
  · rintro ⟨M, hM, ⟨e⟩⟩
    obtain ⟨k, ⟨e'⟩⟩ := exists_homeomorph_of_isDiscUnion hM
    exact ⟨k, ⟨e.symm.trans e'⟩⟩
  · rintro ⟨k, ⟨e⟩⟩
    suffices ∃ M : OrientedMfld n, OrientedMfld.IsDiscUnion M ∧
        Nonempty (M.carrier ≃ₜ Fin k × EuclideanSpace ℝ (Fin n)) from
      this.imp fun M hM => ⟨hM.1, hM.2.map (·.trans e.symm)⟩
    clear e
    induction k with
    | zero =>
      obtain ⟨M, hM, hE, -⟩ := OrientedMfld.exists_empty n
      have : IsEmpty M.carrier := hE
      exact ⟨M, hM, ⟨.empty⟩⟩
    | succ k ih =>
      obtain ⟨M, hM, ⟨e⟩⟩ := ih
      exact ⟨M ⊗ .euclidean n, OrientedMfld.isDiscUnion_tensor hM (Disc.euclidean n).property,
        ⟨(e.sumCongr (Homeomorph.uniqueProd (Fin 1) _).symm).trans
          (Homeomorph.sumProdDistrib.symm.trans
            (finSumFinEquiv.toHomeomorphOfDiscrete.prodCongr (.refl _)))⟩⟩

/-- The discs are glued from disks, and forgetting their orientation and smooth structure gives
disks. -/
theorem discOp_le :
    OrientedMfld.discOp n ≤ gluedPart n ∧
      ∀ φ : (gluedPart n : SSet.{1}) ⟶ (GluedMfldOp.{0} n).1,
        φ ≫ gluedIncl n = (gluedPart n).ι ≫ forgetMap n →
          (OrientedMfld.discOp n).preimage (gluedPart n).ι ≤ (GluedDiskOp n).preimage φ := by
  refine ⟨fun d x hx v i => ?_, fun φ hφ d x hx v => ?_⟩
  · obtain ⟨k, ⟨e⟩⟩ := exists_homeomorph_of_isDiscUnion (hx v i)
    exact .disks k e
  · have e : (gluedIncl n).app _ ((GluedMfldOp.{0} n).1.map v.op (φ.app d x)) =
        (forgetMap n).app _ ((OrientedMfld.mfldOp n).1.map v.op x.1) := by
      rw [← NatTrans.naturality_apply φ v.op x]
      exact congrArg (fun ψ : (gluedPart n : SSet.{1}) ⟶ MfldOp (allManifolds.{0} n) =>
        ψ.app _ ((gluedPart n : SSet.{1}).map v.op x)) hφ
    have h : IsDiskVertex _ ((forgetMap n).app _ ((OrientedMfld.mfldOp n).1.map v.op x.1)) :=
      fun i => exists_homeomorph_of_isDiscUnion (hx v i)
    rw [← e] at h
    exact h

end SharedLemmasB.ForgottenOrientation

end
