/-
Disks with a tangential structure among the disks without one.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.ForgottenOrientation
import Canon.Lemmas.FactorizationHomology.BFramedLine
import Canon.Lemmas.Topology.OpenCopies

/-!
# Forgetting tangential structures

The objects of `FactorizationHomology.BFrMfld.diskOp n E` are disjoint unions of copies of `ℝ^n`
with a smooth and a tangential structure, those of `FurtherTheory.GluedDiskOp n` are disjoint unions
of copies of `ℝ^n` without further structure.  Forgetting the structures is a map from the first
∞-category to the second, and over a nonempty base every disk comes from one with a tangential
structure.

## Main definitions and results

* `SharedLemmasB.ForgottenFraming.forgetMap n E`: the map from the manifolds with a tangential
  structure to the topological manifolds.
* `SharedLemmasB.ForgottenFraming.existsUnique_forget`: its restriction to the disks.
* `SharedLemmasB.ForgottenFraming.exists_isDiskUnion_iff`: the spaces of disks with a tangential
  structure are the disks.
-/

open CategoryTheory Topology Simplicial Opposite Bundle Manifold FurtherTheory
open FurtherTheory.GluedHomology ChainFactorization InfinityCat FactorizationHomology
open FactorizationHomology.BFrMfld

noncomputable section

namespace SharedLemmasB.ForgottenFraming

variable {n : ℕ} {B : Type} [TopologicalSpace B] {E : B → Type} [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

variable (n E) in
/-- The functor that forgets the tangential and the smooth structure. -/
def forgetFunctor : BFrMfld n E ⥤ Mfld (allManifolds.{0} n) where
  obj M := ⟨TopCat.of M.carrier, M.t2, fun x => by
    obtain ⟨k, j, hj⟩ := SmoothMfld.exists_cover M.toSmoothMfld
    obtain ⟨a, y, hy⟩ := Set.mem_iUnion.1 (hj ▸ Set.mem_univ x)
    exact ⟨j a, (j a).2.1, y, hy⟩⟩
  map f := ⟨⟨f.emb, f.emb.2.1.continuous⟩, f.emb.2.1.isEmbedding⟩

/-- The embedding depends continuously on a morphism. -/
theorem continuous_forgetFunctor_map (M N : BFrMfld n E) :
    Continuous fun f : M ⟶ N => (forgetFunctor n E).map f :=
  Mfld.continuous_iff.2 ((ContinuousMap.continuous_postcomp (X := M.carrier)
    (⟨_, FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) : N.carrier → Type _)⟩ :
      C(TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N.carrier, N.carrier))).comp
    ((ContinuousMap.continuous_precomp
      (⟨_, (contMDiff_zeroSection ℝ
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) : M.carrier → Type _)
        (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (n := 0)).continuous⟩ :
        C(M.carrier, TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.carrier))).comp
      (continuous_data M N).fst))

variable (n E) in
/-- The map of symmetric monoidal ∞-categories that forgets tangential and smooth structures. -/
def forgetMap : (mfldOp n E).1 ⟶ MfldOp (allManifolds.{0} n) :=
  operadicNerveMap (U := points n E) (U' := Mfld.forget (allManifolds.{0} n))
    (G := forgetFunctor n E) (hC := continuous_comp) (hC' := Mfld.continuous_comp)
    ⟨fun _ h => h, fun _ _ h => h⟩ continuous_forgetFunctor_map

/-- The map lies over the nerve of pointed finite sets. -/
theorem forgetMap_comp_proj :
    forgetMap n E ≫ MfldOp.proj (allManifolds n) = (mfldOp n E).2 :=
  operadicNerveMap_comp_proj _ _

/-- A disjoint union of disks with a tangential structure is homeomorphic to one of copies of
`ℝ^n`. -/
theorem exists_homeomorph {M : BFrMfld n E} (h : IsDiskUnion M) :
    ∃ k : ℕ, Nonempty (M.carrier ≃ₜ Fin k × EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨k, j, hd, hc⟩ := h
  exact ⟨k, nonempty_homeomorph_fin_prod (fun a => (j a).2.1) hd hc⟩

/-- **Forgetting the tangential and the smooth structure** sends the disks with a tangential
structure to the disks without one, in exactly one way that agrees with forgetting the structures of
all manifolds; this is over the nerve of pointed finite sets. -/
theorem existsUnique_forget :
    ∃! φ : (diskOp n E).1 ⟶ (GluedDiskOp.{0} n : SSet.{1}),
      φ ≫ (GluedDiskOp n).ι ≫ ForgottenOrientation.gluedIncl n =
          (diskSubcomplex n E).ι ≫ forgetMap n E ∧
        φ ≫ (GluedDiskOp n).ι ≫ (GluedMfldOp n).2 = (diskOp n E).2 := by
  have hm : Mono (ForgottenOrientation.gluedIncl n) :=
    inferInstanceAs (Mono (MfldOp.incl (P := gluedClass n) allManifolds_of_mem))
  have hp : ForgottenOrientation.gluedIncl n ≫ MfldOp.proj (allManifolds n) =
      (GluedMfldOp.{0} n).2 := MfldOp.incl_comp_proj (P := gluedClass n) _
  let i := preimageIso (MfldOp.incl (P := gluedClass.{0} n) allManifolds_of_mem)
    (DiskOp (allManifolds.{0} n)) fun hy => MfldOp.exists_incl_eq _ _ fun v i =>
      (gluedClass n).of_homeomorph_fin_prod (hy v i).choose_spec.some
  let r : (diskOp n E).1 ⟶ (DiskOp (allManifolds.{0} n) : SSet.{1}) :=
    SSet.Subcomplex.lift ((diskSubcomplex n E).ι ≫ forgetMap n E) (by
      rintro d _ ⟨x, rfl⟩ v
      exact fun i => exists_homeomorph (x.2 v i))
  let φ : (diskOp n E).1 ⟶ (GluedDiskOp.{0} n : SSet.{1}) := r ≫ i.inv
  have hφ : φ ≫ (GluedDiskOp n).ι ≫ ForgottenOrientation.gluedIncl n =
      (diskSubcomplex n E).ι ≫ forgetMap n E :=
    (Category.assoc _ _ _).trans (congrArg (r ≫ ·) ((Iso.inv_comp_eq i).2
      (SSet.Subcomplex.fromPreimage_ι (DiskOp (allManifolds n)) _).symm))
  refine ⟨φ, ⟨hφ, ?_⟩, fun ψ hψ => ?_⟩
  · rw [← hp, ← Category.assoc (GluedDiskOp n).ι, ← Category.assoc, hφ]
    exact (Category.assoc _ _ _).trans
      (congrArg ((diskSubcomplex n E).ι ≫ ·) forgetMap_comp_proj)
  · exact (cancel_mono ((GluedDiskOp n).ι ≫ ForgottenOrientation.gluedIncl n)).1
      (hψ.1.trans hφ.symm)

variable (n E) in
/-- Over a nonempty base `ℝ^n` has a tangential structure. -/
theorem exists_disk [Nonempty B] : ∃ M : BFrMfld n E, IsDiskUnion M ∧
    Nonempty (M.carrier ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨b⟩ := ‹Nonempty B›
  let A := (trivializationAt (EuclideanSpace ℝ (Fin n)) E b).continuousLinearEquivAt ℝ b
    (mem_baseSet_trivializationAt _ _ b)
  exact ⟨⟨SmoothMfld.euclidean n, framingOfLift _ (.const _ b) (fun _ => A.symm)
      ((FiberBundle.totalSpaceMk_isInducing _ E b).continuous.comp
        (A.symm.continuous.comp continuous_tangent_snd))⟩,
    ⟨1, fun _ => 𝟙 _, fun a b h => absurd (Subsingleton.elim a b) h,
      Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨0, x, rfl⟩⟩, ⟨.refl _⟩⟩

/-- **Every disk comes from disks with a tangential structure**, whatever the structure over a base
that is not empty. -/
theorem exists_isDiskUnion_iff [Nonempty B] {X : Type} [TopologicalSpace X] :
    (∃ M : BFrMfld n E, IsDiskUnion M ∧ Nonempty (M.carrier ≃ₜ X)) ↔
      ∃ k : ℕ, Nonempty (X ≃ₜ Fin k × EuclideanSpace ℝ (Fin n)) := by
  constructor
  · rintro ⟨M, hM, ⟨e⟩⟩
    obtain ⟨k, ⟨e'⟩⟩ := exists_homeomorph hM
    exact ⟨k, ⟨e.symm.trans e'⟩⟩
  · rintro ⟨k, ⟨e⟩⟩
    suffices ∃ M : BFrMfld n E, IsDiskUnion M ∧
        Nonempty (M.carrier ≃ₜ Fin k × EuclideanSpace ℝ (Fin n)) from
      this.imp fun M hM => ⟨hM.1, hM.2.map (·.trans e.symm)⟩
    clear e
    induction k with
    | zero =>
      have : IsEmpty (empty n E).carrier := isEmpty_empty
      exact ⟨empty n E, isDiskUnion_of_isEmpty _, ⟨.empty⟩⟩
    | succ k ih =>
      obtain ⟨M, hM, ⟨e⟩⟩ := ih
      obtain ⟨D, hD, ⟨e'⟩⟩ := exists_disk n E
      exact ⟨sum M D, isDiskUnion_sum hM hD,
        ⟨(e.sumCongr (e'.trans (Homeomorph.uniqueProd (Fin 1) _).symm)).trans
          (Homeomorph.sumProdDistrib.symm.trans
            (finSumFinEquiv.toHomeomorphOfDiscrete.prodCongr (.refl _)))⟩⟩

end SharedLemmasB.ForgottenFraming

end
