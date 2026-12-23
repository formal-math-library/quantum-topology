/-
Left Kan extensions from disks for surfaces and for topological manifolds.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision
import Canon.FactorizationHomology.GluedHomology
import Canon.FactorizationHomology.KanExtension
import Canon.Lemmas.Bordism.Cospan
import Canon.Lemmas.FurtherTheory.GluedHomology.GoodCoverTheories
import Canon.Lemmas.FurtherTheory.GluedHomology.Witnesses.Components
import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Class

/-!
# Left Kan extensions from disks

A functor on manifolds is factorization homology when its values are colimits over the embedded
disks.  This is said for topological manifolds, for conically smooth ones and for framed or oriented
surfaces, and each time it is the one notion `InfinityCat.IsLeftKanExtendedAt`, asked at every
manifold of the kind.  For the coefficients in a commutative monoid, where the values can be
computed, the factorization homology of a surface is that of the topological manifold under it.

## Main results

* `SharedLemmasB.isLeftKanExtendedAt_disks_iff`: the notions of a left Kan extension from disks.
* `SharedLemmasB.isFactorizationHomology_disks_iff`: the notions of factorization homology.
* `SharedLemmasB.exists_equiv_factorizationHomology`,
  `SharedLemmasB.exists_leftKanExtendedFromDisks_equiv`: the two values at a surface with coefficients
  in a commutative monoid.
-/

universe u v

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat FactorizationHomology
open FurtherTheory
open scoped Manifold

noncomputable section

namespace SharedLemmasB

/-- **The notions of a left Kan extension from disks are one**: for topological manifolds, for
framed or oriented surfaces and for conically smooth manifolds, the functor is at every manifold a
left Kan extension of its restriction to the disks. -/
theorem isLeftKanExtendedAt_disks_iff :
    (∀ {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]
        {F : MfldOp.{u} n ⟶ V}, LeftKanExtendedFromDisks n q F ↔ F ≫ q = MfldOp.proj n ∧
      ∀ M : Mfld.{u} n, IsLeftKanExtendedAt q (MfldOp.proj n) (DiskOp n) F
        (IsFactorizationHomology.mfldVertex n M)) ∧
    (∀ {s b : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {F : (Mfld2Op.{u} s).1 ⟶ V},
      IsLeftKanExtendedFromDisk2.{u, v} s b q F ↔ ∀ M : Surface.{u} s, Small.{v} M →
        IsLeftKanExtendedAt q (Mfld2Op s).2 (Disk2Op s b) F (Mfld2Op.vertex M)) ∧
    (∀ {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop} {V : SSet.{1}}
        {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q] {F : BManifold.mfldTensor B P ⟶ V},
      BManifold.IsLeftKanExtendedFromDisks B q F ↔
        F ≫ q = BManifold.mfldTensor.proj B P ∧ ∀ M, IsLeftKanExtendedAt q
          (BManifold.mfldTensor.proj B P) (BManifold.Disk B P) F M) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- **The notions of factorization homology are one**: for topological manifolds glued from disks
and for framed or oriented surfaces, a symmetric monoidal functor is the factorization homology with
coefficients in its restriction to the disks when it is at every manifold a left Kan extension of
this restriction. -/
theorem isFactorizationHomology_disks_iff :
    (∀ {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]
        {F : (GluedMfldOp.{u} n).1 ⟶ V} {A : (GluedAlgDisk n q).obj _⦋0⦌},
      IsSymMonFunctor (GluedMfldOp n).2 q F → (GluedDiskOp n).ι ≫ F = GluedAlgDisk.toHom n q A →
        (IsGluedFactorizationHomology n q A F ↔ ∀ M : GluedMfld.{u} n,
          IsLeftKanExtendedAt q (GluedMfldOp n).2 (GluedDiskOp n) F (GluedMfldOp.pt M))) ∧
    (∀ {s b : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {F : (Mfld2Op.{u} s).1 ⟶ V}
        (hF : F ≫ q = (Mfld2Op.{u} s).2), IsDiskAlgebra s b q ((Disk2Op s b).ι ≫ F) →
        (IsSurfaceFactorizationHomology.{u, v} s b q ((Disk2Op s b).ι ≫ F) (underlyingMap F hF) ↔
          ∀ M : Surface.{u} s, Small.{v} M →
            IsLeftKanExtendedAt q (Mfld2Op s).2 (Disk2Op s b) F (Mfld2Op.vertex M))) := by
  refine ⟨fun h hA => ⟨And.right, fun hM => ⟨⟨h, hA⟩, hM⟩⟩, fun {s b _ _ F} hF hA => ?_⟩
  refine Iff.trans ⟨fun h => h.2.2, fun h => ⟨hA, preimage_ι_comp_underlyingMap F hF, h⟩⟩
    (isLeftKanExtendedFromDisk2_iff b F hF).symm

/-- **The factorization homology of a surface with coefficients in a commutative monoid is that of
the topological manifold under it.**  Let `M` be a surface all of whose points lie in planes, as for
a surface without boundary, and let its space be glued from disks.  The values at `M` of the two
kinds of factorization homology with coefficients in a commutative monoid `A` are in bijection. -/
theorem exists_equiv_factorizationHomology (A : Type) [AddCommMonoid A] {s b : Bool}
    (M : Surface.{0} s) [Small.{v} M] (hM : M.planePoints = ⊤) (hM' : IsGluedManifold 2 M)
    {B : (GluedAlgDisk 2 TypeProd.proj).obj _⦋0⦌}
    (hB : GluedAlgDisk.toHom 2 TypeProd.proj B =
      (GluedDiskOp 2).ι ≫ GluedHomology.ofMonoid (gluedClass 2) A)
    {F : (GluedMfldOp.{0} 2).1 ⟶ nerve TypeProd}
    (hF : IsGluedFactorizationHomology 2 TypeProd.proj B F)
    {G : (underlying (Mfld2Op.{0} s).2 : SSet.{1}) ⟶ (underlying TypeProd.proj : SSet.{1})}
    (hG : IsSurfaceFactorizationHomology.{0, v} s b TypeProd.proj
      ((Disk2Op.{0} s b).ι ≫ Mfld2Op.ofMonoid s A) G) :
    ∃ S T : Type,
      F.app _ (GluedMfldOp.pt ⟨TopCat.of M, hM'⟩).1 = nerveEquiv.symm (TypeProd.single.obj S) ∧
      (G.app _ (Mfld2Op.vertex M)).1 = nerveEquiv.symm (TypeProd.single.obj T) ∧
        Nonempty (S ≃ T) := by
  obtain ⟨S, hS, ⟨e⟩⟩ := GluedHomology.exists_equiv_of_isLeftKanExtendedAt (P := gluedClass 2) A
    hF.1.1.1 (hF.1.2.trans hB) ⟨TopCat.of M, hM'⟩ (hF.2 _)
  obtain ⟨T, hT, ⟨e'⟩⟩ := exists_equiv_of_isSurfaceFactorizationHomology_ofMonoid A hG M
  let φ : M.planePoints ≃ₜ M := (Homeomorph.setCongr (by rw [hM]; rfl)).trans
    (Homeomorph.Set.univ M)
  exact ⟨S, T, hS, hT, ⟨e.trans ((Finsupp.domCongr φ.connectedComponentsEquiv.symm).toEquiv.trans
    e'.symm)⟩⟩

/-- **Left Kan extensions from disks agree on the surfaces without boundary** in the example of a
commutative monoid `A`: for topological manifolds of dimension two and for framed or oriented
surfaces the functor `M ↦ (π₀ M →₀ A)` is a left Kan extension from disks, and at a surface without
boundary that has a finite good cover the two functors have values in bijection. -/
theorem exists_leftKanExtendedFromDisks_equiv (A : Type) [AddCommMonoid A] :
    ∃ F : MfldOp.{0} 2 ⟶ nerve TypeProd, LeftKanExtendedFromDisks 2 TypeProd.proj F ∧
      ∀ s b : Bool, IsLeftKanExtendedFromDisk2.{0, v} s b TypeProd.proj (Mfld2Op.ofMonoid s A) ∧
        ∀ (M : Surface.{0} s) (hM : IsFinitaryManifold 2 M), M.planePoints = ⊤ → ∃ S T : Type,
          F.app _ (MfldOp.pt ⟨TopCat.of M, hM⟩) = nerveEquiv.symm (TypeProd.single.obj S) ∧
          (Mfld2Op.ofMonoid s A).app _ (Mfld2Op.pt M) = nerveEquiv.symm (TypeProd.single.obj T) ∧
            Nonempty (S ≃ T) := by
  have := TypeProd.isSymmetricMonoidal_proj
  refine ⟨GluedHomology.goodCoverIncl GluedHomology.allManifolds_of_isFinitaryManifold ≫
    GluedHomology.ofMonoid (GluedHomology.allManifolds 2) A,
    GluedHomology.leftKanExtendedFromDisks_goodCoverIncl_comp _ rfl
      (GluedHomology.isLeftKanExtendedAt_ofMonoid A), fun s b =>
        ⟨isLeftKanExtendedFromDisk2_ofMonoid A b, fun M hM hM' => ?_⟩⟩
  let φ : M.planePoints ≃ₜ M := (Homeomorph.setCongr (by rw [hM']; rfl)).trans
    (Homeomorph.Set.univ M)
  refine ⟨_, _, ?_, Mfld2Op.ofMonoid_app_pt A M,
    ⟨(Finsupp.domCongr φ.connectedComponentsEquiv.symm).toEquiv⟩⟩
  have h : (GluedHomology.goodCoverIncl GluedHomology.allManifolds_of_isFinitaryManifold).app _
      (MfldOp.pt ⟨TopCat.of M, hM⟩) = GluedHomology.MfldOp.pt ((GluedHomology.ofGoodCover
        GluedHomology.allManifolds_of_isFinitaryManifold).obj ⟨TopCat.of M, hM⟩) :=
    congrArg (fun f : nerve (Mfld.{0} 2) ⟶ _ => f.app (op ⦋0⦌) (nerveEquiv.symm ⟨TopCat.of M, hM⟩))
      (GluedHomology.ofNerve_comp_goodCoverIncl _)
  exact (congrArg ((GluedHomology.ofMonoid _ A).app _) h).trans (GluedHomology.ofMonoid_app_pt A _)

end SharedLemmasB

end
