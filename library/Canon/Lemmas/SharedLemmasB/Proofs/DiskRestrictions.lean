/-
Restriction to disks of homology theories for three kinds of manifolds.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision
import Canon.Lemmas.FurtherTheory.GluedHomology.DiskInclusion
import Canon.Lemmas.FurtherTheory.GluedHomology.Witnesses.Comparison
import Canon.Lemmas.InfinityCat.FunTensorRestriction
import Canon.Lemmas.StratifiedFactorization.DiskSymmetricMonoidal
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Assembly.EmbeddingSpace

/-!
# Restriction to disks

Homology theories are defined for the manifolds with a finite good cover, for those glued from
disks and for the conically smooth ones with a structure on their basics.  In each case there is a
notion of the functor that restricts them to disks.  The three are instances of one notion: the
functor is, on the homology theories, precomposition with the inclusion of the disks.  In the
dimensions zero and one the first two agree along the isomorphism of the two kinds of homology
theories.

## Main definitions and results

* `SharedLemmasB.IsRestrictionTo D q H ev`: the functor `ev`, defined on the part `H` of the symmetric
  monoidal functors from `P` to `V`, restricts them to the part `D` of `P`.
* `SharedLemmasB.isRestrictionTo_iff_exists`: such a functor is the restriction of one that is defined
  on all symmetric monoidal functors.
* `SharedLemmasB.isRestrictionTo_disks_iff`: the three notions of restriction to disks are instances.
* `SharedLemmasB.isDiskRestriction_iff_isGluedDiskRestriction`: the comparison in the dimensions zero
  and one.
-/

universe u v

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat FactorizationHomology FurtherTheory

noncomputable section

namespace SharedLemmasB

section General

variable {P V : SSet.{u}} {p : P ⟶ NFin.{u}} (D : P.Subcomplex) (q : V ⟶ NFin.{u})
  (H : (FunTensor p q : SSet.{u}).Subcomplex)
  (ev : (H : SSet.{u}) ⟶ (FunTensor (D.ι ≫ p) q : SSet.{u}))

/-- The functor `ev` *restricts to* `D` the symmetric monoidal functors that belong to `H`: it is
precomposition with the inclusion of `D`. -/
def IsRestrictionTo : Prop :=
  ev ≫ Subcomplex.ι _ = H.ι ≫ Subcomplex.ι _ ≫ (MonoidalClosed.pre D.ι).app V

variable {D q H ev}

/-- When the inclusion of `D` is a symmetric monoidal functor, a functor that restricts to `D` the
members of `H` is itself the restriction to `H` of a functor that does so for all symmetric monoidal
functors. -/
theorem isRestrictionTo_iff_exists (hD : IsSymMonFunctor (D.ι ≫ p) p D.ι) :
    IsRestrictionTo D q H ev ↔
      ∃ res : (FunTensor p q : SSet.{u}) ⟶ (FunTensor (D.ι ≫ p) q : SSet.{u}),
        res ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (MonoidalClosed.pre D.ι).app V ∧
          ev = H.ι ≫ res := by
  constructor
  · intro h
    have hle := range_pre_le_funTensor hD q
    refine ⟨Subcomplex.lift _ hle, Subcomplex.lift_ι _ hle, ?_⟩
    rw [← cancel_mono (Subcomplex.ι _), h, Category.assoc, Subcomplex.lift_ι]
  · rintro ⟨res, hres, rfl⟩
    rw [IsRestrictionTo, Category.assoc, hres]

/-- A square of maps commutes exactly when its transport along isomorphisms commutes. -/
theorem inv_comp_comp_eq_iff {C : Type u} [Category.{v} C] {X X' Y Y' Z Z' S S' T T' : C}
    (H : X ≅ X') (A : Y ≅ Y') {ev : X ⟶ Y} {a : Y ⟶ S} {a' : Y' ⟶ S'} {b : X ⟶ Z} {b' : X' ⟶ Z'}
    {c : Z ⟶ T} {c' : Z' ⟶ T'} {r : T ⟶ S} {r' : T' ⟶ S'} (i : S ⟶ S') [Mono i] (j : T ⟶ T')
    (ha : A.hom ≫ a' = a ≫ i) (hb : H.hom ≫ b' ≫ c' = b ≫ c ≫ j) (hr : j ≫ r' = r ≫ i) :
    (H.inv ≫ ev ≫ A.hom) ≫ a' = b' ≫ c' ≫ r' ↔ ev ≫ a = b ≫ c ≫ r := by
  have h : H.hom ≫ b' ≫ c' ≫ r' = (b ≫ c ≫ r) ≫ i := by
    simpa only [Category.assoc, hr] using congrArg (· ≫ r') hb
  rw [Category.assoc, Iso.inv_comp_eq, Category.assoc, ha, h, ← Category.assoc, cancel_mono]

end General

/-- **The three notions of restriction to disks are one**: for the manifolds with a finite good
cover, for those glued from disks and for the conically smooth ones with a structure on their
basics, the functor restricts homology theories to disks. -/
theorem isRestrictionTo_disks_iff :
    (∀ {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]
        {ev : HomologyTheory n q ⟶ AlgDisk n q},
      IsRestrictionTo (DiskOp.{u} n) q _ ev.hom ↔ IsDiskRestriction n q ev) ∧
    (∀ {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]
        {ev : GluedHomologyTheory n q ⟶ GluedAlgDisk n q},
      IsRestrictionTo (GluedDiskOp.{u} n) q _ ev.hom ↔ IsGluedDiskRestriction n q ev) ∧
    (∀ {B : CategoryOfBasics} {V : SSet.{1}} {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q]
        {ev : BManifold.HomologyTheory B q ⊤ ⟶ BManifold.AlgDisk B q ⊤},
      IsRestrictionTo (BManifold.Disk B ⊤) q _ ev.hom ↔ BManifold.IsDiskRestriction q ev) := by
  refine ⟨Iff.rfl, fun {n} => isRestrictionTo_iff_exists
    (GluedHomology.isSymMonFunctor_diskOp_ι (gluedClass n)), fun {B} _ _ _ _ =>
      (isRestrictionTo_iff_exists (BManifold.isSymMonFunctor_diskι B ⊤)).trans ⟨?_, ?_⟩⟩
  · exact fun ⟨R, hR, h⟩ => ⟨ObjectProperty.homMk R, hR, h⟩
  · exact fun ⟨R, hR, h⟩ => ⟨R.hom, hR, h⟩

/-- In the dimensions zero and one restriction to disks for the manifolds glued from disks is that
for the manifolds with a finite good cover. -/
theorem isDiskRestriction_iff_isGluedDiskRestriction {n : ℕ} (hn : n ≤ 1) {V : SSet.{u + 1}}
    {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]
    {ev : GluedHomologyTheory n q ⟶ GluedAlgDisk n q} :
    IsDiskRestriction n q (ObjectProperty.homMk
        ((gluedHomologyTheoryIso q hn).inv ≫ ev.hom ≫ (gluedAlgDiskIso n q).hom)) ↔
      IsGluedDiskRestriction n q ev := by
  have hi : Mono ((MonoidalClosed.pre (gluedDiskIso.{u} n).hom).app V) := by
    refine SplitMono.mono ⟨(MonoidalClosed.pre (gluedDiskIso.{u} n).inv).app V, ?_⟩
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id, MonoidalClosed.pre_id]
    rfl
  refine Iff.trans ?_ isRestrictionTo_disks_iff.2.1
  refine inv_comp_comp_eq_iff (gluedHomologyTheoryIso q hn) (gluedAlgDiskIso n q)
    ((MonoidalClosed.pre (gluedDiskIso.{u} n).hom).app V)
    ((MonoidalClosed.pre (gluedMfldIso.{u} hn).hom).app V) rfl rfl ?_
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
    ← MonoidalClosed.pre_map, ι_comp_gluedMfldIso_hom]

end SharedLemmasB

end
