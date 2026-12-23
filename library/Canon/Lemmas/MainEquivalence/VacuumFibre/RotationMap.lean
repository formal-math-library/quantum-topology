import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunInducedBase
import Canon.Lemmas.LanglandsStatement.Whittaker.RootLine
import Canon.Lemmas.MainEquivalence.Centre.CentralScalars
import Canon.MainEquivalence.RotatedBundle

/-!
# Rotations on lines that come from torus bundles

A morphism from a bundle with a fixed torus bundle to its rotation by a constant point of the torus
is an automorphism of the bundle that induces the translation by this point on the torus bundle. So
it acts on a line that comes from torus bundles as the translation does.

## Main results

* `SatakeTheory.MainEquivalence.map_group_eq_smul`: the action of a rotation on such a line.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus
  LanglandsStatement Opposite
open scoped MonObj

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))}
  {D : StackModule (Bun.toBase (C := X) (G := P.ambientGroup))}
  {R : StackModule (Bun.toBase (C := X) (G := P.torusGroup))}

/-- Maps of modules on bundles with their induced torsors are natural on sections. -/
theorem HopfAlgebra.BorelTorus.BunInduced.naturality_overTorus
    (i : D.pullback (toBunGroupOverTorus : BunInduced P X ⥤ _) ⟶ R.pullback toBunTorus)
    {A B : BunInduced P X} (ψ : A ⟶ B) (x : Γ(D.obj B.groupBundle, ⊤)) :
    (R.map ψ.torus).app ⊤ (Scheme.Modules.pullbackSec (Bun.toBase.map ψ.torus).left
      (R.obj B.torusBundle) ⊤ ((i.app B).app ⊤ x)) = (i.app A).app ⊤ ((D.map ψ.group).app ⊤
        (Scheme.Modules.pullbackSec (Bun.toBase.map ψ.group).left (D.obj B.groupBundle) ⊤ x)) := by
  refine (StackModule.naturality_pullbackSec i ψ (U := ⊤) x).trans ?_
  have e : toBunGroupOverTorus.map ψ = ψ.group := Bun.Hom.withBase_eq (toBunGroup.map ψ)
    ψ.torus.base (ψ.torus_base.trans ψ.group_base.symm)
  exact congrArg (fun φ : A.groupBundle ⟶ B.groupBundle => (i.app A).app ⊤ ((D.map φ).app ⊤
    (Scheme.Modules.pullbackSec (Bun.toBase.map φ).left (D.obj B.groupBundle) ⊤ x))) e

namespace SatakeTheory.MainEquivalence

/-- All points of a torus are central. -/
theorem isCentralPoint_torus : IsCentralPoint (𝟙 P.torusGroup) :=
  fun _ t g => mul_comm (G := _ ⟶ P.torusGroup) (t ≫ 𝟙 _) g

/-- A map of a torsor for the Borel subgroup that multiplies the map to a torus torsor by a point of
the torus is, on the inverse image of the torus torsor, the translation by this point. -/
theorem comp_torusPullbackLift {Y Y' : Over (Spec (CommRingCat.of k))} {q : Y' ⟶ Y}
    {E : SchemeTorsor P.borelGroup Y'} {T : SchemeTorsor P.torusGroup Y} {v : E.tot ⟶ T.tot}
    (hv : InducesTorusTorsor q E T v) {m : E.tot ⟶ E.tot} (hm : m ≫ E.proj = E.proj)
    {z : Y' ⟶ P.torusGroup} (hz : IsCentralPoint z) (h : m ≫ v = lift v (E.proj ≫ z) ≫ T.act) :
    m ≫ torusPullbackLift hv = torusPullbackLift hv ≫ ((T.pullback q).translateBy hz).hom := by
  have h₁ := torusPullbackLift_fst hv
  have h₂ := torusPullbackLift_proj hv
  refine (T.isPullback_pullbackFst q).hom_ext ?_ ?_
  · rw [Category.assoc, h₁, h]
    simp only [translateBy, Category.assoc, SchemeTorsor.act_pullbackFst, comp_lift_assoc,
      lift_fst_assoc, lift_snd, Category.id_comp, h₁, reassoc_of% h₂]
  · rw [Category.assoc, Category.assoc, Hom.hom_proj, h₂, hm]

variable {F : SchemeTorsor P.torusGroup X}

variable (F) in
/-- The inverse image of a torus torsor as a bundle over an algebra. -/
abbrev constantBundle (A : CommAlgCat.{u} k) : BunPoint X P.torusGroup :=
  ⟨A, F.pullback (fst X _)⟩

variable {a : BunUnipotentPoint P X F} {t : Multiplicative Λ →* a.borel.algebra}
  (u : a ⟶ a.rotate t) (hu : u.borel.map = 𝟙 a.borel.algebra)
  {z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ P.torusGroup}
  (hz : toUnit _ ≫ z = BunUnipotent.charPoint t)

/-- A morphism to a rotation by a constant point of the torus as an automorphism of a bundle with
its induced torsors. -/
def rotationMap : a.fibreObj.fst ⟶ a.fibreObj.fst where
  bundle := BunUnipotentPoint.borelFamilyMap (A' := a.rotate t) u
  torus := bunFamilyMap (centralHom isCentralPoint_torus z (constantBundle F a.borel.algebra))
  group := bunFamilyMap u.group
  torus_base := congrArg (fun f : a.borel.algebra ⟶ a.borel.algebra =>
    (algSpec (CommRingCat.of k)).map f.op) hu.symm
  group_base := BunUnipotentPoint.algSpec_map_group u
  hom_toTorus := comp_torusPullbackLift a.fixed (m := u.borel.torsor.hom)
    (u.borel.torsor.isPullback.w.trans ((congrArg (fun f : a.borel.algebra ⟶ a.borel.algebra =>
      a.borel.torsor.proj ≫ X ◁ (algSpec (CommRingCat.of k)).map f.op) hu).trans (by simp)))
    (isCentralPoint_torus.comp (toUnit _ ≫ z)) (u.hom_toFixed.trans (by
      simp only [BunUnipotentPoint.rotate, ← hz]; simp))
  hom_toGroup := u.hom_toGroup

include hu hz in
/-- **A rotation on a line that comes from torus bundles** acts as the point of the torus does. -/
theorem map_group_eq_smul (lD : D.IsLineBundle) (lR : R.IsLineBundle)
    (i : D.pullback (BunInduced.toBunGroupOverTorus : BunInduced P X ⥤ _) ≅
      R.pullback BunInduced.toBunTorus) {c : k}
    (hc : ActsBy (H := AddMonoidAlgebra k Λ) (isCentralPoint_torus (P := P)) lR z
      (constantBundle F a.borel.algebra) c)
    (x : (sectionsLine lD).module a.groupPoint) : (sectionsLine lD).map u.group x =
      algebraMap k ((bunStack X P.ambientGroup).p.obj a.groupPoint) c • x := by
  let A := a.fibreObj.fst
  let f : Γ(D.obj (bunFamily a.groupPoint), ⊤) →+
      Γ(R.obj (bunFamily (constantBundle F a.borel.algebra)), ⊤) := ((i.hom.app A).app ⊤).hom
  have h₂ : f ((sectionsLine lD).map u.group x) =
      f (algebraMap k ((bunStack X P.ambientGroup).p.obj a.groupPoint) c • x) :=
    ((hc (f x)).symm.trans (BunInduced.naturality_overTorus i.hom
      (rotationMap u hu hz) x)).symm.trans (Scheme.Modules.Hom.app_smul (U := ⊤) (i.hom.app A)
        (pointFunctions a.groupPoint (algebraMap k a.borel.algebra c)) x).symm
  have h₃ : Function.LeftInverse ((i.inv.app A).app ⊤).hom f := fun y =>
    congr(($(congrArg (fun φ => StackModule.Hom.app φ A) i.hom_inv_id)).app ⊤ y)
  exact h₃.injective h₂

end SatakeTheory.MainEquivalence

end
