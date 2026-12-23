/-
Factorization homology of algebras over little cubes and of algebras over disks with a structure.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalTensor
import Canon.Lemmas.ChainFactorization.CubeHomology
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.StratifiedFactorization.DiskSymmetricMonoidal
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Restrictions
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Assembly.EmbeddingSpace
import Canon.Models.FurtherTheory.SetHomology.Existence

/-!
# Factorization homology over little cubes and over disks

As a functor of the algebra, factorization homology is a left adjoint of restriction to disks.  For
framed manifolds the disks are unions of little cubes, for manifolds with a structure on their
basics they are unions of basics.  A map from the framed manifolds to the manifolds with a structure
that takes cubes to disks, and along which algebras and functors correspond, takes the one notion to
the other.

## Main results

* `SharedLemmasB.CubesAndDisks.nonempty_adjunction_iff_of_square`: adjunctions that correspond under
  equivalences.
* `SharedLemmasB.CubesAndDisks.factorizationHomology_iff_isFactorizationHomology`: the two notions
  agree.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat FactorizationHomology
open ChainFactorization

noncomputable section

namespace SharedLemmasB.CubesAndDisks

section Square

attribute [local instance] TwoCells.homCategoryQCat

/-- A square of functors with equivalences in one direction gives the square with their
inverses. -/
theorem areNaturallyEquivalent_inverse_square {X Y X' Y' : SSet.{u}} [Quasicategory Y]
    [Quasicategory Y'] {F : X ⟶ Y} {F' : X' ⟶ Y'} {Φ : X ⟶ X'} {Ψ : X' ⟶ X} {Φ' : Y ⟶ Y'}
    {Ψ' : Y' ⟶ Y} [Quasicategory X'] (h : AreNaturallyEquivalent (Ψ ≫ Φ) (𝟙 X'))
    (h' : AreNaturallyEquivalent (𝟙 Y) (Φ' ≫ Ψ'))
    (e : AreNaturallyEquivalent (F ≫ Φ') (Φ ≫ F')) :
    AreNaturallyEquivalent (F' ≫ Ψ') (Ψ ≫ F) := by
  have h₁ := h.symm.comp_right (F' ≫ Ψ')
  have h₂ := (e.symm.comp_right Ψ').comp_left Ψ
  have h₃ := h'.symm.comp_left (Ψ ≫ F)
  simp only [Category.assoc, Category.id_comp, Category.comp_id] at h₁ h₂ h₃
  exact (h₁.trans h₂).trans h₃

variable {C D C' D' : SSet.QCat.{u}} {F : C ⟶ D} {L : D ⟶ C} {F' : C' ⟶ D'} {L' : D' ⟶ C'}
  {Φ : C ⟶ C'} {Φ' : D ⟶ D'}

/-- A functor that corresponds under equivalences to a left adjoint is a left adjoint of the
functor that corresponds to the right adjoint. -/
theorem nonempty_adjunction_of_square (hΦ : IsEquivalence Φ.hom) (hΦ' : IsEquivalence Φ'.hom)
    (e : AreNaturallyEquivalent (F.hom ≫ Φ'.hom) (Φ.hom ≫ F'.hom))
    (e' : AreNaturallyEquivalent (L.hom ≫ Φ.hom) (Φ'.hom ≫ L'.hom))
    (adj : InfinityCat.Adjunction L' F') : Nonempty (InfinityCat.Adjunction L F) := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory C'.obj := C'.property
  obtain ⟨L₁, ⟨adj₁⟩, e₁⟩ := exists_leftAdjoint_square F adj hΦ hΦ' e
  obtain ⟨-, -, Ψ, h, -⟩ := hΦ
  have e₂ : AreNaturallyEquivalent L₁.hom L.hom := by
    have h₁ := h.comp_left L₁.hom
    have h₂ := (e₁.trans e'.symm).comp_right Ψ
    have h₃ := h.symm.comp_left L.hom
    simp only [Category.assoc, Category.comp_id] at h₁ h₂ h₃
    exact (h₁.trans h₂).trans h₃
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent e₂
  obtain ⟨a⟩ := (Adjunction.nonempty_iff_bicategory L₁ F).1 ⟨adj₁⟩
  exact (Adjunction.nonempty_iff_bicategory L F).2 (a.nonempty_of_isoLeft i)

/-- **Adjunctions that correspond under equivalences**: of two pairs of functors that correspond
under equivalences one is an adjunction when the other is. -/
theorem nonempty_adjunction_iff_of_square (hΦ : IsEquivalence Φ.hom) (hΦ' : IsEquivalence Φ'.hom)
    (e : AreNaturallyEquivalent (F.hom ≫ Φ'.hom) (Φ.hom ≫ F'.hom))
    (e' : AreNaturallyEquivalent (L.hom ≫ Φ.hom) (Φ'.hom ≫ L'.hom)) :
    Nonempty (InfinityCat.Adjunction L F) ↔ Nonempty (InfinityCat.Adjunction L' F') := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory C'.obj := C'.property
  have : Quasicategory D.obj := D.property
  have : Quasicategory D'.obj := D'.property
  refine ⟨fun ⟨adj⟩ => ?_, fun ⟨adj⟩ => nonempty_adjunction_of_square hΦ hΦ' e e' adj⟩
  obtain ⟨h₁, h₂, Ψ, h, k⟩ := hΦ
  obtain ⟨h₁', h₂', Ψ', h', k'⟩ := hΦ'
  exact nonempty_adjunction_of_square (Φ := ObjectProperty.homMk Ψ) (Φ' := ObjectProperty.homMk Ψ')
    ⟨h₂, h₁, _, k.symm, h.symm⟩ ⟨h₂', h₁', _, k'.symm, h'.symm⟩
    (areNaturallyEquivalent_inverse_square k h' e)
    (areNaturallyEquivalent_inverse_square k' h e') adj

end Square

variable {V : SSet.{1}} {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q] {n : ℕ} {B : CategoryOfBasics}

/-- **Factorization homology over little cubes and over disks agree**: let `w` be a map from the
framed manifolds to the manifolds with a structure that restricts to a map `u` from unions of cubes
to disks.  If restriction along both is an equivalence, a functor is factorization homology for the
disks exactly when the corresponding one is factorization homology for the cubes. -/
theorem factorizationHomology_iff_isFactorizationHomology
    {u : (cubeFamilies.{1} n : SSet.{1}) ⟶ (BManifold.Disk B ⊤ : SSet.{1})}
    {w : FrOp.{1} n ⟶ BManifold.mfldTensor B ⊤}
    (h : u ≫ (BManifold.Disk B ⊤).ι = (cubeFamilies.{1} n).ι ≫ w)
    {U : (FunTensor (BManifold.Disk.proj B ⊤) q : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1})}
    {W : (FunTensor (BManifold.mfldTensor.proj B ⊤) q : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} n) q : SSet.{1})}
    (hU : IsRestrictionAlong _ _ q u U) (hW : IsRestrictionAlong _ _ q w W)
    (eU : IsEquivalence U) (eW : IsEquivalence W)
    {G : (⟨(FunTensor (BManifold.Disk.proj B ⊤) q : SSet.{1}), inferInstance⟩ : SSet.QCat.{1}) ⟶
      (⟨(FunTensor (BManifold.mfldTensor.proj B ⊤) q : SSet.{1}), inferInstance⟩ : SSet.QCat.{1})}
    {G' : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} n) q : SSet.{1})}
    (e : AreNaturallyEquivalent (G.hom ≫ W) (U ≫ G')) :
    BManifold.factorizationHomology B q G ↔ IsFactorizationHomology q G' := by
  let aB : SSet.QCat.{1} := ⟨(FunTensor (BManifold.Disk.proj B ⊤) q : SSet.{1}), eU.1⟩
  let tB : SSet.QCat.{1} := ⟨(FunTensor (BManifold.mfldTensor.proj B ⊤) q : SSet.{1}), eW.1⟩
  let aC : SSet.QCat.{1} := ⟨(FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}), eU.2.1⟩
  let tC : SSet.QCat.{1} := ⟨(FunTensor (FrOp.proj.{1} n) q : SSet.{1}), eW.2.1⟩
  have key (R : tB ⟶ aB) (R' : tC ⟶ aC)
      (hR : IsRestrictionAlong _ _ q (BManifold.Disk B ⊤).ι R.hom)
      (hR' : IsRestrictionAlong _ _ q (cubeFamilies.{1} n).ι R'.hom) :
      Nonempty (InfinityCat.Adjunction (C := aB) (D := tB) G R) ↔
        Nonempty (InfinityCat.Adjunction (C := aC) (D := tC) (ObjectProperty.homMk G') R') := by
    have hRU : R.hom ≫ U = W ≫ R'.hom := by
      rw [← cancel_mono (FunTensor (cubeFamilies.proj.{1} n) q).ι]
      rw [IsRestrictionAlong] at hR hR' hU hW
      simp only [Category.assoc, hR', hU, reassoc_of% hR, reassoc_of% hW]
      simp only [← NatTrans.comp_app, ← MonoidalClosed.pre_map, h]
    refine nonempty_adjunction_iff_of_square (Φ := (ObjectProperty.homMk W : tB ⟶ tC))
      (Φ' := (ObjectProperty.homMk U : aB ⟶ aC)) eW eU ?_ e
    exact hRU ▸ areNaturallyEquivalent_refl _
  obtain ⟨R, hR⟩ := FieldTheoryResults.DefectTriple.exists_isRestrictionAlong
    (BManifold.isSymMonFunctor_diskι B ⊤) q
  obtain ⟨R', hR'⟩ := FieldTheoryResults.DefectTriple.exists_isRestrictionAlong
    (FurtherTheory.SetHomology.isSymMonFunctor_ι (n := n)) q
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  rw [RefinedNotions.isFactorizationHomology_iff]
  constructor
  · rintro ⟨R, hR, adj⟩
    exact ⟨R', eU.2.1, eW.2.1, hR', (key R (ObjectProperty.homMk R') hR hR').1 adj⟩
  · rintro ⟨R', hC, hD, hR', adj⟩
    exact ⟨ObjectProperty.homMk R, hR, (key _ (ObjectProperty.homMk R') hR hR').2 adj⟩

end SharedLemmasB.CubesAndDisks
