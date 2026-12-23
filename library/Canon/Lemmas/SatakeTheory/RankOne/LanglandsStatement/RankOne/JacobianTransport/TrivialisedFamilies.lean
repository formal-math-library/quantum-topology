import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.Multiplication
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteSections.UniversalPushedFamily

/-!
# Families of trivialised torsors

A diagram of trivialised torsors is one of points of the classifying prestack. So if two diagrams
are trivialised and a third has trivialisations that multiply, then on the classifying stack the
third is the product of the first two.

## Main definitions

* `DerivedGeometry.trivialisedPoints`: the points of a trivialised diagram.

## Main results

* `DerivedGeometry.areNaturallyEquivalentOver_of_trivialised`: the product.
* `DerivedGeometry.exists_trivialisation_of_hom`: trivialisations move along comparisons.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite HopfAlgebra SatakeTheory.RankOne.HopfAlgebra
open HopfAlgebra.AffineTorsor SatakeTheory.RankOne.HopfAlgebra.AffineTorsor InfinityCat
  SatakeTheory.RankOne.InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The trivialisations of a torsor over some algebra. -/
abbrev LocallyTrivialTorsor.Trivialisations (a : LocallyTrivialTorsor k H) :=
  AffineTorsor.Hom (Algebra.ofId k a.base) (unit k H) a.torsor

/-- A morphism to a trivialisable torsor makes every other target over the same map trivialisable.
-/
theorem exists_trivialisation_of_hom {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B']
    [Algebra k B'] {f : B →ₐ[k] B'} {U : AffineTorsor k H B} {V W : AffineTorsor k H B'}
    (u : AffineTorsor.Hom f U V) (w : AffineTorsor.Hom f U W)
    (φ : AffineTorsor.Hom (Algebra.ofId k B') (unit k H) V) :
    Nonempty (AffineTorsor.Hom (Algebra.ofId k B') (unit k H) W) := by
  obtain ⟨e, -⟩ := (u.existsUnique_extend (χ := AlgHom.id k B') (χ' := f) (fun _ => rfl) w).exists
  exact ⟨e.mapTrivialisation φ⟩

variable {C : Type (u + 1)} [Category.{u} C] (P : C ⥤ LocallyTrivialTorsor k H)
  (φ : ∀ c, (P.obj c).Trivialisations)

/-- The element between a moved trivialisation and the chosen one. -/
def trivialisedElem {c c' : C} (e : c ⟶ c') : Points k H (P.obj c').base :=
  ((existsUnique_translateLeft_eq (φ c') ((P.map e).map.mapTrivialisation (φ c))).exists.choose)⁻¹

/-- It moves the chosen trivialisation to the moved one. -/
theorem translateLeft_trivialisedElem {c c' : C} (e : c ⟶ c') :
    translateLeft (trivialisedElem P φ e)⁻¹ (φ c') =
      (P.map e).map.mapTrivialisation (φ c) :=
  (congrArg (fun g => translateLeft g (φ c')) (inv_inv _)).trans
    (existsUnique_translateLeft_eq (φ c')
      ((P.map e).map.mapTrivialisation (φ c))).exists.choose_spec

/-- It is the only one. -/
theorem eq_trivialisedElem {c c' : C} {e : c ⟶ c'} {g : Points k H (P.obj c').base}
    (h : translateLeft g⁻¹ (φ c') = (P.map e).map.mapTrivialisation (φ c)) :
    g = trivialisedElem P φ e := by
  refine inv_injective ?_
  exact (existsUnique_translateLeft_eq (φ c') _).unique h (translateLeft_trivialisedElem P φ e)

/-- The points of a trivialised diagram. -/
def trivialisedPoints : C ⥤ ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H))
    where
  obj c := ⟨(P.obj c).base, PUnit.unit⟩
  map e := ⟨(P.map e).base, trivialisedElem P φ e, rfl⟩
  map_id c := by
    refine ActedFunctor.QuotientPoint.Hom.ext (congrArg LocallyTrivialTorsor.Hom.base (P.map_id c))
      (eq_trivialisedElem P φ (g := 1) ?_).symm
    refine (congrArg (fun g => translateLeft g (φ c)) inv_one).trans
      ((translateLeft_one _).trans ?_)
    refine AffineTorsor.Hom.ext ?_
    change (φ c).toAlgHom = (P.map (𝟙 c)).map.toAlgHom.comp (φ c).toAlgHom
    rw [P.map_id]
    exact (AlgHom.id_comp _).symm
  map_comp {a b c} e e' := by
    refine ActedFunctor.QuotientPoint.Hom.ext
      (congrArg LocallyTrivialTorsor.Hom.base (P.map_comp e e')) (eq_trivialisedElem P φ ?_).symm
    refine Eq.trans ?_ (Hom.ext (by rw [P.map_comp]; exact AlgHom.ext fun _ => rfl) :
      (P.map e').map.mapTrivialisation ((P.map e).map.mapTrivialisation (φ a)) =
        (P.map (e ≫ e')).map.mapTrivialisation (φ a))
    rw [← translateLeft_trivialisedElem P φ e, Hom.mapTrivialisation_translateLeft,
      ← translateLeft_trivialisedElem P φ e', translateLeft_translateLeft]
    refine congrArg (fun g => translateLeft g (φ c)) ?_
    exact (mul_inv_rev _ _).trans (congrArg (· * (trivialisedElem P φ e')⁻¹)
      (map_inv (HopfAlgebra.pointsMap k H (P.map e').base.hom) (trivialisedElem P φ e)).symm)

/-- **A trivialised diagram is that of its trivial torsors.** -/
theorem exists_iso_trivialisedPoints :
    ∃ α : trivialisedPoints P φ ⋙ torsorClassifyingFunctor k H ⟶ P,
      ∀ c, (α.app c).base = 𝟙 (P.obj c).base := by
  choose a ha using fun c => exists_hom_trivial (AlgHom.id k (P.obj c).base) (φ c)
  refine ⟨{
    app := fun c => ⟨𝟙 _, a c⟩
    naturality := fun c c' e => ?_ }, fun c => rfl⟩
  have h₁ : (a c').mapTrivialisation ((classifyingTrivialMap k H
        ((trivialisedPoints P φ).map e)).mapTrivialisation
          (trivialisation k H (P.obj c).base)) =
      (P.map e).map.mapTrivialisation (φ c) := by
    refine (congrArg (a c').mapTrivialisation
      (classifyingTrivialMap_spec k H ((trivialisedPoints P φ).map e))).trans ?_
    refine (Hom.mapTrivialisation_translateLeft (a c') _ _).trans ?_
    exact (congrArg (translateLeft _) (ha c')).trans (translateLeft_trivialisedElem P φ e)
  let L : AffineTorsor.Hom (P.map e).base.hom (AffineTorsor.trivial k H (P.obj c).base)
    (P.obj c').torsor :=
    (a c').comp (classifyingTrivialMap k H ((trivialisedPoints P φ).map e)) fun _ => rfl
  let R : AffineTorsor.Hom (P.map e).base.hom (AffineTorsor.trivial k H (P.obj c).base)
    (P.obj c').torsor :=
    (P.map e).map.comp (a c) fun _ => rfl
  have h₂ : L = R := hom_trivial_ext (by
    refine (Hom.ext rfl).trans (h₁.trans ?_)
    rw [← ha c]
    exact Hom.ext rfl)
  exact LocallyTrivialTorsor.Hom.ext
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (congrArg AffineTorsor.Hom.toAlgHom h₂)

section Product

variable (Q W : C ⥤ LocallyTrivialTorsor k H) 
  {Z : Over (animatedAlgebras k : SSet.{u + 1})} {η : classifyingPoints k H ⟶ Z}
  (hG : ∀ (R) (g h : (affineGroupFunctor k H).obj R), g * h = h * g)
  (m : Over.mk (pullback.snd Z.hom Z.hom ≫ Z.hom) ⟶ Z)

/-- The nerve of a diagram of torsors over its algebras. -/
def familyMap (d : C ⥤ CommAlgCat.{u} k) (hP : P ⋙ LocallyTrivialTorsor.forget k H = d) :
    Over.mk (nerveMap d ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (ClassicalPrestack.torsors k H).animatedPoints :=
  Over.homMk (nerveMap P) (by
    subst hP
    exact (Category.assoc _ _ _).symm.trans rfl)

variable {P Q W} {d : C ⥤ CommAlgCat.{u} k}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Z}

/-- A trivialised diagram goes where its points go. -/
theorem areNaturallyEquivalentOver_trivialised (hZ : SSet.leftFibrations Z.hom)
    (hψ : AreNaturallyEquivalentOver Z.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (T : C ⥤ ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)))
    (α : T ⋙ torsorClassifyingFunctor k H ⟶ P)
    (hT : T ⋙ ActedFunctor.QuotientPoint.forget _ = d)
    (hP : P ⋙ LocallyTrivialTorsor.forget k H = d)
    (hα : Functor.whiskerRight α (LocallyTrivialTorsor.forget k H) = eqToHom (hT.trans hP.symm)) :
    AreNaturallyEquivalentOver Z.hom (nerveMap P ≫ ψ.left) (nerveMap T ≫ η.left) := by
  have := animatedAlgebras.quasicategory k
  have := hZ.innerFibration
  have h₁ := LanglandsStatement.ProjectiveLine.areNaturallyEquivalentOver_of_natTrans
    (LocallyTrivialTorsor.forget k H) hZ ψ α (d := d) hT hP hα
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap T) hψ
  refine CatTransfer.areNaturallyEquivalentOver_trans hZ.isCoCartesianFibration
    (CatTransfer.areNaturallyEquivalentOver_symm hZ.isCoCartesianFibration h₁) ?_
  exact (Category.assoc (nerveMap T) (nerveMap (torsorClassifyingFunctor k H)) ψ.left) ▸ h₂

/-- **If two diagrams are trivialised and a third multiplies the points, the third is their
product on the classifying stack.** -/
theorem areNaturallyEquivalentOver_of_trivialised (hZ : SSet.leftFibrations Z.hom)
    (hψ : AreNaturallyEquivalentOver Z.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (hm : AreNaturallyEquivalentOver Z.hom ((ClassicalPrestack.pairsToSquare η).left ≫ m.left)
      ((ClassicalPrestack.animatedPointsMap
        (ClassicalPrestack.classifyingHom (ClassicalPrestack.groupMul _ hG))).left ≫ η.left))
    (T : C ⥤ (ClassicalPrestack.classifying
      (ClassicalPrestack.groupSquare (affineGroupFunctor k H))).obj)
    (α₁ : (T ⋙ (ClassicalPrestack.classifyingHom (ClassicalPrestack.groupFst _)).toFunctor) ⋙
      torsorClassifyingFunctor k H ⟶ P)
    (α₂ : (T ⋙ (ClassicalPrestack.classifyingHom (ClassicalPrestack.groupSnd _)).toFunctor) ⋙
      torsorClassifyingFunctor k H ⟶ Q)
    (α : (T ⋙ (ClassicalPrestack.classifyingHom (ClassicalPrestack.groupMul _ hG)).toFunctor) ⋙
      torsorClassifyingFunctor k H ⟶ W)
    (hT : T ⋙ ActedFunctor.QuotientPoint.forget _ = d)
    (hP : P ⋙ LocallyTrivialTorsor.forget k H = d) (hQ : Q ⋙ LocallyTrivialTorsor.forget k H = d)
    (hW : W ⋙ LocallyTrivialTorsor.forget k H = d)
    (h₁ : Functor.whiskerRight α₁ (LocallyTrivialTorsor.forget k H) = eqToHom (hT.trans hP.symm))
    (h₂ : Functor.whiskerRight α₂ (LocallyTrivialTorsor.forget k H) = eqToHom (hT.trans hQ.symm))
    (h : Functor.whiskerRight α (LocallyTrivialTorsor.forget k H) = eqToHom (hT.trans hW.symm)) :
    AreNaturallyEquivalentOver Z.hom (nerveMap W ≫ ψ.left)
      (pullback.lift ((familyMap P d hP ≫ ψ).left) ((familyMap Q d hQ ≫ ψ).left)
        ((Over.w _).trans (Over.w _).symm) ≫ m.left) := by
  have := animatedAlgebras.quasicategory k
  have := hZ.innerFibration
  have hq := hZ.isCoCartesianFibration
  have e₁ := areNaturallyEquivalentOver_trivialised hZ hψ _ α₁ hT hP h₁
  have e₂ := areNaturallyEquivalentOver_trivialised hZ hψ _ α₂ hT hQ h₂
  have e := areNaturallyEquivalentOver_trivialised hZ hψ _ α hT hW h
  refine CatTransfer.areNaturallyEquivalentOver_trans hq e
    (CatTransfer.areNaturallyEquivalentOver_trans hq ?_
      (CatTransfer.areNaturallyEquivalentOver_comp_right (r := Z.hom) m.left (Over.w m)
        (CatTransfer.areNaturallyEquivalentOver_symm
          (ClassicalPrestack.leftFibrations_square hZ).isCoCartesianFibration
          (areNaturallyEquivalentOver_pairs hZ hZ
            (F := pullback.lift ((familyMap P d hP ≫ ψ).left) ((familyMap Q d hQ ≫ ψ).left)
              ((Over.w _).trans (Over.w _).symm))
            (G := nerveMap T ≫ (ClassicalPrestack.pairsToSquare η).left) ?_ ?_))))
  · have h₀ := CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap T)
      (CatTransfer.areNaturallyEquivalentOver_symm hq hm)
    exact (Category.assoc (nerveMap T) _ _).symm ▸ h₀
  · refine (congrArg₂ (AreNaturallyEquivalentOver Z.hom) (pullback.lift_fst _ _ _) ?_).mpr e₁
    exact (Category.assoc _ _ _).trans ((congrArg (nerveMap T ≫ ·)
      (ClassicalPrestack.pairsToSquare_fst η)).trans (Category.assoc _ _ _).symm)
  · refine (congrArg₂ (AreNaturallyEquivalentOver Z.hom) (pullback.lift_snd _ _ _) ?_).mpr e₂
    exact (Category.assoc _ _ _).trans ((congrArg (nerveMap T ≫ ·)
      (ClassicalPrestack.pairsToSquare_snd η)).trans (Category.assoc _ _ _).symm)

end Product

end SatakeTheory.RankOne.DerivedGeometry

end
