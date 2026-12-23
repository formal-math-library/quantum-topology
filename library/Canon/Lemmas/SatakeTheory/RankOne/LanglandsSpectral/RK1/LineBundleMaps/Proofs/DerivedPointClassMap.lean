import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.LineBundleMaps.Proofs.ClassMap
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.DerivedPointGenerator

/-!
# The map of a class on the derived point

A left fibration corepresented over `k ⊕ k[1]` has one component over `k`.  Hence the map of a
class on the self-intersection of a point of the affine line times `X_dR`, trivial at one point, is
the constant family over `k`.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.subsingleton_π₀_algebraFibre_ofAlgebra_ground`
* `LanglandsSpectral.LineBundleMaps.exists_classMap_pointSelfIntersection`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry
open DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack CommDGAlgCat
  LanglandsStatement InfinityCat.mappingFibration SatakeTheory.RankOne.InfinityCat.mappingFibration

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- **A derived point has one component over the ground field.** -/
theorem subsingleton_π₀_algebraFibre_ofAlgebra_ground
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : leftFibrations W.hom)
    {c : (algebraFibre W (squareZeroShift k k k 1)) _⦋0⦌}
    (hc : IsStronglyInitial ((pullback.fst _ _ : _ ⟶ W.left).app _ c)) :
    Subsingleton (SSet.π₀ (algebraFibre W (CommDGAlgCat.ofAlgebra k k))) := by
  have := animatedAlgebras.quasicategory k
  have hsub : ∀ g g' : squareZeroShift k k k 1 ⟶ CommDGAlgCat.ofAlgebra k k, g = g' := by
    intro g g'
    refine hom_ext_apply fun (y : TrivSqZeroExt k k) => ?_
    have hz : ∀ f : squareZeroShift k k k 1 ⟶ CommDGAlgCat.ofAlgebra k k,
        f.hom.toAlgHom (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k) = 0 := fun f =>
      CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg one_ne_zero
        (f.hom.map_mem (n := 1) (x := (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k))
          ⟨fun _ => rfl, fun h => absurd rfl h⟩)
    have hy : y = algebraMap k _ y.fst + y.snd • (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k) :=
      TrivSqZeroExt.ext (by simp [TrivSqZeroExt.algebraMap_eq_inl])
        (by simp [TrivSqZeroExt.algebraMap_eq_inl])
    have hf : ∀ f : squareZeroShift k k k 1 ⟶ CommDGAlgCat.ofAlgebra k k,
        f.hom.toAlgHom y = algebraMap k k y.fst := fun f =>
      ((congrArg f.hom.toAlgHom hy).trans ((map_add _ _ _).trans (congrArg₂ (· + ·)
        (f.hom.toAlgHom.commutes _) ((map_smul _ _ _).trans (by rw [hz, smul_zero]))))).trans
          (add_zero _)
    exact (hf g).trans (hf g').symm
  have hB : ∀ i < 0, (CommDGAlgCat.ofAlgebra k k).obj.deg i = ⊥ := fun i hi =>
    (Submodule.eq_bot_iff _).2 fun _ hy => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hi.ne hy
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
  obtain ⟨a, ha⟩ := exists_transports_of_isStronglyInitial hc x
  obtain ⟨a', ha'⟩ := exists_transports_of_isStronglyInitial hc y
  obtain ⟨g, rfl⟩ := exists_resolvedClass_eq (isEquivalence_toAnimated k)
    (isSemifree_squareZeroShift_one k) hB a
  obtain ⟨g', rfl⟩ := exists_resolvedClass_eq (isEquivalence_toAnimated k)
    (isSemifree_squareZeroShift_one k) hB a'
  rw [hsub g g'] at ha
  exact ha.π₀_mk_eq hW ha'

namespace LineBundleMaps

variable {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} {Z : Prestack k}
  (p : Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))) ⟶ X)
  (e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj)
  {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}

/-- **The map of a class on the derived point is the constant family over the ground field.** -/
theorem exists_classMap_pointSelfIntersection
    (hv : e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k k))) =
        η.left.app (op ⦋0⦌) (trivialTorsor k (AddMonoidAlgebra k ℤ)))
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    {V : Over (animatedAlgebras k : SSet.{u + 1})} (hV : leftFibrations V.hom)
    {x : V.left _⦋0⦌} (hx : IsStronglyInitial x)
    (hxB : V.hom.app _ x = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k (Polynomial k))))
    (o : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ V)
    (c : SheafClasses (Prestack.prod (pointSelfIntersection hV o)
      (LanglandsStatement.schemeDeRham X)))
    (hc : ∀ (A : (animatedAlgebras k) _⦋0⦌)
      (f : Prestack.Spec A ⟶ Prestack.prod (pointSelfIntersection hV o)
        (LanglandsStatement.schemeDeRham X)),
      pullbackClass f c = 1)
    (hp : pullbackClass (Prestack.prod.lift (𝟙 (pointSelfIntersection hV o))
      (toPoint (pointSelfIntersection hV o) ≫
        (ObjectProperty.homMk (LanglandsStatement.pointSection p) : Prestack.point k ⟶
          LanglandsStatement.schemeDeRham X))) c = 1)
    (hz : ∃ z : Prestack.point k ⟶ pointSelfIntersection hV o,
      pullbackClass (Prestack.prod.map z (𝟙 (LanglandsStatement.schemeDeRham X))) c = 1) :
    ∃ b : (pointSelfIntersection hV o).obj ⟶
        pathFibreProduct (evalSection (LanglandsStatement.pointSection p) Z.obj) e,
      (∀ s, SSet.mapπ₀ (overFibreMap b (resolvedPoint (CommDGAlgCat.ofAlgebra k k))) s =
        SSet.π₀.mk (LanglandsSpectral.sectionValue (rigidifiedUnit p e) _)) ∧
      ∀ L : (QCoh Z : SSet.{u + 1}) _⦋0⦌, IsGeneratingLineBundle Z L →
        pullbackClass (Prestack.prod.map (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) :
            pointSelfIntersection hV o ⟶ LanglandsStatement.localSystems X Z)
              (𝟙 (LanglandsStatement.schemeDeRham X)))
          (sheafClass (universalBundle L)) = c ∨
        pullbackClass (Prestack.prod.map (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) :
            pointSelfIntersection hV o ⟶ LanglandsStatement.localSystems X Z)
              (𝟙 (LanglandsStatement.schemeDeRham X)))
          (sheafClass (universalBundle L)) * c = 1 := by
  obtain ⟨b, hL, hb⟩ := exists_classMap p e hv hη c hc hp
  obtain ⟨z, hz⟩ := hz
  obtain ⟨q, hq⟩ := exists_generator_pointSelfIntersection hV hx hxB o
  have : Subsingleton (SSet.π₀ (Limits.pullback (pointSelfIntersection hV o).obj.hom
      (SSet.const (X := Δ[0]) (resolvedPoint (CommDGAlgCat.ofAlgebra k k))))) :=
    subsingleton_π₀_algebraFibre_ofAlgebra_ground (pointSelfIntersection hV o).2 hq
  exact ⟨b, mapπ₀_eq_rigidifiedUnit_of_point p e b z (hb z hz _), hL⟩

end LineBundleMaps

end SatakeTheory.RankOne.LanglandsSpectral

end
