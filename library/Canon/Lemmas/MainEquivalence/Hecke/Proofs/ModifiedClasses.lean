import Canon.Lemmas.MainEquivalence.Hecke.ChainClasses
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourModifications
import Canon.Lemmas.MainEquivalence.Hecke.SeveralPoints

/-!
# The class of a modification that comes from another bundle

Two bundles on the curve may come from a modification of another bundle, at several points.  Where
this modification has a class in the affine Grassmannian, they have the same class over the larger
algebra.

## Main results

* `SatakeTheory.MainEquivalence.FramedPoint.HasClass.hasCurveClass`: the class.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace SatakeTheory.MainEquivalence

/-- Let two torsors `P'` and `Q'` that agree on an open part come from torsors `P` and `Q` with a
common part.  They have the inverse image of the class of `P` and `Q` along a map of discs. -/
theorem HasRelativeClass.pullback {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {U W Y Y' Z V V' U₀ W₀ : Over S} {P : SchemeTorsor G Y} {M : SchemeTorsor G V}
    {Q : SchemeTorsor G Z} {p : M.tot ⟶ P.tot} {q : M.tot ⟶ Q.tot} {y₀ : W₀ ⟶ Y} {v₀ : U₀ ⟶ V}
    {z₀ : W₀ ⟶ Z} {i₀ : U₀ ⟶ W₀} {d : TrivialisedTorsor.Class G i₀}
    (hd : HasRelativeClass p q y₀ v₀ z₀ d) (hM : ∀ {T : Over S} {a b : T ⟶ M.tot},
      a ≫ p = b ≫ p → a ≫ q ≫ Q.proj = b ≫ q ≫ Q.proj → a = b)
    {P' Q' : SchemeTorsor G Y'} {M' : SchemeTorsor G V'} {p' : M'.tot ⟶ P'.tot}
    {q' : M'.tot ⟶ Q'.tot} {r : V' ⟶ Y'} (hp' : IsPullback p' M'.proj P'.proj r)
    (hq' : q' ≫ Q'.proj = M'.proj ≫ r) {f : Y' ⟶ Y} {h : Y' ⟶ Z} (a : MapOver f P' P)
    (c : MapOver h Q' Q) {w : M'.tot ⟶ M.tot} (hp : w ≫ p = p' ≫ a.hom) (hq : w ≫ q = q' ≫ c.hom)
    {i : U ⟶ W} {g : W ⟶ W₀} {j : U ⟶ U₀} (hj : j ≫ i₀ = i ≫ g) {y : W ⟶ Y'} {v : U ⟶ V'}
    (hv : v ≫ r = i ≫ y) (hy : y ≫ f = g ≫ y₀) (hz : y ≫ h = g ≫ z₀) :
    HasRelativeClass p' q' y v y (d.pullback g j hj) := by
  obtain ⟨b, t, e, m, hb, -, h₀, h₁, rfl⟩ := hd
  obtain ⟨b', hb₁, hb₂⟩ := a.isPullback.exists_lift (g ≫ b) y (by rw [Category.assoc, hb, hy])
  obtain ⟨t', ht₁, ht₂⟩ := hp'.exists_lift (i ≫ b') v (by rw [Category.assoc, hb₂, hv])
  have hw : t' ≫ w = j ≫ t := by
    refine hM ?_ ?_
    · rw [Category.assoc, hp, reassoc_of% ht₁, hb₁, Category.assoc, h₀, reassoc_of% hj]
    · rw [Category.assoc, reassoc_of% hq, c.isPullback.w, reassoc_of% hq', reassoc_of% ht₂,
        reassoc_of% hv, hz, Category.assoc, reassoc_of% h₁, m.isPullback.w, e.triv_proj_assoc,
        reassoc_of% hj]
  let n := c.lift ((MapOver.ofPullback e.torsor g).comp m) y hz
  refine ⟨b', t', e.pullback g j hj, n, hb₂, ht₂, ht₁, c.isPullback.hom_ext ?_ ?_, rfl⟩
  · rw [Category.assoc, ← hq, reassoc_of% hw, h₁, Category.assoc, MapOver.lift_hom_fst]
    exact (e.pullback_triv_fst_assoc g j hj _).symm
  · rw [Category.assoc, hq', reassoc_of% ht₂, hv, Category.assoc, n.isPullback.w,
      TrivialisedTorsor.triv_proj_assoc]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Bundles that come from a modification** have its class at a point that the labels do not
meet unless they agree with it. -/
theorem FramedPoint.HasClass.hasCurveClass {I I' : Type u} [Fintype I] [Fintype I']
    {P : BunPoint X (hopfGroup k H)} {F : FramedPoint P} {A : CommAlgCat.{u} k}
    {y : I → (testScheme P.algebra ⟶ X)} {M : Modification A y P.torsor}
    {c : (torsorGrassmannian (hopfGroup k H)).obj A} (hc : F.HasClass M c)
    {C : HeckePoint X (hopfGroup k H) I'} {φ : A ⟶ C.algebra} (hC : HasModification C M φ)
    (hy : ∀ i, C.points i = testHom φ ≫ movedPoint F.point M.map ∨
      LiesOffGraphs (fun _ : PUnit.{1} => (testHom φ ≫ movedPoint F.point M.map).left) (𝟙 _)
        (C.points i).left) :
    ∃ c' : PointClass (hopfGroup k H) (testHom φ ≫ movedPoint F.point M.map),
      (∀ h, seriesClass F.isAffineOpen F.isCoordinate h c' =
        (torsorGrassmannian (hopfGroup k H)).map φ c) ∧ HasCurveClass C (𝟙 _) c' := by
  obtain ⟨t, a, m, ht, hm, rfl⟩ := hc
  obtain ⟨p, q, w, hp, hq⟩ := hC
  let x₀ := movedPoint F.point M.map
  let x := testHom φ ≫ x₀
  obtain ⟨v, hv⟩ := exists_lift_of_eq_or_liesOffGraphs hy
  let f := functionsTestHom X (PointSection.discMap (CommAlgCat.ofHom M.map) rfl) ≫ F.frame.hom
  let g := functionsTestHom X (PointSection.discMap φ (rfl : x = testHom φ ≫ x₀))
  have hd : HasRelativeClass (P.torsor.pullbackFst (offToBase y M.map)) M.off.hom
      (f ≫ P.torsor.proj) (t ≫ (P.torsor.pullback (offToBase y M.map)).proj) (pointDiscι x₀)
      a.toClass := ⟨f, t, a, m, rfl, rfl, ht, hm.symm, rfl⟩
  have hM {T : Over (Spec (.of k))} {b b' : T ⟶ (P.torsor.pullback (offToBase y M.map)).tot}
      (h₀ : b ≫ P.torsor.pullbackFst (offToBase y M.map) =
        b' ≫ P.torsor.pullbackFst (offToBase y M.map))
      (h₁ : b ≫ M.off.hom ≫ M.source.proj = b' ≫ M.off.hom ≫ M.source.proj) : b = b' := by
    have e (b : T ⟶ (P.torsor.pullback (offToBase y M.map)).tot) :
        (b ≫ (P.torsor.pullback (offToBase y M.map)).proj) ≫ graphsComplementι _ =
          b ≫ M.off.hom ≫ M.source.proj :=
      (Category.assoc _ _ _).trans (congrArg (b ≫ ·) M.off.isPullback.w.symm)
    exact (P.torsor.isPullback_pullbackFst (offToBase y M.map)).hom_ext h₀
      (graphsComplement.hom_ext ((e b).trans (h₁.trans (e b').symm)))
  have hq' : (C.modification.hom.hom ≫ C.target.pullbackFst (graphsComplementι C.points)) ≫
      C.target.proj = (C.source.pullback (graphsComplementι C.points)).proj ≫
        graphsComplementι C.points := by
    rw [Category.assoc, (C.target.isPullback_pullbackFst _).w, C.modification.hom.hom_proj_assoc]
  have h₀ : f ≫ P.torsor.proj = pointDiscι x₀ ≫ X ◁ testHom (CommAlgCat.ofHom M.map) :=
    (Category.assoc _ _ _).trans (PointSection.discMap_comp _ rfl F.frame.isDiscToCurve
      (isDiscToCurve_pointDiscι x₀))
  have h₁ : pointDiscι x ≫ X ◁ testHom φ = g ≫ pointDiscι x₀ :=
    (PointSection.discMap_comp φ rfl (isDiscToCurve_pointDiscι x₀)
      (isDiscToCurve_pointDiscι x)).symm
  have h₂ : pointDiscι x ≫ X ◁ testHom (CommAlgCat.ofHom M.map ≫ φ) = g ≫ f ≫ P.torsor.proj := by
    rw [h₀, PuncturedDiscData.testHom_comp, MonoidalCategory.whiskerLeft_comp, ← Category.assoc,
      ← Category.assoc, h₁]
  exact ⟨a.toClass.pullback g (functionsTestHom X (discMapOff φ rfl)) (discMapOff_comp φ rfl),
    fun h => seriesClass_pullback F.isAffineOpen F.isCoordinate (F.isDiscIn M.map) h a.toClass
      (PointSection.discMap φ rfl) (discMapOff φ rfl) rfl (discMapOff_comp φ rfl), pointDiscι x, v,
    isDiscToCurve_pointDiscι x, hv, hd.pullback hM (C.source.isPullback_pullbackFst _) hq' p q hp hq
      (discMapOff_comp φ rfl) hv h₂ h₁⟩

end SatakeTheory.MainEquivalence

end
