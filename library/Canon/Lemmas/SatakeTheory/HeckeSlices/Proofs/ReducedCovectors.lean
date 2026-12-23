import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.RootExtension
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Proofs.NilpotentCovectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.PulledCovectors
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ExtendedModifications
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.VersalDeformations

/-!
# Nilpotent covectors from reductions over larger fields

Let a covector at a bundle with a root and a point of the curve vanish, over a larger field, on the
deformations of a reduction to a parabolic subgroup.  Then it comes from a nilpotent covector of the
bundle.

## Main results

* `SatakeTheory.HeckeSlices.VanishesOnDeformations.exists_isNilpotent`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor HopfAlgebra
open ClassicalLanglands LanglandsStatement LanglandsStatement.PuncturedDiscData DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open SatakeTheory.Transforms hiding universalPoint
open LanglandsTheory.RanTuples (Labels)
open LanglandsSpectral (TorsorMapAlong exists_squareRootPoint_push)

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))}
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'}

/-- Reductions extend to constant deformations over the dual numbers. -/
theorem exists_constant_reduction {A : CommAlgCat.{u} k}
    {E : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A)}
    {Z : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme A)} (z : TorsorMapAlong π Z E)
    {N : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (dual A))}
    {n : MapOver (X ◁ testHom (dualπ A)) E N} {r : MapOver (X ◁ testHom (dualι A)) N E}
    (h : n.hom ≫ r.hom = 𝟙 _) :
    ∃ (W : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme (dual A))) (w : TorsorMapAlong π W N)
      (v : MapOver (X ◁ testHom (dualπ A)) Z W), z.hom ≫ n.hom = v.hom ≫ w.hom := by
  have hid : X ◁ testHom (dualπ A) ≫ X ◁ testHom (dualι A) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← testHom_comp, dualι_dualπ, testHom_id,
      MonoidalCategory.whiskerLeft_id]
  let I : MapOver (X ◁ testHom (dualι A)) _ Z := .ofPullback _ _
  let v := I.lift (MapOver.idMap Z hid) (X ◁ testHom (dualπ A)) rfl
  obtain ⟨w, hw⟩ := exists_torsorMapAlong_comp z I r
  refine ⟨_, w, v, r.isPullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, h, Category.comp_id, Category.assoc, hw, MapOver.lift_hom_fst_assoc,
      MapOver.idMap_hom, Category.id_comp]
  · rw [Category.assoc, n.isPullback.w, reassoc_of% z.hom_proj, Category.assoc, w.hom_proj,
      v.isPullback.w]

/-- Covectors that vanish on the deformations of a reduction vanish on the deformations of the point
of the curve alone. -/
theorem VanishesOnDeformations.toFun_eq_zero {b : (squareRootGerbe L).obj}
    {y : specOver b.point.algebra ⟶ X} {ζ : Covector (tuplePoint b y)}
    {Z : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme b.point.algebra)}
    {z : TorsorMapAlong π Z b.point.torsor} (hz : VanishesOnDeformations ζ z)
    {v : (squareRootGerbe L).obj}
    {w : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj} (m : v ⟶ w.fst)
    (g : w ⟶ tuplePoint b y)
    (D : tangentVectors (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.map g).hom)
    (hD : ∀ a, D.1 (((squareRootGerbe L).p.map m).hom a) = 0) : ζ.toFun g D = 0 := by
  have hw := exists_eq_tuplePoint w
  obtain ⟨e₁, x₁, rfl⟩ := hw
  let A := b.point.algebra
  let f : e₁ ⟶ b := g.fst
  have hd := exists_dualTangent_eq (q := BunPoint.Hom.map f.point) D
  obtain ⟨d, hd, hdD⟩ := hd
  -- the deformation
  let N : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (dual A)) :=
    e₁.point.torsor.pullback (X ◁ testHom d)
  have hl := exists_squareRootPoint_push e₁ (b := bunPoint (dual A) N) (bunHom d (.ofPullback _ _))
  obtain ⟨R, hR, sq, hsq, l, hl⟩ := hl
  have hp := (squareRootGerbe L).exists_factor l f (dualπ A)
    (hd.symm.trans (congrArg (BunPoint.Hom.map · ≫ dualπ A) hl.symm))
  obtain ⟨p, hp, hlp⟩ := hp
  have hn := exists_mapOver_hom_eq hp.symm p.point.torsor
  obtain ⟨n, hn⟩ := hn
  have hpn : p.point = bunHom (dualπ A) n := BunPoint.Hom.ext hp hn.symm
  have hdm (a) : d.hom (((squareRootGerbe L).p.map m).hom a) =
      (dualι A).hom ((BunPoint.Hom.map f.point).hom (((squareRootGerbe L).p.map m).hom a)) :=
    TrivSqZeroExt.ext (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hd) _)
      ((congrArg (fun E => E.1 (((squareRootGerbe L).p.map m).hom a)) hdD).trans (hD a))
  have hi := (squareRootGerbe L).exists_factor (m ≫ f) (m ≫ l) (dualι A) (by
    refine CommAlgCat.hom_ext (AlgHom.ext fun a => Eq.trans ?_ (hdm a))
    exact congrArg (fun q => (BunPoint.Hom.map q).hom (((squareRootGerbe L).p.map m).hom a)) hl)
  obtain ⟨i, hi, hmi⟩ := hi
  have hip : i ≫ p = 𝟙 b := (squareRootGerbe L).hom_ext_of_factor (m ≫ f)
    (((squareRootGerbe L).p.map_comp i p).trans ((congrArg₂ (· ≫ ·) hi hp).trans
      (dualι_dualπ.trans ((squareRootGerbe L).p.map_id b).symm)))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) hmi).trans ((Category.assoc _ _ _).trans
      ((congrArg (m ≫ ·) hlp).trans (Category.comp_id _).symm))))
  have hr := exists_mapOver_hom_eq hi.symm i.point.torsor
  obtain ⟨r, hr⟩ := hr
  have hnr : n.hom ≫ r.hom = 𝟙 _ := by
    rw [hn, hr]
    exact congrArg (fun q : b ⟶ b => (BunPoint.Hom.torsor q.point).hom) hip
  obtain ⟨W, w', v', hv⟩ := exists_constant_reduction z hnr
  have hld : BunPoint.Hom.map l.point = d := congrArg BunPoint.Hom.map hl
  have hl' : algHomEquivSpec (BunPoint.Hom.map l.point).hom ≫ x₁ = algHomEquivSpec d.hom ≫ x₁ :=
    congrArg (fun q : e₁.point.algebra ⟶ dual A => algHomEquivSpec q.hom ≫ x₁) hld
  have hy : algHomEquivSpec (BunPoint.Hom.map p.point).hom ≫ algHomEquivSpec d.hom ≫ x₁ = y :=
    (congrArg (algHomEquivSpec (BunPoint.Hom.map p.point).hom ≫ ·) hl'.symm).trans
      ((comp_position l p x₁).symm.trans ((congrArg (fun q : e₁ ⟶ b =>
        algHomEquivSpec (BunPoint.Hom.map q.point).hom ≫ x₁) hlp).trans (tupleHom_position g)))
  let D₀ : tangentVectors (BunPoint.Hom.map p.point).hom :=
    dualTangent (𝟙 _) ((Category.id_comp _).trans hp.symm)
  have h₁ := hz n w' v' hv p hpn hy D₀ fun a => rfl
  have h₂ : g = tupleHom l hl' ≫ tupleHom p hy := tupleHom_ext hlp.symm
  have h₃ := ζ.map_comp (tupleHom l hl') (tupleHom p hy) D₀
  have h₄ := ζ.toFun_congr (D := D) (D' := ⟨_, ClassicalPrestack.comp_mem_tangentVectors
    (tupleHom l hl') (tupleHom p hy) D₀.2⟩) h₂ (LinearMap.ext fun a =>
      (congrArg (fun E => E.1 a) hdD).symm.trans (congrArg (fun q : e₁.point.algebra ⟶ dual A =>
        TrivSqZeroExt.snd (q.hom a)) hld.symm))
  exact h₄.trans (h₃.trans h₁)

variable {x : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj} {ζ : Covector x}
  {b : (squareRootGerbe L).obj} {y : specOver b.point.algebra ⟶ X} {e : x ⟶ tuplePoint b y}
  {ζ' : Covector (tuplePoint b y)}
  {Z : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme b.point.algebra)}
  {z : TorsorMapAlong π Z b.point.torsor}

/-- Covectors that vanish on the deformations of a reduction over a larger field come from covectors
of the bundle with a root. -/
theorem VanishesOnDeformations.exists_pullback_eq (hz : VanishesOnDeformations ζ' z)
    (hx : IsField (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj x))
    (hb : IsField b.point.algebra) (he : ζ.IsExtension e ζ') :
    ∃ ξ : Covector x.fst, ∀ ⦃w : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj⦄
      (g : w ⟶ x) (D : tangentVectors ((squareRootGerbe L).p.map g.fst).hom),
        ζ.toFun g D = ξ.toFun g.fst D := by
  let 𝒯 := (squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))
  obtain ⟨ξ, hξ⟩ := (isProduct_prod (squareRootGerbe L)
    (pointsStack X (Labels.{u} 0))).exists_pullback_eq (e := x) (ζ := ζ) fun v w m g D hD => by
      let φ := (𝒯.p.map e).hom
      have h (a) : (𝒯.p.map (g ≫ e)).hom a = φ ((𝒯.p.map g).hom a) :=
        congrArg (fun q => (CommAlgCat.Hom.hom q) a) (𝒯.p.map_comp g e)
      let E : tangentVectors (𝒯.p.map (g ≫ e)).hom := ⟨φ.toLinearMap ∘ₗ D.1, fun a b => by
        rw [h, h]
        exact (congrArg φ (D.2 a b)).trans ((map_add φ _ _).trans (congrArg₂ (· + ·)
          (map_mul φ _ _) (map_mul φ _ _)))⟩
      have h₁ := he g D E fun a => rfl
      have h₂ := hz.toFun_eq_zero m (g ≫ e) E fun a => (congrArg φ (hD a)).trans (map_zero φ)
      let := hx.toField
      have : Nontrivial (𝒯.p.obj (tuplePoint b y)) := hb.nontrivial
      exact φ.toRingHom.injective (h₁.symm.trans (h₂.trans (map_zero φ).symm))
  subst hξ
  exact ⟨ξ, fun w g D => rfl⟩

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] [IsSmoothProjectiveCurve X.hom]

/-- **Covectors that vanish on the deformations of a reduction to a parabolic subgroup**, over a
larger field, come from nilpotent covectors. -/
theorem VanishesOnDeformations.exists_isNilpotent (hG : IsReductive k H)
    (hz : VanishesOnDeformations ζ' z) (hπ : IsParabolic π)
    (hx : IsField (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj x))
    (hx' : letI := hx.toField
      IsAlgClosed (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj x))
    (hb : IsField b.point.algebra) (hb' : letI := hb.toField; IsAlgClosed b.point.algebra)
    (he : ζ.IsExtension e ζ') :
    ∃ ξ : Covector x.fst, IsNilpotent ξ ∧
      ∀ ⦃w : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj⦄ (g : w ⟶ x)
        (D : tangentVectors ((squareRootGerbe L).p.map g.fst).hom),
          ζ.toFun g D = ξ.toFun g.fst D := by
  obtain ⟨ξ, hξ⟩ := hz.exists_pullback_eq hx hb he
  refine ⟨ξ, ?_, hξ⟩
  have hη := exists_covector_point (x := x.fst) hx ξ
  obtain ⟨η, hη⟩ := hη
  have hη' := exists_isExtension_bunPoint (A := x.fst.point.algebra) (E := x.fst.point.torsor) hG hx
    hx' η e.fst.point
  obtain ⟨η', hη'⟩ := hη'
  let F := (fiberProductFst (squareRootGerbe L).toFinal (pointsStack X (Labels.{u} 0)).toFinal).comp
    (squareRootGerbeProj L)
  have hF : ζ' = Covector.pullback F (x := tuplePoint b y) η' := by
    have h₁ : ζ = Covector.pullback F (x := x) η :=
      Covector.toFun_injective (funext fun w => funext fun g => LinearMap.ext fun D =>
        (hξ g D).trans (hη g.fst D).symm)
    have h₂ := exists_hom_of_isAlgClosed hG 0 hx hx'
    obtain ⟨V, s, hV, hs, c, hc, hc', ⟨g⟩⟩ := h₂
    have : Algebra.Smooth k H := smooth_of_finiteType_of_charZero k H
    have : Algebra.Smooth k (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj
      (tuplePoint c.point c.position)) := hc'
    have h₃ : (Covector.pullback F (x := x) η).IsExtension e
      (Covector.pullback F (x := tuplePoint b y) η') := Covector.IsExtension.pullback F hη'
    exact he.unique hasFibreProducts_tuples hc.hasInfinitesimalLifting g hx (h₁ ▸ h₃)
  refine isNilpotent_of_isExtension hG e.fst hx hx' hb hb' hη hη' hπ (z := z) fun w m n h => ?_
  have hs := isThickening_dualπ b.point.algebra
  have hq := Presentation.exists_root_of_thickening b (bunHom (dualπ b.point.algebra) n) hs.1 hs.2
  obtain ⟨R, hR, sq, hsq, q, hq⟩ := hq
  have hy : algHomEquivSpec (BunPoint.Hom.map q.point).hom ≫
      algHomEquivSpec (dualι b.point.algebra).hom ≫ y = y := by
    have h₁ : testHom (dualπ b.point.algebra) ≫ testHom (dualι b.point.algebra) = 𝟙 _ := by
      rw [← testHom_comp, dualι_dualπ, testHom_id]
    rw [hq]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ y) h₁).trans (Category.id_comp y))
  let D : tangentVectors (BunPoint.Hom.map q.point).hom :=
    dualTangent (𝟙 _) ((Category.id_comp _).trans (congrArg BunPoint.Hom.map hq).symm)
  have h₁ := hz n w m h q hq hy D fun a => rfl
  rw [hF] at h₁
  exact (η'.toFun_congr (D' := D) hq.symm rfl).trans h₁

end SatakeTheory.HeckeSlices

end
