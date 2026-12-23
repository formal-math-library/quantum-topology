import Canon.Lemmas.LanglandsTheory.ColourChains.GlobalMorphisms
import Canon.Lemmas.LanglandsTheory.Hecke.Segal.CutFits
import Canon.Lemmas.LanglandsTheory.Hecke.Segal.DiscRegion
import Canon.Lemmas.LanglandsSpectral.HK.CrossRestriction
import Canon.Lemmas.SatakeTheory.HeckeKernel.StepObjects

/-!
# A bundle on the curve modified on the disc of a colour

The discs at the labels of a colour and the curve without the labels are charts of the curve.  So a
chain on the discs whose first bundle is that of a bundle on the curve glues its last bundle with
the latter off the labels.

## Main results

* `SatakeTheory.CoarseFunctor.exists_discCharts`
* `SatakeTheory.CoarseFunctor.exists_modification_of_disc`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsSpectral LanglandsSpectral.CrossChain
open AlgebraicGeometry.SchemeTorsor (MapOver)
open BeilinsonDrinfeldGrassmannian (HasGlueCharts)
open LanglandsTheory.ColourChains (constantChain)
open SatakeTheory.HeckeKernel (offLabels)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

section Charts

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {F : ColourChain.{u, w} X G}
  {m e : ChainNode F.chain.operation} (hms : m.support = Set.univ) (hm : m.punctured = ∅)
  (hes : e.support = Set.univ) (he : e.punctured = Set.univ) (h : m ≤ e)

include hms hm hes he

/-- **The disc of a colour and the part off its labels are charts** of the curve, for the colours
of a chain. -/
theorem exists_discCharts_of_chain (A : GlobalChain.{u, w} X G)
    (o : CrossMap A.operation F.operation) (φ : A.algebra ⟶ F.chain.algebra) [IsIso φ]
    (hp : ∀ i, F.chain.points (F.label i) = testHom φ ≫ A.points (o.labelMap i))
    (hle : o.lift (F.node m) ≤ o.lift (F.node e)) :
    ∃ (i : testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc F.chain.points)) ⟶
        (o.lift (F.node m)).domain A.points)
      (j : testScheme (PuncturedDiscData.functionsFunctor.obj (e.disc F.chain.points)) ⟶
        (o.lift (F.node e)).domain A.points),
      IsDiscToCurve (m.disc F.chain.points) φ (i ≫ domainι A.points _) ∧
        IsDiscToCurve (e.disc F.chain.points) φ (j ≫ domainι A.points _) ∧
        HasGlueCharts (GlobalNode.restrictDomain A.points hle) i ∧
        IsPullback j (functionsTestHom X (ChainNode.discHom F.chain.disjoint h))
          (GlobalNode.restrictDomain A.points hle) i := by
  obtain ⟨τ, ⟨op, R', y, hy, t, r, r₁, r₂⟩, e'⟩ := F
  change op = _ at e'
  subst e'
  change CrossMap A.operation τ at o
  change A.algebra ⟶ R' at φ
  obtain rfl : y = restrictPoints A o φ := funext hp
  let v := toRestrict A o φ
  have : IsIso v.map := inferInstanceAs (IsIso φ)
  have hle' : v.operation.lift ((restrictChain A o φ).node m) ≤
    v.operation.lift ((restrictChain A o φ).node e) := hle
  exact ⟨_, _, (v.restriction m).isDiscToCurve, (v.restriction e).isDiscToCurve,
    LanglandsTheory.Segal.hasGlueCharts_restriction v hms hm hle' he,
    LanglandsTheory.Segal.isPullback_restriction v hms hm h hle' hes⟩

/-- **The disc of a colour and the part off its labels are charts** of the curve, when the curve has
a bundle. -/
theorem exists_discCharts {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k}
    {x : Fin ρ.tgt.size → (testScheme R ⟶ X)} (S : SchemeTorsor G (X ⊗ testScheme R))
    (o : CrossMap ρ F.operation) (φ : R ⟶ F.chain.algebra) [IsIso φ]
    (hp : ∀ i, F.chain.points (F.label i) = testHom φ ≫ x (o.labelMap i))
    (hle : o.lift (F.node m) ≤ o.lift (F.node e)) :
    ∃ (i : testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc F.chain.points)) ⟶
        (o.lift (F.node m)).domain x)
      (j : testScheme (PuncturedDiscData.functionsFunctor.obj (e.disc F.chain.points)) ⟶
        (o.lift (F.node e)).domain x),
      IsDiscToCurve (m.disc F.chain.points) φ (i ≫ domainι x _) ∧
        IsDiscToCurve (e.disc F.chain.points) φ (j ≫ domainι x _) ∧
        HasGlueCharts (GlobalNode.restrictDomain x hle) i ∧
        IsPullback j (functionsTestHom X (ChainNode.discHom F.chain.disjoint h))
          (GlobalNode.restrictDomain x hle) i :=
  exists_discCharts_of_chain hms hm hes he h (constantChain ρ x S) o φ hp hle

end Charts

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {ρ : ModuleOperation.{u + 1}} {ι : Type u} [Fintype ι] {l : ι → Fin ρ.tgt.size}
  {R : CommAlgCat.{u} k} {x : Fin ρ.tgt.size → (testScheme R ⟶ X)}
  {F : ColourChain.{u, u + 1} X (hopfGroup k H)} (o : CrossMap ρ F.operation)
  {φ : R ⟶ F.chain.algebra} [IsIso φ]
  (hp : ∀ i, F.chain.points (F.label i) = testHom φ ≫ x (o.labelMap i))
  {S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)}
  {m₀ m₁ e : ChainNode F.chain.operation} (h₀ : m₀ ≤ e) (h₁ : m₁ ≤ e)
  (hs₁ : m₁.support = Set.univ) (hq₁ : m₁.punctured = ∅) (hes : e.support = Set.univ)
  (he : e.punctured = Set.univ) (hN : (o.lift (F.node e)).punctured = Set.range l)
  (hn₁ : (o.lift (F.node m₁)).punctured = ∅)
  {b₀ : testScheme (PuncturedDiscData.functionsFunctor.obj (m₀.disc F.chain.points)) ⟶
    X ⊗ testScheme R} (hb₀ : IsDiscToCurve (m₀.disc F.chain.points) φ b₀)
  (s₀ : MapOver b₀ (F.chain.torsor m₀) S)

include hp hs₁ hq₁ hes he hN hn₁ hb₀ in
/-- **A chain on discs that starts from a bundle on the curve modifies it off its labels.** -/
theorem exists_modification_of_disc :
    ∃ (Q : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R))
      (β : S.pullback (offLabels l x) ≅ Q.pullback (offLabels l x))
      (j : testScheme (PuncturedDiscData.functionsFunctor.obj (e.disc F.chain.points)) ⟶
        graphsComplement fun i => x (l i))
      (i : testScheme (PuncturedDiscData.functionsFunctor.obj (m₁.disc F.chain.points)) ⟶
        X ⊗ testScheme R)
      (p : MapOver j (F.chain.torsor e) (S.pullback (offLabels l x)))
      (t : MapOver i (F.chain.torsor m₁) Q),
      IsDiscToCurve (e.disc F.chain.points) φ (j ≫ offLabels l x) ∧
        IsDiscToCurve (m₁.disc F.chain.points) φ i ∧
        p.hom ≫ S.pullbackFst (offLabels l x) = (F.chain.restrict h₀).hom ≫ s₀.hom ∧
        p.hom ≫ β.hom.hom ≫ Q.pullbackFst (offLabels l x) =
          (F.chain.restrict h₁).hom ≫ t.hom := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hne : e.support.Nonempty := hes ▸ ⟨⟨0, Nat.succ_pos _⟩, Set.mem_univ _⟩
  have hle := o.lift_mono (F.node_mono h₁) (F.node_support_nonempty hne)
  obtain ⟨i, j, hi, hj, hg, hP⟩ := exists_discCharts hs₁ hq₁ hes he h₁ S o φ hp hle
  let N := o.lift (F.node e)
  let n₁ := o.lift (F.node m₁)
  let f : ι → {q // q ∈ N.puncturedPoints x} := fun i =>
    ⟨x (l i), (GlobalNode.mem_puncturedPoints x).2 ⟨l i, hN.ge ⟨i, rfl⟩, rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨q, hq⟩
    obtain ⟨y, hy, rfl⟩ := (GlobalNode.mem_puncturedPoints x).1 hq
    obtain ⟨i, rfl⟩ := hN.le hy
    exact ⟨i, rfl⟩
  have hμ : graphsComplementUnlabel f hf (fun q => q.1) ≫ domainι x N = offLabels l x :=
    graphsComplementUnlabel_ι f hf fun q => q.1
  have hμ' : graphsComplementRelabel f (fun q => q.1) ≫ offLabels l x = domainι x N :=
    graphsComplementRelabel_ι f fun q => q.1
  let μ : (graphsComplement fun i => x (l i)) ≅ N.domain x :=
    ⟨graphsComplementUnlabel f hf fun q => q.1, graphsComplementRelabel f fun q => q.1,
      graphsComplement.hom_ext (by
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hμ').trans
          (hμ.trans (Category.id_comp _).symm))),
      graphsComplement.hom_ext (by
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hμ).trans
          (hμ'.trans (Category.id_comp _).symm)))⟩
  have : IsIso (domainι x n₁) := GlobalNode.isIso_ι x hn₁
  let c : n₁.domain x ≅ X ⊗ testScheme R := asIso (domainι x n₁)
  have hr : GlobalNode.restrictDomain x hle ≫ c.hom = μ.inv ≫ offLabels l x :=
    (restrictDomain_domainι x hle).trans hμ'.symm
  have hg' : HasGlueCharts (offLabels l x) (i ≫ c.hom) :=
    hg.of_isPullback (c₀ := c.inv) (pU := μ.hom) (jU' := offLabels l x) (pD := 𝟙 _)
      (have : IsIso μ.hom := μ.isIso_hom
      IsPullback.of_horiz_isIso ⟨by
        rw [Iso.eq_comp_inv, Category.assoc, hr, Iso.hom_inv_id_assoc]⟩)
      (IsPullback.of_horiz_isIso ⟨by
        rw [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩)
  have hP' : IsPullback (j ≫ μ.inv) (functionsTestHom X (ChainNode.discHom F.chain.disjoint h₁))
      (offLabels l x) (i ≫ c.hom) :=
    hP.of_iso (Iso.refl _) μ.symm (Iso.refl _) c (by simp) (by simp) hr (by simp)
  have hj' : IsDiscToCurve (e.disc F.chain.points) φ ((j ≫ μ.inv) ≫ offLabels l x) := by
    rw [Category.assoc]
    exact hμ' ▸ hj
  have hb := hb₀.functionsTestHom_comp (ChainNode.discHom F.chain.disjoint h₀)
  have : CompactSpace (X ⊗ testScheme R).left := by
    have : CompactSpace (testScheme R).left := inferInstanceAs (CompactSpace (Spec _))
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd X.hom (testScheme R).hom)
  let p : MapOver (j ≫ μ.inv) (F.chain.torsor e) (S.pullback (offLabels l x)) :=
    (MapOver.ofPullback S (offLabels l x)).lift ((F.chain.restrict h₀).comp s₀) (j ≫ μ.inv)
      (discToCurve_eq hj' (Eq.mp (congrArg (IsDiscToCurve _ · _) (Category.comp_id φ)) hb))
  obtain ⟨Q, a, t, hat⟩ := hg'.canGlue hP' p (F.chain.restrict h₁)
  refine ⟨Q, ((MapOver.ofPullback Q (offLabels l x)).lift a (𝟙 _) (Category.id_comp _)).toIso rfl,
    j ≫ μ.inv, i ≫ c.hom, p, t, hj', hi, MapOver.lift_hom_fst (MapOver.ofPullback S _) _ _ _, ?_⟩
  exact (congrArg (p.hom ≫ ·) (MapOver.lift_hom_fst (MapOver.ofPullback Q (offLabels l x)) a (𝟙 _)
    (Category.id_comp _))).trans hat

end SatakeTheory.CoarseFunctor

end
