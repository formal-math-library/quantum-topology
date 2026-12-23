import Canon.Lemmas.LanglandsSpectral.RK1.TrivialisationPoints
import Canon.Lemmas.MainEquivalence.Chart.TorusFrame
import Canon.Lemmas.FurtherProofs.BasicBundle.Words
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families

/-!
# Bundles with sections over two charts are glued

Sections of a torsor over the two charts of a curve trivialise its restrictions, and the point of
the group by which they differ on the overlap glues the torsor.

## Main results

* `ClassicalLanglands.BunG.IsRealisation.isGluedBy`: the case of any torsor with sections.
* `LanglandsStatement.TorusFrame.IsGluedBy.isGluedBy_family`: the bundle of the group of a point of
  `Bun_{N,F}` is glued by the same point as that of the Borel subgroup.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open HopfAlgebra HopfAlgebra.AffineTorsor TensorProduct ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (trivialSection eq_trivialSection trivialSection_translateLeft
  trivialSection_algebraMap trivialSection_mapTrivialisation)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)

namespace HopfAlgebra.AffineTorsor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {U : AffineTorsor k H B}

/-- Every section is that of a trivialisation. -/
theorem exists_trivialSection_eq {s : U.A →ₐ[k] B} (hs : ∀ b, s (algebraMap B U.A b) = b) :
    ∃ φ : Hom (Algebra.ofId k B) (unit k H) U, trivialSection φ = s := by
  obtain ⟨φ, hφ⟩ := exists_hom_unit_of_section U { s with commutes' := hs }
  refine ⟨φ, (eq_trivialSection ?_ hs).symm⟩
  have h := congrArg s.comp hφ
  rw [RightComodule.IsAlgebraCoaction.comp_act, AlgHom.comp_id] at h
  have hsx : s.comp (U.baseMap.comp s) = s := AlgHom.ext fun a => hs (s a)
  change U.isAlgebraCoaction.act (s.comp (U.baseMap.comp s)) _ = _ at h
  rw [hsx] at h
  exact congrArg WithConv.ofConv ((U.isTorsor.existsUnique_act_eq s s fun _ => rfl).unique h
    (RightComodule.IsAlgebraCoaction.act_one _ s))

/-- A trivialisation is determined by its section. -/
theorem trivialSection_injective : Function.Injective (trivialSection (U := U)) := by
  intro φ φ' h
  obtain ⟨g, rfl, -⟩ := existsUnique_translateLeft_eq φ φ'
  rw [trivialSection_translateLeft] at h
  have e := (U.isTorsor.existsUnique_act_eq (trivialSection φ) _ fun _ => rfl).unique h.symm
    (RightComodule.IsAlgebraCoaction.act_one _ _)
  rw [inv_eq_one.1 (Units.ext e : g⁻¹ = 1), translateLeft_one]

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {B : Type u} [CommRing B] [Algebra k B] {Y : Over (Spec (CommRingCat.of k))}
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y} {U : AffineTorsor k H B}
  {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y} {q : U.torsor.tot ⟶ E.tot}

open BeilinsonDrinfeldGrassmannian (IsBaseChange)

/-- A section of a torsor trivialises its restriction to an affine scheme. -/
theorem exists_trivialSection_comp_eq (h : IsBaseChange U.torsor E j q)
    {e : (Spec (.of B)).asOver (Spec (.of k)) ⟶ E.tot} (he : e ≫ E.proj = j) :
    ∃ φ : Hom (Algebra.ofId k B) (unit k H) U, algHomEquivSpec (trivialSection φ) ≫ q = e := by
  let l := h.isPullback.lift e (𝟙 _) (he.trans (Category.id_comp _).symm)
  obtain ⟨s, hs⟩ : ∃ s : U.A →ₐ[k] B, algHomEquivSpec s = l := algHomEquivSpec.surjective l
  have hsB : s.comp U.baseMap = AlgHom.id k B := algHomEquivSpec.injective (by
    rw [algHomEquivSpec_comp, algHomEquivSpec_id, hs]
    exact h.isPullback.lift_snd _ _ _)
  obtain ⟨φ, rfl⟩ := exists_trivialSection_eq (DFunLike.congr_fun hsB)
  exact ⟨φ, (congrArg (· ≫ q) hs).trans (h.isPullback.lift_fst _ _ _)⟩

/-- Maps of torsors carry the section of a trivialisation to that of its image. -/
theorem trivialSection_specMap_comp {B' : Type u} [CommRing B'] [Algebra k B']
    {U' : AffineTorsor k H B'} {χ : B →ₐ[k] B'} (e : Hom χ U U')
    (φ : Hom (Algebra.ofId k B) (unit k H) U) {Z : Over (Spec (CommRingCat.of k))}
    (q : U.torsor.tot ⟶ Z) :
    algHomEquivSpec (trivialSection (e.mapTrivialisation φ)) ≫ e.specMap ≫ q =
      algHomEquivSpec χ ≫ algHomEquivSpec (trivialSection φ) ≫ q :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) ((algHomEquivSpec_comp _ _).symm.trans
    ((congrArg _ (trivialSection_mapTrivialisation e φ)).trans (algHomEquivSpec_comp _ _)))).trans
      (Category.assoc _ _ _))

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {R : Type u} [CommRing R] [Algebra k R]

/-- **A torsor with sections over the charts is glued** by the point by which they differ. -/
theorem IsRealisation.isGluedBy {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {T : TwoChartTorsor H C.toTwoChartCurve R}
    {q₀ : T.P₀.torsor.tot ⟶ E.tot} {q₁ : T.P₁.torsor.tot ⟶ E.tot} (h : IsRealisation E T q₀ q₁)
    {e₀ : (Spec (.of (R ⊗[k] C.toTwoChartCurve.A₀))).asOver (Spec (.of k)) ⟶ E.tot}
    {e₁ : (Spec (.of (R ⊗[k] C.toTwoChartCurve.A₁))).asOver (Spec (.of k)) ⟶ E.tot}
    (he₀ : e₀ ≫ E.proj = C.chart₀ R) (he₁ : e₁ ≫ E.proj = C.chart₁ R)
    {γ : Points k H (R ⊗[k] C.toTwoChartCurve.A)}
    (hγ : algHomEquivSpec ((C.toTwoChartCurve.res₁ R).restrictScalars k) ≫ e₁ =
      lift (algHomEquivSpec ((C.toTwoChartCurve.res₀ R).restrictScalars k) ≫ e₀)
        (algHomEquivSpec (γ : WithConv (H →ₐ[k] R ⊗[k] C.toTwoChartCurve.A)).ofConv) ≫ E.act) :
    T.IsGluedBy γ := by
  obtain ⟨τ₀, rfl⟩ := exists_trivialSection_comp_eq h.isBaseChange₀ he₀
  obtain ⟨τ₁, rfl⟩ := exists_trivialSection_comp_eq h.isBaseChange₁ he₁
  refine ⟨τ₀, τ₁, trivialSection_injective ?_⟩
  let σ₀ := trivialSection (T.ι₀.mapTrivialisation τ₀)
  let σ₁ := trivialSection (T.ι₁.mapTrivialisation τ₁)
  have hb := T.ι₀.isBaseChange.comp h.isBaseChange₀
  have key : T.P.isAlgebraCoaction.act σ₀ (γ : WithConv (H →ₐ[k] _)) = σ₁ := by
    refine algHomEquivSpec.injective (hb.isPullback.hom_ext ?_ ?_)
    · refine (congrArg (· ≫ _) (SchemeTorsor.lift_specAct _ _ _).symm).trans
        ((Category.assoc _ _ _).trans ((hb.lift_act (algHomEquivSpec σ₀) _).symm.trans ?_))
      refine (congrArg (CartesianMonoidalCategory.lift · _ ≫ _)
        (trivialSection_specMap_comp T.ι₀ τ₀ q₀)).trans (hγ.symm.trans ?_)
      exact (trivialSection_specMap_comp T.ι₁ τ₁ q₁).symm.trans
        (congrArg (algHomEquivSpec σ₁ ≫ ·) h.comm.symm)
    · refine (algHomEquivSpec_comp _ _).symm.trans (.trans (congrArg _ (AlgHom.ext fun b => ?_))
        (algHomEquivSpec_comp _ _))
      exact (T.P.isAlgebraCoaction.act_algebraMap T.P.isTorsor.isInvariantOver _ _ _).trans
        ((trivialSection_algebraMap _ _).trans (trivialSection_algebraMap _ _).symm)
  rw [trivialSection_translateLeft]
  change T.P.isAlgebraCoaction.act σ₁ _ = σ₀
  rw [← key, RightComodule.IsAlgebraCoaction.act_act]
  exact (congrArg _ (congrArg Units.val (mul_inv_cancel γ))).trans
    (RightComodule.IsAlgebraCoaction.act_one _ _)

end ClassicalLanglands.BunG

namespace LanglandsStatement.TorusFrame

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {F : SchemeTorsor P.torusGroup X} {w : TorusFrame F}

/-- **The bundle of the group is glued by the same point** as that of the Borel subgroup. -/
theorem IsGluedBy.isGluedBy_family {a : BunUnipotentPoint P X F}
    {γ : Points k H (a.borel.algebra ⊗[k] w.curve.A)} (h : w.IsGluedBy a γ)
    (r : Restriction w.cover a.groupPoint) : r.family.IsGluedBy γ := by
  obtain ⟨g, e₀, e₁, rfl, h₀, h₁, -, -, h⟩ := h
  have hp := a.inducesGroup.comp_proj.trans (Category.comp_id _)
  refine r.isRealisation.isGluedBy (e₀ := e₀ ≫ a.toGroup) (e₁ := e₁ ≫ a.toGroup)
    ((Category.assoc _ _ _).trans ((congrArg (e₀ ≫ ·) hp).trans h₀))
    ((Category.assoc _ _ _).trans ((congrArg (e₁ ≫ ·) hp).trans h₁)) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.toGroup) h).trans ?_)
  rw [Category.assoc, a.inducesGroup.equivariant, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
    Category.assoc]
  exact congrArg (CartesianMonoidalCategory.lift _ · ≫ _) (algHomEquivSpec_comp _ _).symm

end LanglandsStatement.TorusFrame

end
