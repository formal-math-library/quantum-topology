import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families
import Canon.Lemmas.SatakeTheory.VacuumChart.PointFrame
import Canon.Lemmas.SatakeTheory.VacuumChart.ReductionFamily
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusSection

/-!
# Sections of bundles over their fixed torus bundle

Bundles with sections over their fixed torus bundle are isomorphic. Two sections of one bundle
differ by a point of the unipotent radical.

## Main results

* `LanglandsStatement.BunUnipotentPoint.IsTorusSection.exists_hom`
* `LanglandsStatement.BunUnipotentPoint.IsTorusSection.exists_radicalPoint`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
open HopfAlgebra HopfAlgebra.BorelTorus
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (FamilyAlong TorsorMapAlong)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)
open scoped MonObj

namespace LanglandsStatement.BunUnipotentPoint.IsTorusSection

/-- The functions on a split torus are finitely presented. -/
theorem finitePresentation_torus (k Λ : Type*) [Field k] [AddCommGroup Λ] [Module.Finite ℤ Λ] :
    Algebra.FinitePresentation k (AddMonoidAlgebra k Λ) :=
  have : AddMonoid.FG Λ := AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 ‹_›)
  Algebra.FinitePresentation.of_finiteType.1 inferInstance

attribute [local instance] finitePresentation_torus

section Frame

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup X}
  {z : BunUnipotentPoint P X F} {s : z.torusTorsor.tot ⟶ z.borel.torsor.tot}
  (hs : IsTorusSection s)

include hs

/-- A section over the fixed torus bundle lifts the sections of this bundle on two charts, with the
same transition. -/
theorem exists_isTransition {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hinj : Function.Injective P.productHom) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    (c : SchemeTorsor.TwoPieceFrame F
      (fst X ((algSpec (CommRingCat.of k)).obj (.op z.borel.algebra)))) : ∃ t₀ t₁,
      t₀ ≫ z.torusTorsor.proj = c.incl₀ ∧ t₁ ≫ z.torusTorsor.proj = c.incl₁ ∧
      c.res₁ ≫ t₁ = lift (c.res₀ ≫ t₀) c.point ≫ z.torusTorsor.act ∧
      c.IsTransition (borelProjection r) P.torusInclusion P.radicalInclusion z.borel.torsor
        z.toFixed (t₀ ≫ s) (t₁ ≫ s) 1 := by
  let m := SchemeTorsor.MapOver.ofPullback F
    (fst X ((algSpec (CommRingCat.of k)).obj (.op z.borel.algebra)))
  have hp := m.isPullback
  obtain ⟨h1, h2⟩ := (inducesTorusTorsor_iff hinj hr).1 z.fixed
  let t₀ := hp.lift c.sect₀ c.incl₀ c.sect₀_proj
  let t₁ := hp.lift c.sect₁ c.incl₁ c.sect₁_proj
  have h3 : c.res₁ ≫ t₁ = lift (c.res₀ ≫ t₀) c.point ≫ z.torusTorsor.act := by
    refine hp.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, m.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd,
        Category.assoc, hp.lift_fst, hp.lift_fst]
      exact c.transition
    · rw [Category.assoc, Category.assoc, SchemeTorsor.act_proj, lift_fst_assoc, Category.assoc,
        hp.lift_snd, hp.lift_snd, c.isPullback.w]
  have h4 : t₀ ≫ z.torusTorsor.proj = c.incl₀ := hp.lift_snd _ _ _
  have h5 : t₁ ≫ z.torusTorsor.proj = c.incl₁ := hp.lift_snd _ _ _
  refine ⟨t₀, t₁, h4, h5, h3, h2, h1, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [Category.assoc, hs.comp_proj]
  · rwa [Category.assoc, hs.comp_proj]
  · rw [Category.assoc, hs.comp_toFixed]
    exact hp.lift_fst _ _ _
  · rw [Category.assoc, hs.comp_toFixed]
    exact hp.lift_fst _ _ _
  · rw [reassoc_of% h3, hs.act_comp, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
      MonObj.one_comp, one_mul, Category.assoc]

end Frame

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hG : IsReductive k H) {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} {z : BunUnipotentPoint P X F}
  {s : z.torusTorsor.tot ⟶ z.borel.torsor.tot} (hs : IsTorusSection s)

include hG hs

/-- **Bundles with sections over their fixed torus bundle are isomorphic.** -/
theorem exists_hom {z' : BunUnipotentPoint P X F} {s' : z'.torusTorsor.tot ⟶ z'.borel.torsor.tot}
    (hs' : IsTorusSection s') (f : z.borel.algebra ⟶ z'.borel.algebra) :
    ∃ m : z ⟶ z', m.borel.map = f := by
  classical
  have : IsIntegral X.left := CurveBridge.isIntegral X.hom
  obtain ⟨_, _, _, _, _, _, _, c, -⟩ := BunUnipotent.exists_curveTwoCharts (k := k) (C := X) F
  obtain ⟨_, hA, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hA
  have := flat_borelGroup_hom (P := P)
  have := locallyOfFinitePresentation_borelGroup_hom (P := P)
  obtain ⟨_, _, -, -, -, he⟩ := hs.exists_isTransition hinj hr (c.frame z.borel.algebra)
  obtain ⟨_, _, -, -, -, he'⟩ := hs'.exists_isTransition hinj hr (c.frame z'.borel.algebra)
  obtain ⟨u, ⟨hu, huh, -⟩, -⟩ := he.existsUnique_map (c.frameMap f)
    (radicalInclusion_borelProjection hr) he' 1 1 (by simp)
  obtain ⟨m, hm, -⟩ := existsUnique_hom hA hinj hr c
    (⟨f, ⟨u, hu.isPullback, hu.act⟩⟩ : z.borel ⟶ z'.borel) huh
  exact ⟨m, by rw [hm]⟩

/-- **Two sections over the fixed torus bundle** differ by a point of the unipotent radical. -/
theorem exists_radicalPoint [Algebra.FinitePresentation k H] {D : TwoChartCover X.hom}
    {s' : z.torusTorsor.tot ⟶ z.borel.torsor.tot} (hs' : IsTorusSection s')
    (A : Restriction (H := H) D z.groupPoint)
    (B : Restriction (H := AddMonoidAlgebra k Λ) D ⟨z.borel.algebra, z.torusTorsor⟩)
    {r r' : FamilyAlong P.torus A.family B.family}
    (hr : IsRealisationAlong A.map₀ A.map₁ B.map₀ B.map₁ hs.toGroup r)
    (hr' : IsRealisationAlong A.map₀ A.map₁ B.map₀ B.map₁ hs'.toGroup r') :
    ∃ g : H →ₐ[k] B.family.P, (∀ f ∈ P.radical, g f = 0) ∧ ∀ x, r'.hom.toAlgHom x =
      Algebra.TensorProduct.lift r.hom.toAlgHom g (fun _ _ ↦ .all _ _)
        (A.family.P.coaction.coact x) := by
  classical
  obtain ⟨_, hA, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨ρ, hρ⟩ := P.exists_torusRetraction hinj hA
  obtain ⟨b, hb, -⟩ := SchemeTorsor.existsUnique_translation z.borel.torsor s s'
    (hs.comp_proj.trans hs'.comp_proj.symm)
  have hb1 : b ≫ borelProjection ρ = 1 := by
    refine (SchemeTorsor.existsUnique_translation F (s ≫ z.toFixed) (s ≫ z.toFixed) rfl).unique
      (Eq.trans ?_ (hs'.comp_toFixed.trans hs.comp_toFixed.symm)) (F.action.act_one_point _)
    rw [← hb, Category.assoc, ((inducesTorusTorsor_iff hinj hρ).1 z.fixed).2, comp_lift_assoc,
      lift_fst_assoc, lift_snd_assoc]
  obtain ⟨n, hn, -⟩ := existsUnique_radical_point hinj hρ b hb1
  let j : B.family.P.torsor.tot ⟶ z.torusTorsor.tot := B.family.ι₀.specMap ≫ B.map₀
  obtain ⟨g, hg⟩ : ∃ g : H ⧸ P.radical →ₐ[k] B.family.P, algHomEquivSpec g = j ≫ n :=
    ⟨algHomEquivSpec.symm _, Equiv.apply_symm_apply _ _⟩
  let φ : H →ₐ[k] B.family.P := g.comp (Ideal.Quotient.mkₐ k P.radical)
  have hφ : algHomEquivSpec φ = (j ≫ b ≫ P.borelInclusion : _ ⟶ P.ambientGroup) := by
    have e : P.radicalInclusion ≫ P.borelInclusion =
        algHomEquivSpec (Ideal.Quotient.mkₐ k P.radical) :=
      Over.OverMorphism.ext (Spec.map_comp _ _).symm
    have e' : (j ≫ n) ≫ P.radicalInclusion ≫ P.borelInclusion = j ≫ b ≫ P.borelInclusion := by
      simp only [← hn, Category.assoc]
    exact (algHomEquivSpec_comp _ _).trans ((congrArg₂ (· ≫ ·) hg e.symm).trans e')
  have hc {r : FamilyAlong P.torus A.family B.family} {w : TorsorMapAlong P.torus z.torusTorsor
      z.group} (hr : IsRealisationAlong A.map₀ A.map₁ B.map₀ B.map₁ w r) :
      r.hom.torsorMapAlong.hom ≫ A.family.ι₀.specMap ≫ A.map₀ = j ≫ w.hom := by
    have e : r.hom.torsorMapAlong.hom ≫ A.family.ι₀.specMap =
        B.family.ι₀.specMap ≫ r.hom₀.torsorMapAlong.hom :=
      (algHomEquivSpec_comp _ _).symm.trans ((congrArg _ r.comm₀).trans (algHomEquivSpec_comp _ _))
    rw [reassoc_of% e, show r.hom₀.torsorMapAlong.hom ≫ A.map₀ = _ from hr.comm₀, Category.assoc]
  have hA' := A.family.ι₀.isBaseChange.comp A.isRealisation.isBaseChange₀
  refine ⟨φ, fun f hf ↦ (congrArg g (Ideal.Quotient.eq_zero_iff_mem.2 hf)).trans (map_zero g),
    DFunLike.congr_fun (AffineTorsor.algHom_ext_point hA' (f := r'.hom.toAlgHom)
      (f' := A.family.P.isAlgebraCoaction.act r.hom.toAlgHom (WithConv.toConv φ)) (fun a ↦ ?_) ?_)⟩
  · exact (r'.hom.map_algebraMap a).trans ((A.family.P.isAlgebraCoaction.act_algebraMap
      A.family.P.isTorsor.isInvariantOver _ _ a).trans (r.hom.map_algebraMap a)).symm
  · have e : s' ≫ z.toGroup = lift (s ≫ z.toGroup) (b ≫ P.borelInclusion) ≫ z.group.act := by
      rw [← hb, Category.assoc, z.inducesGroup.equivariant, comp_lift_assoc, lift_fst_assoc,
        lift_snd_assoc]
    have e' (x : B.family.P.torsor.tot ⟶ A.family.P.torsor.tot) (y : _ ⟶ P.ambientGroup) :
        (lift x y ≫ A.family.P.torsor.act) ≫ A.family.ι₀.specMap ≫ A.map₀ =
          lift (x ≫ A.family.ι₀.specMap ≫ A.map₀) y ≫ z.group.act := by
      rw [Category.assoc, hA'.act, comp_lift_assoc, lift_fst_assoc, lift_snd]
    refine (hc hr').trans ((congrArg (j ≫ ·) e).trans (Eq.trans ?_ ((e' r.hom.torsorMapAlong.hom
      (algHomEquivSpec φ)).symm.trans (congrArg (· ≫ A.family.ι₀.specMap ≫ A.map₀)
        (SchemeTorsor.lift_specAct A.family.P.isAlgebraCoaction r.hom.toAlgHom
          (WithConv.toConv φ))))))
    rw [hc hr, hφ, comp_lift_assoc]
    rfl

end LanglandsStatement.BunUnipotentPoint.IsTorusSection

end
