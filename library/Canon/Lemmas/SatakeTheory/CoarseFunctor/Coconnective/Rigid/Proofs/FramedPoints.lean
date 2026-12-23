import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.Proofs.PoleDictionary
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.PoleValue
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Rigid.FramedConnections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Rigid.Proofs.PullbackDictionary
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.TorsorRetract

/-!
# Framed bundles with a connection with poles have cartesian injections

Let bundles with a connection with poles have a frame at a point of the second chart.  Isomorphisms
of two of them over an algebra are defined over each subalgebra over which the two are.

See more: C. Simpson, Publ. Math. IHÉS 80 (1994), Section 4.

## Main results

* `SatakeTheory.CoarseFunctor.exists_map_of_torsorsAtPoint`: families on the charts.
* `SatakeTheory.CoarseFunctor.hasCartesianInjections_torsor_poleValue`: the stack.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.PoleChart
open AlgebraicGeometry (Spec)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Frames

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {T U U' : LocallyTrivialTorsor k H}
  {ξ : T.torsor.A →ₐ[k] T.base}

/-- A section of a torsor gives one of each torsor that it maps to. -/
theorem exists_section_of_hom (hξ : ∀ b, ξ (algebraMap T.base T.torsor.A b) = b) (t : T ⟶ U) :
    ∃ e : U.torsor.A →ₐ[k] U.base, (∀ a, e (t.map.toAlgHom a) = t.base.hom (ξ a)) ∧
      ∀ b, e (algebraMap U.base U.torsor.A b) = b := by
  obtain ⟨e, ⟨h₁, h₂⟩, -⟩ := t.map.existsUnique_algHom (t.base.hom.comp ξ) (AlgHom.id k U.base)
    fun b => congrArg t.base.hom (hξ b)
  exact ⟨e, DFunLike.congr_fun h₁, DFunLike.congr_fun h₂⟩

/-- Sections given by one section correspond. -/
theorem section_comp_hom (t : T ⟶ U) (g : U ⟶ U') {e : U.torsor.A →ₐ[k] U.base}
    (he : ∀ a, e (t.map.toAlgHom a) = t.base.hom (ξ a))
    (hb : ∀ b, e (algebraMap U.base U.torsor.A b) = b) {e' : U'.torsor.A →ₐ[k] U'.base}
    (he' : ∀ a, e' ((t ≫ g).map.toAlgHom a) = (t ≫ g).base.hom (ξ a))
    (hb' : ∀ b, e' (algebraMap U'.base U'.torsor.A b) = b) (a : U.torsor.A) :
    e' (g.map.toAlgHom a) = g.base.hom (e a) := by
  refine DFunLike.congr_fun (f := e'.comp g.map.toAlgHom) (g := g.base.hom.comp e)
    (t.map.algHom_ext (fun c => ?_) fun b => ?_) a
  · exact (he' c).trans (congrArg g.base.hom (he c).symm)
  · exact (congrArg e' (g.map.map_algebraMap b)).trans
      ((hb' _).trans (congrArg g.base.hom (hb b).symm))

end Frames

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} {P : PoleChart X}

/-- **Maps of framed families with a connection descend along injections.** -/
theorem exists_map_of_torsorsAtPoint (hP : P.IsAdapted) (x : P.C.A₁ →ₐ[k] k)
    {T : LocallyTrivialTorsor k H} {ξ : T.torsor.A →ₐ[k] T.base}
    (hξ : ∀ b, ξ (algebraMap T.base T.torsor.A b) = b) {a a' b : PoleFamily H P}
    (t : T ⟶ (torsorsAtPoint H P x).obj a) (t' : T ⟶ (torsorsAtPoint H P x).obj a')
    (u : a ⟶ b) (u' : a' ⟶ b) (β : a.family.base ⟶ a'.family.base)
    (h : t ≫ (torsorsAtPoint H P x).map u = t' ≫ (torsorsAtPoint H P x).map u')
    (hβ : β ≫ u'.map.base = u.map.base) (hu' : Function.Injective u'.map.base.hom) :
    ∃ θ : a ⟶ a', θ.map.base = β ∧ θ ≫ u' = u ∧ t ≫ (torsorsAtPoint H P x).map θ = t' := by
  let Γ := torsorsAtPoint H P x
  let ν := LanglandsSpectral.LocallyTrivialTorsor.toPushDiagram (chartTorsors H P)
    (evaluationAtPoint H P x)
  obtain ⟨e, he, heb⟩ := exists_section_of_hom hξ t
  obtain ⟨e', he', heb'⟩ := exists_section_of_hom hξ t'
  obtain ⟨e'', he'', heb''⟩ := exists_section_of_hom hξ (t ≫ Γ.map u)
  have key := section_comp_hom t (Γ.map u) he heb he'' heb''
  have key' := section_comp_hom t' (Γ.map u') he' heb' (h ▸ he'') heb''
  let f : ∀ c : PoleFamily H P, c.family.family.P₁.A →ₐ[k] (Γ.obj c).torsor.A := fun c =>
    (ν.app c).map.toAlgHom
  have hf : ∀ {c d : PoleFamily H P} (m : c ⟶ d) (p : c.family.family.P₁.A),
      f d (m.map.map.map₁ p) = (Γ.map m).map.toAlgHom (f c p) := fun m p =>
    DFunLike.congr_fun (congrArg (fun g => g.map.toAlgHom) (ν.naturality m)) p
  obtain ⟨θ, hθ, hθu⟩ := exists_map_of_frame hP x u u' β hβ hu' (e.comp (f a)) (e'.comp (f a'))
    (e''.comp (f b)) (fun r g => (congrArg e'' ((ν.app b).map.map_algebraMap _)).trans (heb'' _))
    (fun p => (congrArg e'' (hf u p)).trans (key _))
    (fun p => (congrArg e'' (hf u' p)).trans (key' _))
  refine ⟨θ, hθ, hθu, ?_⟩
  have hc : (t ≫ Γ.map θ) ≫ Γ.map u' = t' ≫ Γ.map u' := by
    rw [Category.assoc, ← Γ.map_comp, hθu, h]
  refine LocallyTrivialTorsor.Hom.ext (CommAlgCat.hom_ext (AlgHom.ext fun c => hu' ?_))
    (AlgHom.ext fun p => (Γ.map u').map.injective hu' ?_)
  · exact DFunLike.congr_fun (congrArg (fun g => g.base.hom) hc) c
  · exact DFunLike.congr_fun (congrArg (fun g => g.map.toAlgHom) hc) p

section

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H]

/-- A torsor over an algebraically closed field has a section. -/
theorem exists_section_of_iso {T : LocallyTrivialTorsor k H} (e : T.base ≅ CommAlgCat.of k k) :
    ∃ ξ : T.torsor.A →ₐ[k] T.base, ∀ b, ξ (algebraMap T.base T.torsor.A b) = b := by
  have hb : Function.Bijective e.inv.hom := ConcreteCategory.bijective_of_isIso e.inv
  have : Nontrivial T.base := hb.1.nontrivial
  have := T.torsor.isTorsor.faithfullyFlat
  have := T.torsor.isTorsor.smooth
  have : Nontrivial T.torsor.A := (FaithfulSMul.algebraMap_injective T.base T.torsor.A).nontrivial
  have : Algebra.FiniteType k T.base := Algebra.FiniteType.of_surjective e.inv.hom hb.2
  have : Algebra.FiniteType k T.torsor.A := Algebra.FiniteType.trans (S := T.base) ‹_› inferInstance
  obtain ⟨z⟩ := LanglandsTheory.exists_algHom_of_finiteType (k := k) (B := T.torsor.A)
  refine ⟨(Algebra.ofId k T.base).comp z, fun b => ?_⟩
  obtain ⟨c, rfl⟩ := hb.2 b
  rw [show e.inv.hom c = algebraMap k T.base c from e.inv.hom.commutes c,
    ← IsScalarTower.algebraMap_apply]
  exact congrArg (algebraMap k T.base) (z.commutes c)

variable [CharZero k] {X : Over (Spec (CommRingCat.of k))} {P : PoleChart X}

/-- **Bundles with a connection with poles and a frame at a point** have cartesian injections. -/
theorem hasCartesianInjections_torsor_poleValue (hP : P.IsAdapted) {BG : Prestack k}
    (η : classifyingPoints k H ⟶ BG.obj)
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (x : P.C.A₁ →ₐ[k] k)
    {σ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ diagramSupport P.poleDiagram}
    (hσ : ∀ {f : (connectionFamilies H P (𝟭 PoleVertex.{u})).animatedPoints ⟶
      (P.poleStack BG).obj}, IsDiagramFamily P.poleDiagram
        (ConnectionFamily.forget H P _ ⋙ ChartFamily.algebra H P.C) ψ (poleTorsors H P) f →
      AreNaturallyEquivalentOver BG.obj.hom (f ≫ mappingFibration.evalSection σ BG.obj).left
        (nerveMap (torsorsAtPoint H P x) ≫ ψ.left))
    {ι : Type (u + 1)} (u : ι → (P.bundleStack BG).points _⦋0⦌) :
    HasCartesianInjections (torsor η (poleValue P BG u σ)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (P.poleStack BG).property
  obtain ⟨f, hf, hfw, -⟩ := PoleChart.exists_poleDictionary P ψ hψ
  let Φ : (connectionFamilies H P (𝟭 PoleVertex.{u})).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.torsors k H).toBasedCategory := { toFunctor := torsorsAtPoint H P x }
  let i : P.openPole BG u ⟶ P.poleStack BG := ObjectProperty.homMk (coveredPartι _ u)
  let v : P.poleStack BG ⟶ BG := ObjectProperty.homMk (mappingFibration.evalSection σ BG.obj)
  let b : DiscretePoint BG.proj := discreteImage η
    (⟨CommAlgCat.of k k, PUnit.unit⟩ : (ClassicalPrestack.classifying (affineGroupFunctor k H)).obj)
  obtain ⟨T, s, hs, hsT, ⟨e⟩⟩ := exists_isStronglyInitial_imagePoint ψ hψ b
  obtain ⟨ξ, hξ⟩ := exists_section_of_iso (T := T) e
  exact @hasCartesianInjections_strictPullback_of_dictionary _ _ _ _ _ _ _ _ _ i
    (isFullyFaithful_fullSubcomplex_ι _) v Φ ψ f hψ hfw (hσ hf) _
    (pointSlice.leftFibrations_points BG _) T s hs hsT
    fun t t' m m' β h hβ hm' => exists_map_of_torsorsAtPoint hP x hξ t t' m m' β h hβ hm'

end

end SatakeTheory.CoarseFunctor

end
