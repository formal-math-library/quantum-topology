import Canon.Lemmas.MainEquivalence.Atlas.CocycleAtlas
import Canon.Lemmas.MainEquivalence.Chart.GluedBaseChange
import Canon.Lemmas.MainEquivalence.Coefficients.ConstantType
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.ConstantCoefficient
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.GluedAtlas
import Canon.Lemmas.MainEquivalence.VacuumFibre.SimpleCoordinates
import Canon.MainEquivalence.LinePush
import Canon.MainEquivalence.MovedFrame

/-!
# Coefficients of constant types on glued bundles

The bundles for a Borel subgroup that are glued by root elements are a free atlas of the bundles of
a constant type. So the coefficient of a function on the bundles of this type is that of the atlas,
if the function is linear on glued bundles.

## Main results

* `LanglandsStatement.TorusFrame.GluedAtlas.exists_isFreeAtlas`
* `LanglandsStatement.TorusFrame.GluedAtlas.nonempty_ofRoots_coefficient_iso`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement TensorProduct
open LanglandsTheory.BunPicard MainEquivalence SatakeTheory.CoarseFunctor DerivedGeometry
open SatakeTheory.MainEquivalence (ofHalfTwisted)
open Module (Dual)

namespace LanglandsStatement.TorusFrame

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {L : StackLine (bunStack X P.ambientGroup)}
  {F : SchemeTorsor P.torusGroup X} {w : TorusFrame F}
  {ι Y : Type u} [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {n : ℕ} {i : Fin n → ι}
  {f : Fin n → w.curve.A}

/-- Bundles glued by functions that span the cohomology are a free atlas. -/
theorem GluedAtlas.isFreeAtlas [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hG : IsReductive k H) (hD : D.torus = P.torus) (h : w.IsSpanning D i f)
    (A : w.GluedAtlas D i f L) : IsFreeAtlas (bunUnipotentStack P X F).p A.point := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨N, hN⟩ := exists_coproduct_gluing hG hD h.root_mem h.span_sup_coboundaries
  intro b
  obtain ⟨d, m₁, m₀, y, hy, h⟩ := hN A.bijective_aeval A.isGluedBy b
  exact ⟨.mk m₁ m₀, Limits.BinaryCofan.IsColimit.mk _ (fun f₁ f₀ => (h f₁ f₀).choose)
    (fun f₁ f₀ => (h f₁ f₀).choose_spec.1.1) (fun f₁ f₀ => (h f₁ f₀).choose_spec.1.2)
    fun f₁ f₀ t h₁ h₀ => (h f₁ f₀).choose_spec.2 t ⟨h₁, h₀⟩, N, y, hy⟩

variable {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hinj : Function.Injective P.productHom)
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) {l : ι → Dual k w.curve.A}

/-- A function on the bundles of constant type that is linear on glued bundles is the character of
an atlas of these. -/
theorem GluedAtlas.map_eq_character (A : w.GluedAtlas D i f L)
    {ψ : ∀ E : BundlesOfType X (groupMap r) (constantType F), E.right.algebra}
    (hl : ∀ (E : BundlesOfType X (groupMap r) (constantType F)) (x : Fin n → E.right.algebra),
      w.IsGluedBy (constantTypePoint hinj hr F E) (w.gluing D i f x) →
        ψ E = ∑ t, l (i t) (f t) • x t)
    {E : BundlesOfType X (groupMap r) (constantType F)}
    (e : constantTypePoint hinj hr F E ≅ A.point) :
    e.hom.borel.map (ψ E) = A.character l := by
  have := A.isGluedBy.of_hom e.inv
  rw [pointsMap_gluing] at this
  refine (congrArg e.hom.borel.map (hl E _ this)).trans ((map_sum e.hom.borel.map.hom _ _).trans
    (Finset.sum_congr rfl fun t _ ↦ (map_smul e.hom.borel.map.hom _ _).trans
      (congrArg (_ • ·) ?_)))
  exact ConcreteCategory.congr_hom (congrArg (fun m : A.point ⟶ A.point ↦ m.borel.map)
    e.inv_hom_id) (A.coord t)

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
  (hD : D.torus = P.torus)

variable {V : BunPoint X P.torusGroup} (m : V ⟶ constantType F) [IsIso m]

include hG hD in
/-- Glued bundles as a free atlas of the bundles of a constant type. -/
theorem GluedAtlas.exists_isFreeAtlas (h : w.IsSpanning D i f) (A : w.GluedAtlas D i f L) :
    ∃ E : BundlesOfType X (groupMap r) (constantType F),
      IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) V) ((StructuredArrow.map m).obj E) ∧
        Nonempty (constantTypePoint hinj hr F E ≅ A.point) := by
  let Φ := constantTypeFunctor hinj hr F
  have : Φ.IsEquivalence := isEquivalence_constantTypeFunctor hinj hr F
  have hE : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) (constantType F))
      (Φ.inv.obj A.point) := IsFreeAtlas.map_of_isEquivalence (F := Φ.inv)
    (show Φ.inv ⋙ BundlesOfType.toAlgebra X (groupMap r) (constantType F) ≅
      (bunUnipotentStack P X F).p from Functor.isoWhiskerRight Φ.asEquivalence.counitIso
        (bunUnipotentStack P X F).p) (A.isFreeAtlas hG hD h)
  let Ψ := StructuredArrow.mapIso (T := LanglandsTheory.BunPicard.inducedFunctor X (groupMap r))
    (asIso m).symm
  exact ⟨Φ.inv.obj A.point, IsFreeAtlas.map_of_isEquivalence (F := Ψ.functor)
    (show Ψ.functor ⋙ BundlesOfType.toAlgebra X (groupMap r) V ≅
      BundlesOfType.toAlgebra X (groupMap r) (constantType F) from Iso.refl _) hE,
    ⟨Φ.asEquivalence.counitIso.app A.point⟩⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

include hG hD in
/-- **The coefficient of a constant type** is that of an atlas of glued bundles, if the function on
the bundles is linear on these. -/
theorem GluedAtlas.nonempty_ofRoots_coefficient_iso (h : w.IsSpanning D i f)
    (A : w.GluedAtlas D i f L) {T : SchemeTorsor P.torusGroup
      (X ⊗ (algSpec (.of k)).obj (Opposite.op (CommAlgCat.of k k)))}
    (m : ⟨.of k k, T⟩ ⟶ constantType F) [IsIso m]
    {rt : BunPoint X P.borelGroup ⥤ (squareRootGerbe L).obj}
    (j : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.borelInclusion)
    {ψ : ∀ E : BundlesOfType X (groupMap r) ⟨.of k k, T⟩, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X (groupMap r) ⟨.of k k, T⟩} (m : E ⟶ E'),
      m.right.map (ψ E) = ψ E')
    (hl : ∀ (E : BundlesOfType X (groupMap r) (constantType F)) (x : Fin n → E.right.algebra),
      w.IsGluedBy (constantTypePoint hinj hr F E) (w.gluing D i f x) →
        ψ ((StructuredArrow.map m).obj E) = ∑ t, l (i t) (f t) • x t)
    {b : BundlesOfType X (groupMap r) ⟨.of k k, T⟩} [Algebra.Smooth k
      ((squareRootGerbe L).p.obj ((CoefficientDatum.ofRoots j ⟨.of k k, T⟩ ψ hψ).point.obj b))]
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) ⟨.of k k, T⟩) b) :
    Nonempty ((CoefficientDatum.ofRoots j ⟨.of k k, T⟩ ψ hψ).coefficient b ≅
      A.coefficient l) := by
  refine (A.exists_isFreeAtlas hinj hr hG hD m h).elim fun E hE ↦ hE.2.elim fun e ↦ ?_
  have hψE := A.map_eq_character hinj hr (ψ := fun E ↦ ψ ((StructuredArrow.map m).obj E)) hl e
  let Δ := CoefficientDatum.ofRoots j ⟨.of k k, T⟩ ψ hψ
  let σ : E.right.algebra ≅ CommAlgCat.of k (MvPolynomial (Fin n) k) :=
    (bunUnipotentStack P X F).p.mapIso e ≪≫
      CommAlgCat.isoMk (AlgEquiv.ofBijective _ A.bijective_aeval).symm
  let θ : (Δ.point.obj ((StructuredArrow.map m).obj E)).point ≅ A.rootPoint.point :=
    j.app E.right ≪≫ (bunUnipotentToBunGroup P X F).toFunctor.mapIso e
  have hθ : Δ.toPoint ((StructuredArrow.map m).obj E) ≫ θ.hom.map = e.hom.borel.map := by
    refine Eq.trans ?_ e.hom.group_map
    exact congrArg BunPoint.Hom.map (Iso.inv_hom_id_assoc (j.app E.right) e.hom.group)
  have hs : Algebra.Smooth k ((bunStack X P.ambientGroup).p.obj A.rootPoint.point) :=
    A.smooth_rootPoint
  have : Algebra.Smooth k
      ((squareRootGerbe L).p.obj (Δ.point.obj ((StructuredArrow.map m).obj E))) :=
    .of_equiv (CommAlgCat.algEquivOfIso ((bunStack X P.ambientGroup).p.mapIso θ)).symm
  exact ⟨(Δ.nonempty_coefficient_iso hb hE.1).some ≪≫ (Δ.nonempty_coefficient_iso_joint
    ((StructuredArrow.map m).obj E) σ (Q := A.rootPoint) θ (f := Algebra.ofId k _)
      (AlgHom.ext fun t ↦ AlgHom.commutes _ t)
      ((ConcreteCategory.congr_hom hθ (ψ ((StructuredArrow.map m).obj E))).trans hψE)).some⟩

end LanglandsStatement.TorusFrame

end
