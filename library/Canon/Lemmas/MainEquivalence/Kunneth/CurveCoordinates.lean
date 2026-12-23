import Canon.Lemmas.LanglandsTheory.Hecke.CurveFibres
import Canon.Lemmas.MainEquivalence.Isogeny.AlgebraData
import Canon.Lemmas.MainEquivalence.Kunneth.RootedBundles
import Canon.Lemmas.MainEquivalence.Kunneth.RootedCurveBundles

/-!
# Chains of modifications on the curve with a point of affine space

Let a bundle of a second group on the curve depend on a point of affine space.  Then chains of
modifications on the curve with roots and a point of affine space over their algebra give chains
for the second group, over the same operations and algebras.

## Main definitions

* `MainEquivalence.curveCoordinates L n`: the points of affine space over the algebra of a chain on
  the curve.
* `MainEquivalence.curveBundleFunctor`: the chains that belong to a chain on the curve and a point
  of affine space.

## Main results

* `MainEquivalence.exists_lift_elements`, `MainEquivalence.existsUnique_factor_elements`: objects
  with an element move as the objects do.
-/

noncomputable section

universe u v w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory.Hecke SatakeTheory.Tori

namespace MainEquivalence

section Elements

variable {C D : Type*} [Category* C] [Category* D] {p : C ⥤ D} (F : C ⥤ Type w)

/-- Objects with an element have images when the objects do. -/
theorem exists_lift_elements
    (hlift : ∀ (a : C) {d : D} (f : p.obj a ⟶ d), ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
    (a : F.Elements) {d : D} (f : (CategoryOfElements.π F ⋙ p).obj a ⟶ d) :
    ∃ (b : F.Elements) (φ : a ⟶ b), (CategoryOfElements.π F ⋙ p).IsHomLift f φ := by
  obtain ⟨b, φ, h⟩ := hlift a.1 f
  exact ⟨⟨b, F.map φ a.2⟩, ⟨φ, rfl⟩, IsHomLift.of_fac' _ _ _ rfl
    (@IsHomLift.codomain_eq _ _ _ _ p _ _ _ _ f φ h) (@IsHomLift.fac' _ _ _ _ p _ _ _ _ f φ h)⟩

/-- Maps of objects with an element are coCartesian when all maps of the objects are. -/
theorem existsUnique_factor_elements
    (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
      p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
    {a b c : F.Elements} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (CategoryOfElements.π F ⋙ p).obj b ⟶ (CategoryOfElements.π F ⋙ p).obj c)
    (h : (CategoryOfElements.π F ⋙ p).map φ ≫ w = (CategoryOfElements.π F ⋙ p).map g) :
    ∃! χ : b ⟶ c, (CategoryOfElements.π F ⋙ p).map χ = w ∧ φ ≫ χ = g := by
  obtain ⟨χ, ⟨h₁, h₂⟩, h₃⟩ := hfac φ.1 g.1 w h
  refine ⟨⟨χ, ?_⟩, ⟨h₁, CategoryOfElements.ext F _ _ h₂⟩, fun χ' h' => CategoryOfElements.ext F _ _
    (h₃ χ'.1 ⟨h'.1, congrArg Subtype.val h'.2⟩)⟩
  rw [← φ.2, ← Functor.map_comp_apply, h₂, g.2]

end Elements

section Curve

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [GrpObj G] (L : StackLine (bunStack X G)) (n : ℕ)

/-- The points of affine space over the algebra of a chain on the curve. -/
abbrev curveCoordinates : RootedGlobalChain.{u, u + 1} L ⥤ Type (u + 1) :=
  (rootedCurveBase L ⋙ CategoryTheory.Prod.snd _ _) ⋙ affineCoordinates k n

/-- The operation and the algebra of a chain on the curve with a point of affine space. -/
abbrev coordinateCurveBase :
    (curveCoordinates L n).Elements ⥤ ModuleOperation.{u + 1} × CommAlgCat.{u} k :=
  CategoryOfElements.π _ ⋙ rootedCurveBase L

end Curve

variable {k : Type u} [Field k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {R : CommAlgCat.{u} k} {𝓔 : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H₂) (X ⊗ testScheme R)}
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {n : ℕ} (e : MvPolynomial (Fin n) k ≃ₐ[k] R)

/-- The points of affine space of chains on the curve move along maps. -/
theorem affinePoint_curveElements {A B : (curveCoordinates L₁ n).Elements} (f : A ⟶ B) :
    affinePoint e A.2.down ≫ (RootedGlobalChain.Hom.chain f.1).map = affinePoint e B.2.down := by
  exact (affinePoint_comp e A.2.down _).trans (congrArg (affinePoint e) (congrArg ULift.down f.2))

/-- **The chains on the curve that belong to a chain and a point of affine space.** -/
def curveBundleFunctor (ℓ : LineExtension 𝓔 L₁ L₂) :
    (curveCoordinates L₁ n).Elements ⥤ RootedGlobalChain.{u, u + 1} L₂ where
  obj A := (curveBundles 𝓔 A.1.chain (affinePoint e A.2.down)).rootedChain ℓ
  map {A B} f := (curveBundles 𝓔 A.1.chain (affinePoint e A.2.down)).rootedMap ℓ
    (curveBundles 𝓔 B.1.chain (affinePoint e B.2.down)) f.1 (affinePoint_curveElements e f)
  map_id A := (curveBundles 𝓔 A.1.chain (affinePoint e A.2.down)).rootedMap_id ℓ _
  map_comp f g := CurveBundles.rootedMap_comp ℓ _ _ _ f.1 g.1 _ _ _

end MainEquivalence
