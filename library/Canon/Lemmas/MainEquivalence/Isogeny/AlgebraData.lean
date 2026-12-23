import Canon.LanglandsStatement.GlobalAutomorphicFamily
import Canon.Lemmas.SatakeTheory.Existence.Framed.ConstantElements
import Canon.Lemmas.SatakeTheory.Existence.Middle.ConstantClasses
import Canon.Lemmas.SatakeTheory.Existence.Middle.Transport

/-!
# Chains of modifications with a datum over the algebra

A space over the Hecke spaces is a datum over the algebras when its points move along maps and are
constant along the paths on which the algebra is.  An example is a point of affine space over the
algebra of a chain.

## Main definitions

* `MainEquivalence.IsAlgebraDatum g a`: data over the algebras.
* `MainEquivalence.globalCoordinateSpace χ hχ n`: the global Hecke spaces times affine space.
* `MainEquivalence.globalDatumSheaves g`: the sheaves on a space over the global Hecke spaces, with
  `MainEquivalence.globalDatumSheaves.fromChains g`, the pullback.

## Main results

* `MainEquivalence.isAlgebraDatum_globalCoordinateSpace`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SatakeTheory CartesianMonoidalCategory ClassicalLanglands

noncomputable section

namespace MainEquivalence

/-- **Data over the algebras**: spaces over `W` whose points move along maps and are constant along
the paths on which the algebra is. -/
structure IsAlgebraDatum {M W B : SSet.{u}} (g : M ⟶ W) (a : W ⟶ B) : Prop where
  /-- Points move along maps. -/
  leftFibrations : SSet.leftFibrations g
  /-- The space is constant where the algebra is. -/
  isConstantAlong ⦃K : SSet.{u}⦄ (t : K ⊗ Δ[1] ⟶ W) (b : K ⟶ B) :
    t ≫ a = fst _ _ ≫ b → IsConstantAlong g t

/-- They are constant over all maps of operations. -/
theorem IsAlgebraDatum.isConstantOver {M W B : SSet.{u}} {O : Type u} [Category.{0} O]
    {π : O ⥤ FinPtd.{u}} {ω : W ⟶ nerve (Operation π)} {g : M ⟶ W} {a : W ⟶ B}
    (hg : IsAlgebraDatum g a) {ρ σ : Operation π} (f : ρ ⟶ σ) : IsConstantOver ω a g f :=
  fun _ t b _ hb => hg.isConstantAlong t b hb

section Elements

variable {k : Type u} [CommRing k] {W : SSet.{u + 1}} {C : Type (u + 1)} [Category.{u} C]

/-- Where the algebra of a chain is constant, it moves by isomorphisms. -/
theorem isIso_map_homotopyEdge {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
    {p : C ⥤ CommAlgCat.{u} k} (hc : c ≫ nerveMap p = a ≫ animatedAlgebras.reducedPiZero k)
    {K : SSet.{u + 1}} {t : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ W} {b : K ⟶ animatedAlgebras k}
    (hb : t ≫ a = fst _ _ ≫ b) (y : K _⦋0⦌) :
    IsIso (p.map (c.app _ (homotopyEdge t y).edge : ComposableArrows C 1).hom) := by
  have h₂ : a.app _ (homotopyEdge t y).edge = (animatedAlgebras k).σ 0 (b.app _ y) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hb (op ⦋1⦌)) _).trans
      (NatTrans.naturality_apply b (SimplexCategory.σ 0).op y)
  have e := NatTrans.naturality_apply (animatedAlgebras.reducedPiZero k) (SimplexCategory.σ 0).op
    (b.app _ y)
  have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋1⦌)) (homotopyEdge t y).edge
  let P : ComposableArrows (CommAlgCat.{u} k) 1 → Prop := fun d => IsIso d.hom
  have h₄ : P ((nerveMap p).app _ (c.app _ (homotopyEdge t y).edge)) := (congrArg P (h₃.trans
    ((congrArg ((animatedAlgebras.reducedPiZero k).app _) h₂).trans e))).mpr (isIso_hom_σ _)
  exact h₄

/-- Functors of chains that see only the algebra are data over the algebras. -/
theorem isAlgebraDatum_nerveElements {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
    {p : C ⥤ CommAlgCat.{u} k} (hc : c ≫ nerveMap p = a ≫ animatedAlgebras.reducedPiZero k)
    {F : C ⥤ Type (u + 1)}
    (hF : ∀ {x y : C} (f : x ⟶ y), IsIso (p.map f) → Function.Bijective (F.map f)) :
    IsAlgebraDatum (nerveElements c F).hom a :=
  ⟨leftFibrations_elementsOver _ _, fun _ _ _ hb => isConstantAlong_nerveElements fun y =>
    hF _ (isIso_map_homotopyEdge hc hb y)⟩

end Elements

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (n : ℕ)

variable (k) in
/-- The points of affine space over an algebra. -/
def affineCoordinates : CommAlgCat.{u} k ⥤ Type (u + 1) where
  obj A := ULift.{u + 1} (Fin n → A)
  map f := ↾fun z => ULift.up fun i => f.hom (z.down i)

/-- The points of affine space over the algebra of a chain. -/
def globalCoordinates : HeckeChain χ hχ ⥤ Type (u + 1) :=
  (HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.snd _ _) ⋙ affineCoordinates k n

/-- **The global Hecke spaces times affine space.** -/
abbrev globalCoordinateSpace : Over (globalAutomorphicPoints χ hχ).left :=
  nerveElements (globalAutomorphicPoints.toChains χ hχ) (globalCoordinates χ hχ n)

/-- **A point of affine space is a datum over the algebras.** -/
theorem isAlgebraDatum_globalCoordinateSpace : IsAlgebraDatum (globalCoordinateSpace χ hχ n).hom
    (globalAutomorphicPoints.toAlgebras χ hχ) := by
  refine isAlgebraDatum_nerveElements
    (p := HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.snd _ _) ?_ fun f hf => ?_
  · have h : globalAutomorphicPoints.toChains χ hχ ≫ nerveMap (HeckeChain.toBase χ hχ) =
        (globalAutomorphicPoints χ hχ).hom ≫ reducedHeckeChains := pullback.condition.symm
    exact congrArg (· ≫ nerveMap (CategoryTheory.Prod.snd _ (CommAlgCat.{u} k))) h
  · have : IsIso ((HeckeChain.toBase χ hχ).map f).2 := hf
    have hbij : Function.Bijective ((HeckeChain.toBase χ hχ).map f).2.hom :=
      ConcreteCategory.bijective_of_isIso (((HeckeChain.toBase χ hχ).map f).2)
    refine ⟨fun v v' h => ULift.ext _ _ (funext fun i => hbij.1
      (congrFun (congrArg ULift.down h) i)), fun v => ?_⟩
    choose w hw using fun i => hbij.2 (v.down i)
    exact ⟨⟨w⟩, ULift.ext _ _ (funext hw)⟩

section Sheaves

variable [CharZero k] {χ hχ} {M : SSet.{u + 1}} (g : M ⟶ (globalAutomorphicPoints χ hχ).left)

/-- The operations of the dg points of a space over the global Hecke spaces. -/
abbrev globalDatumOperations :
    dgPointsOver (g ≫ globalAutomorphicPoints.toAlgebras χ hχ) ⟶ nerve HeckeOperation.{u} :=
  pullback.fst _ _ ≫ g ≫ globalAutomorphicPoints.toOperation χ hχ

/-- The dg algebras of these points. -/
abbrev globalDatumAlgebras :
    dgPointsOver (g ≫ globalAutomorphicPoints.toAlgebras χ hχ) ⟶ DGAlgebra k :=
  pullback.snd _ _

/-- **The sheaves on a space over the global Hecke spaces**, over the operators. -/
abbrev globalDatumSheaves : SSet.{u + 1} :=
  correspondenceFamily (globalDatumOperations g) (globalDatumAlgebras g) (moduleFamilyProj k)

/-- They lie over the operators. -/
abbrev globalDatumSheaves.proj : globalDatumSheaves g ⟶ nerve HeckeActionOperad.{u + 1} :=
  correspondenceFamily.proj _ _ _

omit [CharZero k] in
theorem dgPointsOverMap_globalOperations :
    dgPointsOverMap g rfl ≫ globalOperations χ hχ = globalDatumOperations g := by
  rw [dgPointsOverMap, pullback.lift_fst_assoc, Category.assoc]

/-- **Pullback of sheaves on the global Hecke spaces.** -/
def globalDatumSheaves.fromChains : globalHeckeSheaves χ hχ ⟶ globalDatumSheaves g :=
  correspondenceFamily.pullback (moduleFamilyProj k) (dgPointsOverMap g rfl)
    (dgPointsOverMap_globalOperations g) (pullback.lift_snd _ _ _)

end Sheaves

end MainEquivalence

end
