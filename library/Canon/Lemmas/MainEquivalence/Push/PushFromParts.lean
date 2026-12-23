import Canon.Lemmas.MainEquivalence.Push.CoveredPush

/-!
# Reductions with a push, from frames on the parts of a cover

Maps out of a disjoint union of schemes over a base are families of maps, and may be compared on
the parts. So the frames from which `MainEquivalence.exists_pushMap_of_cover` constructs a reduction
with a push may be given on a family of pieces that cover the scheme together.

## Main definitions

* `MainEquivalence.overSum`: the disjoint union of a family of schemes over a base.

## Main results

* `MainEquivalence.exists_pushMap_of_parts`
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry
open LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace MainEquivalence

section Sums

variable {S : Scheme.{u}} {I : Type u} (W : I → Over S)

/-- The disjoint union of a family of schemes over a base. -/
def overSum : Over S :=
  Over.mk (Limits.Sigma.desc fun i => (W i).hom)

variable {W}

/-- Its parts. -/
def overSumPart (i : I) : W i ⟶ overSum W :=
  Over.homMk (Limits.Sigma.ι (fun i => (W i).left) i) (Limits.Sigma.ι_desc _ _)

/-- Maps from the disjoint union. -/
def overSumDesc {Z : Over S} (f : ∀ i, W i ⟶ Z) : overSum W ⟶ Z :=
  Over.homMk (Limits.Sigma.desc fun i => (f i).left) (Limits.Sigma.hom_ext _ _ fun i =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Z.hom) (Limits.Sigma.ι_desc _ i)).trans
      ((Over.w (f i)).trans (Limits.Sigma.ι_desc (fun i => (W i).hom) i).symm)))

/-- Their values on the parts. -/
theorem overSumPart_desc {Z : Over S} (f : ∀ i, W i ⟶ Z) (i : I) :
    overSumPart i ≫ overSumDesc f = f i :=
  Over.OverMorphism.ext (Limits.Sigma.ι_desc _ _)

/-- Maps from a scheme over the disjoint union are determined over the parts. -/
theorem overSum_hom_ext {V Z : Over S} (a : V ⟶ overSum W) {φ ψ : V ⟶ Z}
    (h : ∀ (i : I) {T : Over S} (b : T ⟶ V) (c : T ⟶ W i), b ≫ a = c ≫ overSumPart i →
      b ≫ φ = b ≫ ψ) : φ = ψ := by
  let 𝒰 := (sigmaOpenCover fun i => (W i).left).pullback₁ a.left
  refine Over.OverMorphism.ext (Scheme.Cover.hom_ext 𝒰 _ _ fun i => ?_)
  let p : 𝒰.X i ⟶ (W i).left := Limits.pullback.snd _ _
  have e : 𝒰.f i ≫ a.left = p ≫ (overSumPart (W := W) i).left := Limits.pullback.condition
  have hp : p ≫ (W i).hom = 𝒰.f i ≫ V.hom := by
    rw [← Over.w a, reassoc_of% e, Over.w]
  exact congrArg CommaMorphism.left (h i (Over.homMk (𝒰.f i) : Over.mk (𝒰.f i ≫ V.hom) ⟶ V)
    (Over.homMk p hp) (Over.OverMorphism.ext e))

/-- Maps from the disjoint union are determined on the parts. -/
theorem overSum_hom_ext_parts {Z : Over S} {φ ψ : overSum W ⟶ Z}
    (h : ∀ i, overSumPart i ≫ φ = overSumPart i ≫ ψ) : φ = ψ :=
  overSum_hom_ext (𝟙 _) fun i T b c e => by
    rw [Category.comp_id] at e
    rw [e, Category.assoc, Category.assoc, h]

end Sums

section Cover

variable {k : Type u} [CommRing k] {P G Y Y₀ U : Over (Spec (CommRingCat.of k))} [GrpObj P]
  [GrpObj G] [IsAffineHom P.hom] [Flat P.hom] [LocallyOfFinitePresentation P.hom]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] (j : P ⟶ G) [IsMonHom j]
  [IsClosedImmersion j.left] {c : Contraction P} {L : SchemeTorsor (lineUnits k) Y}
  {s : SectionOfLine L} {E : SchemeTorsor G Y} {F : SchemeTorsor P Y₀} {q : Y ⟶ Y₀} {v : U ⟶ Y}

/-- **Reductions with a push**, from corresponding frames on pieces that cover the scheme. -/
theorem exists_pushMap_of_parts [Mono v]
    (hv : ∀ {T : Over (Spec (CommRingCat.of k))} (l : T ⟶ L.tot) (u : T ⟶ lineUnits k),
      l ≫ s.toFun = u ≫ lineUnitsInclusion k → ∃ a, a ≫ v = l ≫ L.proj)
    (hs : HasRegularEquations ((lineZero k).comap s.toFun.left))
    (θ : MapOver (v ≫ q) (E.pullback v) (inducedAlong j F)) {I : Type u}
    {W : I → Over (Spec (CommRingCat.of k))} (w : ∀ i, W i ⟶ Y) (hw : ∀ i, Flat (w i).left)
    (hw' : ∀ i, LocallyOfFinitePresentation (w i).left)
    (hW : ⋃ i, Set.range (w i).left = Set.univ)
    (x : ∀ i, W i ⟶ E.tot) (hx : ∀ i, x i ≫ E.proj = w i) (y : ∀ i, W i ⟶ F.tot)
    (hy : ∀ i, y i ≫ F.proj = w i ≫ q) (l : ∀ i, W i ⟶ L.tot) (hl : ∀ i, l i ≫ L.proj = w i)
    (h : ∀ i {T : Over (Spec (CommRingCat.of k))} (a : T ⟶ W i) (u : T ⟶ lineUnits k)
      (z : T ⟶ (E.pullback v).tot), a ≫ l i ≫ s.toFun = u ≫ lineUnitsInclusion k →
        z ≫ E.pullbackFst v = a ≫ x i →
          z ≫ θ.hom = (lift (a ≫ y i) (u ≫ c.cocharacter) ≫ F.act) ≫ toInducedAlong j F) :
    ∃ (Q : SchemeTorsor P Y) (m : MapOver (𝟙 Y) (inducedAlong j Q) E) (p : PushMap c s Q q F),
      p.IsInducedFrom j m θ := by
  have : Flat (overSumDesc w).left :=
    have : IsZariskiLocalAtSource @Flat.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
    IsZariskiLocalAtSource.sigmaDesc (P := @Flat) hw
  have : LocallyOfFinitePresentation (overSumDesc w).left :=
    have : IsZariskiLocalAtSource @LocallyOfFinitePresentation.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource
    IsZariskiLocalAtSource.sigmaDesc (P := @LocallyOfFinitePresentation) hw'
  have : Surjective (overSumDesc w).left := Surjective.sigmaDesc_of_union_range_eq_univ hW
  have key {Z Z' : Over (Spec (CommRingCat.of k))} {a : ∀ i, W i ⟶ Z} {b : ∀ i, W i ⟶ Z'}
      {p : Z ⟶ Z'} (h : ∀ i, a i ≫ p = b i) : overSumDesc a ≫ p = overSumDesc b :=
    overSum_hom_ext_parts fun i => by
      rw [← Category.assoc, overSumPart_desc, overSumPart_desc, h]
  refine exists_pushMap_of_cover j hv hs θ (overSumDesc w) (overSumDesc x) (key hx) (overSumDesc y)
    ((key hy).trans (key fun i => rfl).symm) (overSumDesc l) (key hl) fun a u z h₁ h₂ =>
      overSum_hom_ext a fun i T b d e => ?_
  have e' {Z : Over (Spec (CommRingCat.of k))} (φ : ∀ i, W i ⟶ Z) :
      b ≫ a ≫ overSumDesc φ = d ≫ φ i := by
    rw [reassoc_of% e, overSumPart_desc]
  have h₃ := h i d (b ≫ u) (b ≫ z)
    (by rw [← reassoc_of% e' l, h₁, Category.assoc])
    (by rw [Category.assoc, h₂, e'])
  rw [← Category.assoc, h₃, ← e' y]
  simp only [Category.assoc, comp_lift_assoc]

end Cover

end MainEquivalence
