import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.ComparedRoots

/-!
# Half-twisted crystals and isometries of charts

Two choices of an atlas of half forms and an invariant form give quadratic forms on the adjoint
sections of a chain off its point.  Isometries of these forms over the maps of chains, which are
compatible with the isometries of the charts of each choice, compare the canonical roots.  So the
half-twisted crystals agree.

## Main definitions and results

* `SatakeTheory.ChartIsometries`: these isometries.
* `SatakeTheory.ChartIsometries.nonempty_rootedCrystals_iso`: the half-twisted crystals agree.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation (Label)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 𝒜' : HalfFormAtlas X)
  (F F' : AdjointForm k H)

/-- Isometries over maps of chains, from the sections with the forms of the charts of one choice to
those with the forms of another. -/
structure ChartIsometries where
  /-- The isometry for two charts. -/
  toSpinorMap ⦃A B : ChainPoint.{u, u + 1} X (hopfGroup k H)⦄ [Subsingleton (Label A.operation)]
    [Subsingleton (Label B.operation)] ⦃i : 𝒜.Chart⦄ ⦃j : 𝒜'.Chart⦄ (h : IsSpinorChart 𝒜 F A i)
    (h' : IsSpinorChart 𝒜' F' B j) (f : ChainPoint.Hom A B) :
      SpinorMap (h.toSpinorSpace hH) (h'.toSpinorSpace hH) f
  /-- Isometries of charts may come first. -/
  map_map_left ⦃A B C : ChainPoint.{u, u + 1} X (hopfGroup k H)⦄ [Subsingleton (Label A.operation)]
    [Subsingleton (Label B.operation)] [Subsingleton (Label C.operation)] ⦃i i' : 𝒜.Chart⦄
    ⦃j : 𝒜'.Chart⦄ (h : IsSpinorChart 𝒜 F A i) (h' : IsSpinorChart 𝒜 F B i')
    (h'' : IsSpinorChart 𝒜' F' C j) (f : ChainPoint.Hom A B) (g : ChainPoint.Hom B C) (x) :
      (toSpinorMap h' h'' g).map ((h.toSpinorMap hH h' f).map x) =
        (toSpinorMap h h'' (ChainPoint.Hom.comp f g)).map x
  /-- Isometries of charts may come last. -/
  map_map_right ⦃A B C : ChainPoint.{u, u + 1} X (hopfGroup k H)⦄
    [Subsingleton (Label A.operation)] [Subsingleton (Label B.operation)]
    [Subsingleton (Label C.operation)] ⦃i : 𝒜.Chart⦄ ⦃j j' : 𝒜'.Chart⦄
    (h : IsSpinorChart 𝒜 F A i) (h' : IsSpinorChart 𝒜' F' B j)
    (h'' : IsSpinorChart 𝒜' F' C j') (f : ChainPoint.Hom A B) (g : ChainPoint.Hom B C) (x) :
      (h'.toSpinorMap hH h'' g).map ((toSpinorMap h h' f).map x) =
        (toSpinorMap h h'' (ChainPoint.Hom.comp f g)).map x

namespace ChartIsometries

variable {hH 𝒜 𝒜' F F'} (φ : ChartIsometries hH 𝒜 𝒜' F F')
  {A B : (hasSpinorChart 𝒜 F).FullSubcategory} {A' B' : (hasSpinorChart 𝒜' F').FullSubcategory}

variable (A A') in
/-- The map of the canonical roots. -/
def toRoots (f : A.obj ⟶ A'.obj) : (spinorRoot hH 𝒜 F).obj A ⟶ (spinorRoot hH 𝒜' F').obj A' :=
  have := A.property.choose_spec.subsingleton
  have := A'.property.choose_spec.subsingleton
  (φ.toSpinorMap A.property.choose_spec A'.property.choose_spec f).toRooted hH

theorem map_toRoots (f : A ⟶ B) (g : B.obj ⟶ B'.obj) :
    (spinorRoot hH 𝒜 F).map f ≫ φ.toRoots B B' g = φ.toRoots A B' (f.hom ≫ g) :=
  have := A.property.choose_spec.subsingleton
  have := B.property.choose_spec.subsingleton
  have := B'.property.choose_spec.subsingleton
  (SpinorMap.toRooted_comp hH _ (φ.map_map_left A.property.choose_spec B.property.choose_spec
    B'.property.choose_spec f.hom g)).symm

theorem toRoots_map (f : A.obj ⟶ A'.obj) (g : A' ⟶ B') :
    φ.toRoots A A' f ≫ (spinorRoot hH 𝒜' F').map g = φ.toRoots A B' (f ≫ g.hom) :=
  have := A.property.choose_spec.subsingleton
  have := A'.property.choose_spec.subsingleton
  have := B'.property.choose_spec.subsingleton
  (SpinorMap.toRooted_comp hH _ (φ.map_map_right A.property.choose_spec A'.property.choose_spec
    B'.property.choose_spec f g.hom)).symm

/-- The maps of the canonical roots on the chains with charts for both choices. -/
def rootsMap : ObjectProperty.ιOfLE (inf_le_left : hasSpinorCharts 𝒜 𝒜' F F' ≤ _) ⋙
    spinorRoot hH 𝒜 F ⟶ ObjectProperty.ιOfLE inf_le_right ⋙ spinorRoot hH 𝒜' F' where
  app A := φ.toRoots ((ObjectProperty.ιOfLE inf_le_left).obj A)
    ((ObjectProperty.ιOfLE inf_le_right).obj A) (𝟙 A.obj)
  naturality _ _ f :=
    (φ.map_toRoots ((ObjectProperty.ιOfLE inf_le_left).map f) _).trans ((congrArg _
      ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm)).trans
        (φ.toRoots_map _ ((ObjectProperty.ιOfLE inf_le_right).map f)).symm)

include φ in
/-- **The half-twisted crystals agree.** -/
theorem nonempty_rootedCrystals_iso {ρ : FactorisationOperation.{u + 1}} (hρ : HasOneLabel ρ)
    (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {I : Type} [Nonempty I]
    (c : I → ChainNode ρ) :
    Nonempty (rootedCrystals hH 𝒜 F hρ hL c ≅ rootedCrystals hH 𝒜' F' hρ hL c) :=
  SatakeTheory.nonempty_rootedCrystals_iso hL hH hρ c (τ := φ.rootsMap) fun _ => rfl

end ChartIsometries

end SatakeTheory

end
