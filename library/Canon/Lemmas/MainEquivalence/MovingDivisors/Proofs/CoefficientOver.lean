import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FreeAtlas
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.InverseColours
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.RootedPushes
import Canon.MainEquivalence.LinePush

/-!
# Coefficients over an affine scheme

Sheaves on the bundles over an affine scheme `S`, with a square root of a line, have coefficients
over `S` for the bundles of a type over `S`. They do not depend on the free atlas of these bundles.
For inverse images of half-twisted crystals they are the coefficients of the crystals.

## Main definition

* `MainEquivalence.coefficientOver`: coefficients over `S`.

## Main results

* `MainEquivalence.nonempty_coefficientOver_iso`: they do not depend on the atlas.
* `MainEquivalence.nonempty_coefficientOver_iso_coefficient`: inverse images of half-twisted
  crystals.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsSpectral LanglandsStatement
open DerivedGeometry (ClassicalPrestack differentialOperators)
open DerivedGeometry.ClassicalPrestack
open LanglandsTheory.BunPicard (inducedFunctor)
open SatakeTheory.MainEquivalence SatakeTheory.CoarseFunctor

/-- A coefficient does not change along affine spaces. -/
theorem BunUnipotent.IsFreeExtension.nonempty_coefficient_iso_of_eq {k : Type u} [Field k]
    [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {Y : ClassicalPrestack k} {w c : Y.obj} [Algebra.Smooth k (Y.p.obj w)]
    [Algebra.Smooth k (Y.p.obj c)] {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S]
    (m : w ⟶ c) {n : ℕ} {x : Fin n → Y.p.obj c} (h : IsFreeExtension (Y.p.map m) x)
    {f : S →ₐ[k] Y.p.obj w} {f' : S →ₐ[k] Y.p.obj c} (hf : (Y.p.map m).hom.comp f = f')
    {ψ : Y.p.obj w} {ψ' : Y.p.obj c} (hψ : Y.p.map m ψ = ψ') :
    Nonempty (Joint.coefficient w f ψ ≅ Joint.coefficient c f' ψ') := by
  subst hf hψ
  exact h.nonempty_coefficient_iso m f ψ

namespace MainEquivalence

variable {k : Type u} [Field k] {X P M : Over (Spec (CommRingCat.of k))}
  [GrpObj P] [GrpObj M] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {j : P ⟶ hopfGroup k H} [IsMonHom j] {V : BunPoint X M}
  {S : CommAlgCat.{u} k}

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {L : StackLine (bunStack X (hopfGroup k H))}

/-- Maps of square roots, over an affine scheme. -/
def rootPointMap {Q Q' : (squareRootGerbe L).obj} (φ : Q ⟶ Q')
    {f : S ⟶ (squareRootGerbe L).p.obj Q} {f' : S ⟶ (squareRootGerbe L).p.obj Q'}
    (h : f ≫ (squareRootGerbe L).p.map φ = f') : rootPoint Q f ⟶ rootPoint Q' f' where
  point := ⟨φ.point, ⟨(squareRootGerbe L).p.map φ, h⟩,
    (Category.comp_id _).trans (Category.id_comp _).symm⟩
  root := φ.root
  root_smul := φ.root_smul
  span_range_root := φ.span_range_root
  map_square := φ.map_square

variable {R : BunPoint X P ⥤ (squareRootGerbe L).obj}
  (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)

/-- An affine space over the algebra of a bundle is one over that of its root. -/
theorem isFreeExtension_map_root {E E' : BunPoint X P} (m : E ⟶ E') {n : ℕ}
    {x : Fin n → E'.algebra} (h : BunUnipotent.IsFreeExtension m.map x) :
    BunUnipotent.IsFreeExtension ((squareRootGerbe L).p.map (R.map m))
      fun t => (i.inv.app E').map (x t) :=
  h.of_iso ((bunStack X (hopfGroup k H)).p.mapIso (i.app E).symm)
    ((bunStack X (hopfGroup k H)).p.mapIso (i.app E').symm)
      (congrArg BunPoint.Hom.map (i.inv.naturality m).symm)

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The coefficient over `S` of sheaves on bundles over `S` with a root, on an atlas of the bundles
of a type over `S`. -/
def coefficientOver [Algebra.Smooth k S] (f : S ⟶ V.algebra)
    (ψ : ∀ E : BundlesOfType X π V, E.right.algebra) (E : BundlesOfType X π V)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (R.obj E.right))] :
    sheafColours (squareRootGerbe (lineOver L S)).deRham ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k S)) :=
  have : Algebra.Smooth k ((squareRootGerbe (lineOver L S)).p.obj (rootOfType i f E)) := ‹_›
  colourCoefficient (rootOfType i f E) (rootMapOfType i f E)
    ((i.inv.app E.right).map (ψ E))

section Atlases

variable [Algebra.Smooth k S] (f : S ⟶ V.algebra)
  {ψ : ∀ E : BundlesOfType X π V, E.right.algebra}
  (hψ : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')

include hψ

/-- The coefficients on two bundles, if the algebra of one is an affine space over that of the
other one. -/
theorem nonempty_coefficientOver_iso_of_isFreeExtension {E E' : BundlesOfType X π V} (m : E ⟶ E')
    [hE : Algebra.Smooth k ((squareRootGerbe L).p.obj (R.obj E.right))]
    [hE' : Algebra.Smooth k ((squareRootGerbe L).p.obj (R.obj E'.right))] {n : ℕ}
    {x : Fin n → E'.right.algebra} (h : BunUnipotent.IsFreeExtension m.right.map x) :
    Nonempty (coefficientOver i f ψ E ≅ coefficientOver i f ψ E') := by
  have hm : (i.inv.app E.right).map ≫ (squareRootGerbe L).p.map (R.map m.right) =
      m.right.map ≫ (i.inv.app E'.right).map :=
    congrArg BunPoint.Hom.map (i.inv.naturality m.right).symm
  have h₁ : rootMapOfType i f E ≫ (squareRootGerbe L).p.map (R.map m.right) =
      rootMapOfType i f E' := by
    refine (Category.assoc _ _ _).trans (congrArg (f ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (E.hom.map ≫ ·) hm).trans ((Category.assoc _ _ _).symm.trans ?_))))
    exact congrArg (· ≫ (i.inv.app E'.right).map) (congrArg BunPoint.Hom.map (StructuredArrow.w m))
  have h₂ : (squareRootGerbe L).p.map (R.map m.right) ((i.inv.app E.right).map (ψ E)) =
      (i.inv.app E'.right).map (ψ E') :=
    (ConcreteCategory.congr_hom hm _).trans (congrArg (i.inv.app E'.right).map (hψ m))
  have : Algebra.Smooth k ((squareRootGerbe (lineOver L S)).p.obj (rootOfType i f E)) := hE
  have : Algebra.Smooth k ((squareRootGerbe (lineOver L S)).p.obj (rootOfType i f E')) := hE'
  obtain ⟨e⟩ := BunUnipotent.IsFreeExtension.nonempty_coefficient_iso_of_eq
    (Y := squareRootGerbe (lineOver L S)) (w := rootOfType i f E) (c := rootOfType i f E')
    (rootPointMap (R.map m.right) h₁) (isFreeExtension_map_root i m.right h)
    (congrArg CommAlgCat.Hom.hom h₁) h₂
  have := SatakeTheory.isEquivalence_toSheafColours (squareRootGerbe (lineOver L S)).deRham
  exact ⟨Functor.isoWhiskerLeft (toSheafColours (squareRootGerbe (lineOver L S)).deRham).inv e⟩

/-- **The coefficient over `S` does not depend on the free atlas.** -/
theorem nonempty_coefficientOver_iso
    {b b' : BundlesOfType X π V} [Algebra.Smooth k ((squareRootGerbe L).p.obj (R.obj b.right))]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (R.obj b'.right))]
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π V) b)
    (hb' : IsFreeAtlas (BundlesOfType.toAlgebra X π V) b') :
    Nonempty (coefficientOver i f ψ b ≅ coefficientOver i f ψ b') := by
  obtain ⟨c, hc, n, x, hx⟩ := hb b'
  obtain ⟨c', hc', n', x', hx'⟩ := hb' b
  let e : c'.pt ≅ c.pt := hc'.coconePointUniqueUpToIso (Limits.BinaryCofan.isColimitFlip hc)
  have he : c'.inl ≫ e.hom = c.inr :=
    hc'.comp_coconePointUniqueUpToIso_hom (Limits.BinaryCofan.isColimitFlip hc) ⟨.left⟩
  have hx'' := hx'.of_iso (.refl _) ((BundlesOfType.toAlgebra X π V).mapIso e)
    (j' := (BundlesOfType.toAlgebra X π V).map c.inr) (by
      rw [← he, Functor.map_comp]
      exact Category.id_comp _)
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj (R.obj c.pt.right)) :=
    (isFreeExtension_map_root i (E := b'.right) (E' := c.pt.right) c.inl.right hx).smooth_of_smooth
  obtain ⟨i₁⟩ := nonempty_coefficientOver_iso_of_isFreeExtension i f hψ (E := b) (E' := c.pt)
    c.inr hx''
  obtain ⟨i₂⟩ := nonempty_coefficientOver_iso_of_isFreeExtension i f hψ (E := b') (E' := c.pt)
    c.inl hx
  exact ⟨i₁ ≪≫ i₂.symm⟩

end Atlases

/-- **The coefficients of half-twisted crystals** are those of their inverse images over the base of
the type. -/
theorem nonempty_coefficientOver_iso_coefficient [Algebra.Smooth k V.algebra]
    {ψ : ∀ E : BundlesOfType X π V, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
    {b : BundlesOfType X π V} [hs : Algebra.Smooth k ((squareRootGerbe L).p.obj (R.obj b.right))] :
    haveI : Algebra.Smooth k ((squareRootGerbe L).p.obj
      ((CoefficientDatum.ofRoots i V ψ hψ).point.obj b)) := hs
    Nonempty ((ofHalfTwisted L ⋙ toSheafColours _ ⋙ colourPullback (deRhamMap (rootOver L))) ⋙
      coefficientOver i (𝟙 _) ψ b ≅ (CoefficientDatum.ofRoots i V ψ hψ).coefficient b) := by
  have : Algebra.Smooth k ((squareRootGerbe (lineOver L V.algebra)).p.obj
    (rootOfType i (𝟙 _) b)) := hs
  obtain ⟨e⟩ := nonempty_colourPullback_colourCoefficient_iso (S := V.algebra) (rootOver L)
    (x := rootOfType i (𝟙 _) b) (y := R.obj b.right) (𝟙 _) (φ := 𝟙 _)
    (hφ := IsHomLift.id rfl) Function.bijective_id
    (f := b.hom.map ≫ (i.inv.app b.right).map) (f' := 𝟙 _ ≫ b.hom.map ≫ (i.inv.app b.right).map)
    (Category.comp_id _) (ψ := (i.inv.app b.right).map (ψ b))
    (ψ' := (i.inv.app b.right).map (ψ b)) rfl
  have := SatakeTheory.isEquivalence_toSheafColours (squareRootGerbe L).deRham
  exact ⟨Functor.isoWhiskerLeft (ofHalfTwisted L ⋙ toSheafColours _) e ≪≫
    Functor.isoWhiskerLeft (ofHalfTwisted L) (Functor.isoWhiskerRight
      (toSheafColours (squareRootGerbe L).deRham).asEquivalence.unitIso.symm
        (Joint.coefficient (R.obj b.right) _ _))⟩

end MainEquivalence

end
