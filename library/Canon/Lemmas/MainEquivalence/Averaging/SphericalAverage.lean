import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageComposition
import Canon.Lemmas.LanglandsSatake.AmbientVariety
import Canon.Lemmas.LanglandsSatake.Convolution.LevelSchubert
import Canon.Lemmas.LanglandsSatake.DerivedCategory.ExactBifunctor
import Canon.Lemmas.LanglandsSatake.Exact.InvariancePush
import Canon.Lemmas.LanglandsSatake.Exact.RelativeDimension
import Canon.Lemmas.LanglandsSatake.Exact.SectionGeometry
import Canon.Lemmas.LanglandsSatake.Fibre.CutRestriction
import Canon.Lemmas.LanglandsSatake.HolonomicOperations
import Canon.Lemmas.MainEquivalence.Averaging.JetSquares

/-!
# The average of a complex under the arcs

Let `a (h, y) = h y` and `q (h, y) = y` be the action and the projection of the jets on the lattice
ambient.  The average of a holonomic complex `K` is `q_* a^* K`; if `K` vanishes off the affine
Grassmannian, its cohomology lies in the Satake category.

## Main results

* `SatakeTheory.MainEquivalence.isSatakeModule_homology_jetAverage`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSatake
  DerivedGeometry TensorProduct
open ClassicalLanglands.ProperComparison

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- A holonomic complex vanishes on an open as soon as its cohomology does. -/
theorem vanishesOn_of_isZeroOn_homology {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
    {T : SmoothVariety k} {U : T.obj.left.Opens} {A : Hol.{w} T}
    (hA : ∀ n, IsZeroOn ((DerivedCategory.homologyFunctor _ n).obj A.obj) U) :
    I.operations.vanishesOn T U A := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf T.obj)))
  have h : supportOutside U (differentialOperatorSheaf T.obj) A.obj :=
    isZero_of_isZero_homology fun n => (isZero_restrictModules_of_isZeroOn (hA n)).of_iso
      (((restrictModules U (differentialOperatorSheaf T.obj)).mapDerivedHomologyIso n).app A.obj)
  exact IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
    ((isZero_shriekPullback_openInclusion_iff T U A.property).2 h)

variable {T S S' : SmoothVariety k} (a p : S ⟶ T)
  {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf T.obj))}
  (hK : holonomicComplexes T.obj K)

include hK

/-- **An average is invariant.** Let `f` be a map which the maps `a'` and `p'` make the pullback of
`p` along `a` and along `p`. If `a' ≫ a = p' ≫ a`, the cohomology of `p_* a^* K` is invariant. -/
theorem isInvariantAlong_homology_average (d : ℕ)
    [SmoothOfRelativeDimension d (toSchemeHom a)] [SmoothOfRelativeDimension d (toSchemeHom p)]
    (f a' p' : S' ⟶ S)
    (ha : IsPullback (toSchemeHom a') (toSchemeHom f) (toSchemeHom p) (toSchemeHom a))
    (hp : IsPullback (toSchemeHom p') (toSchemeHom f) (toSchemeHom p) (toSchemeHom p))
    (h : a' ≫ a = p' ≫ a) (n : ℤ) :
    IsInvariantAlong a.hom p.hom ((DerivedCategory.homologyFunctor _ n).obj
      ((directImage p.hom).obj ((derivedInverseImage a.hom).obj K))) := by
  have := T.property.1
  have := S.property.1
  have := S'.property.1
  have : Smooth a.hom.left := SmoothOfRelativeDimension.smooth d (toSchemeHom a)
  obtain ⟨I⟩ := nonempty_holonomicInputs (k := k) holonomicPreservation.{w}
  let B : DerivedCategory.TStructure.t.bounded.FullSubcategory := ⟨K, hK.1⟩
  refine isInvariantAlong_homology_push I p f a p a' p' d ha hp
    ⟨_, holonomicComplexes_derivedInverseImage_of_smooth a.hom hK⟩ ⟨?_⟩ n
  exact (derivedInverseImageCompIso a'.hom a.hom).app B ≪≫
    eqToIso (congrArg (fun g : S' ⟶ T => (derivedInverseImage g.hom).obj K) h) ≪≫
      ((derivedInverseImageCompIso p'.hom a.hom).app B).symm

omit [IsAlgClosed k] in
/-- The inverse image of a complex along a smooth map vanishes on preimages. -/
theorem isZeroOn_homology_derivedInverseImage [Smooth (toSchemeHom a)] {U : T.obj.left.Opens}
    (hoff : ∀ n, IsZeroOn ((DerivedCategory.homologyFunctor _ n).obj K) U) (n : ℤ) :
    IsZeroOn ((DerivedCategory.homologyFunctor _ n).obj ((derivedInverseImage a.hom).obj K))
      (toSchemeHom a ⁻¹ᵁ U) := by
  have := T.property.1
  have := S.property.1
  have : Smooth a.hom.left := ‹Smooth (toSchemeHom a)›
  obtain ⟨e⟩ := nonempty_homology_derivedInverseImage_iso a hK n
  exact (isZeroOn_transferPullback a.hom (hK.2 n).1.1 (hoff n)).of_iso e.symm

/-- **The support of an average.** The cohomology of `p_* a^* K` vanishes on an open with one
preimage under `a` and `p` as soon as that of `K` does. -/
theorem isZeroOn_homology_average [Smooth (toSchemeHom a)] {U : T.obj.left.Opens}
    (hU : toSchemeHom a ⁻¹ᵁ U = toSchemeHom p ⁻¹ᵁ U)
    (hoff : ∀ n, IsZeroOn ((DerivedCategory.homologyFunctor _ n).obj K) U) (n : ℤ) :
    IsZeroOn ((DerivedCategory.homologyFunctor _ n).obj
      ((directImage p.hom).obj ((derivedInverseImage a.hom).obj K))) U := by
  have := T.property.1
  have := S.property.1
  have : Smooth a.hom.left := ‹Smooth (toSchemeHom a)›
  obtain ⟨I⟩ := nonempty_holonomicInputs (k := k) holonomicPreservation.{w}
  let A : Hol.{w} S := ⟨_, holonomicComplexes_derivedInverseImage_of_smooth a.hom hK⟩
  exact isZeroOn_homology_of_vanishesOn I (I.operations.vanishesOn_push p
    (vanishesOn_of_isZeroOn_homology I (A := A) fun i =>
      hU ▸ isZeroOn_homology_derivedInverseImage a hK hoff i)) n

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] (ρ : MatrixRealisation k H) (N : ℕ)

/-- The ambient over the jets as a smooth variety. -/
abbrev jetSource : SmoothVariety k :=
  ⟨familySource ρ (JetAlgebra k H (2 * N)) N,
    haveI := JetAlgebra.smooth k H (2 * N); smoothSeparated_familySource ρ _ N⟩

/-- The action of the jets on the ambient. -/
abbrev jetAct : jetSource ρ N ⟶ ambientVariety ρ N :=
  ObjectProperty.homMk (ρ.ambientAction N)

/-- The projection from the ambient over the jets. -/
abbrev jetProj : jetSource ρ N ⟶ ambientVariety ρ N :=
  ObjectProperty.homMk (ρ.ambientProjection N (JetAlgebra k H (2 * N)))

variable [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- The average of a complex on the ambient under the jets: the direct image along the projection
of the inverse image along the action. -/
def jetAverage :
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))) ⥤
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))) :=
  haveI := (jetSource ρ N).property.1
  derivedInverseImage (ρ.ambientAction N) ⋙
    directImage (ρ.ambientProjection N (JetAlgebra k H (2 * N)))

variable
  {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))}

omit [IsAlgClosed k] in
/-- The average of a complex by maps of smooth varieties. -/
theorem jetAverage_obj : haveI := (jetSource ρ N).property.1
    (jetAverage ρ N).obj K =
      (directImage (jetProj ρ N).hom).obj ((derivedInverseImage (jetAct ρ N).hom).obj K) := by
  have := (jetSource ρ N).property.1
  have h : jetAverage ρ N =
    derivedInverseImage (jetAct ρ N).hom ⋙ directImage (jetProj ρ N).hom := rfl
  exact (congrArg (fun F => F.obj K) h).trans (Functor.comp_obj _ _ _)

variable (hK : holonomicComplexes (ρ.latticeAmbient N k) K)

include hK

/-- The average of a holonomic complex is holonomic. -/
theorem holonomicComplexes_jetAverage :
    holonomicComplexes (ρ.latticeAmbient N k) ((jetAverage ρ N).obj K) := by
  have := (ambientVariety ρ N).property.1
  have := (jetSource ρ N).property.1
  have : Smooth (jetAct ρ N).hom.left := ρ.smooth_ambientAction N
  rw [jetAverage_obj]
  exact holonomicPreservation.push (jetProj ρ N) _
    (holonomicComplexes_derivedInverseImage_of_smooth (jetAct ρ N).hom hK)

variable [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X)
  (hoff : ∀ n, IsZeroOn ((DerivedCategory.homologyFunctor _ n).obj K)
    ⟨(closure (ρ.loopClosedPoint N '' {g | ρ.IsBounded N g}))ᶜ, isClosed_closure.isOpen_compl⟩)
  (n : ℤ)

include hG hoff

include P in
/-- The average of a complex on the affine Grassmannian vanishes off it. -/
theorem isZeroOn_homology_jetAverage :
    IsZeroOn ((DerivedCategory.homologyFunctor _ n).obj ((jetAverage ρ N).obj K))
      ⟨(closure (ρ.loopClosedPoint N '' {g | ρ.IsBounded N g}))ᶜ,
        isClosed_closure.isOpen_compl⟩ := by
  have : Smooth (toSchemeHom (jetAct ρ N)) := ρ.smooth_ambientAction N
  rw [jetAverage_obj]
  refine isZeroOn_homology_average (jetAct ρ N) (jetProj ρ N) hK
    (TopologicalSpace.Opens.ext ?_) hoff n
  exact congrArg compl (preimage_ambientAction_closure_boundedPoints hG P ρ (le_refl N))

/-- **The average under the arcs lies in the Satake category.** If a holonomic complex vanishes off
the affine Grassmannian, the cohomology of its average are Satake modules. -/
theorem isSatakeModule_homology_jetAverage :
    ρ.IsSatakeModule P N ((DerivedCategory.homologyFunctor _ n).obj
      ((jetAverage ρ N).obj K)) := by
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨d, hd⟩ := exists_smoothOfRelativeDimension_jets (k := k) (H := H) (2 * N)
  have hact : SmoothOfRelativeDimension d (toSchemeHom (jetAct ρ N)) :=
    smoothOfRelativeDimension_familyAction ρ N hd _ _
  have hproj : SmoothOfRelativeDimension d (toSchemeHom (jetProj ρ N)) :=
    smoothOfRelativeDimension_projection ρ N _ hd
  obtain ⟨f, a', p', ha, hp, h⟩ := exists_jetSquares ρ N
  have := JetAlgebra.smooth k H (2 * N)
  have : Algebra.Smooth k (JetAlgebra k H (2 * N) ⊗[k] JetAlgebra k H (2 * N)) :=
    Algebra.Smooth.comp k (JetAlgebra k H (2 * N)) _
  let S' : SmoothVariety k :=
    ⟨familySource ρ (JetAlgebra k H (2 * N) ⊗[k] JetAlgebra k H (2 * N)) N,
      smoothSeparated_familySource ρ _ N⟩
  obtain ⟨F, -, hF⟩ := closure_boundedPoints_eq_biUnion hG P ρ (le_refl N)
  refine ⟨(holonomicComplexes_jetAverage ρ N hK).2 n, ⟨F, fun V hV W hW =>
    isZeroOn_homology_jetAverage ρ N hK hG P hoff n W fun x hx hx' =>
      Set.disjoint_left.1 hV (hW hx) (hF ▸ hx')⟩, ?_⟩
  rw [jetAverage_obj]
  exact isInvariantAlong_homology_average (S' := S') (jetAct ρ N) (jetProj ρ N) hK d
    (ObjectProperty.homMk f) (ObjectProperty.homMk a') (ObjectProperty.homMk p') ha hp
    (ObjectProperty.hom_ext _ h) n

end SatakeTheory.MainEquivalence

end
