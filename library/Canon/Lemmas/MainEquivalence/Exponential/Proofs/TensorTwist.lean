import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistCalculus
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.AffineTwist
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.PointValue
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.AffineVanishing

/-!
# Products with exponentials are twists

The product of a crystal on a prestack with the inverse image of the exponential crystal along a
function is, at each smooth point, the twist by the exponential of the value of the function.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.nonempty_tensorTwist_iso`: for functors.
* `SatakeTheory.CoarseFunctor.Joint.nonempty_tensorTwist_obj_iso`: for one crystal.
* `LanglandsStatement.IsTensorWith.nonempty_chartComplex_iso`: for tensor products in the
  infinity-category of crystals.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry DerivedGeometry InfinityCat SSet
open DerivedGeometry.ClassicalPrestack Opposite Simplicial
open DerivedGeometry.Prestack (isStableCategory_qcoh underlyingPullback)
open DerivedGeometry.SmoothCrystals
open LanglandsSpectral (colourPullback sheafColours toSheafColours)

namespace SatakeTheory.CoarseFunctor.Joint

section

variable {B C D V V' : Type*} [Category* B] [Category* C] [Category* D] [Category* V]
  [Category* V'] [MonoidalCategory V] [MonoidalCategory V'] {T : C ⥤ C} {τ : C ⥤ V'} {N : V'}
  (i : T ⋙ τ ≅ τ ⋙ tensorLeft N) {r : C ⥤ B} {τ' : B ⥤ V} [τ'.Full] [τ'.Faithful] {c : V' ⥤ V}
  [c.Monoidal] (j : r ⋙ τ' ≅ τ ⋙ c) {E : D ⥤ B} [E.IsEquivalence] {S : D ⥤ D} {M : V}
  (s : S ⋙ E ⋙ τ' ≅ (E ⋙ τ') ⋙ tensorLeft M) (e : c.obj N ≅ M)

/-- Tensor products, seen by a monoidal functor and an equivalence. -/
def tensorTwistIso : T ⋙ r ⋙ E.inv ≅ (r ⋙ E.inv) ⋙ S :=
  let a : (T ⋙ r ⋙ E.inv) ⋙ E ⋙ τ' ≅ r ⋙ τ' ⋙ tensorLeft M :=
    Functor.isoWhiskerLeft (T ⋙ r) (Functor.isoWhiskerRight E.asEquivalence.counitIso τ') ≪≫
      Functor.isoWhiskerLeft T j ≪≫ Functor.isoWhiskerRight i c ≪≫
      Functor.isoWhiskerLeft τ (Functor.Monoidal.commTensorLeft c N).symm ≪≫
      Functor.isoWhiskerRight j.symm (tensorLeft (c.obj N)) ≪≫
      Functor.isoWhiskerLeft (r ⋙ τ') ((curriedTensor V).mapIso e)
  let b : r ⋙ τ' ⋙ tensorLeft M ≅ ((r ⋙ E.inv) ⋙ S) ⋙ E ⋙ τ' :=
    Functor.isoWhiskerLeft r (Functor.isoWhiskerRight E.asEquivalence.counitIso.symm
      (τ' ⋙ tensorLeft M)) ≪≫ Functor.isoWhiskerLeft (r ⋙ E.inv) s.symm
  Functor.fullyFaithfulCancelRight (E ⋙ τ') (a ≪≫ b)

end

section

open LanglandsStatement (IsExponentialCrystal IsTensorWith lineValue lineValue_pointFunctor
  map_lineValue pullback_twist)

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {e : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
  {X : ClassicalPrestack k} (G : X.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory)

/-- The inverse image of a crystal on the line, in the monoidal category of crystals. -/
abbrev lineColour (e : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌) :
    sheafColours X.deRham :=
  (colourPullback (deRhamMap G)).obj ((toSheafColours (affineLine k).deRham).obj (SSet.hoObj e))

include he in
/-- The exponential of a function at a point with coordinates. -/
theorem nonempty_lineColour_iso (w : X.obj) [Algebra.Smooth k (X.p.obj w)] {n : ℕ}
    (c : CoordinateSystem k (X.p.obj w) (Fin n)) :
    Nonempty ((colourPullback (deRhamMap (pointFunctor X (𝟙 (pointSpec w))))).obj
      (lineColour G e) ≅ (moduleCrystalColour k (X.p.obj w)).obj
        ((DerivedCategory.singleFunctor _ 0).obj (twistedFunctions (k := k) (lineValue G w)))) := by
  obtain ⟨θ⟩ := he.nonempty_moduleCrystal_iso c
    (BasedFunctor.comp (pointFunctor X (𝟙 (pointSpec w))) G)
  rw [lineValue_pointFunctor, ← pullback_twist] at θ
  let p := deRhamMap (pointFunctor X (𝟙 (pointSpec w)))
  exact ⟨(colourPullback p).mapIso ((toSheafColoursIso (deRhamMap G)).symm.app (SSet.hoObj e)) ≪≫
    (toSheafColoursIso p).symm.app _ ≪≫ (toSheafColours _).mapIso θ.symm⟩

include he in
/-- Products with the exponential of a function are twists, at a point with coordinates. -/
theorem nonempty_tensorTwist_iso_of_coordinates {w : X.obj} [Algebra.Smooth k (X.p.obj w)] {n : ℕ}
    (c : CoordinateSystem k (X.p.obj w) (Fin n))
    (s : exponentialTwist (k := k) (lineValue G w) ⋙ moduleCrystalColour k (X.p.obj w) ≅
      moduleCrystalColour k (X.p.obj w) ⋙ tensorLeft ((moduleCrystalColour k (X.p.obj w)).obj
        ((DerivedCategory.singleFunctor _ 0).obj (twistedFunctions (k := k) (lineValue G w)))))
    {T : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤
      StableHomotopy (isStableCategory_qcoh X.deRham)}
    (i : T ⋙ toSheafColours X.deRham ≅ toSheafColours X.deRham ⋙ tensorLeft (lineColour G e)) :
    Nonempty (T ⋙ chartComplex w ≅ chartComplex w ⋙ exponentialTwist (lineValue G w)) := by
  obtain ⟨j⟩ := nonempty_lineColour_iso he G w c
  let Y := ReductionPoint.schemePointsPrestack (pointSpec w)
  let p := deRhamMap (pointFunctor X (𝟙 (pointSpec w)))
  let r : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤
    StableHomotopy (isStableCategory_qcoh Y.deRham) := chartRestriction w
  let τ : StableHomotopy (isStableCategory_qcoh Y.deRham) ⥤ sheafColours Y.deRham :=
    toSheafColours Y.deRham
  have : τ.IsEquivalence := Operators.isEquivalence_underlyingToColours _
  let E : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj w))) ⥤
      StableHomotopy (isStableCategory_qcoh Y.deRham) := moduleCrystal k (X.p.obj w)
  have : E.IsEquivalence := isEquivalence_moduleCrystal k (X.p.obj w)
  let j' : r ⋙ τ ≅ toSheafColours X.deRham ⋙ colourPullback p := toSheafColoursIso p
  exact ⟨tensorTwistIso i j' (E := E) s j⟩

attribute [local instance] sectionsAlgebra in
variable (k) in
/-- Every smooth algebra is a retract of one with coordinates, where twists are tensor products. -/
theorem exists_retraction_twist (S : Type u) [CommRing S] [Algebra k S] [Algebra.Smooth k S] :
    ∃ (B : CommAlgCat.{u} k) (_ : Algebra.Smooth k B) (n : ℕ) (_ : CoordinateSystem k B (Fin n))
      (i : S →ₐ[k] B) (r : B →ₐ[k] S), r.comp i = AlgHom.id k S ∧ ∀ ψ : B,
        Nonempty (exponentialTwist (k := k) ψ ⋙ moduleCrystalColour k B ≅
          moduleCrystalColour k B ⋙ tensorLeft ((moduleCrystalColour k B).obj
            ((DerivedCategory.singleFunctor _ 0).obj (twistedFunctions (k := k) ψ)))) := by
  obtain ⟨n, V, _, _, _, i, r, h, ⟨c⟩⟩ := exists_coordinateSystem_retraction k S
  let φ : CommRingCat.of k ⟶ CommRingCat.of V := CommRingCat.ofHom (algebraMap k V)
  let Z : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨specOver (.of k V), HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 ‹_›),
      inferInstanceAs (IsSeparated (Spec.map φ)), inferInstanceAs (QuasiCompact (Spec.map φ))⟩
  let ε : V ≃ₐ[k] Γ(Z.obj.left, ⊤) := functionsOnSpec k V
  have hZ : IsAffineOpen (⊤ : Z.obj.left.Opens) := isAffineOpen_top (Spec (CommRingCat.of V))
  have := LanglandsTheory.CrystalPoint.smooth_of_fullSubcategory Z
  have := smooth_functions (k := k) hZ
  obtain ⟨c'⟩ := nonempty_coordinateSystem_spec (B := .of k V) c
  refine ⟨.of k Γ(Z.obj.left, ⊤), this, n, c', ε.toAlgHom.comp i, r.comp ε.symm.toAlgHom,
    AlgHom.ext fun s => ?_, fun ψ => nonempty_exponentialTwist_tensor_iso hZ c' ψ⟩
  exact (congrArg r (ε.symm_apply_apply (i s))).trans (DFunLike.congr_fun h s)

include he in
/-- **Products with the exponential of a function are twists** at all smooth points. -/
theorem nonempty_tensorTwist_iso (w : X.obj) [Algebra.Smooth k (X.p.obj w)]
    {T : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤
      StableHomotopy (isStableCategory_qcoh X.deRham)}
    (i : T ⋙ toSheafColours X.deRham ≅ toSheafColours X.deRham ⋙ tensorLeft (lineColour G e)) :
    Nonempty (T ⋙ chartComplex w ≅ chartComplex w ⋙ exponentialTwist (lineValue G w)) := by
  obtain ⟨B, hB, n, c, a, r, har, s⟩ := exists_retraction_twist k (X.p.obj w)
  let f : X.p.obj w ⟶ B := CommAlgCat.ofHom a
  let f' : B ⟶ X.p.obj w := CommAlgCat.ofHom r
  have h : 𝟙 (X.p.obj w) = f ≫ f' := CommAlgCat.hom_ext har.symm
  obtain ⟨w', g, hg⟩ := X.exists_lift w f
  obtain rfl : X.p.obj w' = B := IsHomLift.codomain_eq X.p f g
  have := X.isStronglyCocartesian_of_isHomLift f g
  let ρ : w' ⟶ w := Functor.IsStronglyCocartesian.map X.p f g h (𝟙 w)
  obtain ⟨t⟩ := nonempty_tensorTwist_iso_of_coordinates he G c (s _).some i
  obtain ⟨d⟩ := nonempty_chartComplex_iso ρ
  obtain ⟨b⟩ := nonempty_exponentialTwist_comp_derivedPullback (X.p.map ρ).hom (lineValue G w')
  rw [map_lineValue] at b
  exact ⟨Functor.isoWhiskerLeft T d.symm ≪≫
    Functor.isoWhiskerRight t (derivedPullback (X.p.map ρ).hom) ≪≫
      Functor.isoWhiskerLeft (chartComplex w') b ≪≫
        Functor.isoWhiskerRight d (exponentialTwist (lineValue G w))⟩

include he in
/-- **The product of a crystal with the exponential of a function** is its twist at all smooth
points. -/
theorem nonempty_tensorTwist_obj_iso (w : X.obj) [Algebra.Smooth k (X.p.obj w)]
    {F F' : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (i : (toSheafColours X.deRham).obj F' ≅
      lineColour G e ⊗ (toSheafColours X.deRham).obj F) :
    Nonempty ((chartComplex w).obj F' ≅
      (exponentialTwist (lineValue G w)).obj ((chartComplex w).obj F)) := by
  let τ : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤ sheafColours X.deRham :=
    toSheafColours X.deRham
  have : τ.IsEquivalence := Operators.isEquivalence_underlyingToColours _
  let c := τ.asEquivalence.counitIso
  obtain ⟨t⟩ := nonempty_tensorTwist_iso he G w (T := τ ⋙ tensorLeft (lineColour G e) ⋙ τ.inv)
    (Functor.isoWhiskerLeft (τ ⋙ tensorLeft (lineColour G e)) c)
  exact ⟨(chartComplex w).mapIso (τ.preimageIso (i ≪≫ (c.app _).symm)) ≪≫ t.app F⟩

include he in
/-- The twist of a crystal by a function, as tensor product in the infinity-category of crystals. -/
theorem _root_.LanglandsStatement.IsTensorWith.nonempty_chartComplex_iso {A : SSet.{u + 1}}
    {Q T : A ⟶ Prestack.QCoh X.deRham}
    (h : IsTensorWith ((underlyingPullback (deRhamMap G)).app _ e) Q T) (w : X.obj)
    [Algebra.Smooth k (X.p.obj w)] (N : A _⦋0⦌) :
    Nonempty ((chartComplex w).obj (SSet.hoObj (T.app _ N)) ≅
      (exponentialTwist (lineValue G w)).obj ((chartComplex w).obj (SSet.hoObj (Q.app _ N)))) := by
  have := quasicategory_dgAlgebra k
  have h' := h.comp_left (SSet.const N : Δ[0] ⟶ A)
  rw [SSet.const_comp, SSet.const_comp] at h'
  obtain ⟨i⟩ := h'.nonempty_objColour_iso (isCoCartesianFamily_moduleFamilyProj k)
  exact nonempty_tensorTwist_obj_iso he G w (i.symm ≪≫ β_ _ _ ≪≫
    whiskerRightIso ((toSheafColoursIso (deRhamMap G)).app (SSet.hoObj e)) _)

end

end SatakeTheory.CoarseFunctor.Joint

end
