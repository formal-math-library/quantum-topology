import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LocalHomology
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.InvariancePush
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SupportPush

/-!
# The cohomology along a constant factor

For `p : J × X ⟶ X` the modules `H^i p_* p^! N` keep what is used to bound costalks: they vanish
where `N` vanishes and are invariant along two maps when `N` is.

## Main results

* `LanglandsSatake.isZeroOn_productHomology`
* `LanglandsSatake.isInvariantAlong_productHomology`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory

noncomputable section

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {J X : SmoothVariety k}
  {N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} {M : Hol.{w} X}
  (e : M.obj ≅ (singleFunctor _ 0).obj N) (hN : IsHolonomicDModule N)

include I e hN in
/-- **The support along a constant factor.** `H^i p_* p^! N` vanishes where `N` does. -/
theorem isZeroOn_productHomology (i : ℤ) {V : X.obj.left.Opens} (hV : IsZeroOn N V) :
    IsZeroOn ((homologyFunctor _ i).obj
      ((P.holPush (pullbackSnd (toPoint J) (toPoint X))).obj
        ((P.holPull (pullbackSnd (toPoint J) (toPoint X))).obj M)).obj) V := by
  let p := pullbackSnd (toPoint J) (toPoint X)
  let A := (P.holPush p).obj ((P.holPull p).obj M)
  have := X.property.1
  have := (restrictOpen X V).property.1
  have hA : I.operations.vanishesOn X V A := I.operations.vanishesOn_push p
    (I.operations.vanishesOn_pull p ((vanishesOn_single_iff I V M hN.isQuasicoherent e).2 hV))
  refine (vanishesOn_single_iff I V (pushHomology (P := P) p ((P.holPull p).obj M) i)
    (A.property.2 i).isQuasicoherent (Iso.refl _)).1 ?_
  obtain ⟨s⟩ := nonempty_shriekPullback_homology_iso (openInclusion X V) A i
  exact isZero_hol_of_isZero_obj (((singleFunctor _ 0).map_isZero ((homologyFunctor _ i).map_isZero
    ((holonomicComplexes _).ι.map_isZero hA))).of_iso s.symm)

omit [IsAlgClosed k] in
include e hN in
/-- The inverse images `f^!` of an invariant module along maps of one relative dimension agree. -/
theorem nonempty_holPull_iso_of_isInvariantAlong {Y : SmoothVariety k} (a p : Y ⟶ X) (d : ℕ)
    [SmoothOfRelativeDimension d (toSchemeHom a)] [SmoothOfRelativeDimension d (toSchemeHom p)]
    (h : IsInvariantAlong a.hom p.hom N) :
    Nonempty ((P.holPull a).obj M ≅ (P.holPull p).obj M) := by
  have := X.property.1
  have := Y.property.1
  obtain ⟨N', φ, ψ, hφ, hψ⟩ := h
  obtain ⟨ea⟩ := nonempty_iso_of_isUniversal hφ (isUniversal_transferUnit a.hom hN.isQuasicoherent)
  obtain ⟨ep⟩ := nonempty_iso_of_isUniversal hψ (isUniversal_transferUnit p.hom hN.isQuasicoherent)
  obtain ⟨sa⟩ := nonempty_shriekPullback_single_shift_iso a d N
  obtain ⟨sp⟩ := nonempty_shriekPullback_single_shift_iso p d N
  exact ⟨(holonomicComplexes _).fullyFaithfulι.preimageIso
    ((shriekPullback a.hom).mapIso e ≪≫ sa ≪≫
      (shiftFunctor _ (d : ℤ)).mapIso ((singleFunctor _ 0).mapIso (ea.symm ≪≫ ep)) ≪≫
        sp.symm ≪≫ (shriekPullback p.hom).mapIso e.symm)⟩

include I e hN in
/-- **Invariance along a constant factor.** If `N` is invariant along `a, p : Y ⟶ X`, smooth of
one relative dimension, so is `H^i p_* p^! N`. -/
theorem isInvariantAlong_productHomology {Y : SmoothVariety k} (a p : Y ⟶ X) (d : ℕ)
    [SmoothOfRelativeDimension d (toSchemeHom a)] [SmoothOfRelativeDimension d (toSchemeHom p)]
    (h : IsInvariantAlong a.hom p.hom N) (i : ℤ) :
    IsInvariantAlong a.hom p.hom ((homologyFunctor _ i).obj
      ((P.holPush (pullbackSnd (toPoint J) (toPoint X))).obj
        ((P.holPull (pullbackSnd (toPoint J) (toPoint X))).obj M)).obj) := zeta% clean% by
  let q := pullbackSnd (toPoint J) (toPoint X)
  let r := pullbackSnd (toPoint J) (toPoint Y)
  have lift : ∀ b : Y ⟶ X, ∃ l : pullbackVariety (toPoint J) (toPoint Y) ⟶
      pullbackVariety (toPoint J) (toPoint X), l ≫ q = r ≫ b ∧
        IsPullback (toSchemeHom l) (toSchemeHom r) (toSchemeHom q) (toSchemeHom b) := fun b => by
    obtain ⟨l, hl₁, hl₂⟩ := exists_lift (toPoint J) (toPoint X)
      (pullbackFst (toPoint J) (toPoint Y)) (r ≫ b)
      ((pullback_condition (toPoint J) (toPoint Y)).trans
        (ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((congrArg (toSchemeHom r ≫ ·)
          (Over.w b.hom).symm).trans (Category.assoc _ _ _).symm))))
    refine ⟨l, hl₂, IsPullback.of_right ?_ (congrArg toSchemeHom hl₂)
      (isPullback_pullbackVariety (toPoint J) (toPoint X))⟩
    have e₁ : toSchemeHom l ≫ toSchemeHom (pullbackFst (toPoint J) (toPoint X)) =
        toSchemeHom (pullbackFst (toPoint J) (toPoint Y)) := congrArg toSchemeHom hl₁
    have e₂ : toSchemeHom b ≫ toSchemeHom (toPoint X) = toSchemeHom (toPoint Y) := Over.w b.hom
    rw [e₁, e₂]
    exact isPullback_pullbackVariety (toPoint J) (toPoint Y)
  obtain ⟨la, ha, hpa⟩ := lift a
  obtain ⟨lp, hp, hpp⟩ := lift p
  obtain ⟨g⟩ := nonempty_holPull_iso_of_isInvariantAlong (P := P) e hN a p d h
  obtain ⟨c₁⟩ := P.nonempty_holPullComp la q
  obtain ⟨c₂⟩ := P.nonempty_holPullComp r a
  obtain ⟨c₃⟩ := P.nonempty_holPullComp lp q
  obtain ⟨c₄⟩ := P.nonempty_holPullComp r p
  let K := (P.holPull q).obj M
  let γ : (P.holPull la).obj K ≅ (P.holPull lp).obj K :=
    (c₁ ≪≫ eqToIso (congrArg P.holPull ha) ≪≫ c₂.symm).app M ≪≫ (P.holPull r).mapIso g ≪≫
      ((c₃ ≪≫ eqToIso (congrArg P.holPull hp) ≪≫ c₄.symm).app M).symm
  have := X.property.1
  have := (pullbackVariety (toPoint J) (toPoint X)).property.1
  have := (pullbackVariety (toPoint J) (toPoint Y)).property.1
  have := (pullbackVariety (toPoint J) (toPoint Y)).property.2.2
  have : SmoothOfRelativeDimension d la.hom.left :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback hpa.flip
      ‹SmoothOfRelativeDimension d (toSchemeHom a)›
  have : SmoothOfRelativeDimension d lp.hom.left :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback hpp.flip
      ‹SmoothOfRelativeDimension d (toSchemeHom p)›
  refine isInvariantAlong_homology_push I q r a p la lp d hpa hpp K ⟨?_⟩ i
  exact (shiftFunctor _ (d : ℤ)).preimageIso ((shriekPullbackSmoothIso la.hom d).symm.app K.obj ≪≫
    (holonomicComplexes _).ι.mapIso γ ≪≫ (shriekPullbackSmoothIso lp.hom d).app K.obj)

end SatakePackage.LanglandsSatake

end
