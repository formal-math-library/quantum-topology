import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SupportedPullback
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilySlices
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairFamily
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.RetractionClass
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.HolonomicOperations

/-!
# The fibre of the lift in a family

Let `i` be the slice at a rational point of the parameters, `q` and `e` maps over them with slices
`q₀` and `e₀`, `e` a closed immersion, and `p` the projection. The extraordinary inverse image by
`i` of the sections with support on `E` of `q^!` of the direct image by `e` of `p^* M` is, up to
the dimension of the parameters, that of `q₀^!` of the direct image by `e₀` of `M` with support on
the slice of `E`. Where the two live in one degree, this identifies the fibre of the lift in a
family; at a point where `h = tᴺ` and `f = tᵃ` it is the lift to graphs.

## Main results

* `DerivedCategory.nonempty_map_single_homology_iso`
* `LanglandsSatake.familyLift_obj_eq_homology`
* `LanglandsSatake.isPullback_rationalSlice`: slices of maps over the parameters are cartesian.
* `LanglandsSatake.nonempty_holPull_section_iso`
* `LanglandsSatake.nonempty_shriekPullback_slice_sections`
* `LanglandsSatake.nonempty_shriekPullback_familyLift_iso`: the fibre of `L_S`.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory SatakePackage.CategoryTheory Limits TopologicalSpace
  DerivedGeometry ClassicalLanglands SatakePackage.ClassicalLanglands
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory LanglandsStatement Polynomial

namespace SatakePackage.DerivedCategory

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]

/-- If `X` and `X₀` live in degree `n` alone, a shifted iso `F X ≅ X₀` compares their
cohomology in that degree as complexes. -/
theorem nonempty_map_single_homology_iso (F : DerivedCategory C ⥤ DerivedCategory D)
    [F.CommShift ℤ] {X : DerivedCategory C} {X₀ : DerivedCategory D} {n : ℤ}
    (hX : ∀ m, m ≠ n → IsZero ((homologyFunctor C m).obj X))
    (hX₀ : ∀ m, m ≠ n → IsZero ((homologyFunctor D m).obj X₀)) (d : ℤ)
    (e : F.obj X ≅ X₀⟦-d⟧) :
    Nonempty (F.obj ((singleFunctor C 0).obj ((homologyFunctor C n).obj X)) ≅
      (singleFunctor D d).obj ((homologyFunctor D n).obj X₀)) := by
  have : X.IsGE n := (isGE_iff _ n).2 fun i hi => hX i hi.ne
  have : X.IsLE n := (isLE_iff _ n).2 fun i hi => hX i hi.ne'
  have : X₀.IsGE n := (isGE_iff _ n).2 fun i hi => hX₀ i hi.ne
  have : X₀.IsLE n := (isLE_iff _ n).2 fun i hi => hX₀ i hi.ne'
  obtain ⟨Y, ⟨a⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X n
  obtain ⟨Y₀, ⟨a₀⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X₀ n
  let l : (singleFunctor C n).obj ((homologyFunctor C n).obj X) ≅ X :=
    (singleFunctor C n).mapIso ((homologyFunctor C n).mapIso a ≪≫
      (singleFunctorCompHomologyFunctorIso C n).app Y) ≪≫ a.symm
  let l₀ : (singleFunctor D n).obj ((homologyFunctor D n).obj X₀) ≅ X₀ :=
    (singleFunctor D n).mapIso ((homologyFunctor D n).mapIso a₀ ≪≫
      (singleFunctorCompHomologyFunctorIso D n).app Y₀) ≪≫ a₀.symm
  exact ⟨(shiftFunctor _ (-n)).preimageIso ((F.commShiftIso (-n)).symm.app _ ≪≫
    F.mapIso (((singleFunctors C).shiftIso (-n) n 0 (by omega)).app _ ≪≫ l) ≪≫ e ≪≫
    (shiftFunctor _ (-d)).mapIso l₀.symm ≪≫
    ((singleFunctors D).shiftIso (-d) (d + n) n (by omega)).app _ ≪≫
    (((singleFunctors D).shiftIso (-n) (d + n) d (by omega)).app _).symm)⟩

end SatakePackage.DerivedCategory

namespace SatakePackage

/-- The value of a composite of six functors. -/
theorem CategoryTheory.Functor.comp₆_obj {A B C D E F G : Type*} [Category* A] [Category* B]
    [Category* C] [Category* D] [Category* E] [Category* F] [Category* G] (f₁ : A ⥤ B) (f₂ : B ⥤ C)
    (f₃ : C ⥤ D) (f₄ : D ⥤ E) (f₅ : E ⥤ F) (f₆ : F ⥤ G) (X : A) :
    (f₁ ⋙ f₂ ⋙ f₃ ⋙ f₄ ⋙ f₅ ⋙ f₆).obj X =
      f₆.obj (f₅.obj (f₄.obj (f₃.obj (f₂.obj (f₁.obj X))))) :=
  rfl

end SatakePackage

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Slice

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] (φ : R →ₐ[k] k)

/-- **A slice is cartesian** over the slice of the target, for a map over the parameters. -/
theorem isPullback_rationalSlice {X Y : Over (Spec (CommRingCat.of k))}
    (e : X ⨯ baseOver k R ⟶ Y ⨯ baseOver k R) (he : e ≫ prod.snd = prod.snd) (e₀ : X ⟶ Y)
    (h : rationalSlice φ X ≫ e = e₀ ≫ rationalSlice φ Y) :
    IsPullback (rationalSlice φ X).left e₀.left e.left (rationalSlice φ Y).left := by
  have hs : ∀ Z, rationalSlice φ Z ≫ (prod.fst : Z ⨯ baseOver k R ⟶ Z) = 𝟙 Z := fun Z =>
    prod.lift_fst _ _
  have hp : ∀ Z, rationalSlice φ Z ≫ (prod.snd : Z ⨯ baseOver k R ⟶ _) =
      toBaseOver Z ≫ baseMap k φ := fun Z => prod.lift_snd _ _
  have : Mono (rationalSlice φ Y) := (SplitMono.mk _ (hs Y)).mono
  have key : ∀ s : PullbackCone e (rationalSlice φ Y),
      (s.fst ≫ prod.fst) ≫ rationalSlice φ X = s.fst := fun s => by
    refine Limits.prod.hom_ext ?_ ?_
    · rw [Category.assoc, hs, Category.comp_id]
    · have c := congrArg (· ≫ prod.snd) s.condition
      simp only [Category.assoc, he, hp] at c
      rw [c, Category.assoc, hp, ← Category.assoc (_ ≫ prod.fst), ← Category.assoc s.snd,
        comp_toBaseOver, comp_toBaseOver]
  refine (IsPullback.of_isLimit' ⟨h⟩ (PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ prod.fst)
    key (fun s => ?_) fun s m hm _ => ?_)).map (Over.forget _)
  · refine (cancel_mono (rationalSlice φ Y)).1 ?_
    rw [Category.assoc _ e₀, ← h, ← Category.assoc _ (rationalSlice φ X), key]
    exact s.condition
  · rw [← hm, Category.assoc, hs, Category.comp_id]

end Slice

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

section General

attribute [local instance] DerivedCategory.kInjectiveDerivedCommShift

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

include I in
/-- **Along a section of a smooth map of relative dimension `d`** the extraordinary inverse image of
an inverse image is the module in degree `d`. -/
theorem nonempty_holPull_section_iso {V W : SmoothVariety k} (i : V ⟶ W) (p : W ⟶ V)
    (hip : i ≫ p = 𝟙 V) (d : ℕ) [SmoothOfRelativeDimension d (toSchemeHom p)]
    {M : SheafOfModules.{u} (differentialOperatorSheaf V.obj)}
    (hM : holonomicComplexes V.obj ((singleFunctor _ 0).obj M)) :
    Nonempty ((shriekPullback i.hom).obj ((singleFunctor _ 0).obj ((modulePullback p.hom).obj M)) ≅
      (singleFunctor _ (d : ℤ)).obj M) := by
  have := V.property.1
  have := W.property.1
  have := V.property.2.2
  have := W.property.2.2
  have : SmoothOfRelativeDimension d p.hom.left := ‹SmoothOfRelativeDimension d (toSchemeHom p)›
  have : Smooth p.hom.left := SmoothOfRelativeDimension.smooth d _
  let M₀ : Hol.{w} V := ⟨_, hM⟩
  obtain ⟨j⟩ := nonempty_derivedInverseImage_single_iso p.hom M
  obtain ⟨c⟩ := I.operations.pullComp i p
  have hid : (shriekPullback (i ≫ p).hom).obj M₀.obj ≅ (singleFunctor _ 0).obj M := by
    rw [hip]
    exact (shriekPullbackIdIso (X := V.obj)).app ⟨_, hM.1⟩
  let η : (shriekPullback i.hom).obj
      (((singleFunctor _ 0).obj ((modulePullback p.hom).obj M))⟦(d : ℤ)⟧) ≅
        (singleFunctor _ 0).obj M :=
    (shriekPullback i.hom).mapIso ((shiftFunctor _ (d : ℤ)).mapIso j.symm ≪≫
      ((shriekPullbackSmoothIso p.hom d).app _).symm) ≪≫
        (holonomicComplexes V.obj).ι.mapIso (c.app M₀) ≪≫ hid
  exact ⟨(shiftFunctor _ (d : ℤ)).preimageIso
    ((((shriekPullback i.hom).commShiftIso (d : ℤ)).symm.app _) ≪≫ η ≪≫
      ((SingleFunctors.shiftIso (singleFunctors _) (d : ℤ) 0 d (add_zero _)).app M).symm)⟩

variable {Z Z₀ B B₀ W V : SmoothVariety k} (i : Z₀ ⟶ Z) (iB : B₀ ⟶ B) (iW : V ⟶ W)
  (q : Z ⟶ B) (q₀ : Z₀ ⟶ B₀) (hq : i ≫ q = q₀ ≫ iB) (e : W ⟶ B) (e₀ : V ⟶ B₀)
  [IsClosedImmersion (toSchemeHom e)] [IsClosedImmersion (toSchemeHom e₀)]
  (he : IsPullback (toSchemeHom iW) (toSchemeHom e₀) (toSchemeHom e) (toSchemeHom iB))
  (p : W ⟶ V) (hp : iW ≫ p = 𝟙 V) (d : ℕ) [SmoothOfRelativeDimension d (toSchemeHom p)]
  (E : Closeds Z.obj.left.toTopCat) (E₀ : Closeds Z₀.obj.left.toTopCat)
  (hE : ∀ x, x ∈ E₀ ↔ toSchemeHom i x ∈ E)
  {M : SheafOfModules.{u} (differentialOperatorSheaf V.obj)}
  (hM : haveI := V.property.1; IsHolonomicDModule M)

include I hq he hp hE hM in
/-- **Sections with supports restrict to a slice**, shifted by the dimension of the parameters. -/
theorem nonempty_shriekPullback_slice_sections :
    Nonempty ((shriekPullback i.hom).obj
        ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj
          ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj
            ((pushforwardDModule e.hom).obj ((modulePullback p.hom).obj M))))) ≅
      ((derivedSupportedSections E₀ (differentialOperatorSheaf Z₀.obj)).obj
          ((shriekPullback q₀.hom).obj ((singleFunctor _ 0).obj
            ((pushforwardDModule e₀.hom).obj M))))⟦-(d : ℤ)⟧) := by
  have := V.property.1
  have := W.property.1
  have := B.property.1
  have := B₀.property.1
  have := Z.property.1
  have := Z₀.property.1
  have := Z₀.property.2.2
  have : IsClosedImmersion e.hom.left := ‹IsClosedImmersion (toSchemeHom e)›
  have : IsClosedImmersion e₀.hom.left := ‹IsClosedImmersion (toSchemeHom e₀)›
  have : SmoothOfRelativeDimension d p.hom.left := ‹SmoothOfRelativeDimension d (toSchemeHom p)›
  have : Smooth p.hom.left := SmoothOfRelativeDimension.smooth d _
  let O := I.operations
  let M₀ : Hol.{w} V := ⟨_, holonomicComplexes_of_module hM⟩
  obtain ⟨j⟩ := nonempty_derivedInverseImage_single_iso p.hom M
  have hM' : holonomicComplexes W.obj ((singleFunctor _ 0).obj ((modulePullback p.hom).obj M)) := by
    refine (holonomicComplexes W.obj).prop_of_iso ?_
      (((P.holPull p).obj M₀)⟦-(d : ℤ)⟧).property
    exact ((holonomicComplexes W.obj).ι.commShiftIso (-(d : ℤ))).app ((P.holPull p).obj M₀) ≪≫
      (shiftFunctor _ (-(d : ℤ))).mapIso ((shriekPullbackSmoothIso p.hom d).app _) ≪≫
        (shiftFunctorCompIsoId _ (d : ℤ) (-(d : ℤ)) (add_neg_cancel _)).app _ ≪≫ j
  let N : Hol.{w} W := ⟨_, hM'⟩
  obtain ⟨a⟩ := nonempty_directImage_single_iso e.hom
  obtain ⟨a₀⟩ := nonempty_directImage_single_iso e₀.hom
  obtain ⟨s⟩ := nonempty_holPull_section_iso I iW p hp d M₀.property
  obtain ⟨bc⟩ := O.baseChange iW e₀ e iB he
  obtain ⟨c₁⟩ := O.pullComp i q
  obtain ⟨c₂⟩ := O.pullComp q₀ iB
  let D : Hol.{w} B := (P.holPush e).obj N
  have hD : holonomicComplexes B.obj ((singleFunctor _ 0).obj
      ((pushforwardDModule e.hom).obj ((modulePullback p.hom).obj M))) :=
    (holonomicComplexes B.obj).prop_of_iso (a.app _) D.property
  let N₁ : Hol.{w} B := ⟨_, hD⟩
  let D₀ : Hol.{w} B₀ := (P.holPush e₀).obj M₀
  -- the extraordinary inverse image of the middle complex
  let t : (P.holPull i).obj ((P.holPull q).obj N₁) ≅ (P.holPull q₀).obj ((P.holPull iB).obj D) :=
    (P.holPull i).mapIso ((P.holPull q).mapIso ((holonomicComplexes B.obj).ι.preimageIso
        (X := N₁) (Y := D) (a.app _).symm)) ≪≫ c₁.app D ≪≫
      eqToIso (congrArg (fun f => (P.holPull f).obj D) hq) ≪≫ (c₂.app D).symm
  let sV : (P.holPull iW).obj N ≅ M₀⟦-(d : ℤ)⟧ := (holonomicComplexes V.obj).ι.preimageIso
    (s ≪≫ ((SingleFunctors.shiftIso (singleFunctors _) (-(d : ℤ)) d 0 (by omega)).app M).symm ≪≫
      (((holonomicComplexes V.obj).ι.commShiftIso (-(d : ℤ))).app M₀).symm)
  let m : (shriekPullback i.hom).obj ((shriekPullback q.hom).obj N₁.obj) ≅
      ((shriekPullback q₀.hom).obj ((singleFunctor _ 0).obj
        ((pushforwardDModule e₀.hom).obj M)))⟦-(d : ℤ)⟧ :=
    (holonomicComplexes Z₀.obj).ι.mapIso (t ≪≫ (P.holPull q₀).mapIso (bc.app N ≪≫
      (P.holPush e₀).mapIso sV ≪≫ ((P.holPush e₀).commShiftIso (-(d : ℤ))).app M₀) ≪≫
        ((P.holPull q₀).commShiftIso (-(d : ℤ))).app D₀) ≪≫
      ((holonomicComplexes Z₀.obj).ι.commShiftIso (-(d : ℤ))).app _ ≪≫
        (shiftFunctor _ (-(d : ℤ))).mapIso ((shriekPullback q₀.hom).mapIso (a₀.app M))
  obtain ⟨g⟩ := nonempty_shriekPullback_supportedSections_iso P I i E E₀ hE
    ((P.holPull q).obj N₁).property
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Z₀.obj)
  let S := kInjectiveDerived (supportedSections E₀ (differentialOperatorSheaf Z₀.obj))
  exact ⟨g ≪≫ S.mapIso m ≪≫ (S.commShiftIso (-(d : ℤ))).app _⟩

include I in
/-- **The lowest cohomology of sections with supports restricts to a slice** where sections with
supports live in one degree: the spaces and maps given as ones over the field. -/
theorem nonempty_shriekPullback_slice_homology {Z Z₀ B B₀ W V : SmoothVariety k}
    {Xq Xq₀ Xb Xb₀ Xw Xv : Over (Spec (CommRingCat.of k))} [Smooth Xq.hom] [Smooth Xq₀.hom]
    [Smooth Xb.hom] [Smooth Xb₀.hom] [Smooth Xw.hom] [Smooth Xv.hom] [QuasiCompact Xq.hom]
    [QuasiCompact Xq₀.hom] (h₁ : Z.obj = Xq) (h₂ : Z₀.obj = Xq₀) (h₃ : B.obj = Xb)
    (h₄ : B₀.obj = Xb₀) (h₅ : W.obj = Xw) (h₆ : V.obj = Xv)
    {iq : Xq₀ ⟶ Xq} {ib : Xb₀ ⟶ Xb} {iw : Xv ⟶ Xw} {f : Xq ⟶ Xb} {f₀ : Xq₀ ⟶ Xb₀} {g : Xw ⟶ Xb}
    {g₀ : Xv ⟶ Xb₀} {r : Xw ⟶ Xv} (i : Z₀ ⟶ Z) (iB : B₀ ⟶ B) (iW : V ⟶ W) (q : Z ⟶ B)
    (q₀ : Z₀ ⟶ B₀) (e : W ⟶ B) (e₀ : V ⟶ B₀) (p : W ⟶ V) (ei : i.hom ≍ iq) (eq' : q.hom ≍ f)
    (eq₀ : q₀.hom ≍ f₀) (ee : e.hom ≍ g) (ee₀ : e₀.hom ≍ g₀) (ep : p.hom ≍ r)
    (eiB : iB.hom ≍ ib) (eiW : iW.hom ≍ iw) (hf : i ≫ q = q₀ ≫ iB)
    [IsClosedImmersion (toSchemeHom e)] [IsClosedImmersion (toSchemeHom e₀)]
    (hg : IsPullback (toSchemeHom iW) (toSchemeHom e₀) (toSchemeHom e) (toSchemeHom iB))
    (hr : iW ≫ p = 𝟙 V) (c : ℕ) [SmoothOfRelativeDimension c (toSchemeHom p)]
    (E : Closeds Xq.left) (E₀ : Closeds Xq₀.left)
    (hE : ∀ x, x ∈ E₀ ↔ iq.left x ∈ E)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Xv)} (hM : IsHolonomicDModule M) {n : ℤ}
    (h0 : ∀ m, m ≠ n → IsZero ((homologyFunctor _ m).obj
      ((derivedSupportedSections E (differentialOperatorSheaf Xq)).obj ((shriekPullback f).obj
        ((singleFunctor _ 0).obj ((pushforwardDModule g).obj ((modulePullback r).obj M)))))))
    (h0' : ∀ m, m ≠ n → IsZero ((homologyFunctor _ m).obj
      ((derivedSupportedSections E₀ (differentialOperatorSheaf Xq₀)).obj ((shriekPullback f₀).obj
        ((singleFunctor _ 0).obj ((pushforwardDModule g₀).obj M))))))
    {L : SheafOfModules.{u} (differentialOperatorSheaf Xq)}
    (hL : L = (homologyFunctor _ n).obj
      ((derivedSupportedSections E (differentialOperatorSheaf Xq)).obj ((shriekPullback f).obj
        ((singleFunctor _ 0).obj ((pushforwardDModule g).obj ((modulePullback r).obj M))))))
    {L₀ : SheafOfModules.{u} (differentialOperatorSheaf Xq₀)}
    (hL₀ : L₀ = (homologyFunctor _ n).obj
      ((derivedSupportedSections E₀ (differentialOperatorSheaf Xq₀)).obj
        ((shriekPullback f₀).obj ((singleFunctor _ 0).obj ((pushforwardDModule g₀).obj M))))) :
    Nonempty ((shriekPullback iq).obj ((singleFunctor _ 0).obj L) ≅
      (singleFunctor _ (c : ℤ)).obj L₀) := by
  subst h₁ h₂ h₃ h₄ h₅ h₆ hL hL₀
  cases ei
  cases eq'
  cases eq₀
  cases ee
  cases ee₀
  cases ep
  cases eiB
  cases eiW
  obtain ⟨σ⟩ := nonempty_shriekPullback_slice_sections I i iB iW q q₀ hf e e₀ hg p hr c E E₀ hE hM
  exact DerivedCategory.nonempty_map_single_homology_iso (shriekPullback i.hom) h0 h0' c σ

end General

variable {H R : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) [CommRing R]
  [Algebra k R] [Algebra.Smooth k R]

attribute [local instance] smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver
  quasiCompact_graphAmbient_baseOver MatrixRealisation.smooth_latticeAmbient

omit [IsAlgClosed k] in
/-- The value of the lift in a family as cohomology. -/
theorem familyLift_obj_eq_homology {N a B : ℕ} (h f : R[X]) (hh : h.Monic) (hhN : h.natDegree = N)
    (hf : f.Monic) (hfa : f.natDegree = a) (hB : N + a = B)
    (E : Closeds (graphAmbient ρ a B ⨯ baseOver k R).left)
    (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))) :
    letI : ∀ T : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
      fun _ => HasDerivedCategory.standard _
    (familyLift ρ h f hh hhN hf hfa hB E).obj A =
      (homologyFunctor _ (-(jetsDimension k H (2 * a) : ℤ))).obj
        ((derivedSupportedSections E _).obj ((shriekPullback (familyLattice ρ B f hf hfa)).obj
          ((singleFunctor _ 0).obj
            ((pushforwardDModule (familyInclusion ρ hB h f hh hhN hf hfa)).obj
            ((modulePullback (prod.fst : ρ.latticeAmbient N k ⨯ baseOver k R ⟶ _)).obj A))))) :=
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  (Functor.congr_obj (show familyLift ρ h f hh hhN hf hfa hB E =
    modulePullback (prod.fst : ρ.latticeAmbient N k ⨯ baseOver k R ⟶ _) ⋙
      pushforwardDModule (familyInclusion ρ hB h f hh hhN hf hfa) ⋙
        DerivedCategory.singleFunctor _ 0 ⋙ shriekPullback (familyLattice ρ B f hf hfa) ⋙
          derivedSupportedSections E
            (differentialOperatorSheaf (graphAmbient ρ a B ⨯ baseOver k R)) ⋙
            DerivedCategory.homologyFunctor _ (-(jetsDimension k H (2 * a) : ℤ)) from rfl) A).trans
    (Functor.comp₆_obj _ _ _ _ _ _ A)

variable {N a : ℕ} (h f : R[X]) (hh : h.Monic) (hhN : h.natDegree = N) (hf : f.Monic)
  (hfa : f.natDegree = a) (φ : R →ₐ[k] k) (eh : h.map φ.toRingHom = X ^ N)
  (ef : f.map φ.toRingHom = X ^ a) {d : ℕ}
  (hd : SmoothOfRelativeDimension d (baseOver k R).hom)
  (E : Closeds (graphAmbient ρ a (N + a) ⨯ baseOver k R).left)
  (hE : ∀ x, x ∈ graphLocus ρ a (N + a) ↔ (rationalSlice φ _).left x ∈ E)
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  (hA : IsHolonomicDModule A)
  (hC : letI : ∀ T : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
      fun _ => HasDerivedCategory.standard _
    ∀ m, m ≠ -(jetsDimension k H (2 * a) : ℤ) → IsZero ((homologyFunctor _ m).obj
      ((derivedSupportedSections E _).obj ((shriekPullback (familyLattice ρ (N + a) f hf hfa)).obj
        ((singleFunctor _ 0).obj ((pushforwardDModule (familyInclusion ρ rfl h f hh hhN hf hfa)).obj
          ((modulePullback (prod.fst : ρ.latticeAmbient N k ⨯ baseOver k R ⟶ _)).obj A)))))))
  (hC₀ : letI : ∀ T : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
      fun _ => HasDerivedCategory.standard _
    ∀ m, m ≠ -(jetsDimension k H (2 * a) : ℤ) → IsZero ((homologyFunctor _ m).obj
      ((derivedSupportedSections (graphLocus ρ a (N + a)) _).obj
        ((shriekPullback (graphLattice ρ a (N + a))).obj ((singleFunctor _ 0).obj
          ((pushforwardDModule (windowLevelHom ρ N a)).obj A))))))

include eh ef hd hE hA hC hC₀ in
/-- **The fibre of the lift in a family where `h = tᴺ` and `f = tᵃ`**: the lift to graphs of the
direct image along the inclusion of the ambients, in the degree of the parameters. -/
theorem nonempty_shriekPullback_familyLift_iso :
    letI : ∀ T : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
      fun _ => HasDerivedCategory.standard _
    Nonempty ((shriekPullback (rationalSlice φ (graphAmbient ρ a (N + a)))).obj
        ((singleFunctor _ 0).obj ((familyLift ρ h f hh hhN hf hfa rfl E).obj A)) ≅
      (singleFunctor _ (d : ℤ)).obj
        ((graphLift ρ a (N + a)).obj ((pushforwardDModule (windowLevelHom ρ N a)).obj A))) := by
  letI : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))
  let S := parameterVariety k R
  have hsq : rationalSlice φ (ρ.latticeAmbient N k) ≫ familyInclusion ρ rfl h f hh hhN hf hfa =
      windowLevelHom ρ N a ≫ rationalSlice φ _ :=
    rationalSlice_familyInclusion_X_pow ρ φ hh hhN hf hfa eh ef
  have : IsClosedImmersion (toSchemeHom (familyInclusionMap ρ hf hfa rfl h hh hhN)) :=
    isClosedImmersion_familyInclusion ρ rfl h f hh hhN hf hfa
  have hpb : IsPullback (rationalSlice φ (ρ.latticeAmbient N k)).left (windowLevelHom ρ N a).left
      (toSchemeHom (familyInclusionMap ρ hf hfa rfl h hh hhN))
      (rationalSlice φ (ρ.latticeAmbient (N + a) k)).left :=
    isPullback_rationalSlice φ _ (familyInclusion_comp_snd ρ rfl h f hh hhN hf hfa) _ hsq
  have : IsClosedImmersion (windowLevelHom ρ N a).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hpb this
  have : IsClosedImmersion (toSchemeHom (ObjectProperty.homMk (windowLevelHom ρ N a) :
      ambientVariety ρ N ⟶ ambientVariety ρ (N + a))) :=
    ‹IsClosedImmersion (windowLevelHom ρ N a).left›
  have : SmoothOfRelativeDimension d
      (toSchemeHom (prodVarietyFst (ambientVariety ρ N) S)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback
      (isPullback_prodVariety (ambientVariety ρ N) S).flip hd
  exact nonempty_shriekPullback_slice_homology I
    (Z := prodVariety (graphVariety ρ a (N + a)) S) (Z₀ := graphVariety ρ a (N + a))
    (B := prodVariety (ambientVariety ρ (N + a)) S) (B₀ := ambientVariety ρ (N + a))
    (W := prodVariety (ambientVariety ρ N) S) (V := ambientVariety ρ N)
    (Xq := graphAmbient ρ a (N + a) ⨯ baseOver k R) (Xq₀ := graphAmbient ρ a (N + a))
    (Xb := ρ.latticeAmbient (N + a) k ⨯ baseOver k R) (Xb₀ := ρ.latticeAmbient (N + a) k)
    (Xw := ρ.latticeAmbient N k ⨯ baseOver k R) (Xv := ρ.latticeAmbient N k)
    (iq := rationalSlice φ _) (ib := rationalSlice φ _) (iw := rationalSlice φ _)
    (f := familyLattice ρ (N + a) f hf hfa) (f₀ := graphLattice ρ a (N + a))
    (g := familyInclusion ρ rfl h f hh hhN hf hfa) (g₀ := windowLevelHom ρ N a) (r := prod.fst)
    rfl rfl rfl rfl rfl rfl (ObjectProperty.homMk (rationalSlice φ _))
    (ObjectProperty.homMk (rationalSlice φ _)) (ObjectProperty.homMk (rationalSlice φ _))
    (ObjectProperty.homMk (familyLattice ρ (N + a) f hf hfa))
    (ObjectProperty.homMk (graphLattice ρ a (N + a))) (familyInclusionMap ρ hf hfa rfl h hh hhN)
    (ObjectProperty.homMk (windowLevelHom ρ N a)) (prodVarietyFst (ambientVariety ρ N) S)
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    (square_of_hom_heq (rationalSlice_familyLattice_X_pow ρ φ hf hfa ef) rfl rfl rfl rfl HEq.rfl
      HEq.rfl HEq.rfl HEq.rfl) hpb
    (ObjectProperty.hom_ext _ (prod.lift_fst _ _)) d E _ hE hA hC hC₀
    (familyLift_obj_eq_homology ρ h f hh hhN hf hfa rfl E A) rfl

end SatakePackage.LanglandsSatake

end
