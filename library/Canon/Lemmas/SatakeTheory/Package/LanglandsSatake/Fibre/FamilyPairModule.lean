import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyLowestProducts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyOpenChart
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyOpenModule
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyPairProfile

/-!
# The module of a family of pairs

Let a complex on pairs over a curve be a product with the base near a fibre, where it is a shift of
a direct image with the costalk profiles of twisted pairs.  Let `L` be its lowest truncation and
suppose that off the fibre the direct image `M` of `L` to the second lattices is `σ_* q^!` of a
module in degree `d`, `q` the projection of relative dimension `d`.  Then `M` is a holonomic module
without submodules or quotients on the fibre, its fibre is in degree one the direct image of the
lowest cohomology of the fibre of the complex, and off the fibre it is `σ_*` of the inverse image of that module.

## Main results

* `LanglandsSatake.isGE_pull_openInclusion_of_range`,
  `LanglandsSatake.bounds_pull_openInclusion_of_range`: bounds along an open immersion.
* `LanglandsSatake.exists_minimal_module_of_family`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated Opposite DerivedGeometry
  DerivedCategory

open ClassicalLanglands ClassicalLanglands.ProperComparison

open LanglandsStatement (MatrixRealisation)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

/-- The value of a functor is a module in degree one when an object with this value has the module
as its shift. -/
private theorem nonempty_single_one_iso {A D : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] [Category* D] {Q : ObjectProperty (DerivedCategory A)}
    [Q.IsStableUnderShift ℤ] {X : Q.FullSubcategory} {F : D ⥤ DerivedCategory A} {Y Y' : D}
    (hX : X.obj = F.obj Y) (e : Y ≅ Y') {N : A}
    (h : (X⟦(1 : ℤ)⟧).obj ≅ (singleFunctor A 0).obj N) :
    Nonempty (F.obj Y' ≅ (singleFunctor A (1 : ℤ)).obj N) :=
  ⟨(F.mapIso e).symm ≪≫ eqToIso hX.symm ≪≫ (shiftFunctor _ (1 : ℤ)).preimageIso
    (((Q.ι.commShiftIso (1 : ℤ)).app X).symm ≪≫ h ≪≫
      (((singleFunctors A).shiftIso (1 : ℤ) 0 1 (by omega)).app N).symm)⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {P : HolonomicPreservation.{w} k}

omit [IsAlgClosed k] in
/-- An open immersion factors the inclusion of its range, up to isomorphism. -/
theorem exists_pull_openInclusion_iso {U' T : SmoothVariety k} (j : U' ⟶ T)
    [IsOpenImmersion (toSchemeHom j)] (U : T.obj.left.Opens)
    (hU : (toSchemeHom j).opensRange = U) (M : Hol.{w} T) :
    ∃ f : restrictOpen T U ⟶ U', SmoothOfRelativeDimension 0 f.hom.left ∧
      Nonempty ((P.holPull f).obj ((P.holPull j).obj M) ≅
        (P.holPull (openInclusion T U)).obj M) := by
  have hr : Set.range (toSchemeHom j) = U := congrArg SetLike.coe hU
  have := isIso_openLift j U hr
  let e := asIso (openLift j U hr.le)
  have : IsIso e.inv.hom.left :=
    inferInstanceAs (IsIso (((ObjectProperty.ι _) ⋙ Over.forget _).map e.inv))
  have he : e.inv ≫ j = openInclusion T U := by
    rw [Iso.inv_comp_eq]
    exact (openLift_comp j U hr.le).symm
  obtain ⟨c⟩ := P.nonempty_holPullComp e.inv j
  exact ⟨e.inv, inferInstance, ⟨c.app M ≪≫ (eqToIso (congrArg P.holPull he)).app M⟩⟩

omit [IsAlgClosed k] in
/-- Lower bounds along an open immersion are lower bounds on its range. -/
theorem isGE_pull_openInclusion_of_range {U' T : SmoothVariety k} (j : U' ⟶ T)
    [IsOpenImmersion (toSchemeHom j)] (U : T.obj.left.Opens)
    (hU : (toSchemeHom j).opensRange = U) (M : Hol.{w} T) (n : ℤ)
    (h : ((P.holPull j).obj M).obj.IsGE n) :
    ((P.holPull (openInclusion T U)).obj M).obj.IsGE n := by
  obtain ⟨f, hf, ⟨e⟩⟩ := exists_pull_openInclusion_iso (P := P) j U hU M
  have h₁ := isGE_holPull_of_smooth P f 0 _ n h
  simp only [Nat.cast_zero, neg_zero, add_zero] at h₁
  exact @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
    ((holonomicComplexes _).ι.mapIso e) _ h₁

omit [IsAlgClosed k] in
/-- Bounds along an open immersion are bounds on its range. -/
theorem bounds_pull_openInclusion_of_range {U' T : SmoothVariety k} (j : U' ⟶ T)
    [IsOpenImmersion (toSchemeHom j)] (U : T.obj.left.Opens)
    (hU : (toSchemeHom j).opensRange = U) (M : Hol.{w} T)
    (h : ((P.holPull j).obj M).obj.IsGE 0 ∧ ((P.holPull j).obj M).obj.IsLE 0) :
    ((P.holPull (openInclusion T U)).obj M).obj.IsGE 0 ∧
      ((P.holPull (openInclusion T U)).obj M).obj.IsLE 0 := by
  obtain ⟨f, hf, ⟨e⟩⟩ := exists_pull_openInclusion_iso (P := P) j U hU M
  have h₂ := isLE_holPull_of_smooth P f 0 _ 0 h.2
  simp only [Nat.cast_zero, neg_zero, add_zero] at h₂
  exact ⟨isGE_pull_openInclusion_of_range j U hU M 0 h.1,
    @Triangulated.TStructure.isLE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
      ((holonomicComplexes _).ι.mapIso e) _ h₂⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (B : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) {M M' : ℕ} {S : Finset ((X →+ ℤ) × (X →+ ℤ))}
  (hG : HopfAlgebra.IsReductive k H) (hS : ∀ p ∈ S, B.IsDominant p.1 ∧ B.IsDominant p.2)

attribute [local instance] smooth_ambientPair

include hG hS in
/-- **The module of a family of pairs.** -/
theorem exists_minimal_module_of_family {T' T C : SmoothVariety k} (π : T' ⟶ T)
    [IsProper (toSchemeHom π)] (base : T' ⟶ C)
    [SmoothOfRelativeDimension 1 (toSchemeHom (toPoint C))]
    (i : ambientVariety ρ M' ⟶ T) [IsClosedImmersion (toSchemeHom i)] {U : T.obj.left.Opens}
    [IsAffineHom U.ι] (hU : ∀ p, p ∈ U ∨ p ∈ Set.range (toSchemeHom i))
    (hi : ∀ y, toSchemeHom i y ∉ U) (i' : ambientPair ρ M M' ⟶ T')
    (hsq : IsPullback (toSchemeHom i') (toSchemeHom (pairSnd ρ M M')) (toSchemeHom π)
      (toSchemeHom i))
    (z : ambientPair ρ M M' ⟶ point) (s : point ⟶ C)
    (hfib : IsPullback (toSchemeHom i') (toSchemeHom z) (toSchemeHom base) (toSchemeHom s))
    {K L G : Hol.{w} T'} (hK : K.obj.IsGE 0) {a : L ⟶ K} {b : K ⟶ G} {c : G ⟶ L⟦(1 : ℤ)⟧}
    (hd : Triangle.mk a b c ∈ distTriang _) (hL : L.obj.IsLE 0) (hG' : G.obj.IsGE 1)
    (hloc : ∀ x : point ⟶ ambientPair ρ M M', ∃ W : T'.obj.left.Opens,
      pointImage (x ≫ i') ∈ W ∧ (IsZero ((P.holPull (openInclusion T' W)).obj K) ∨
        ∃ (T₁ V : SmoothVariety k) (ι : T₁ ⟶ restrictOpen T' W) (f : T₁ ⟶ V) (K₁ : Hol.{w} V),
          IsClosedImmersion (toSchemeHom ι) ∧
          IsPullback (toSchemeHom f) (toSchemeHom (ι ≫ openInclusion T' W ≫ base))
            (toSchemeHom (toPoint V)) (toSchemeHom (toPoint C)) ∧
          Nonempty ((P.holPull (openInclusion T' W)).obj K ≅
            (P.holPush ι).obj ((P.holPull f).obj K₁))))
    {S₀ : SmoothVariety k} (π₀ : S₀ ⟶ ambientPair ρ M M') (E : Hol.{w} S₀)
    (hprof : ∀ n : ℤ, HasPairCostalks ρ B P S (pushHomology (P := P) π₀ E n) ∧
      HasPairCostalks ρ B P S ((P.holDual _).obj (op (pushHomology (P := P) π₀ E n))))
    (m : ℤ) (e₀ : (P.holPull i').obj K ≅ ((P.holPush π₀).obj E)⟦m⟧)
    {U' T₁ V : SmoothVariety k} (j : U' ⟶ T) [IsOpenImmersion (toSchemeHom j)]
    (hj : (toSchemeHom j).opensRange = U) (σ : T₁ ⟶ U') [IsClosedImmersion (toSchemeHom σ)]
    (q : T₁ ⟶ V) (d : ℕ) [SmoothOfRelativeDimension d (toSchemeHom q)] {K₁ : Hol.{w} V}
    {N₁ : SheafOfModules.{u} (differentialOperatorSheaf V.obj)}
    (eK₁ : K₁.obj ≅ ((singleFunctor _ 0).obj N₁)⟦-(d : ℤ)⟧)
    (e₁ : (P.holPull j).obj ((P.holPush π).obj L) ≅ (P.holPush σ).obj ((P.holPull q).obj K₁)) :
    ∃ (N : SheafOfModules.{u} (differentialOperatorSheaf T.obj))
      (N₀ : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient M' k))),
      IsHolonomicDModule N ∧ IsHolonomicDModule N₀ ∧
      Nonempty (((P.holPush π).obj L).obj ≅ (singleFunctor _ 0).obj N) ∧
      (∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf T.obj)) (f : Q ⟶ N), Mono f →
        isQuasicoherentDModule T.obj Q → IsZero (Q.over U) → IsZero Q) ∧
      (∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf T.obj)) (p : N ⟶ Q), Epi p →
        isQuasicoherentDModule T.obj Q → IsZero (Q.over U) → IsZero Q) ∧
      Nonempty (((P.holPush (pairSnd ρ M M')).obj (pushHomology (P := P) π₀ E (m + 1))).obj ≅
        (singleFunctor _ 0).obj N₀) ∧
      Nonempty ((shriekPullback i.hom).obj ((singleFunctor _ 0).obj N) ≅
        (singleFunctor _ (1 : ℤ)).obj N₀) ∧
      Nonempty ((restrictDModules j.hom).obj N ≅ (pushforwardDModule σ.hom).obj
        ((transferBimodule q.hom).sheafTensorOnSheaves.obj N₁)) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  have hlocL : ∀ x : point ⟶ ambientPair ρ M M', ∃ W : T'.obj.left.Opens,
      pointImage (x ≫ i') ∈ W ∧ (IsZero ((P.holPull (openInclusion T' W)).obj L) ∨
        ∃ (T₁ V : SmoothVariety k) (ι : T₁ ⟶ restrictOpen T' W) (f : T₁ ⟶ V) (K₁ : Hol.{w} V),
          IsClosedImmersion (toSchemeHom ι) ∧
          IsPullback (toSchemeHom f) (toSchemeHom (ι ≫ openInclusion T' W ≫ base))
            (toSchemeHom (toPoint V)) (toSchemeHom (toPoint C)) ∧
          Nonempty ((P.holPull (openInclusion T' W)).obj L ≅
            (P.holPush ι).obj ((P.holPull f).obj K₁))) := fun x => by
    obtain ⟨W, hx, h⟩ := hloc x
    rcases exists_local_product_lowest P I base (c := 1) s hK hd hL hG' h with
      hz | ⟨T₁, V, ι, f, K', hι, hb, -, e⟩
    · exact ⟨W, hx, Or.inl hz⟩
    · exact ⟨W, hx, Or.inr ⟨T₁, V, ι, f, K', hι, hb, e⟩⟩
  obtain ⟨b₁, b₂, b₃⟩ :=
    bounds_pull_lowest_of_products P I base (c := 1) i' z s hfib hK hloc hd hL hG'
  obtain ⟨hp, hp'⟩ := hasPairCostalks_pull_lowest B ρ i' π₀ E hprof hd m e₀ b₁ b₂ b₃
  obtain ⟨hge, hle⟩ := bounds_pull_openInclusion_of_range j U hj _
    (isGE_isLE_pull_of_openChart j σ q d eK₁ e₁)
  obtain ⟨N, N₀, hN, hN₀, ⟨eN⟩, hsub, hquot, h₁, h₂⟩ :=
    exists_minimal_module_of_pairCostalks B ρ hG hS π base i hU hi i' hsq z s hfib L hlocL hge hle
      hp hp'
  obtain ⟨eF⟩ := exists_pull_lowest_shift_iso_pushHomology i' π₀ hd E m e₀ b₁ b₂ b₃
  obtain ⟨e₂⟩ := h₁
  obtain ⟨e₃⟩ := h₂
  exact ⟨N, N₀, hN, hN₀, ⟨eN⟩, hsub, hquot,
    ⟨((holonomicComplexes _).ι.mapIso ((P.holPush _).mapIso eF)).symm ≪≫ e₂⟩,
    nonempty_single_one_iso (F := shriekPullback i.hom) rfl eN e₃,
    nonempty_restrictDModules_iso_of_openChart j σ q d eK₁ e₁ eN⟩

end SatakePackage.LanglandsSatake

end
