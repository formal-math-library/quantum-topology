import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.LiftInvariance
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SectionGeometry
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.RightActionSmooth

/-!
# The lift to graphs is invariant under jets on the right

A shear that keeps a closed subset of a noetherian space keeps its complement, so the locus of
loops is its own preimage under the jets on the right. As they act over the lattice, the lift of
any holonomic module to graphs has one inverse image along the action and along the projection.

## Main results

* `LanglandsSatake.preimage_eq_of_mapsTo`
* `LanglandsSatake.rightJetAction_mem_graphLocus_iff`
* `LanglandsSatake.nonempty_transferPullback_graphLift_rightJetAction_iso`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

/-- A homeomorphism of a noetherian space that maps a closed set into itself maps it onto
itself. -/
theorem preimage_eq_of_mapsTo {X : Type*} [TopologicalSpace X] [NoetherianSpace X] (h : X ≃ₜ X)
    {S : Set X} (hS : IsClosed S) (hm : Set.MapsTo h S S) : h ⁻¹' S = S := by
  obtain ⟨C, ⟨n, hn⟩, hmin⟩ := wellFounded_lt.has_min
    {C : Closeds X | ∃ n : ℕ, SetLike.coe C = (h^[n]) '' S} ⟨⟨S, hS⟩, 0, by simp⟩
  let C' : Closeds X := ⟨h '' (SetLike.coe C), h.isClosed_image.2 C.isClosed⟩
  have hC' : SetLike.coe C' = (h^[n + 1]) '' S := by
    show h '' _ = _
    rw [hn, Function.iterate_succ', Set.image_comp]
  have hle : C' ≤ C := fun x hx => by
    rw [← SetLike.mem_coe, hC'] at hx
    rw [← SetLike.mem_coe, hn]
    obtain ⟨s, hs, rfl⟩ := hx
    exact ⟨h s, hm hs, (congrFun (Function.iterate_succ h n) s).symm⟩
  have he : (h^[n + 1]) '' S = (h^[n]) '' S := by
    rw [← hC', ← hn]
    exact congrArg SetLike.coe (hle.eq_or_lt.resolve_right (hmin C' ⟨n + 1, hC'⟩))
  rw [Function.iterate_succ, Set.image_comp] at he
  have e := (h.injective.iterate n).image_injective he
  conv_lhs => rw [← e]
  exact h.injective.preimage_image S

/-- The value of a composite of four functors. -/
theorem comp₄_obj {A B C D E : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Category* E] (f₁ : A ⥤ B) (f₂ : B ⥤ C) (f₃ : C ⥤ D) (f₄ : D ⥤ E) (X : A) :
    (f₁ ⋙ f₂ ⋙ f₃ ⋙ f₄).obj X = f₄.obj (f₃.obj (f₂.obj (f₁.obj X))) :=
  rfl

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] (ρ : MatrixRealisation k H) {a b : ℕ}

/-- **The locus of loops is its own preimage under the jets on the right.** -/
theorem rightJetAction_mem_graphLocus_iff (hab : a ≤ b)
    (hJ : smoothSeparated k (affineJetScheme k H (2 * a)))
    (p : (graphAmbient ρ a b ⨯ affineJetScheme k H (2 * a)).left) :
    (rightJetAction ρ a b).left p ∈ graphLocus ρ a b ↔
      (prod.fst : _ ⟶ graphAmbient ρ a b).left p ∈ graphLocus ρ a b := by
  let Z := graphAmbient ρ a b ⨯ affineJetScheme k H (2 * a)
  obtain ⟨hs, -, hqc⟩ : smoothSeparated k Z :=
    smoothSeparated_prod (smoothSeparated_graphAmbient ρ a b) hJ
  have : Smooth Z.hom := hs
  have : QuasiCompact Z.hom := hqc
  have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  have : CompactSpace Z.left := QuasiCompact.compactSpace_of_compactSpace Z.hom
  have : IsNoetherian Z.left := ⟨⟩
  have := isIso_lift_rightJetAction ρ a b
  let θ := prod.lift (rightJetAction ρ a b) (prod.snd : _ ⟶ affineJetScheme k H (2 * a))
  have : IsIso θ.left := inferInstanceAs (IsIso ((Over.forget _).map θ))
  let h : Z.left ≃ₜ Z.left := TopCat.homeoOfIso (asIso θ.left.base)
  have hfst : ∀ q, (prod.fst : Z ⟶ graphAmbient ρ a b).left (h q) =
      (rightJetAction ρ a b).left q := fun q => by
    show (prod.fst : Z ⟶ graphAmbient ρ a b).left (θ.left q) = _
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, prod.lift_fst]
  have e := preimage_eq_of_mapsTo h (S := (prod.fst : Z ⟶ graphAmbient ρ a b).left ⁻¹'
      (graphLocus ρ a b : Set _))
    ((graphLocus ρ a b).isClosed.preimage (prod.fst : Z ⟶ _).left.continuous) fun q hq => by
      show (prod.fst : Z ⟶ graphAmbient ρ a b).left (h q) ∈ graphLocus ρ a b
      rw [hfst]
      exact rightJetAction_mem_graphLocus hab hq
  rw [← hfst]
  exact Set.ext_iff.1 e p

variable [CharZero k]

omit [IsAlgClosed k] [CharZero k] in
/-- The lowest sections with support of an inverse image, read at equal spaces and maps. -/
theorem heq_homology_supportedSections [∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T))]
    {Z Z' B B' : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] [Smooth Z'.hom] [Smooth B.hom]
    [Smooth B'.hom] [QuasiCompact Z.hom] [QuasiCompact Z'.hom] (hZ : Z = Z') (hB : B = B')
    {q : Z ⟶ B} {q' : Z' ⟶ B'} (hq : q ≍ q') {E : Closeds Z.left} {E' : Closeds Z'.left}
    (hE : E ≍ E') {K : SheafOfModules.{u} (differentialOperatorSheaf B)}
    {K' : SheafOfModules.{u} (differentialOperatorSheaf B')} (hK : K ≍ K')
    (n : ℤ) :
    (DerivedCategory.homologyFunctor _ n).obj
        ((derivedSupportedSections E _).obj ((shriekPullback q).obj
          ((DerivedCategory.singleFunctor _ 0).obj K))) ≍
      (DerivedCategory.homologyFunctor _ n).obj
        ((derivedSupportedSections E' _).obj ((shriekPullback q').obj
          ((DerivedCategory.singleFunctor _ 0).obj K'))) := by
  subst hZ hB
  cases hq
  cases hE
  cases hK
  exact HEq.rfl

/-- An object of a full subcategory through a lifted functor. -/
theorem lift_obj_obj {C D : Type*} [Category* C] [Category* D] (p : ObjectProperty D)
    (p₀ : ObjectProperty C) (G : C ⥤ D) {h} (x : p₀.FullSubcategory) :
    ((p.lift (p₀.ι ⋙ G) h).obj x).obj = G.obj x.obj :=
  rfl

omit [IsAlgClosed k] [CharZero k] in
/-- An iso of two inverse images, read at equal spaces. -/
theorem nonempty_transferPullback_iso_congr {T T' Z Z' : Over (Spec (CommRingCat.of k))}
    (hT : T = T') (hZ : Z = Z') {f f' : T ⟶ Z} {g g' : T' ⟶ Z'} (hf : f ≍ g) (hf' : f' ≍ g')
    {A : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {A' : SheafOfModules.{u} (differentialOperatorSheaf Z')} (hA : A ≍ A')
    (e : Nonempty (transferPullback f A ≅ transferPullback f' A)) :
    Nonempty (transferPullback g A' ≅ transferPullback g' A') := by
  subst hT hZ
  cases hf
  cases hf'
  cases hA
  exact e

/-- **The lift to graphs is invariant under jets on the right.** -/
theorem nonempty_transferPullback_graphLift_rightJetAction_iso {d : ℕ}
    (hd : SmoothOfRelativeDimension d (affineJetScheme k H (2 * a)).hom) (hab : a ≤ b)
    (hJ : smoothSeparated k (affineJetScheme k H (2 * a)))
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hM : haveI := ρ.smooth_latticeAmbient b k; IsHolonomicDModule M) :
    Nonempty (transferPullback (prod.fst : graphAmbient ρ a b ⨯ affineJetScheme k H (2 * a) ⟶ _)
        ((graphLift ρ a b).obj M) ≅
      transferPullback (rightJetAction ρ a b) ((graphLift ρ a b).obj M)) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  have hP : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs hP
  let Z : SmoothVariety k := ⟨graphAmbient ρ a b, smoothSeparated_graphAmbient ρ a b⟩
  let B : SmoothVariety k := ⟨ρ.latticeAmbient b k, smoothSeparated_latticeAmbient ρ b⟩
  let Z' : SmoothVariety k := ⟨_, smoothSeparated_prod (smoothSeparated_graphAmbient ρ a b) hJ⟩
  have := ρ.smooth_latticeAmbient b k
  let q : Z ⟶ B := ObjectProperty.homMk (graphLattice ρ a b)
  let g₁ : Z' ⟶ Z := ObjectProperty.homMk prod.fst
  let g₂ : Z' ⟶ Z := ObjectProperty.homMk (rightJetAction ρ a b)
  have : SmoothOfRelativeDimension d (toSchemeHom g₁) :=
    smoothOfRelativeDimension_prod_fst a d _
  have : SmoothOfRelativeDimension d (toSchemeHom g₂) :=
    smoothOfRelativeDimension_rightJetAction ρ a b d
  let M₀ : Hol.{u + 1} B := ⟨_, holonomicComplexes_of_module hM⟩
  obtain ⟨c₁⟩ := I.operations.pullComp g₁ q
  obtain ⟨c₂⟩ := I.operations.pullComp g₂ q
  have h : g₁ ≫ q = g₂ ≫ q :=
    ObjectProperty.hom_ext _ (rightJetAction_graphLattice (ρ := ρ) (a := a) b).symm
  have hlift : (graphLift ρ a b).obj M =
      (DerivedCategory.homologyFunctor _ (-(jetsDimension k H (2 * a) : ℤ))).obj
        ((derivedSupportedSections (graphLocus ρ a b) _).obj
          ((shriekPullback (graphLattice ρ a b)).obj
          ((DerivedCategory.singleFunctor _ 0).obj M))) :=
    (Functor.congr_obj (show graphLift ρ a b = DerivedCategory.singleFunctor _ 0 ⋙
      shriekPullback (graphLattice ρ a b) ⋙ derivedSupportedSections (graphLocus ρ a b) _ ⋙
        DerivedCategory.homologyFunctor _ (-(jetsDimension k H (2 * a) : ℤ)) from rfl) M).trans
      (comp₄_obj _ _ _ _ M)
  rw [hlift]
  refine nonempty_transferPullback_iso_congr (T := Z'.obj) (Z := Z.obj) (f := g₁.hom) (f' := g₂.hom)
    (A := (DerivedCategory.homologyFunctor _ (-(jetsDimension k H (2 * a) : ℤ))).obj
      ((derivedSupportedSections (graphLocus ρ a b) _).obj (((hP.holPull q).obj M₀).obj)))
    rfl rfl HEq.rfl HEq.rfl
    ((heq_of_eq (congrArg (fun x => (DerivedCategory.homologyFunctor _
        (-(jetsDimension k H (2 * a) : ℤ))).obj
          ((derivedSupportedSections (graphLocus ρ a b) _).obj x))
        (lift_obj_obj (holonomicComplexes Z.obj) (holonomicComplexes B.obj) (shriekPullback q.hom)
          M₀))).trans (heq_homology_supportedSections (Z := Z.obj) (B := B.obj) (q := q.hom)
        (Z' := graphAmbient ρ a b) (B' := ρ.latticeAmbient b k) (q' := graphLattice ρ a b)
        (E := graphLocus ρ a b) (K := M) (K' := M) rfl rfl HEq.rfl HEq.rfl HEq.rfl _)) ?_
  exact nonempty_transferPullback_homology_supportedSections_iso I g₁ g₂ d (graphLocus ρ a b)
    (fun p => (rightJetAction_mem_graphLocus_iff ρ hab hJ p).symm)
    ((hP.holPull q).obj M₀).property
    ⟨(holonomicComplexes Z'.obj).ι.mapIso (c₁.app M₀ ≪≫
      eqToIso (congrArg (fun f => (hP.holPull f).obj M₀) h) ≪≫ (c₂.app M₀).symm)⟩
    (-(jetsDimension k H (2 * a) : ℤ))

end SatakePackage.LanglandsSatake

end
