import Canon.Lemmas.LanglandsSatake.Convolution.LiftInvarianceConverse
import Canon.Lemmas.LanglandsSatake.Convolution.LiftOfInvariant
import Canon.Lemmas.LanglandsSatake.Convolution.LiftRetraction
import Canon.Lemmas.LanglandsSatake.Convolution.SatakeWindows
import Canon.Lemmas.LanglandsSatake.Weight.SelfDual
import Canon.Lemmas.SatakeTheory.IntermediateClauses

/-!
# Lifts to graphs of loops and duality

The dual of the lift of a module of the Satake category to the graphs of loops is invariant like the
lift, so it is a lift again.  Lifts are exact and fully faithful, so the dual of the lift of a
simple module is the lift of a simple module with the same support, which is the module itself.

## Main results

* `SatakeTheory.exists_duality_graphLift_iso`: the dual of a lift is a lift.
* `SatakeTheory.isSimpleDModule_of_iso_duality_graphLift`: of a simple module when the first is.
* `SatakeTheory.nonempty_duality_graphLift_iso`: lifts of simple modules are self-dual.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands ClassicalLanglands.ProperComparison
  DerivedCategory DerivedGeometry LanglandsSatake LanglandsStatement Opposite TopologicalSpace

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H} {a b : ℕ}

/-- A functor keeps a monomorphism when the short exact sequence it begins stays exact. -/
private theorem mono_map_of_shortExact {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] (F : C ⥤ D) [F.PreservesZeroMorphisms] {A B : C} (f : A ⟶ B)
    (h : ((ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).map F).ShortExact) :
    Mono (F.map f) :=
  h.mono_f

/-- An object of the subcategory on which four functors give the identity. -/
private theorem nonempty_iso_of_retraction {C D E F : Type*} [Category* C] [Category* D]
    [Category* E] [Category* F] {W : ObjectProperty C} {F₁ : C ⥤ D} {F₂ : D ⥤ E} {F₃ : E ⥤ F}
    {F₄ : F ⥤ C} (h : Nonempty (W.ι ⋙ F₁ ⋙ F₂ ⋙ F₃ ⋙ F₄ ≅ W.ι)) {A : C} (hA : W A) :
    Nonempty (F₄.obj (F₃.obj (F₂.obj (F₁.obj A))) ≅ A) :=
  h.map fun e => e.app ⟨A, hA⟩

section Lifts

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The modules of a window are holonomic and of its level. -/
theorem levelModules_of_windowModules {N : ℕ}
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
    (hA : windowModules ρ P a (a + N) A) : levelModules ρ a N A := by
  have hz := hA.2.1.isZeroOn_boundedPoints_compl
  rw [Nat.add_sub_cancel_left] at hz
  exact ⟨hA.1.1, hz⟩

variable (hG : HopfAlgebra.IsReductive k H) (hab : a ≤ b)
  {A T : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  (hA : windowModules ρ P a b A) (hT : windowModules ρ P a b T)

include hG hab hA

/-- A module vanishes where its lift does. -/
theorem isZeroOn_of_isZeroOn_graphLift {V : (ρ.latticeAmbient b k).left.Opens}
    (hV : IsZeroOn ((graphLift ρ a b).obj A) ((graphLattice ρ a b).left ⁻¹ᵁ V)) :
    IsZeroOn A V := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hab
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨e⟩ := nonempty_iso_of_retraction
    (nonempty_retraction_graphLift_levelModules hG P ρ a N) (levelModules_of_windowModules hA)
  exact (isZeroOn_homology_directImage_single (smoothSeparated_graphAmbient ρ a (a + N))
    (smoothSeparated_latticeAmbient ρ (a + N)) (graphLattice ρ a (a + N))
    (isHolonomicDModule_graphLift ρ hA.1.1) hV _).of_iso e

include hT

/-- The lifts are fully faithful. -/
theorem bijective_map_graphLift : Function.Bijective fun f : A ⟶ T => (graphLift ρ a b).map f := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact bijective_graphLift_map hG P ρ (levelModules_of_windowModules hA)
    (levelModules_of_windowModules hT)

/-- The lifts keep monomorphisms. -/
theorem mono_map_graphLift (f : A ⟶ T) [Mono f] : Mono ((graphLift ρ a b).map f) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hsh : (ShortComplex.mk f (cokernel.π f) (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel f }
  have hTq := isQuasicoherent_of_isHolonomic hT.1.1
  have hq := isQuasicoherentDModule_cokernel f (isQuasicoherent_of_isHolonomic hA.1.1) hTq
  exact mono_map_of_shortExact _ f (shortExact_map_graphLift hG P ρ hsh
    (levelModules_of_windowModules hA) ⟨hT.1.1.of_epi (cokernel.π f) hq,
      isZeroOn_of_epi (cokernel.π f) hTq hq (levelModules_of_windowModules hT).2⟩)

end Lifts

variable (hG : HopfAlgebra.IsReductive k H) (hab : a ≤ b)
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {A T : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}

include hG hab

/-- **The dual of a lift is a lift.** -/
theorem exists_duality_graphLift_iso (hA : windowModules ρ P a b A) :
    ∃ T, windowModules ρ P a b T ∧
      Nonempty ((duality (graphAmbient ρ a b)).obj
        (op ((singleFunctor _ 0).obj ((graphLift ρ a b).obj A))) ≅
          (singleFunctor _ 0).obj ((graphLift ρ a b).obj T)) := by
  have : Algebra.Smooth k H := hG.1
  have hL := isHolonomicDModule_graphLift (a := a) ρ hA.1.1
  obtain ⟨B, hB, ⟨e⟩⟩ := exists_isHolonomicDModule_iso_duality hL
  have hJ : ∀ m, smoothSeparated k (affineJetScheme k H m) := fun m =>
    haveI := JetAlgebra.smooth k H m
    smoothSeparated_baseOver (k := k) (JetAlgebra k H m)
  have hd := fun m => smoothOfRelativeDimension_jets (k := k) (H := H) hG m
  have := (hJ (2 * a)).1
  have := (hJ (2 * b)).1
  have hr : IsInvariantAlong (rightJetAction ρ a b) prod.fst B := by
    have := hd (2 * a)
    have := smooth_prod_hom (smooth_graphAmbient ρ a b) (hJ (2 * a)).1
    have := smoothOfRelativeDimension_rightJetAction ρ a b (jetsDimension k H (2 * a))
    have := smoothOfRelativeDimension_prod_fst (H := H) a (jetsDimension k H (2 * a))
      (graphAmbient ρ a b)
    exact isInvariantAlong_of_iso_duality _ _ (jetsDimension k H (2 * a))
      (jetsDimension k H (2 * a)) hL (isQuasicoherent_of_isHolonomic hB)
      (isInvariantAlong_of_nonempty_iso _ _ (isQuasicoherent_of_isHolonomic hL)
        ((nonempty_transferPullback_graphLift_rightJetAction_iso ρ (hd _) hab (hJ _) hA.1.1).map
          Iso.symm)) e
  have hl : IsInvariantAlong (prod.lift (prod.snd ≫ jetGraph ρ b) prod.fst ≫ graphComp ρ a b b)
      (prod.fst : graphAmbient ρ a b ⨯ affineJetScheme k H (2 * b) ⟶ _) B := by
    have := JetAlgebra.smooth k H (2 * b)
    have := smooth_prod_hom (smooth_graphAmbient ρ a b) (hJ (2 * b)).1
    obtain ⟨hp, hq⟩ := smoothOfRelativeDimension_translation ρ (a := a)
      (fun j => ρ.jetMatrix_rightInverse j b) (C := fun j => ρ.jetMatrix j b) (hd (2 * b))
    have : SmoothOfRelativeDimension (jetsDimension k H (2 * b))
      (prod.lift (prod.snd ≫ jetGraph ρ b) prod.fst ≫ graphComp ρ a b b).left := hq
    have : SmoothOfRelativeDimension (jetsDimension k H (2 * b))
      (prod.fst : graphAmbient ρ a b ⨯ affineJetScheme k H (2 * b) ⟶ _).left := hp
    exact isInvariantAlong_of_iso_duality _ _ (jetsDimension k H (2 * b))
      (jetsDimension k H (2 * b)) hL (isQuasicoherent_of_isHolonomic hB)
      (isInvariantAlong_of_nonempty_iso _ _ (isQuasicoherent_of_isHolonomic hL)
        ((nonempty_transferPullback_graphLift_iso ρ (hd _) hab (smoothSeparated_graphAmbient ρ a b)
          (smoothSeparated_latticeAmbient ρ b) (hJ _)
          (smoothSeparated_familySource ρ (JetAlgebra k H (2 * b)) b) hA.1.1 hA.1.2.2).map
            Iso.symm)) e
  have h0 : IsZeroOn B (graphLocus ρ a b).compl := isZeroOn_of_iso_duality hL e fun O hO =>
    isZeroOn_of_isZero_restrictModules (isZero_restrictModules_graphLift ρ a b A) O hO
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨T, hT, hTW, ⟨i⟩⟩ := exists_graphLift_iso_of_invariant hG P ρ hB h0 hr
  have hs := isSatakeModule_of_isInvariantAlong_graphLift hG P ρ hT hTW (hl.of_iso i.symm)
    ((isQuasicoherentDModule _).prop_of_iso i.symm (isQuasicoherent_of_isHolonomic hB))
  exact ⟨T, (windowModules_iff hab).2 ⟨hs.1, by rw [Nat.add_sub_cancel_left]; exact hs.2⟩,
    ⟨e ≪≫ (singleFunctor _ 0).mapIso i.symm⟩⟩

/-- A monomorphism to the module with dual lift `A` gives a map from `A`, which is only zero when
it is and only a monomorphism when it is invertible. -/
theorem exists_dual_of_mono {Y : SheafOfModules.{u} (differentialOperatorSheaf _)}
    (hA : windowModules ρ P a b A) (hT : windowModules ρ P a b T) (hY : windowModules ρ P a b Y)
    (e : (duality (graphAmbient ρ a b)).obj
        (op ((singleFunctor _ 0).obj ((graphLift ρ a b).obj T))) ≅
      (singleFunctor _ 0).obj ((graphLift ρ a b).obj A)) (g : Y ⟶ T) [Mono g] :
    ∃ Y', windowModules ρ P a b Y' ∧ ∃ ψ : A ⟶ Y', (ψ = 0 → g = 0) ∧ (Mono ψ → IsIso g) := by
  let L := graphLift ρ a b
  let s := singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a b))) 0
  let D := duality (graphAmbient ρ a b)
  have hL {Z} (hZ : windowModules ρ P a b Z) : IsHolonomicDModule (L.obj Z) :=
    isHolonomicDModule_graphLift ρ hZ.1.1
  obtain ⟨Y', hY', ⟨c⟩⟩ := exists_duality_graphLift_iso hG hab hY
  obtain ⟨ψ, hψ⟩ := (bijective_map_graphLift hG hab hA hY').2
    (s.preimage (e.inv ≫ D.map (s.map (L.map g)).op ≫ c.hom))
  have hφ : s.map (L.map ψ) = e.inv ≫ D.map (s.map (L.map g)).op ≫ c.hom :=
    (congrArg s.map hψ).trans (s.map_preimage _)
  refine ⟨Y', hY', ψ, fun h => (bijective_map_graphLift hG hab hY hT).1 ?_, fun h => ?_⟩
  · have := isIso_biduality_app_single _ (isHolonomicDModule_iff.1 (hL hT)).1 0
    refine (singleFunctor_map_eq_zero_of_natTrans (biduality _) (L.map g) ?_).trans
      (L.map_zero _ _).symm
    have h0 : s.map (L.map ψ) = 0 := by rw [h, L.map_zero, s.map_zero]
    rw [← cancel_mono c.hom, ← cancel_epi e.inv, ← hφ, h0, zero_comp, comp_zero]
  · have := mono_map_graphLift hG hab hY hT g
    have := mono_map_graphLift hG hab hA hY' ψ
    have : Epi (L.map ψ) :=
      epi_of_mono_of_map_eq_duality (L.map g) (isQuasicoherent_of_isHolonomic (hL hY)) (hL hT)
        e.symm c hφ
    have : IsIso (L.map ψ) := isIso_of_mono_of_epi _
    have : IsIso (D.map (s.map (L.map g)).op) := by
      have : IsIso (e.inv ≫ D.map (s.map (L.map g)).op ≫ c.hom) := hφ ▸ inferInstance
      have := IsIso.of_isIso_comp_left e.inv (D.map (s.map (L.map g)).op ≫ c.hom)
      exact IsIso.of_isIso_comp_right _ c.hom
    have : IsIso (L.map g) := isIso_of_isIso_map_duality (L.map g) (hL hY) (hL hT)
    obtain ⟨h, hh⟩ := (bijective_map_graphLift hG hab hT hY).2 (inv (L.map g))
    exact ⟨h, (bijective_map_graphLift hG hab hY hY).1 (by simp [dsimp% hh, L]),
      (bijective_map_graphLift hG hab hT hT).1 (by simp [dsimp% hh, L])⟩

/-- **The dual of the lift of a simple module is the lift of a simple module.** -/
theorem isSimpleDModule_of_iso_duality_graphLift (hA : windowModules ρ P a b A)
    (hS : IsSimpleDModule A) (hT : windowModules ρ P a b T)
    (e : (duality (graphAmbient ρ a b)).obj
        (op ((singleFunctor _ 0).obj ((graphLift ρ a b).obj A))) ≅
      (singleFunctor _ 0).obj ((graphLift ρ a b).obj T)) : IsSimpleDModule T := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨hq, hs⟩ := hS
  obtain ⟨e'⟩ := nonempty_duality_iso_of_iso_duality (isHolonomicDModule_graphLift ρ hA.1.1) e
  refine ⟨isQuasicoherent_of_isHolonomic hT.1.1, ⟨fun {Y} g _ => ⟨fun _ h => ?_, fun hne => ?_⟩⟩⟩
  · have h0 : 𝟙 T = 0 := congrArg (·.hom) ((IsIso.inv_hom_id g).symm.trans
      ((congrArg (inv g ≫ ·) h).trans comp_zero))
    have hz := ((duality (graphAmbient ρ a b)).map_isZero ((singleFunctor _ 0).map_isZero
      ((graphLift ρ a b).map_isZero ((IsZero.iff_id_eq_zero _).2 h0))).op).of_iso e'.symm
    exact Simple.not_isZero (⟨A, hq⟩ : DModule _) ((IsZero.iff_id_eq_zero _).2
      (ObjectProperty.hom_ext _ ((bijective_map_graphLift hG hab hA hA).1
        ((singleFunctor _ 0).map_injective (hz.eq_of_src _ _)))))
  · have : Mono g.hom := inferInstanceAs (Mono ((isQuasicoherentDModule _).ι.map g))
    have hY : windowModules ρ P a b Y.obj :=
      (windowModules_iff hab).2 ⟨isSatakeModule_of_mono hT.1 g.hom Y.property,
        hT.2.1.imp fun _ h => ⟨h.1, fun V hV => isZeroOn_of_mono g.hom (h.2 V hV)⟩⟩
    obtain ⟨Y', hY', ψ, hψ, hg⟩ := exists_dual_of_mono hG hab hA hT hY e' g.hom
    let ψ' : (⟨A, hq⟩ : DModule _) ⟶ ⟨Y', isQuasicoherent_of_isHolonomic hY'.1.1⟩ :=
      ObjectProperty.homMk ψ
    have : Mono ψ' := mono_of_nonzero_from_simple fun h =>
      hne (ObjectProperty.hom_ext _ (hψ (congrArg (·.hom) h)))
    have : IsIso ((isQuasicoherentDModule _).ι.map g) :=
      hg (inferInstanceAs (Mono ((isQuasicoherentDModule _).ι.map ψ')))
    exact isIso_of_fully_faithful (isQuasicoherentDModule _).ι g

/-- A module whose lift is dual to the lift of `A` vanishes where `A` does. -/
theorem isZeroOn_of_iso_duality_graphLift (hA : windowModules ρ P a b A)
    (hT : windowModules ρ P a b T)
    (e : (duality (graphAmbient ρ a b)).obj
        (op ((singleFunctor _ 0).obj ((graphLift ρ a b).obj A))) ≅
      (singleFunctor _ 0).obj ((graphLift ρ a b).obj T)) {V : (ρ.latticeAmbient b k).left.Opens}
    (hV : IsZeroOn A V) : IsZeroOn T V := by
  refine isZeroOn_of_isZeroOn_graphLift hG hab hT
    (isZeroOn_of_iso_duality (isHolonomicDModule_graphLift ρ hA.1.1) e ?_)
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact isZeroOn_graphLift hG P ρ hA.1.1 (levelModules_of_windowModules hA).2 hV

/-- **The lifts of the simple modules of the Satake category are self-dual.** -/
theorem nonempty_duality_graphLift_iso (hA : windowModules ρ P a b A) (hS : IsSimpleDModule A) :
    Nonempty ((duality (graphAmbient ρ a b)).obj
        (op ((singleFunctor _ 0).obj ((graphLift ρ a b).obj A))) ≅
      (singleFunctor _ 0).obj ((graphLift ρ a b).obj A)) := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨m, hm, hI⟩ := ρ.exists_isIntersectionCohomology_of_mono hG P (𝟙 A) hA.1 hS
  obtain ⟨T, hT, ⟨e⟩⟩ := exists_duality_graphLift_iso hG hab hA
  obtain ⟨e'⟩ := nonempty_duality_iso_of_iso_duality (isHolonomicDModule_graphLift ρ hA.1.1) e
  have hpt : ρ.loopClosedPoint b (P.loopPoint m) ∈ ρ.schubertCell P b m :=
    ((ρ.schubertCell_inter_closedPoints hG P hm).superset ⟨_, ⟨hI.1, 1, by simp⟩, rfl⟩).1
  obtain ⟨i⟩ := ρ.nonempty_iso_intersectionCohomology_of_support hG P hm hI
    (isSimpleDModule_of_iso_duality_graphLift hG hab hA hS hT e)
    (isZeroOn_of_iso_duality_graphLift hG hab hA hT e (isZeroOn_of_isIntermediateExtension hI.2))
    (fun W hW h => hI.2.subset_of_isZeroOn (ρ.isLocallyClosed_schubertCell P m)
      (ρ.isIrreducible_schubertCell hG P hm hI.1) W.isOpen.isClosed_compl
      (by
        convert isZeroOn_of_iso_duality_graphLift hG hab hT hA e' h using 1
        ext x
        simp) hpt hW)
    fun _ _ _ hE => hE T (isQuasicoherent_of_isHolonomic hT.1.1) hT.1.2.2
  exact ⟨e ≪≫ (singleFunctor _ 0).mapIso ((graphLift ρ a b).mapIso i)⟩

end SatakeTheory

end
