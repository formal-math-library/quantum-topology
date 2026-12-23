import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftLocalZero
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.RestrictionExtension

/-!
# Modules on graphs that are locally lifts are lifts

Let the lattices be covered, round the points of the loops of level `N`, by opens `U g` over
each of whose affine opens the lift to graphs is fully faithful. A module on the graphs that
vanishes off the locus and is over each `U g` the lift of a module of level `N` is the lift of a
module of level `N`: the local modules glue, as their transition maps are unique.

## Main results

* `LanglandsSatake.exists_graphLift_iso_of_local`
-/

noncomputable section

universe u

open CategoryTheory Limits ZeroObject AlgebraicGeometry Topology TopologicalSpace DerivedGeometry
  Opposite ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

open AlgebraicGeometry (LoopGroup)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient

/-- Every map from the image of `M` to `F` is the image of one map from `M` to `E`, followed by
`u`. -/
private def IsUniversalFrom {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D) (M : C) {E : C}
    {F : D} (u : L.obj E ⟶ F) : Prop :=
  Function.Bijective fun h : M ⟶ E => L.map h ≫ u

private theorem IsUniversalFrom.bijective {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D}
    {M : C} {E : C} {F : D} {u : L.obj E ⟶ F} (h : IsUniversalFrom L M u) :
    Function.Bijective fun h : M ⟶ E => L.map h ≫ u := h

section General

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {W : X.left.Opens}

omit [CharZero k] [Smooth X.hom] in
/-- An extension of a module vanishing on an open vanishes there. -/
theorem isZeroOn_extendFromOpen (V : X.left.Opens)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (h : IsZeroOn M W) :
    IsZeroOn ((extendFromOpen V (differentialOperatorSheaf X)).obj M) W :=
  fun O hO => h (V ⊓ O) (inf_le_right.trans hO)

omit [CharZero k] [Smooth X.hom] in
/-- A finite product of modules vanishing on an open vanishes there. -/
theorem isZeroOn_prod {ι : Type} [Finite ι]
    (A : ι → SheafOfModules.{u} (differentialOperatorSheaf X)) (h : ∀ i, IsZeroOn (A i) W) :
    IsZeroOn (∏ᶜ A) W := by
  let V : Opens X.left.toTopCat := W
  let r := restrictModules V (differentialOperatorSheaf X)
  refine isZeroOn_of_isZero_restrictModules (IsZero.of_iso ?_ (PreservesProduct.iso r A))
  exact (IsZero.iff_id_eq_zero _).2 (Pi.hom_ext _ _ fun i =>
    (isZero_restrictModules_of_isZeroOn (h i)).eq_of_tgt _ _)

omit [CharZero k] [Smooth X.hom] in
/-- There is one map into a module that vanishes on the opens it is determined by. -/
theorem subsingleton_hom_of_isZeroOn {V : X.left.Opens}
    {A B : SheafOfModules.{u} (differentialOperatorSheaf X)} (h : IsZeroOn B V) :
    Subsingleton (A ⟶ (extendFromOpen V (differentialOperatorSheaf X)).obj B) :=
  ⟨fun _ _ => SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun O => ModuleCat.hom_ext <|
    LinearMap.ext fun _ => (h (V ⊓ O.unop) inf_le_left).elim _ _⟩

variable [IsSeparated X.hom] [QuasiCompact X.hom] {Y : Over (Spec (CommRingCat.of k))}
  (q : Y.left ⟶ X.left)
  {L : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y)} {κ : Type*} {U : κ → X.left.Opens}
  (hU : ∀ x ∉ W, ∃ g, x ∈ U g) {A : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  (hA : IsZeroOn A (q ⁻¹ᵁ W)) (hL : ∀ T, IsZeroOn (L.obj T) (q ⁻¹ᵁ W))

include hU hA hL in
/-- **The image of a functor fully faithful on a cover is local**, for the holonomic modules that
vanish on an open. -/
theorem exists_iso_of_local_lift
    (hiso : ∀ {B C : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : B ⟶ C),
      IsHolonomicDModule B ∧ IsZeroOn B W → IsHolonomicDModule C ∧ IsZeroOn C W →
      ∀ {V : X.left.Opens}, (∀ V' ≤ V, Function.Bijective (f.val.app (op V'))) →
        ∀ {O : Y.left.Opens}, O ≤ q ⁻¹ᵁ V → Function.Bijective ((L.map f).val.app (op O)))
    (hbij : ∀ g (V : X.left.Opens), IsAffineOpen V → V ≤ U g →
      ∀ B C : SheafOfModules.{u} (differentialOperatorSheaf X),
        IsHolonomicDModule B → IsZeroOn B W → IsHolonomicDModule C → IsZeroOn C W →
        Function.Bijective fun h : B ⟶ (extendFromOpen V (differentialOperatorSheaf X)).obj C =>
          L.map h ≫ (extendFromOpenUnit (q ⁻¹ᵁ V) (differentialOperatorSheaf Y)).app _)
    (hlift : ∀ g, ∃ T, IsHolonomicDModule T ∧ IsZeroOn T W ∧
      ∃ a : L.obj T ⟶ (extendFromOpen (q ⁻¹ᵁ U g) (differentialOperatorSheaf Y)).obj A,
        ∀ O ≤ q ⁻¹ᵁ U g, Function.Bijective (a.val.app (op O))) :
    ∃ T, IsHolonomicDModule T ∧ IsZeroOn T W ∧ Nonempty (L.obj T ≅ A) := by
  classical
  let Lev : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X)) := fun T =>
    IsHolonomicDModule T ∧ IsZeroOn T W
  let 𝒱 : X.left.Opens → Prop := fun V => IsAffineOpen V ∧ ((∃ g, V ≤ U g) ∨ V ≤ W)
  have : X.left.IsSeparated := ⟨by
    rw [← terminal.comp_from X.hom]
    infer_instance⟩
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  -- an affine cover
  have hx : ∀ x, ∃ V, 𝒱 V ∧ x ∈ V := fun x => by
    obtain ⟨S₀, hS₀, hxS⟩ : ∃ S₀ : X.left.Opens, ((∃ g, S₀ ≤ U g) ∨ S₀ ≤ W) ∧ x ∈ S₀ := by
      by_cases h : x ∈ W
      · exact ⟨W, Or.inr le_rfl, h⟩
      · obtain ⟨g, hg⟩ := hU x h
        exact ⟨U g, Or.inl ⟨g, le_rfl⟩, hg⟩
    obtain ⟨V, hV, hxV, hVS⟩ := exists_isAffineOpen_mem_and_subset hxS
    refine ⟨V, ⟨hV, ?_⟩, hxV⟩
    exact hS₀.imp (fun ⟨g, hg⟩ => ⟨g, le_trans hVS hg⟩) fun h => le_trans hVS h
  choose V hV hxV using hx
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X.left))
    (fun x => (V x).2) fun x _ => Set.mem_iUnion.2 ⟨x, hxV x⟩
  let ι : Type := Fin s.card
  let U' : ι → X.left.Opens := fun i => V (s.equivFin.symm i).1
  have hqU : ⨆ i, q ⁻¹ᵁ U' i = ⊤ := eq_top_iff.2 fun y _ => by
    obtain ⟨x, hxs, hy⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ (q y)))
    exact Opens.mem_iSup.2 ⟨s.equivFin ⟨x, hxs⟩, by simpa [U'] using hy⟩
  -- the class of modules
  have hqc : ∀ V : X.left.Opens, IsAffineOpen V → QuasiCompact V.ι := fun V hV => by
    have : IsAffine V := hV
    have : IsAffineHom V.ι := MorphismProperty.of_postcomp (W := @IsAffineHom)
      (W' := @IsSeparated) V.ι (terminal.from X.left) inferInstance inferInstance
    infer_instance
  have hLev : ∀ V : X.left.Opens, IsAffineOpen V → ∀ T, Lev T →
      Lev ((extendFromOpen V (differentialOperatorSheaf X)).obj T) := fun V hV T hT =>
    haveI := hqc V hV
    ⟨isHolonomicDModule_extendFromOpen V hT.1, isZeroOn_extendFromOpen V hT.2⟩
  have h0 : Lev 0 := ⟨ClassicalLanglands.isHolonomicDModule_of_isZero (isZero_zero _), fun O _ =>
    ⟨fun a b => (congr(($((isZero_zero _).eq_of_src
        (𝟙 (0 : SheafOfModules.{u} (differentialOperatorSheaf X))) 0)).val.app
      (op O) a) : a = 0).trans (congr(($((isZero_zero _).eq_of_src
        (𝟙 (0 : SheafOfModules.{u} (differentialOperatorSheaf X))) 0)).val.app
          (op O) b) : b = 0).symm⟩⟩
  -- full faithfulness on the members
  have hbij' : ∀ V T T', 𝒱 V → Lev T → Lev T' → IsUniversalFrom L T
      ((extendFromOpenUnit (q ⁻¹ᵁ V) (differentialOperatorSheaf Y)).app
        (L.obj ((extendFromOpen V (differentialOperatorSheaf X)).obj T'))) := by
    intro V T T' hV hT hT'
    obtain ⟨hVa, ⟨g, hg⟩ | hVW⟩ := hV
    · exact hbij g V hVa hg T T' hT.1 hT.2 hT'.1 hT'.2
    · have h₁ := subsingleton_hom_of_isZeroOn (A := T) (B := T') fun O hO =>
        hT'.2 O (le_trans hO hVW)
      have h₂ := subsingleton_hom_of_isZeroOn (A := L.obj T)
        (B := L.obj ((extendFromOpen V (differentialOperatorSheaf X)).obj T'))
        (V := q ⁻¹ᵁ V) fun O hO => hL _ O (le_trans hO (q.preimage_mono hVW))
      exact ⟨fun x y _ => h₁.elim x y, fun y => ⟨0, h₂.elim _ _⟩⟩
  -- the local lifts
  have hloc : ∀ i, ∃ T, Lev T ∧ ∃ a : L.obj T ⟶
      (extendFromOpen (q ⁻¹ᵁ U' i) (differentialOperatorSheaf Y)).obj A,
      ∀ O ≤ q ⁻¹ᵁ U' i, Function.Bijective (a.val.app (op O)) := by
    intro i
    obtain ⟨hVa, ⟨g, hg⟩ | hVW⟩ := hV (s.equivFin.symm i).1
    · obtain ⟨T, hT, hTW, a, ha⟩ := hlift g
      refine ⟨T, ⟨hT, hTW⟩, a ≫ (extendFromOpenMap (differentialOperatorSheaf Y)
        (q.preimage_mono hg)).app A, fun O hO => ?_⟩
      exact (bijective_extendFromOpenMap_app (q.preimage_mono hg)
        (inf_le_right.trans hO)).comp (ha O (hO.trans (q.preimage_mono hg)))
    · refine ⟨0, h0, 0, fun O hO => ?_⟩
      have := hL 0 O (le_trans hO (q.preimage_mono hVW))
      have := hA (q ⁻¹ᵁ U' i ⊓ O) (inf_le_left.trans (q.preimage_mono hVW))
      exact ⟨fun a b _ => Subsingleton.elim (α := dSections _ O) a b,
        fun y => ⟨0, Subsingleton.elim (α := dSections A (q ⁻¹ᵁ U' i ⊓ O)) _ y⟩⟩
  choose T hT a ha using hloc
  obtain ⟨T₀, hT₀, e⟩ := exists_iso_of_local_essImage L Lev
    (Opens.map q.base).obj 𝒱 U' (fun V V' h => q.preimage_mono h) hqU (fun _ _ => rfl)
    (fun i => hV _) (fun V V' hV hV' => ⟨hV.1.inf hV'.1,
      hV.2.imp (fun ⟨g, hg⟩ => ⟨g, inf_le_left.trans hg⟩) fun h => inf_le_left.trans h⟩)
    (fun V T hV hT => hLev V hV.1 T hT)
    (fun A hA => ⟨(IsHolonomicDModule (X := X)).prop_product fun i => (hA i).1,
      isZeroOn_prod A fun i => (hA i).2⟩)
    (fun A hA => ⟨(IsHolonomicDModule (X := X)).prop_product fun i => (hA i).1,
      isZeroOn_prod A fun i => (hA i).2⟩)
    (fun f hA hB => ⟨isHolonomicDModule_kernel f hA.1 hB.1, isZeroOn_of_mono (kernel.ι f) hA.2⟩)
    (fun V T T' f _ hT hT' hf O hO => hiso f hT hT' hf hO)
    (fun V M N hV hM hN => IsUniversalFrom.bijective (by exact hbij' V M N hV hM hN)) T hT a ha
  exact ⟨T₀, hT₀.1, hT₀.2, e⟩

end General

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) {M N : ℕ}

include hG P in
/-- **A module that is locally a lift is a lift.** -/
theorem exists_graphLift_iso_of_local
    {A : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ M (M + N)))}
    (hA : IsZeroOn A (graphLocus ρ M (M + N)).compl)
    (U : {g : LoopGroup k H k // ρ.IsBounded N g} → (ρ.latticeAmbient (M + N) k).left.Opens)
    (hgU : ∀ g, ρ.loopClosedPoint (M + N) g.1 ∈ U g)
    (hbij : ∀ g (V : (ρ.latticeAmbient (M + N) k).left.Opens), IsAffineOpen V → V ≤ U g →
      ∀ B C : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k)),
        IsHolonomicDModule B → IsZeroOn B ⟨(closure (ρ.loopClosedPoint (M + N) ''
            {g | ρ.IsBounded N g}))ᶜ, isClosed_closure.isOpen_compl⟩ →
        IsHolonomicDModule C → IsZeroOn C ⟨(closure (ρ.loopClosedPoint (M + N) ''
            {g | ρ.IsBounded N g}))ᶜ, isClosed_closure.isOpen_compl⟩ →
        Function.Bijective fun h : B ⟶
            (extendFromOpen V (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k))).obj C =>
          (graphLift ρ M (M + N)).map h ≫
            (extendFromOpenUnit ((graphLattice ρ M (M + N)).left ⁻¹ᵁ V)
              (differentialOperatorSheaf (graphAmbient ρ M (M + N)))).app _)
    (hlift : ∀ g, ∃ T, IsHolonomicDModule T ∧ IsZeroOn T ⟨(closure (ρ.loopClosedPoint (M + N) ''
            {g | ρ.IsBounded N g}))ᶜ, isClosed_closure.isOpen_compl⟩ ∧
        Nonempty ((restrictDModules (openInclusion (graphVariety ρ M (M + N))
            ((graphLattice ρ M (M + N)).left ⁻¹ᵁ U g)).hom).obj ((graphLift ρ M (M + N)).obj T) ≅
          (restrictDModules (openInclusion (graphVariety ρ M (M + N))
            ((graphLattice ρ M (M + N)).left ⁻¹ᵁ U g)).hom).obj A)) :
    ∃ T, IsHolonomicDModule T ∧ IsZeroOn T ⟨(closure (ρ.loopClosedPoint (M + N) ''
        {g | ρ.IsBounded N g}))ᶜ, isClosed_closure.isOpen_compl⟩ ∧
      Nonempty ((graphLift ρ M (M + N)).obj T ≅ A) := by
  have : IsSeparated (ρ.latticeAmbient (M + N) k).hom := (ambientVariety ρ (M + N)).property.2.1
  have : QuasiCompact (ρ.latticeAmbient (M + N) k).hom := (ambientVariety ρ (M + N)).property.2.2
  refine exists_iso_of_local_lift (graphLattice ρ M (M + N)).left (fun x hx => ?_) (fun O hO => ?_)
    (isZeroOn_graphLift_compl ρ) (bijective_graphLift_map_app hG P ρ) hbij fun g => ?_
  · exact Opens.mem_iSup.1 (closure_boundedPoints_subset hG P ρ (S := ⨆ g, U g)
      (fun g hg => Opens.mem_iSup.2 ⟨⟨g, hg⟩, hgU ⟨g, hg⟩⟩) (not_not.1 hx))
  · exact hA O fun x hx hxE =>
      hO hx (graphLattice_mem_closure ρ M N ((coe_graphLocus ρ M N).subset hxE))
  · obtain ⟨T, hT, hTW, ⟨e⟩⟩ := hlift g
    refine ⟨T, hT, hTW, ?_⟩
    have h := exists_bijective_map_extendFromOpen
      (openInclusion (graphVariety ρ M (M + N)) ((graphLattice ρ M (M + N)).left ⁻¹ᵁ U g)).hom e
    have hr : (openInclusion (graphVariety ρ M (M + N))
        ((graphLattice ρ M (M + N)).left ⁻¹ᵁ U g)).hom.left.opensRange =
          (graphLattice ρ M (M + N)).left ⁻¹ᵁ U g := Scheme.Opens.opensRange_ι _
    exact hr ▸ h

end SatakePackage.LanglandsSatake

end
