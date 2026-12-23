import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftExact
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LocalEssentialImage
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.LiftLocalGraph
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.InvariantAlong.SatakeAbelian
import Canon.Lemmas.SatakeTheory.Package.SatakeCategory.SmoothPullbackIntermediate

/-!
# The lift to graphs is local on the lattices

A holonomic module of level `N` that vanishes on an open `V` of the lattices has a lift to graphs
that vanishes over `V`. As the lift is exact on these modules, it takes a map bijective on the
sections inside `V` to a map bijective on the sections over `V`.

## Main results

* `LanglandsSatake.isZeroOn_graphLift`
* `LanglandsSatake.bijective_graphLift_map_app`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Topology TopologicalSpace DerivedGeometry Opposite
  ClassicalLanglands SatakePackage.ClassicalLanglands ClassicalLanglands.ProperComparison
  LanglandsStatement

open AlgebraicGeometry (LoopGroup)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient

section General

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- A map that is invertible on restriction to an open is bijective on the sections inside it. -/
theorem bijective_app_of_isIso_restrictModules {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {A B : SheafOfModules.{u} R}
    (f : A ⟶ B) {V : Opens T} [IsIso ((restrictModules V R).map f)] {O : Opens T} (hO : O ≤ V) :
    Function.Bijective (f.val.app (op O)) := by
  let O' : Opens ((Opens.toTopCat T).obj V) :=
    ⟨Subtype.val ⁻¹' (O : Set T), O.2.preimage continuous_subtype_val⟩
  have hO' : (openImage V).obj O' = O := SetLike.coe_injective
    ((Set.image_preimage_eq_iff (f := Subtype.val)).2 (by simpa using hO))
  let G := SheafOfModules.forget (restrictSheafRing V R) ⋙ PresheafOfModules.toPresheaf _
  have h := (ConcreteCategory.isIso_iff_bijective
    ((G.map ((restrictModules V R).map f)).app (op O'))).1 inferInstance
  change Function.Bijective (f.val.app (op ((openImage V).obj O'))) at h
  rwa [hO'] at h

/-- A map of D-modules bijective on the sections inside an open is invertible on restriction. -/
theorem isIso_restrictModules_map_of_bijective
    {A B : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : A ⟶ B) (V : X.left.Opens)
        (hf : ∀ V' ≤ V, Function.Bijective (f.val.app (op V'))) :
    IsIso ((restrictModules V (differentialOperatorSheaf X)).map f) :=
  isIso_restrictModules_map f hf

/-- A map of D-modules invertible on restriction to an open is bijective on the sections inside. -/
theorem bijective_dModuleMap_app {A B : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (f : A ⟶ B) (V : X.left.Opens) [IsIso ((restrictModules V (differentialOperatorSheaf X)).map f)]
    {O : X.left.Opens} (hO : O ≤ V) : Function.Bijective (f.val.app (op O)) :=
  bijective_app_of_isIso_restrictModules f hO

/-- A module that vanishes on two opens vanishes on their union. -/
theorem isZeroOn_sup {V V' : X.left.Opens} (h : IsZeroOn M V) (h' : IsZeroOn M V') :
    IsZeroOn M (V ⊔ V') := fun O hO => ⟨fun _ _ => dSections_ext_nhds fun _ hx =>
  (hO hx).elim
    (fun hV => ⟨O ⊓ V, inf_le_left, ⟨hx, hV⟩, (h _ inf_le_right).elim _ _⟩)
    (fun hV => ⟨O ⊓ V', inf_le_left, ⟨hx, hV⟩, (h' _ inf_le_right).elim _ _⟩)⟩

/-- A functor `L` that is exact on the objects with a property `Q`, and keeps those killed by the
exact functor `r` among those killed by `r'`, keeps a map inverted by `r` among those inverted by
`r'`. -/
theorem isIso_map_map_of_shortExact {C D E F : Type*} [Category* C] [Category* D] [Category* E]
    [Category* F] [Abelian C] [Abelian D] [Abelian E] [Abelian F] (L : C ⥤ D) (r : C ⥤ E)
    (r' : D ⥤ F) [L.PreservesZeroMorphisms] [r.PreservesZeroMorphisms] [r'.PreservesZeroMorphisms]
    [PreservesFiniteLimits r] [PreservesFiniteColimits r] [PreservesFiniteLimits r']
    [PreservesFiniteColimits r'] (Q : C → Prop)
    (hL : ∀ S : ShortComplex C, S.ShortExact → Q S.X₁ → Q S.X₃ → (S.map L).ShortExact)
    (hr : ∀ A, Q A → IsZero (r.obj A) → IsZero (r'.obj (L.obj A))) {A B : C} (f : A ⟶ B)
    (hK : Q (kernel f)) (hI : Q (Abelian.coimage f))
    (hC : Q (cokernel (Abelian.factorThruCoimage f))) (hf : IsIso (r.map f)) :
    IsIso (r'.map (L.map f)) := by
  let π := Abelian.coimage.π f
  let m := Abelian.factorThruCoimage f
  have hS₁ : (ShortComplex.mk (kernel.ι f) π (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
  have hS₂ : (ShortComplex.mk m (cokernel.π m) (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
  have hπm : π ≫ m = f := Abelian.coimage.fac f
  have : IsIso (r.map π ≫ r.map m) := by rwa [← r.map_comp, hπm]
  have : IsIso (r.map π) :=
    have := mono_of_mono (r.map π) (r.map m)
    isIso_of_mono_of_epi _
  have : IsIso (r.map m) := IsIso.of_isIso_comp_left (r.map π) (r.map m)
  have : IsIso (r'.map (L.map π)) := ((hL _ hS₁ hK hI).map_of_exact r').isIso_g_iff.2
    (hr _ hK ((hS₁.map_of_exact r).isIso_g_iff.1 ‹_›))
  have : IsIso (r'.map (L.map m)) := ((hL _ hS₂ hI hC).map_of_exact r').isIso_f_iff.2
    (hr _ hC ((hS₂.map_of_exact r).isIso_f_iff.1 ‹_›))
  rw [← hπm, L.map_comp, r'.map_comp]
  infer_instance

/-- A functor `L` of D-modules that is exact on the modules with a property `Q`, and takes those
that vanish on `V` to modules that vanish on `V'`, takes a map bijective inside `V` to one
bijective inside `V'`. -/
theorem bijective_map_app_of_shortExact {Y : Over (Spec (CommRingCat.of k))}
    (L : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y)) [L.PreservesZeroMorphisms]
    (Q : SheafOfModules.{u} (differentialOperatorSheaf X) → Prop)
    (hL : ∀ S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X)), S.ShortExact →
      Q S.X₁ → Q S.X₃ → (S.map L).ShortExact) {V : X.left.Opens} {V' : Y.left.Opens}
    (hV : ∀ A, Q A → IsZeroOn A V → IsZeroOn (L.obj A) V')
    {A B : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : A ⟶ B)
    (hK : Q (kernel f)) (hI : Q (Abelian.coimage f))
    (hC : Q (cokernel (Abelian.factorThruCoimage f)))
    (hf : ∀ O ≤ V, Function.Bijective (f.val.app (op O))) {O : Y.left.Opens} (hO : O ≤ V') :
    Function.Bijective ((L.map f).val.app (op O)) :=
  have := isIso_map_map_of_shortExact L (restrictModules V _) (restrictModules V' _) Q hL
    (fun K hK h => isZero_restrictModules_of_isZeroOn
      (hV K hK (isZeroOn_of_isZero_restrictModules h))) f hK hI hC
    (isIso_restrictModules_map_of_bijective f V hf)
  bijective_dModuleMap_app _ _ hO

end General

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) {M N : ℕ}

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The lift vanishes over the lattices off the closure of the points of level `N`. -/
theorem isZeroOn_graphLift_compl
    (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k))) :
    IsZeroOn ((graphLift ρ M (M + N)).obj A) ((graphLattice ρ M (M + N)).left ⁻¹ᵁ
      ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
        isClosed_closure.isOpen_compl⟩) :=
  fun O hO => isZeroOn_of_isZero_restrictModules (isZero_restrictModules_graphLift ρ M (M + N) A) O
    fun _ hx hxE => hO hx (graphLattice_mem_closure ρ M N ((coe_graphLocus ρ M N).subset hxE))

include hG P in
/-- An open with the points of the loops of level `N` holds the closure of their set. -/
theorem closure_boundedPoints_subset {S : (ρ.latticeAmbient (M + N) k).left.Opens}
    (hS : ∀ g, ρ.IsBounded N g → ρ.loopClosedPoint (M + N) g ∈ S) :
    closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}) ⊆ S := by
  have : JacobsonSpace (ρ.latticeAmbient (M + N) k).left :=
    LocallyOfFiniteType.jacobsonSpace (ρ.latticeAmbient (M + N) k).hom
  intro x hx
  by_contra hxS
  obtain ⟨y, ⟨hyC, hyS⟩, hyc⟩ := nonempty_inter_closedPoints
    (Z := closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}) ∩ (S : Set _)ᶜ)
    ⟨x, hx, hxS⟩ (isClosed_closure.inter S.2.isClosed_compl).isLocallyClosed
  obtain ⟨g, hg, rfl⟩ :=
    (closure_boundedPoints_inter_closedPoints hG P ρ (L := M + N) (N := N) (by omega)).subset
      ⟨hyC, hyc⟩
  exact hyS (hS g hg)

include hG P in
/-- **The lift of a module of level `N` vanishing on an open vanishes over it.** -/
theorem isZeroOn_graphLift
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k))}
    (hA : IsHolonomicDModule A)
    (hAW : IsZeroOn A ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩)
    {V : (ρ.latticeAmbient (M + N) k).left.Opens} (hV : IsZeroOn A V) :
    IsZeroOn ((graphLift ρ M (M + N)).obj A) ((graphLattice ρ M (M + N)).left ⁻¹ᵁ V) := by
  intro O hO
  have hchart := fun g : {g : LoopGroup k H k // ρ.IsBounded N g} =>
    exists_graphChart hG P ρ M N g.2
  choose U Y i hgU hic hid hrange hover using hchart
  refine ⟨fun a b => dSections_ext_nhds fun x hx => ?_⟩
  let q := (graphLattice ρ M (M + N)).left
  let W : (ρ.latticeAmbient (M + N) k).left.Opens :=
    ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩
  by_cases hxW : q x ∈ W
  · exact ⟨O ⊓ q ⁻¹ᵁ W, inf_le_left, ⟨hx, hxW⟩,
      (isZeroOn_graphLift_compl ρ A _ inf_le_right).elim _ _⟩
  obtain ⟨g, hg⟩ := Opens.mem_iSup.1 (closure_boundedPoints_subset hG P ρ (S := ⨆ g, U g)
    (fun g hg => Opens.mem_iSup.2 ⟨⟨g, hg⟩, hgU ⟨g, hg⟩⟩) (not_not.1 hxW))
  let Z := graphVariety ρ M (M + N)
  let Vg : Z.obj.left.Opens := q ⁻¹ᵁ U g
  let j := openInclusion Z Vg
  let p := (i g ≫ j).hom ≫ graphLattice ρ M (M + N)
  have : IsClosedImmersion (toSchemeHom (i g)) := hic g
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * M)) p.left := by
    change SmoothOfRelativeDimension _ ((toSchemeHom (i g) ≫ _) ≫ _)
    rw [Category.assoc]
    exact hid g
  have hZ : smoothSeparated k (graphAmbient ρ M (M + N)) := Z.property
  have hB : smoothSeparated k (ρ.latticeAmbient (M + N) k) := (ambientVariety ρ (M + N)).property
  let i' : Y g ⟶ restrictOpen ⟨graphAmbient ρ M (M + N), hZ⟩ Vg := i g
  have : IsClosedImmersion (toSchemeHom i') := hic g
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * M))
      ((i' ≫ openInclusion ⟨graphAmbient ρ M (M + N), hZ⟩ Vg).hom ≫
        graphLattice ρ M (M + N)).left :=
    ‹SmoothOfRelativeDimension (jetsDimension k H (2 * M)) p.left›
  obtain ⟨e⟩ := nonempty_restrict_graphLift_iso ρ M (M + N) hZ hB (W ⊔ V) hA
    (isZeroOn_sup hAW hV) Vg i'
    (fun y hy => hrange g y ((coe_graphLocus ρ M N).subset hy)) fun y hy => by
      by_contra h
      exact hy ((coe_graphLocus ρ M N).ge
        (hover g y (not_not.1 fun h' => h (Or.inl h'))))
  have hp : IsZeroOn ((transferBimodule p).sheafTensorOnSheaves.obj A)
      (p.left ⁻¹ᵁ (W ⊔ V)) :=
    isZeroOn_transferPullback p hA.isQuasicoherent (isZeroOn_sup hAW hV)
  have : IsClosedImmersion (i g).hom.left := hic g
  have := (Y g).property.1
  have := (restrictOpen Z Vg).property.1
  have hz : IsZeroOn ((restrictDModules j.hom).obj ((graphLift ρ M (M + N)).obj A))
      (j.hom.left ⁻¹ᵁ (q ⁻¹ᵁ (W ⊔ V))) :=
    IsZeroOn.of_iso e.symm ((isZeroOn_pushforwardDModule_iff (i g).hom _).2 hp)
  let O' : Opens (restrictOpen Z Vg).obj.left := j.hom.left ⁻¹ᵁ O
  have hO' : O' ≤ j.hom.left ⁻¹ᵁ (q ⁻¹ᵁ (W ⊔ V)) := fun y hy => Or.inr (hO hy)
  refine ⟨j.hom.left ''ᵁ O', ?_, ⟨⟨x, hg⟩, hx, rfl⟩, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hy
  · exact (hz O' hO').elim _ _

include hG P in
/-- **The lift of a map bijective inside an open is bijective over it.** -/
theorem bijective_graphLift_map_app
    {A B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k))}
    (f : A ⟶ B) (hA : IsHolonomicDModule A ∧ IsZeroOn A
      ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
        isClosed_closure.isOpen_compl⟩)
    (hB : IsHolonomicDModule B ∧ IsZeroOn B
      ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
        isClosed_closure.isOpen_compl⟩)
    {V : (ρ.latticeAmbient (M + N) k).left.Opens}
    (hf : ∀ V' ≤ V, Function.Bijective (f.val.app (op V')))
    {O : (graphAmbient ρ M (M + N)).left.Opens}
    (hO : O ≤ (graphLattice ρ M (M + N)).left ⁻¹ᵁ V) :
    Function.Bijective (((graphLift ρ M (M + N)).map f).val.app (op O)) := by
  let Q (K : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k))) : Prop :=
    IsHolonomicDModule K ∧ IsZeroOn K ⟨(closure (ρ.loopClosedPoint (M + N) ''
      {g | ρ.IsBounded N g}))ᶜ, isClosed_closure.isOpen_compl⟩
  have hI : Q (Abelian.coimage f) :=
    ⟨isHolonomicDModule_cokernel _ (isHolonomicDModule_kernel f hA.1 hB.1) hA.1,
      isZeroOn_of_mono (Abelian.factorThruCoimage f) hB.2⟩
  have hC := isHolonomicDModule_cokernel (Abelian.factorThruCoimage f) hI.1 hB.1
  exact bijective_map_app_of_shortExact (graphLift ρ M (M + N)) Q
    (fun _ hS h₁ h₃ => shortExact_map_graphLift hG P ρ hS h₁ h₃)
    (fun _ hK h => isZeroOn_graphLift hG P ρ hK.1 hK.2 h) f
    ⟨isHolonomicDModule_kernel f hA.1 hB.1, isZeroOn_of_mono (kernel.ι f) hA.2⟩ hI
    ⟨hC, isZeroOn_of_epi (cokernel.π _) hB.1.isQuasicoherent hC.isQuasicoherent hB.2⟩ hf hO

end SatakePackage.LanglandsSatake

end
