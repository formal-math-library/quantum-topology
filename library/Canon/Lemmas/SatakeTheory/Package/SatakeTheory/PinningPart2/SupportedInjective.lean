import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.DirectImageBound
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.LocalForm
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.HolonomicOperations
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.NaturalDuality
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.Fibre.Excision
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.Fibre.SupportComparison
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SupportedDeRhamBound
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateSupport

/-!
# Low de Rham classes are seen on a large open

Let a holonomic module live on a closed `K` and let `W` be an open with `K ∖ W` of dimension at
most `e` in the part of dimension `n`. A class `O_n ⟶ M` of degree `q` with `q + e < n` that
vanishes on `W` is zero: it comes from the part supported off `W`, whose cohomology modules live
on `K ∖ W` and have no such classes.

## Main results

* `DerivedCategory.subsingleton_hom_shift_of_forall_homology`
* `SatakeTheory.ext_eq_zero_of_restrictDModules_eq_zero`
-/

noncomputable section

universe w' w v u

open CategoryTheory Limits Pretriangulated

namespace SatakePackage.DerivedCategory

open _root_.DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A morphism into the second object of a distinguished triangle which dies in the third comes from
the first. -/
theorem exists_eq_comp_of_distTriang {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {X Y Z A : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C)
    (a : A ⟶ Y) (ha : a ≫ g = 0) : ∃ b : A ⟶ X, a = b ≫ f :=
  Triangle.coyoneda_exact₂ _ hT a ha

/-- Morphisms into a bounded complex vanish when those into its shifted cohomology do. -/
theorem subsingleton_hom_shift_of_forall_homology (S : DerivedCategory C) {K : DerivedCategory C}
    {a b q : ℤ} (ha : K.IsGE a) (hb : K.IsLE b)
    (h : ∀ i, a ≤ i → Subsingleton
      (S ⟶ ((singleFunctor C 0).obj ((homologyFunctor C i).obj K))⟦q - i⟧)) :
    Subsingleton (S ⟶ K⟦q⟧) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b + 1 ≤ a + m := ⟨(b + 1 - a).toNat, by omega⟩
  induction m generalizing b K with
  | zero =>
    have hz : IsZero K := TStructure.t.isZero K b a (by omega)
    exact ⟨fun f g => ((shiftFunctor _ q).map_isZero hz).eq_of_tgt f g⟩
  | succ m ih =>
    rcases lt_or_ge b a with hba | hba
    · exact ih ha hb h (by omega)
    obtain ⟨T, hT, rfl, h₁, h₁', hiso, ⟨e⟩⟩ := exists_triangle_top_homology K a b hba
    have h₁s : Subsingleton (S ⟶ T.obj₁⟦q⟧) := ih h₁ h₁' (fun i hi => ?_) (by omega)
    · have h₃ : Subsingleton (S ⟶ T.obj₃⟦q⟧) := by
        have : Subsingleton (S ⟶ ((singleFunctors C).functor 0 ⋙
            shiftFunctor (DerivedCategory C) (q - b)).obj ((homologyFunctor C b).obj T.obj₂)) :=
          h b hba
        exact ((shiftFunctor _ q).mapIso e ≪≫
          (((singleFunctors C).shiftIso q (b - q) b (by omega)).app _) ≪≫
          ((((singleFunctors C).shiftIso (q - b) (b - q) 0 (by omega)).app _)).symm).homToEquiv
            (Z := S) |>.subsingleton
      refine subsingleton_of_forall_eq 0 fun f => ?_
      obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished T hT q) f
        (h₃.elim _ _)
      exact (congrArg (· ≫ _) (h₁s.elim g 0)).trans zero_comp
    · rcases lt_or_ge i b with hib | hib
      · obtain ⟨ei⟩ := hiso i hib
        have := h i hi
        exact ((shiftFunctor _ (q - i)).mapIso
          ((singleFunctor C 0).mapIso ei)).homToEquiv (Z := S) |>.subsingleton
      · exact ⟨fun f g => ((shiftFunctor _ _).map_isZero ((singleFunctor C 0).map_isZero
          (isZero_of_isLE T.obj₁ (b - 1) i (by omega)))).eq_of_tgt f g⟩

end SatakePackage.DerivedCategory

open Abelian AlgebraicGeometry TopologicalSpace DerivedCategory SatakePackage.DerivedCategory
  DerivedGeometry ClassicalLanglands LanglandsStatement SatakePackage.LanglandsStatement
  LanglandsSatake SatakePackage.LanglandsSatake ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

attribute [local instance] SheafOfModules.hasExt

/-- A class that dies under an exact functor which sees all classes of `B` dies in the derived
category under every exact functor that inverts `f : B ⟶ A`. -/
private theorem map_hom_eq_zero_of_mapExactFunctor_eq_zero {C : Type*} [Category* C] [Abelian C]
    {D : Type*} [Category* D] [Abelian D] {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{w} C] [HasDerivedCategory.{v} E] [HasExt.{w'} C] [HasExt.{w'} D]
    [HasExt.{w'} E] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] {A B M : C}
    (f : B ⟶ A) {q : ℕ} (hF : Function.Bijective (F.mapExtAddHom B M q)) (hf : IsIso (G.map f))
    {L : DerivedCategory C ⥤ DerivedCategory E}
    (e : L ≅ G.mapDerivedCategory) (v : Ext.{w'} A M q) (hv : v.mapExactFunctor F = 0) :
    L.map v.hom = 0 := by
  have h0 : (Ext.mk₀ f).comp v (zero_add q) = 0 := hF.1 <| by
    rw [map_zero, Functor.mapExtAddHom_apply, Ext.mapExactFunctor_comp, hv, Ext.comp_zero]
  have h1 : v.mapExactFunctor G = 0 := by
    have h := congrArg
      (fun a => (Ext.mk₀ (inv (G.map f))).comp (a.mapExactFunctor G) (zero_add q)) h0
    simpa only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_zero,
      Ext.mk₀_comp_mk₀_assoc, IsIso.inv_hom_id, Ext.mk₀_id_comp, Ext.comp_zero] using h
  have h := congrArg Ext.hom h1
  rw [Ext.mapExactFunctor_hom, Ext.zero_hom, Preadditive.IsIso.comp_left_eq_zero,
    Preadditive.IsIso.comp_right_eq_zero, ShiftedHom.map] at h
  rw [← cancel_mono (e.hom.app _), e.hom.naturality, (Preadditive.IsIso.comp_right_eq_zero _ _).1 h,
    comp_zero, zero_comp]

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

set_option maxHeartbeats 1000000 in
-- each mention of the operations synthesises the instances of the family of holonomic complexes
/-- **A low class of a holonomic module that vanishes on a large open is zero.** -/
theorem ext_eq_zero_of_restrictDModules_eq_zero {X V : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom] (j : V ⟶ X) [IsOpenImmersion j.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
    {K : Set X.left} (hK : IsClosed K)
    (hM₀ : ∀ x, x ∉ K → IsZero ((SheafOfModules.stalkAb _ x).obj M)) {n e : ℕ}
    (hn : K \ Set.range j.left ⊆ dimensionLocus X n)
    (hdim : topologicalKrullDim ↥(K \ Set.range j.left) ≤ (e : ℕ)) {q : ℕ}
    (hq : (K \ Set.range j.left).Nonempty → q + e < n)
    (v : Ext.{u} (structureModuleOfDim X n) M q)
    (hv : v.mapExactFunctor (restrictDModules j) = 0) : v = 0 := by
  obtain ⟨X, rfl⟩ : ∃ X' : SmoothVariety k, X'.obj = X := ⟨⟨X, ‹_›, ‹_›, ‹_›⟩, rfl⟩
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  let P : HolonomicPreservation.{u + 1} k := LanglandsSatake.holonomicPreservation
  obtain ⟨I⟩ := LanglandsSatake.nonempty_holonomicInputs P
  let O := I.operations
  let W : X.obj.left.Opens := j.left.opensRange
  have hWrange : (W : Set X.obj.left) = Set.range j.left := rfl
  have : IsOpenImmersion (openInclusion X W).hom.left := inferInstanceAs (IsOpenImmersion W.ι)
  have : IsOpenImmersion (toSchemeHom (openInclusion X W)) :=
    ‹IsOpenImmersion (openInclusion X W).hom.left›
  let A := structureModuleOfDim X.obj n
  -- its morphism, and the part supported off the open
  let S : Hol.{u + 1} X := ⟨(singleFunctor _ 0).obj A,
    LanglandsSatake.holonomicComplexes_of_module (isHolonomicDModule_structureModuleOfDim n)⟩
  let N : Hol.{u + 1} X := ⟨((singleFunctor _ 0).obj M)⟦(q : ℤ)⟧,
    (holonomicComplexes X.obj).le_shift (q : ℤ) _ (LanglandsSatake.holonomicComplexes_of_module hM)⟩
  let f : S ⟶ N := ObjectProperty.homMk v.hom
  have hpull : (O.pull (openInclusion X W)).map f = 0 := ObjectProperty.hom_ext _ <|
    map_hom_eq_zero_of_mapExactFunctor_eq_zero (restrictDModules j) _ (sectionsSupportedInι A W)
      (bijective_mapExtAddHom_restrictDModules j (sectionsSupportedIn A W)
        (fun x hx => isZero_stalkAb_sectionsSupportedIn A fun h => hx h) M q)
      (SheafOfModules.isIso_of_stalkAb _ fun z =>
        isIso_stalkAb_restrictDModules_map (openInclusion X W).hom _ <|
          isIso_stalkAb_sectionsSupportedInι A (x := (openInclusion X W).hom.left z)
            (W.range_ι.le ⟨z, rfl⟩)) (shriekPullbackOpenIso (openInclusion X W).hom) v hv
  obtain ⟨T, ε, hT₀, -, h, hdist⟩ := exists_supportedPart O W N
  obtain ⟨g, hg⟩ := exists_eq_comp_of_distTriang hdist f <|
    ((O.openAdj (openInclusion X W)).unit.naturality f).trans <|
      (congrArg (_ ≫ ·) ((congrArg (O.push (openInclusion X W)).map hpull).trans
        (Functor.map_zero _ _ _))).trans comp_zero
  -- that part receives nothing
  suffices hsub : Subsingleton (S.obj ⟶ T.obj) by
    have : f = 0 := hg.trans ((congrArg (· ≫ _) (ObjectProperty.hom_ext _ (hsub.elim g.hom 0) :
      g = 0)).trans zero_comp)
    exact Ext.ext ((congrArg InducedCategory.Hom.hom this).trans (Ext.zero_hom _ _ _).symm)
  let D : Set X.obj.left := K \ W
  have hD : IsClosed D := hK.inter W.isOpen.isClosed_compl
  -- lower bound
  have hN : N.obj.IsGE (-(q : ℤ)) :=
    TStructure.t.isGE_shift ((singleFunctor _ 0).obj M) 0 (q : ℤ) (-(q : ℤ)) (by omega)
  have hNW : ((O.push (openInclusion X W)).obj
      ((O.pull (openInclusion X W)).obj N)).obj.IsGE (-(q : ℤ)) := by
    have h0 : ((O.pull (openInclusion X W)).obj N).obj.IsGE (-(q : ℤ)) := by
      have := (restrictOpen X W).property.1
      have h1 : ((shriekPullback (openInclusion X W).hom).obj ((singleFunctor _ 0).obj M)).IsGE 0 :=
        (isGE_isLE_shriekPullback_openInclusion X W M).1
      have h2 := TStructure.t.isGE_shift ((shriekPullback (openInclusion X W).hom).obj
        ((singleFunctor _ 0).obj M)) 0 (q : ℤ) (-(q : ℤ)) (by omega)
      exact @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
        (((shriekPullback (openInclusion X W).hom).commShiftIso (q : ℤ)).app
          ((singleFunctor _ 0).obj M)).symm (-(q : ℤ)) h2
    have : SmoothOfRelativeDimension 0 (toSchemeHom (openInclusion X W)) :=
      inferInstanceAs (SmoothOfRelativeDimension 0 W.ι)
    have h3 := isGE_holPush_of_smooth P I (openInclusion X W) 0 _ h0
    rw [Nat.cast_zero, sub_zero] at h3
    exact h3
  have hTdist := (holonomicComplexes X.obj).ι.map_distinguished _ hdist
  have hT : T.obj.IsGE (-(q : ℤ)) := (isGE_iff _ _).2 fun i hi =>
    (HomologySequence.exact₁ _ hTdist (i - 1) i (by omega)).isZero_of_both_isZero
      (isZero_of_isGE _ (-(q : ℤ)) (i - 1) (by omega) (hX := hNW))
      (isZero_of_isGE _ (-(q : ℤ)) i hi (hX := hN))
  obtain ⟨⟨-, b, hb⟩, hhom⟩ := T.property
  -- support
  let U : X.obj.left.Opens := ⟨Kᶜ, hK.isOpen_compl⟩
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf X.obj))) :=
    HasDerivedCategory.standard _
  have := ClassicalLanglands.isTriangulated_supportOutside U
    (differentialOperatorSheaf X.obj)
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing W (differentialOperatorSheaf X.obj))) :=
    HasDerivedCategory.standard _
  have hNU : O.vanishesOn X U N := IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
    ((isZero_shriekPullback_openInclusion_iff X U N.property).2
      ((supportOutside U _).le_shift (q : ℤ) _
        (supportOutside_single_of_isZero_stalkAb fun x hx => hM₀ x hx)))
  have hTU : O.vanishesOn X U T :=
    Triangle.isZero₁_of_isZero₂₃ _ ((O.pull (openInclusion X U)).map_distinguished _ hdist)
      hNU (O.vanishesOn_push _ (O.vanishesOn_pull _ hNU))
  have hstalk : ∀ i x, x ∉ D → IsZero
      ((SheafOfModules.stalkAb _ x).obj ((homologyFunctor _ i).obj T.obj)) := by
    intro i x hx
    by_cases hxK : x ∈ K
    · refine isZero_stalkAb_homology_of_mem
        ((isZero_shriekPullback_openInclusion_iff X W T.property).1
          ((holonomicComplexes _).ι.map_isZero hT₀)) i (x := x) ?_
      exact not_not.1 fun h => hx ⟨hxK, h⟩
    · exact isZero_stalkAb_homology_of_mem
        ((isZero_shriekPullback_openInclusion_iff X U T.property).1
          ((holonomicComplexes _).ι.map_isZero hTU)) i (x := x) hxK
  have hkey := subsingleton_hom_shift_of_forall_homology S.obj (q := 0) hT hb fun i hi => by
    rcases le_or_gt i 0 with hi0 | hi0
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = 0 - i := ⟨(0 - i).toNat, by omega⟩
      have : Subsingleton (Ext.{u} A ((homologyFunctor _ i).obj T.obj) r) := by
        rcases D.eq_empty_or_nonempty with h0 | hne
        · have h : IsIso (0 : (homologyFunctor _ i).obj T.obj ⟶ (homologyFunctor _ i).obj T.obj) :=
            SheafOfModules.isIso_of_stalkAb _ fun x =>
              ⟨0, (hstalk i x (by simp [h0])).eq_of_src _ _,
                (hstalk i x (by simp [h0])).eq_of_src _ _⟩
          have hid : 𝟙 ((homologyFunctor _ i).obj T.obj) = 0 :=
            (@IsIso.hom_inv_id _ _ _ _ _ h).symm.trans zero_comp
          exact subsingleton_of_forall_eq 0 fun v => by
            rw [← Ext.comp_mk₀_id v, hid, Ext.mk₀_zero, Ext.comp_zero]
        · have := hq hne
          exact subsingleton_ext_structureModuleOfDim_of_supported hD hn hdim (hhom i) (hstalk i)
            (by omega)
      rw [← hr]
      exact @Equiv.subsingleton _ _ (Ext.homEquiv (X := A) (n := r)
        (Y := (homologyFunctor _ i).obj T.obj)).symm this
    · exact subsingleton_hom_shift_of_neg A _ (by omega)
  exact ((shiftFunctorZero _ ℤ).app T.obj).homToEquiv (Z := S.obj) |>.symm.subsingleton

end SatakePackage.SatakeTheory

end
