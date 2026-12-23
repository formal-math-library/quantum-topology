import Canon.Lemmas.LanglandsSatake.Convolution.SmoothPairDimension
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.IntegrateCells
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.IntegrateHolonomic
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.IntegrateSectionCell
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.ClosedUnionClasses

/-!
# Reaching passes along a proper smooth map onto a paved closed subset

Let `f : X ⟶ Y` be proper and smooth, `M` supported on a closed `Y₀` of the part of dimension
`d + n` with direct image a module `N`, and `T` give a closed union of cells in the part of
dimension `n` of `Y`, containing the image of `Y₀`, with sections into `Y₀` over every cell. Classes
of `N` are classes of `M`, and one reaches the classes with supports in the union as soon as the
class upstairs reaches those with supports in `Y₀`.

## Main results

* `SatakeTheory.exists_closeds_chain`
* `SatakeTheory.exists_addEquiv_reaches_of_strata`
-/

noncomputable section

universe s w u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedCategory
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.Strata LanglandsSatake
  SatakePackage.LanglandsSatake ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] SheafOfModules.hasExt

/-- A closed union of strata grows from nothing one stratum at a time. -/
theorem exists_closeds_chain {X : TopCat.{u}} {Λ : Type s} [PartialOrder Λ] [Finite Λ]
    (S : Strata X Λ) (T : LowerSet Λ) :
    ∃ (Z : ℕ → Closeds X) (l : ℕ), Z 0 = ⊥ ∧ Monotone Z ∧ (Z l : Set X) = S.closedUnion T ∧
      ∀ n < l, ∃ a ∈ T, (Z (n + 1) : Set X) \ Z n = S.stratum a := by
  classical
  induction hc : (T : Set Λ).ncard using Nat.strongRecOn generalizing T with
  | ind c ih =>
    rcases (T : Set Λ).eq_empty_or_nonempty with h | h
    · exact ⟨fun _ => ⊥, 0, rfl, monotone_const,
        by simp [Strata.closedUnion, ← SetLike.mem_coe, h], fun n hn => absurd hn n.not_lt_zero⟩
    obtain ⟨a, ha⟩ := (T : Set Λ).toFinite.exists_maximal h
    obtain ⟨Z, l, h₀, hmono, hl, hstep⟩ := ih ((T.erase a : LowerSet Λ) : Set Λ).ncard
      (hc ▸ Set.ncard_lt_ncard (LowerSet.erase_lt.2 ha.1) (T : Set Λ).toFinite) (T.erase a) rfl
    let K : Closeds X := ⟨S.closedUnion T, S.isClosed_closedUnion T⟩
    refine ⟨fun n => if n ≤ l then Z n else K, l + 1, by simpa using h₀, ?_, by simp [K],
      fun n hn => ?_⟩
    · refine monotone_nat_of_le_succ fun n => ?_
      by_cases h' : n + 1 ≤ l
      · simp only [if_pos h', if_pos (Nat.le_of_succ_le h')]
        exact hmono n.le_succ
      · simp only [if_neg h']
        split_ifs with h''
        · exact (hmono h'').trans (hl.trans_subset (S.closedUnion_mono LowerSet.erase_le))
        · exact le_rfl
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hn) with hlt | rfl
      · obtain ⟨b, hb, hb'⟩ := hstep n hlt
        exact ⟨b, LowerSet.erase_le hb, by
          simp only [if_pos (Nat.succ_le_of_lt hlt), if_pos hlt.le, hb']⟩
      · refine ⟨a, ha.1, ?_⟩
        simp only [le_refl, if_true, if_neg (Nat.not_succ_le_self n), hl]
        exact (Set.inter_comm _ _).trans (S.compl_erase_inter ha)

/-- The module `N` in degree zero is the direct image of the module `M`. -/
structure IsDirectImage {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [Smooth Y.hom]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] (f : X ⟶ Y)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) : Prop where
  nonempty_iso :
    Nonempty ((directImage f).obj ((singleFunctor _ 0).obj M) ≅ (singleFunctor _ 0).obj N)

/-- The direct image of a holonomic module as a holonomic complex. -/
theorem IsDirectImage.nonempty_holPush_iso {k : Type u} [Field k] [CharZero k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    (P : HolonomicPreservation.{w} k) {X Y : SmoothVariety k} [Smooth X.obj.hom] [Smooth Y.obj.hom]
    {f : X ⟶ Y} {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (h : IsDirectImage f.hom M N)
    (hM : IsHolonomicDModule M) :
    Nonempty (((P.holPush f).obj ⟨_, holonomicComplexes_of_module hM⟩).obj ≅
      (singleFunctor _ 0).obj N) :=
  h.nonempty_iso

/-- What holds above holds below, for elements that correspond. -/
def PassesThrough {A B : Type*} [Add A] [Add B] (p : A → Prop) (q : B → Prop) : Prop :=
  ∃ Φ : B ≃+ A, ∀ w, p (Φ w) → q w

/-- What holds of the non-zero elements above holds of those below. -/
theorem PassesThrough.of_ne_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B] {p : A → Prop}
    {q : B → Prop} (h : PassesThrough p q) (hA : ∀ v, v ≠ 0 → p v) (w : B) (hw : w ≠ 0) : q w := by
  obtain ⟨Φ, hΦ⟩ := h
  exact hΦ w (hA _ fun h0 => hw (Φ.injective (h0.trans Φ.map_zero.symm)))

/-- The classes of the functions of dimension `m` with values in `N` correspond to those of the
functions of dimension `n` with values in `M`, and reach on `W` when these reach on `Z`. -/
def ReachesThrough {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [Smooth Y.hom] (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) {Z : Set X.left}
    (hZ : IsLocallyClosed Z) {W : Set Y.left} (hW : IsLocallyClosed W) (n m q p : ℕ) : Prop :=
  PassesThrough
    (fun v : Ext.{u} (structureModuleOfDim X n) M q => Reaches hZ v (structureModuleOfDim X n))
    (fun w : Ext.{u} (structureModuleOfDim Y m) N p => Reaches hW w (structureModuleOfDim Y m))

/-- The non-zero classes below reach when those above do. -/
theorem ReachesThrough.reaches {k : Type u} [Field k] [CharZero k]
    {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} {Z : Set X.left}
    {hZ : IsLocallyClosed Z} {W : Set Y.left} {hW : IsLocallyClosed W} {n m q p : ℕ}
    (h : ReachesThrough M N hZ hW n m q p)
    (hM : ∀ v : Ext.{u} (structureModuleOfDim X n) M q, v ≠ 0 →
      Reaches hZ v (structureModuleOfDim X n))
    (w : Ext.{u} (structureModuleOfDim Y m) N p) (hw : w ≠ 0) :
    Reaches hW w (structureModuleOfDim Y m) :=
  PassesThrough.of_ne_zero h hM w hw

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) {X Y : SmoothVariety k} (f : X ⟶ Y)
  [IsProper (toSchemeHom f)] [Smooth (toSchemeHom f)]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM : IsHolonomicDModule M)
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
  (φ : ((P.holPush f).obj ⟨_, haveI := X.property.1; holonomicComplexes_of_module hM⟩).obj ≅
    (singleFunctor _ 0).obj N)
  (Y₀ : Closeds X.obj.left) {d nY : ℕ}
  (hYX : (Y₀ : Set X.obj.left) ⊆ dimensionLocus X.obj (d + nY))
  (hM₀ : ∀ x, x ∉ Y₀ → IsZero ((SheafOfModules.stalkAb _ x).obj M))
  {Λ : Type s} [PartialOrder Λ] [Finite Λ] (S : Strata Y.obj.left.toPresheafedSpace.carrier Λ)
  {m : Λ → ℕ} (hcell : ∀ a, IsCellChart Y.obj (S.stratum a) (m a)) (T : LowerSet Λ)
  (hTY : S.closedUnion T ⊆ dimensionLocus Y.obj nY)
  (hle : (Y₀ : Set X.obj.left) ⊆ toSchemeHom f ⁻¹' S.closedUnion T)
  (hsec : ∀ a ∈ T, ∀ (Ω : Y.obj.left.Opens) (V : SmoothVariety k) (i : V ⟶ restrictOpen Y Ω),
    IsClosedImmersion (toSchemeHom i) →
    Set.range (toSchemeHom (i ≫ openInclusion Y Ω)) ⊆ S.stratum a →
    ∃ σ : V ⟶ restrictOpen X (toSchemeHom f ⁻¹ᵁ Ω),
      σ ≫ restrictHom f Ω _ le_rfl = i ∧
      Set.range (toSchemeHom (σ ≫ openInclusion X _)) ⊆ (Y₀ : Set X.obj.left))

omit [IsProper (toSchemeHom f)] [Smooth (toSchemeHom f)] [IsAlgClosed k] in
include hM hM₀ in
/-- A module supported on a closed subset vanishes on the complement. -/
theorem holPull_kernel_of_isZero_stalkAb :
    (P.holPull (openInclusion X Y₀.compl)).kernel
      ⟨_, haveI := X.property.1; holonomicComplexes_of_module hM⟩ := by
  have := X.property.1
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing Y₀.compl (differentialOperatorSheaf X.obj))) :=
    HasDerivedCategory.standard _
  exact IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
      ((isZero_shriekPullback_openInclusion_iff X Y₀.compl (holonomicComplexes_of_module hM)).2
        (supportOutside_single_of_isZero_stalkAb fun x hx => hM₀ x hx))

omit [IsProper (toSchemeHom f)] [Smooth (toSchemeHom f)] in
include hM φ hM₀ in
/-- The direct image lives on a closed subset that receives the support. -/
theorem isZero_stalkAb_of_holPush (X₀ : Closeds Y.obj.left)
    (hle : (Y₀ : Set X.obj.left) ⊆ toSchemeHom f ⁻¹' (X₀ : Set Y.obj.left)) :
    ∀ y, y ∉ (X₀ : Set Y.obj.left) → IsZero ((SheafOfModules.stalkAb _ y).obj N) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  let O := I.operations
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing X₀.compl (differentialOperatorSheaf Y.obj))) :=
    HasDerivedCategory.standard _
  let M₀ : Hol.{w} X := ⟨_, holonomicComplexes_of_module hM⟩
  have hM₀V : O.vanishesOn X Y₀.compl M₀ := holPull_kernel_of_isZero_stalkAb P hM Y₀ hM₀
  have hs := (isZero_shriekPullback_openInclusion_iff Y X₀.compl
    ((O.push f).obj M₀).property).1 ((holonomicComplexes _).ι.map_isZero
      (O.vanishesOn_push f (O.vanishesOn_mono (U := Y₀.compl)
        (U' := toSchemeHom f ⁻¹ᵁ X₀.compl) (fun x hx h => hx (hle h)) hM₀V)))
  exact fun y hy => (isZero_stalkAb_homology_of_mem hs 0 (x := y) hy).of_iso
    ((SheafOfModules.stalkAb _ y).mapIso (((singleFunctorCompHomologyFunctorIso _ 0).app N).symm ≪≫
      (homologyFunctor _ 0).mapIso φ.symm))

omit [Finite Λ] [IsProper (toSchemeHom f)] [Smooth (toSchemeHom f)] in
include hcell hTY hsec in
/-- **Integration is onto over a paved closed subset** with sections over the cells. -/
theorem integratesOnto_of_strata (I : HolonomicInputs P) (W : X.obj.left.Opens)
    [IsProper (toSchemeHom (openInclusion X W ≫ f))]
    [SmoothOfRelativeDimension d (openInclusion X W ≫ f).hom.left]
    (hYW : (Y₀ : Set X.obj.left) ⊆ W)
    (eS : (I.operations.star (openInclusion X W ≫ f)).obj (holFunctions Y nY) ≅
      (holStructureModule (restrictOpen X W))⟦-(d : ℤ)⟧)
    (eP : (I.operations.pull (openInclusion X W ≫ f)).obj (holFunctions Y nY) ≅
      (holStructureModule (restrictOpen X W))⟦(d : ℤ)⟧)
    (Z : ℕ → Closeds Y.obj.left) (l : ℕ) (h₀ : Z 0 = ⊥) (hmono : Monotone Z)
    (hle : (Y₀ : Set X.obj.left) ⊆ toSchemeHom f ⁻¹' Z l)
    (hstep : ∀ n < l, ∃ a ∈ T, (Z (n + 1) : Set Y.obj.left) \ Z n = S.stratum a) (r : ℕ) :
    IntegratesOnto I.operations (openInclusion X W ≫ f)
      (toSchemeHom (openInclusion X W) ⁻¹ᵁ Y₀.compl) (Z l).compl (holFunctions Y nY) r := by
  have := Y.property.1
  have := (restrictOpen X W).property.1
  obtain ⟨e⟩ : Nonempty (P.holBang (openInclusion X W ≫ f) ≅ P.holPush (openInclusion X W ≫ f)) :=
    LanglandsSatake.nonempty_holBang_iso_holPush P _
  refine integratesOnto_of_cells I.operations _ eS eP e (m := ((r + 2 * d + 1 : ℕ) : ℤ))
    (by push_cast; ring) (fun n => (Z n).compl) l (Opens.ext (by simp [h₀]))
    (fun n hn x hx h => hx (hmono hn h)) (fun x hx h => hx (hle h)) fun n hn => ?_
  obtain ⟨a, ha, he⟩ := hstep n hn
  have hloc : IsLocallyClosed ((Z (n + 1) : Set Y.obj.left) \ Z n) := he ▸ S.isLocallyClosed a
  have hC : IsCellChart Y.obj ((Z (n + 1) : Set Y.obj.left) \ Z n) (m a) := he ▸ hcell a
  have hn : (Z (n + 1) : Set Y.obj.left) \ Z n ⊆ dimensionLocus Y.obj nY :=
    he.le.trans ((S.stratum_subset ha).trans hTY)
  by_cases hr : r = 2 * m a
  · refine Or.inr (HasSectionOver.mono (fun C h => receivesNothing_hol I
      (C.isClosed.inter ((Z n).isClosed.preimage (toSchemeHom (openInclusion X W ≫ f)).continuous))
      (Set.compl_inter _ _).symm h) (hC.exists_section_data (openInclusion X W ≫ f) d hn hr.le
        fun V i hi hrange => ?_))
    obtain ⟨σ, hσi, hσ⟩ := hsec a ha _ V i hi (hrange.trans he.le)
    have := hi
    obtain ⟨σ', hσ', hσi', hσr⟩ := exists_section_openInclusion f W _ hYW σ hσi hσ
    exact ⟨σ', hσ', hσi', hσr.trans fun x hx h => h hx⟩
  · exact Or.inl (factorsInto_hol I (hmono n.le_succ) hloc
      ((hC.finrank_ext_ofDim hloc hn nY r).1 fun h => hr h.2))

include hM φ hYX hM₀ hcell hTY hle hsec in
/-- **Reaching passes to the paved image**, with values in the functions of the dimensions
there. -/
theorem exists_addEquiv_reaches_of_strata (p : ℕ) :
    haveI := X.property.1
    haveI := Y.property.1
    ReachesThrough M N Y₀.isClosed.isLocallyClosed (S.isClosed_closedUnion T).isLocallyClosed
      (d + nY) nY (p + d) p := by
  have := X.property.1
  have := Y.property.1
  have : Smooth f.hom.left := ‹Smooth (toSchemeHom f)›
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  let W : X.obj.left.Opens := dimensionPairLocus f.hom (d + nY, nY)
  have hW : IsClosed (W : Set X.obj.left) :=
    (Semipurity.isClosed_dimensionLocus (X := X.obj) (d + nY)).inter
      ((Semipurity.isClosed_dimensionLocus (X := Y.obj) nY).preimage (toSchemeHom f).continuous)
  have hYW : (Y₀ : Set X.obj.left) ⊆ W := fun x hx => ⟨hYX hx, hTY (hle hx)⟩
  have : SmoothOfRelativeDimension d (openInclusion X W ≫ f).hom.left := by
    have h := smoothOfRelativeDimension_dimensionPairLocus f.hom (d + nY, nY)
    rw [show ((d + nY, nY) : ℕ × ℕ).1 - ((d + nY, nY) : ℕ × ℕ).2 = d by simp] at h
    exact h
  have hrange : Set.range (toSchemeHom (openInclusion X W)) = W := W.range_ι
  have : IsClosedImmersion (toSchemeHom (openInclusion X W)) :=
    IsClosedImmersion.of_isPreimmersion _ (hrange ▸ hW)
  have : IsProper (toSchemeHom (openInclusion X W ≫ f)) :=
    inferInstanceAs (IsProper (toSchemeHom (openInclusion X W) ≫ toSchemeHom f))
  let K : Closeds Y.obj.left := ⟨_, S.isClosed_closedUnion T⟩
  obtain ⟨Z, l, h₀, hmono, hl, hstep⟩ := exists_closeds_chain S T
  have hK : Z l = K := SetLike.ext' hl
  have hN₀ := isZero_stalkAb_of_holPush P f hM φ Y₀ hM₀ K hle
  let M₀ : Hol.{w} X := ⟨_, holonomicComplexes_of_module hM⟩
  have hV : I.operations.vanishesOn X Y₀.compl M₀ := holPull_kernel_of_isZero_stalkAb P hM Y₀ hM₀
  obtain ⟨eQ⟩ := nonempty_holPull_holFunctions_iso (P := P) (openInclusion X W) (n := d + nY)
    fun x => x.2.1
  obtain ⟨⟨eS⟩, ⟨eP⟩⟩ := nonempty_inverseImages_holFunctions I (openInclusion X W ≫ f) d (n := nY)
    fun x => x.2.2
  have hX := readsClasses_hol I Y₀ (d + nY) hM₀ (p := p + d) (T := (M₀⟦(p : ℤ)⟧)⟦(d : ℤ)⟧) <|
    (holonomicComplexes X.obj).ι.mapIso
        ((shiftFunctorAdd' _ (p : ℤ) (d : ℤ) ((p + d : ℕ) : ℤ) (by push_cast; ring)).app M₀).symm ≪≫
      ((holonomicComplexes X.obj).ι.commShiftIso _).app M₀
  have hY := readsClasses_hol I K nY hN₀ (p := p) (T := (I.operations.push f).obj (M₀⟦(p : ℤ)⟧)) <|
    (holonomicComplexes Y.obj).ι.mapIso (((I.operations.push f).commShiftIso (p : ℤ)).app M₀) ≪≫
      ((holonomicComplexes Y.obj).ι.commShiftIso (p : ℤ)).app _ ≪≫
        (shiftFunctor _ (p : ℤ)).mapIso φ
  refine exists_addEquiv_reaches_of_clopen I.operations W hW f (V := Y₀.compl)
    (fun x => (em (x ∈ Y₀)).symm.imp_right fun h => hYW h) (vanishesOn_shift _ _ _ hV) eQ eS eP
    hX hY fun r => ?_
  have h := integratesOnto_of_strata P f Y₀ S hcell T hTY hsec I W hYW eS eP Z l h₀ hmono
    (hK ▸ hle) hstep r
  rwa [hK] at h

end SatakePackage.SatakeTheory

end
