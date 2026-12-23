import Canon.Lemmas.LanglandsSatake.Convolution.SmoothPairDimension
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateComponent
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateDimensions
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateSectionCell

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
  ClassicalLanglands.ProperComparison

namespace SatakeTheory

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

/-- The classes of the functions of dimension `m` with values in `N` correspond to those of the
functions of dimension `n` with values in `M`, and reach on `W` when these reach on `Z`. -/
def ReachesThrough {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [Smooth Y.hom] (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) {Z : Set X.left}
    (hZ : IsLocallyClosed Z) {W : Set Y.left} (hW : IsLocallyClosed W) (n m q p : ℕ) : Prop :=
  ∃ Φ : Ext.{u} (structureModuleOfDim Y m) N p ≃+ Ext.{u} (structureModuleOfDim X n) M q,
    ∀ w, Reaches hZ (Φ w) (structureModuleOfDim X n) → Reaches hW w (structureModuleOfDim Y m)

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
    Reaches hW w (structureModuleOfDim Y m) := by
  obtain ⟨Φ, hΦ⟩ := h
  exact hΦ w (hM _ fun h0 => hw (Φ.injective (h0.trans Φ.map_zero.symm)))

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

set_option maxHeartbeats 2000000 in
-- each mention of the operations synthesises the instances of the family of holonomic complexes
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
  let W : X.obj.left.Opens := dimensionPairLocus f.hom (d + nY, nY)
  have hW : IsClosed (W : Set X.obj.left) :=
    (Semipurity.isClosed_dimensionLocus (X := X.obj) (d + nY)).inter
      ((Semipurity.isClosed_dimensionLocus (X := Y.obj) nY).preimage (toSchemeHom f).continuous)
  have hYW : (Y₀ : Set X.obj.left) ⊆ W := fun x hx => ⟨hYX hx, hTY (hle hx)⟩
  have : SmoothOfRelativeDimension d (openInclusion X W ≫ f).hom.left := by
    have h := smoothOfRelativeDimension_dimensionPairLocus f.hom (d + nY, nY)
    rw [show ((d + nY, nY) : ℕ × ℕ).1 - ((d + nY, nY) : ℕ × ℕ).2 = d by simp] at h
    exact h
  obtain ⟨Z, l, h₀, hmono, hl, hstep⟩ := exists_closeds_chain S T
  refine (exists_addEquiv_reaches_of_component P f W hW d hM φ Y₀ hYW hM₀ Z l h₀ hmono
    (hle.trans (Set.preimage_mono hl.ge)) (p := p) (fun r _ j hj => ?_)).elim fun Φ hΦ => ?_
  rotate_left
  · have hN₀ : ∀ y, y ∉ S.closedUnion T → IsZero ((SheafOfModules.stalkAb _ y).obj N) :=
      isZero_stalkAb_of_holPush P f hM φ Y₀ hM₀ ⟨_, S.isClosed_closedUnion T⟩ hle
    obtain ⟨eX, heX⟩ := exists_addEquiv_retraction_comp Y₀.isClosed hYX hM₀ (p + d)
    obtain ⟨eY, heY⟩ :=
      exists_addEquiv_retraction_comp (S.isClosed_closedUnion T) hTY hN₀ p
    refine ⟨eY.trans (Φ.trans eX.symm), fun w hv => ?_⟩
    have h := reaches_retraction_comp Y₀.isClosed hYX hv
    rw [← heX, AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.apply_symm_apply] at h
    have key : ∀ {K : Set Y.obj.left} (hK : IsLocallyClosed K), (Z l : Set Y.obj.left) = K →
        Reaches hK (eY w) (structureModule Y.obj) := by
      intro K hK e
      subst e
      exact hΦ _ h
    have h' := reaches_ι_comp (n := nY) (S.isClosed_closedUnion T)
      (key (S.isClosed_closedUnion T).isLocallyClosed hl)
    rw [heY, Ext.mk₀_comp_mk₀_assoc] at h'
    erw [ι_comp_retraction, Ext.mk₀_id_comp] at h'
    exact h'
  · obtain ⟨a, ha, he⟩ := hstep j hj
    have hloc : IsLocallyClosed ((Z (j + 1) : Set Y.obj.left) \ Z j) := he ▸ S.isLocallyClosed a
    have hC : IsCellChart Y.obj ((Z (j + 1) : Set Y.obj.left) \ Z j) (m a) := he ▸ hcell a
    by_cases hr : r = 2 * m a
    · refine Or.inr (hC.exists_section_data (openInclusion X W ≫ f) d
        (he.le.trans ((S.stratum_subset ha).trans hTY)) hr.le fun V i hi hrange => ?_)
      obtain ⟨σ, hσi, hσ⟩ := hsec a ha _ V i hi (hrange.trans he.le)
      have := hi
      obtain ⟨σ', hσ', hσi', hσr⟩ := exists_section_openInclusion f W _ hYW σ hσi hσ
      exact ⟨σ', hσ', hσi', hσr.trans fun x hx h => h hx⟩
    · exact Or.inl ⟨hloc, (hC.ext_eq hloc r).1 hr⟩

end SatakeTheory

end
