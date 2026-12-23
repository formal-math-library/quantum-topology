/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.IrreducibleProducts
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SimpleProducts
import Canon.Lemmas.SatakeCategory.AffineSplitting
import Canon.Lemmas.SatakeCategory.IntermediateExistenceImmersion
import Canon.Lemmas.SatakeCategory.IntermediateExtensionIso

/-!
# External products of intermediate extensions

The external product of the intermediate extensions of the structure sheaves of two irreducible
subvarieties is that of their product. Both are simple, and on a product of charts in which the
subvarieties are coordinate subspaces the product of the generators of the two delta modules is
killed by the relations of the delta module of the product; so they are isomorphic there, hence
everywhere.

## Main results

* `SatakeTheory.nonempty_iso_of_smul_eq_zero`: simple D-modules are compared on one affine open.
* `SatakeTheory.isIntermediateExtensionOfStructure_externalProduct`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace
  ClassicalLanglands LanglandsSatake

namespace SatakeTheory

attribute [local instance] sectionsAlgebra operatorsRing

/-- A simple module with a non-zero vector killed by the relations of another one is isomorphic to
it. -/
theorem exists_linearEquiv_of_smul_eq_zero {D L K : Type*} [Ring D] {I : Submodule D D}
    [AddCommGroup L] [Module D L] [AddCommGroup K] [Module D K] (G : (D ⧸ I) ≃ₗ[D] L)
    (hL : Nontrivial L → IsSimpleModule D L) (hK : Nontrivial K → IsSimpleModule D K) {v : K}
    (hv : v ≠ 0) (h : ∀ P ∈ I, P • v = 0) : ∃ a : L, a ≠ 0 ∧ Nonempty (L ≃ₗ[D] K) := by
  have hI : I ≤ LinearMap.ker (LinearMap.toSpanSingleton D K v) := h
  let j : L →ₗ[D] K := (Submodule.liftQ I _ hI).comp G.symm.toLinearMap
  have hj : j (G (Submodule.Quotient.mk 1)) = v := by
    change Submodule.liftQ I _ hI (G.symm (G (Submodule.Quotient.mk 1))) = v
    rw [G.symm_apply_apply]
    exact one_smul D v
  have hG : G (Submodule.Quotient.mk 1) ≠ 0 := fun h => hv <| by rw [← hj, h, map_zero]
  have := hL ⟨_, _, hG⟩
  have := hK ⟨_, _, hv⟩
  exact ⟨_, hG, ⟨LinearEquiv.ofBijective j (LinearMap.bijective_of_ne_zero fun h =>
    hv (by rw [← hj, h, LinearMap.zero_apply]))⟩⟩

/-- Simple D-modules are isomorphic if, on an affine open, one is the delta module of a coordinate
subspace and the other one has a non-zero section killed by the relations of this module. -/
theorem nonempty_iso_of_smul_eq_zero {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    {L K : SheafOfModules.{u} (differentialOperatorSheaf X)} (hL : IsSimpleDModule L)
    (hK : IsSimpleDModule K) {U : X.left.Opens} {hU : IsAffineOpen U} {n : ℕ}
    {c : CoordinateSystem k Γ(X.left, U) (Fin n)} {S : Set (Fin n)} (h : IsDeltaOn L hU c S)
    {v : sectionsModule X K U} (hv : v ≠ 0) (hkill : ∀ P ∈ deltaRelations hU c S, P • v = 0) :
    Nonempty (L ≅ K) := by
  obtain ⟨G⟩ := h
  have hc : ∀ A : X.left.Opens, IsAffineOpen A → IsCompact ((A ⊓ U : X.left.Opens) : Set X.left) :=
    fun A hA => isCompact_inf_of_smooth hA U
  obtain ⟨a, ha, ⟨e⟩⟩ := exists_linearEquiv_of_smul_eq_zero G
    (fun _ => hL.isSimpleModule_sectionsModule hU hc)
    (fun _ => hK.isSimpleModule_sectionsModule hU hc) hv hkill
  obtain ⟨hLq, _⟩ := hL
  obtain ⟨hKq, _⟩ := hK
  obtain ⟨φ⟩ := nonempty_iso_over_of_linearEquiv hU hLq hKq e
  obtain ⟨ψ⟩ := nonempty_iso_of_over_iso (A := ⟨L, hLq⟩) (B := ⟨K, hKq⟩) hc
    (not_isZero_over_of_ne_zero ha) φ
  exact ⟨(isQuasicoherentDModule X).ι.mapIso ψ⟩

section Charts

variable {k : Type u} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
  {p : Z ⟶ X} {q : Z ⟶ Y} (H : IsPullback p.left q.left X.hom Y.hom) {U : X.left.Opens}
  {V : Y.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) {r s : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin r)) (e : CoordinateSystem k Γ(Y.left, V) (Fin s))
  {A : Set (Fin r)} {B : Set (Fin s)}

/-- The coordinates of a product with indices in sets of indices of the factors. -/
@[reducible] def productIndices (A : Set (Fin r)) (B : Set (Fin s)) : Set (Fin (r + s)) :=
  Fin.castAdd s '' A ∪ Fin.natAdd r '' B

/-- In product coordinates the product of two coordinate subspaces is one. -/
theorem mem_inter_preimage_iff_coord {S : Set X.left} {T : Set Y.left}
    (hS : ∀ x ∈ U, x ∈ S ↔ ∀ i ∈ A, x ∉ X.left.basicOpen (c.coord i))
    (hT : ∀ y ∈ V, y ∈ T ↔ ∀ j ∈ B, y ∉ Y.left.basicOpen (e.coord j)) {z : Z.left}
    (hz : z ∈ prodOpen p q U V) : z ∈ p.left ⁻¹' S ∩ q.left ⁻¹' T ↔
      ∀ l ∈ productIndices A B, z ∉ Z.left.basicOpen ((prodCoordinates H hU hV c e).coord l) := by
  simp only [productIndices, Set.mem_union, or_imp, forall_and, Set.forall_mem_image,
    prodCoordinates_coord]
  refine and_congr ((hS _ hz.1).trans (forall₂_congr fun i _ => not_congr ?_))
    ((hT _ hz.2).trans (forall₂_congr fun j _ => not_congr ?_))
  · rw [Fin.append_left, show Z.left.basicOpen (fstSection p q U V (c.coord i)) =
      prodOpen p q U V ⊓ p.left ⁻¹ᵁ X.left.basicOpen (c.coord i) from
        Scheme.basicOpen_appLE _ _ _ _ _]
    exact ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩
  · rw [Fin.append_right, show Z.left.basicOpen (sndSection p q U V (e.coord j)) =
      prodOpen p q U V ⊓ q.left ⁻¹ᵁ Y.left.basicOpen (e.coord j) from
        Scheme.basicOpen_appLE _ _ _ _ _]
    exact ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩

variable [CharZero k] {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf Z)} (φ : DModulePairing p q M N E)

/-- The relations of a product of coordinate subspaces kill the products of sections killed by the
relations of the factors. -/
theorem smul_pairing_eq_zero {m : sectionsModule X M U} {n : sectionsModule Y N V}
    (hm : ∀ P ∈ deltaRelations hU c A, P • m = 0) (hn : ∀ P ∈ deltaRelations hV e B, P • n = 0)
    {P : differentialOperatorsOn Z (prodOpen p q U V)}
    (hP : P ∈ deltaRelations (isAffineOpen_prodOpen H hU hV) (prodCoordinates H hU hV c e)
      (productIndices A B)) :
    (P • φ.app U V m n : sectionsModule Z E (prodOpen p q U V)) = 0 := by
  have hW := isAffineOpen_prodOpen H hU hV
  have hcoord := prodCoordinates_coord H hU hV c e
  let v : sectionsModule Z E (prodOpen p q U V) := φ.app U V m n
  have hv {m' : sectionsModule X M U} (h : m' = 0) : (φ.app U V m' n :
      sectionsModule Z E (prodOpen p q U V)) = 0 := by
    rw [h, map_zero, AddMonoidHom.zero_apply]
  have hv' {n' : sectionsModule Y N V} (h : n' = 0) : (φ.app U V m n' :
      sectionsModule Z E (prodOpen p q U V)) = 0 := by rw [h, map_zero]
  suffices h : deltaRelations hW (prodCoordinates H hU hV c e) (productIndices A B) ≤
      LinearMap.ker (LinearMap.toSpanSingleton _ _ v) from h hP
  refine Submodule.span_le.2 (Set.union_subset ?_ ?_)
  · rintro _ ⟨l, ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩, rfl⟩
    · change (differentialFrameOn Z hW (prodCoordinates H hU hV c e)).coeff _ • v = 0
      rw [coe_differentialFrameOn_coeff, hcoord, Fin.append_left]
      refine (φ.app_smul_left U V (c.coord i) m n).symm.trans (hv ?_)
      exact (congrArg (fun P : differentialOperatorsOn X U => P • m)
        (coe_differentialFrameOn_coeff X hU c (c.coord i))).symm.trans
          (hm _ (Submodule.subset_span (.inl ⟨i, hi, rfl⟩)))
    · change (differentialFrameOn Z hW (prodCoordinates H hU hV c e)).coeff _ • v = 0
      rw [coe_differentialFrameOn_coeff, hcoord, Fin.append_right]
      refine (φ.app_smul_right U V (e.coord j) m n).symm.trans (hv' ?_)
      exact (congrArg (fun P : differentialOperatorsOn Y V => P • n)
        (coe_differentialFrameOn_coeff Y hV e (e.coord j))).symm.trans
          (hn _ (Submodule.subset_span (.inl ⟨j, hj, rfl⟩)))
  · rintro _ ⟨l, hl, rfl⟩
    refine (operatorSMul_op_pairing φ hU hV hW c e _ hcoord le_rfl le_rfl l m n).trans ?_
    induction l using Fin.addCases with
    | left i =>
      rw [Fin.addCases_left]
      exact hv (hm _ (Submodule.subset_span (.inr ⟨i, fun hi => hl (.inl ⟨i, hi, rfl⟩), rfl⟩)))
    | right j =>
      rw [Fin.addCases_right]
      exact hv' (hn _ (Submodule.subset_span (.inr ⟨j, fun hj => hl (.inr ⟨j, hj, rfl⟩), rfl⟩)))

end Charts

attribute [local instance] smooth_prod sectionsScalars

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [CompactSpace (X ⨯ Y).left]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} {S : Set X.left} {T : Set Y.left}
  (hS : IsLocallyClosed S) (hirrS : IsIrreducible S) (hT : IsLocallyClosed T)
  (hirrT : IsIrreducible T) (hM : IsIntermediateExtensionOfStructure X S M)
  (hN : IsIntermediateExtensionOfStructure Y T N)

include hS hirrS hT hirrT hM hN

/-- **The external product of intermediate extensions is one**, of the product of the
subvarieties, which is irreducible. -/
theorem isIntermediateExtensionOfStructure_externalProduct :
    IsIntermediateExtensionOfStructure (X ⨯ Y)
        ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹' S ∩ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹' T)
        (((externalProduct X Y).obj M).obj N) ∧
      IsIrreducible ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹' S ∩ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹' T) := by
  have H := isPullback_prod_left X Y
  obtain ⟨Z, f, _, _, _, hf⟩ := exists_irreducible_smooth_immersion hS hirrS hM
  obtain ⟨Z', g, _, _, _, hg⟩ := exists_irreducible_smooth_immersion hT hirrT hN
  have := irreducibleSpace_prod Z Z'
  have : MorphismProperty.IsStableUnderComposition @IsImmersion.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : IsImmersion (prod.map f g).left := prop_prod_map_left @IsImmersion.{u} f g ‹_› ‹_›
  obtain ⟨L, hL⟩ := exists_isIntermediateExtensionOfStructure_of_isImmersion (prod.map f g)
  have hr := range_prod_map_left f g
  have hC := (prod.map f g).left.isLocallyClosed_range
  have hirr : IsIrreducible (Set.range (prod.map f g).left) :=
    Set.image_univ ▸ (IrreducibleSpace.isIrreducible_univ _).image _
      (prod.map f g).left.continuous.continuousOn
  rw [hf, hg] at hr
  rw [hr] at hL hC hirr
  refine ⟨?_, hirr⟩
  obtain ⟨x, hx⟩ := hirrS.nonempty
  obtain ⟨y, hy⟩ := hirrT.nonempty
  obtain ⟨U, hU, r, c, A, hxU, hA, hD⟩ := (isIntermediateExtensionOfStructure_iff.1 hM).2.2.2 x hx
  obtain ⟨V, hV, s, e, B, hyV, hB, hF⟩ := (isIntermediateExtensionOfStructure_iff.1 hN).2.2.2 y hy
  obtain ⟨m, hm, hmA⟩ := exists_section_of_isDeltaOn hS hirrS hM hD hx hxU hA
  obtain ⟨n, hn, hnB⟩ := exists_section_of_isDeltaOn hT hirrT hN hF hy hyV hB
  have hW := isAffineOpen_prodOpen H hU hV
  have hmem (z) (hz) := mem_inter_preimage_iff_coord H hU hV c e hA hB (z := z) hz
  have hG : IsDeltaOn L hW (prodCoordinates H hU hV c e) (productIndices A B) :=
    nonempty_deltaEquiv_of_subset_coborder hW _ hC hirr hL (subset_coborder_of_coord _ hmem) hmem
  have hMq := isQuasicoherent_of_isHolonomic (isHolonomic_of_isIntermediateExtension hM)
  have hNq := isQuasicoherent_of_isHolonomic (isHolonomic_of_isIntermediateExtension hN)
  have hv : (externalPairing X Y M N).app U V m n ≠ 0 := by
    obtain ⟨φ, hφ⟩ := exists_addEquiv_externalPairing X Y hMq hNq hU hV
    exact (hφ _ _).symm.trans_ne (φ.map_ne_zero_iff.2 (tmul_ne_zero hm hn))
  obtain ⟨i⟩ := nonempty_iso_of_smul_eq_zero (hL.isSimpleDModule hC hirr)
    (isSimpleDModule_externalProduct hS hirrS hT hirrT hM hN) hG hv fun P hP =>
      smul_pairing_eq_zero H hU hV c e (externalPairing X Y M N) hmA hnB hP
  exact hL.of_iso i

end SatakeTheory
