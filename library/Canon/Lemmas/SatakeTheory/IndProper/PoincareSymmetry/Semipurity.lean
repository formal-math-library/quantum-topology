import Canon.Lemmas.AlgebraicGeometry.SmoothDimension
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.PointClosure
import Canon.Lemmas.SatakeTheory.IndProper.PoincareSymmetry.Support
import Mathlib.FieldTheory.Perfect

/-!
# Semipurity

On a variety smooth of dimension `D` the constant sheaf has no maps to the constant object with
supports in a closed set of dimension at most `e`, shifted by less than `-2e`. By Noetherian
induction it is enough to know this for a closed set that is a smooth variety of dimension
`r ≤ e`, where the constant object has no endomorphisms of negative degree.

## Main results

* `SatakeTheory.exists_smooth_closedPiece`: a non-empty closed set contains a smooth piece.
* `SatakeTheory.TraceOperations.subsingleton_hom_shift_of_vanishesOn`: semipurity.
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace
  ClassicalLanglands ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakeTheory

/-- A smooth morphism has a relative dimension near each point. -/
theorem exists_smoothOfRelativeDimension {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] (x : X) :
    ∃ (n : ℕ) (V : X.Opens), x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f) := by
  obtain ⟨U, hU, V, hV, hxV, e, hf⟩ := Smooth.exists_isStandardSmooth f x
  algebraize [(f.appLE U V e).hom]
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := Γ(Y, U)) (S := Γ(X, V))
  have hn : RingHom.IsStandardSmoothOfRelativeDimension P.dimension (f.appLE U V e).hom :=
    P.isStandardSmoothOfRelativeDimension rfl
  have : IsAffine (U : Scheme) := hU
  have : IsAffine (V : Scheme) := hV
  refine ⟨P.dimension, V, hxV, ?_⟩
  have hres : SmoothOfRelativeDimension P.dimension (f.resLE U V e) := by
    rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension P.dimension)]
    exact ((RingHom.locally_respectsIso
      RingHom.isStandardSmoothOfRelativeDimension_respectsIso).arrow_mk_iso_iff
        (arrowResLEAppIso f U V e)).mpr
      (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hn)
  rw [← Scheme.Hom.resLE_comp_ι f e]
  exact smoothOfRelativeDimension_comp (n := P.dimension) (m := 0) _ _

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

/-- A non-empty closed set of dimension at most `e` is, on some open meeting it, a smooth variety
of some pure dimension `r ≤ e`. -/
theorem exists_smooth_closedPiece (P : SmoothVariety k) {Z : Closeds P.obj.left}
    (hne : (Z : Set P.obj.left).Nonempty) {e : ℕ}
    (hdim : topologicalKrullDim (Z : Set P.obj.left) ≤ e) :
    ∃ (U : P.obj.left.Opens) (S : SmoothVariety k) (g : S ⟶ restrictOpen P U) (r : ℕ),
      IsClosedImmersion (toSchemeHom g) ∧
      SmoothOfRelativeDimension r (toSchemeHom (toPoint S)) ∧ r ≤ e ∧
      (∃ z ∈ Z, z ∈ U) ∧ Set.range (toSchemeHom g) = U.ι ⁻¹' (Z : Set P.obj.left) := by
  have := P.property.1
  have := P.property.2.1
  have := P.property.2.2
  have := LocallyOfFiniteType.isLocallyNoetherian P.obj.hom
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  let a := I.subschemeι ≫ P.obj.hom
  have hrangeι : Set.range I.subschemeι = (Z : Set P.obj.left) := by
    rw [I.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have := LocallyOfFiniteType.isLocallyNoetherian a
  have : IsReduced I.subscheme := Scheme.isReduced_subscheme_vanishingIdeal Z
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨t₀, rfl⟩ := hrangeι.ge hz₀
  have : Nonempty I.subscheme := ⟨t₀⟩
  obtain ⟨t, ht⟩ := a.dense_smoothLocus_of_perfectField.nonempty
  let Q := a.smoothLocus
  have hQ : Smooth (Q.ι ≫ a) := Scheme.Hom.smoothLocus_eq_top_iff.1 (by
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    exact Q.ι_preimage_self)
  obtain ⟨r, V, htV, hV⟩ := exists_smoothOfRelativeDimension (Q.ι ≫ a) ⟨t, ht⟩
  obtain ⟨W, hW, hWV⟩ := I.subschemeι.isClosedEmbedding.isInducing.isOpen_iff.1
    (Q.ι ''ᵁ V).isOpen
  let U : P.obj.left.Opens := ⟨W, hW⟩
  have hUV : I.subschemeι ⁻¹ᵁ U = Q.ι ''ᵁ V := Opens.ext hWV
  have hcomp : (I.subschemeι ∣_ U) ≫ U.ι ≫ P.obj.hom = (I.subschemeι ⁻¹ᵁ U).ι ≫ a := by
    rw [morphismRestrict_ι_assoc]
  have hS : SmoothOfRelativeDimension r ((I.subschemeι ∣_ U) ≫ U.ι ≫ P.obj.hom) := by
    rw [hcomp, hUV, ← Scheme.Hom.isoImage_inv_ι Q.ι V, Category.assoc, Category.assoc]
    have := smoothOfRelativeDimension_comp (n := 0) (m := r) (Q.ι.isoImage V).inv
      (V.ι ≫ Q.ι ≫ a)
    rwa [Nat.zero_add] at this
  have hg : IsClosedImmersion (I.subschemeι ∣_ U) :=
    IsZariskiLocalAtTarget.restrict (P := @IsClosedImmersion) inferInstance U
  have hsm : Smooth ((I.subschemeι ∣_ U) ≫ U.ι ≫ P.obj.hom) := SmoothOfRelativeDimension.smooth r _
  have hsep : IsSeparated ((I.subschemeι ∣_ U) ≫ U.ι ≫ P.obj.hom) := inferInstance
  have hqc : QuasiCompact ((I.subschemeι ∣_ U) ≫ U.ι ≫ P.obj.hom) := inferInstance
  let S : SmoothVariety k :=
    ⟨Over.mk ((I.subschemeι ∣_ U) ≫ U.ι ≫ P.obj.hom), hsm, hsep, hqc⟩
  let g : S ⟶ restrictOpen P U := ObjectProperty.homMk (Over.homMk (I.subschemeι ∣_ U))
  have hr : Set.range (toSchemeHom g) = U.ι ⁻¹' (Z : Set P.obj.left) := by
    change Set.range (I.subschemeι ∣_ U) = _
    refine (congrArg Set.range (morphismRestrict_base _ U)).trans
      ((Set.range_restrictPreimage _ _).trans ?_)
    rw [hrangeι]
    rfl
  have ht' : t ∈ I.subschemeι ⁻¹ᵁ U := hUV.ge ⟨⟨t, ht⟩, htV, rfl⟩
  refine ⟨U, S, g, r, hg, hS, ?_, ⟨I.subschemeι t, hrangeι.le ⟨t, rfl⟩, ht'⟩, hr⟩
  have : Nonempty S.obj.left := ⟨⟨t, ht'⟩⟩
  have : SmoothOfRelativeDimension r S.obj.hom := hS
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension S.obj.hom r
  have hemb :=
    U.ι.isOpenEmbedding.isEmbedding.comp (I.subschemeι ∣_ U).isClosedEmbedding.isEmbedding
  have hle : topologicalKrullDim S.obj.left ≤ topologicalKrullDim (Z : Set P.obj.left) :=
    (hemb.codRestrict _ fun s => hr.le ⟨s, rfl⟩).isInducing.topologicalKrullDim_le
  exact_mod_cast (hd.symm.trans_le hle).trans hdim

section Triangulated

variable {C : Type v} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Without maps into the shifts of the outer terms there are none into that of the middle one. -/
theorem subsingleton_hom_shift_of_distinguished {T : Triangle C} (hT : T ∈ distTriang C) (A : C)
    (b : ℤ) (h₁ : Subsingleton (A ⟶ T.obj₁⟦b⟧)) (h₃ : Subsingleton (A ⟶ T.obj₃⟦b⟧)) :
    Subsingleton (A ⟶ T.obj₂⟦b⟧) := by
  let e : ∀ M, (A⟦-b⟧ ⟶ M) ≃ (A ⟶ M⟦b⟧) := fun M =>
    (shiftEquiv C b).symm.toAdjunction.homEquiv A M
  have h₁' : Subsingleton (A⟦-b⟧ ⟶ T.obj₁) := (e _).subsingleton
  have h₃' : Subsingleton (A⟦-b⟧ ⟶ T.obj₃) := (e _).subsingleton
  have : Subsingleton (A⟦-b⟧ ⟶ T.obj₂) := subsingleton_of_forall_eq 0 fun f => by
    obtain ⟨f', rfl⟩ := T.coyoneda_exact₂ hT f (Subsingleton.elim _ _)
    rw [Subsingleton.elim f' 0, zero_comp]
  exact (e _).symm.subsingleton

end Triangulated

namespace TraceOperations

variable {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)] [∀ X, HasShift (H X) ℤ]
  [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]
  (O : TraceOperations H) {P S : SmoothVariety k}

omit [CharZero k] [IsAlgClosed k] in
/-- Semipurity for a closed set which is a smooth variety. -/
theorem subsingleton_hom_shift_of_closedPiece (D r : ℕ) [SmoothOfRelativeDimension D P.obj.hom]
    (g : S ⟶ P) [hg : IsClosedImmersion (toSchemeHom g)]
    [hS : SmoothOfRelativeDimension r (toSchemeHom (toPoint S))] {b : ℤ}
    (hb : b + 2 * (r : ℤ) < 0) {K : H P} (κ : K ⟶ O.constant P)
    (hK : ∀ x : point ⟶ P, pointImage x ∉ Set.range (toSchemeHom g) → IsZero ((O.pull x).obj K))
    (hκ : ∀ x : point ⟶ P, pointImage x ∈ Set.range (toSchemeHom g) →
      IsIso ((O.pull x).map κ)) :
    Subsingleton ((O.constant P)⟦-(2 * D : ℤ)⟧ ⟶ K⟦b⟧) := by
  have := O.isIso_counit_app_of_points g hK
  let adj := O.closedAdj g hg
  have : IsIso ((O.pull g).map κ) := O.isIso_of_point _ fun x =>
    (NatIso.isIso_map_iff (O.pullComp x g).some κ).2 (hκ (x ≫ g) ⟨_, rfl⟩)
  let e₁ : (O.pull g).obj K ≅ O.constant S :=
    asIso ((O.pull g).map κ) ≪≫
      (O.nonempty_pullComp_eq g (toPoint P) (eq_toPoint _)).some.app _
  let e₂ : K⟦b⟧ ≅ (O.push g).obj ((O.constant S)⟦b⟧) :=
    (shiftFunctor (H P) b).mapIso ((asIso (adj.counit.app K)).symm ≪≫ (O.push g).mapIso e₁) ≪≫
      (((O.push g).commShiftIso b).app _).symm
  have hP : SmoothOfRelativeDimension D (toSchemeHom (toPoint P)) :=
    inferInstanceAs (SmoothOfRelativeDimension D P.obj.hom)
  have h : Subsingleton (O.constant S ⟶ (O.constant S)⟦b + 2 * (r : ℤ)⟧) :=
    O.subsingleton_hom_shift_of_neg S _ hb
  have h' : Subsingleton ((O.smoothPull (toPoint S) r).obj O.unitObject ⟶
      (O.constant S)⟦b⟧) :=
    ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor (H S) (-(2 * r : ℤ)))).homEquiv.trans
      (((shiftFunctorAdd' (H S) (b + 2 * (r : ℤ)) (-(2 * r : ℤ)) b (by omega)).symm.app
        _).homToEquiv)).symm.subsingleton
  have h'' : Subsingleton (O.unitObject ⟶ (O.push (toPoint S)).obj ((O.constant S)⟦b⟧)) :=
    ((O.smoothAdj (toPoint S) r hS).homEquiv _ _).symm.subsingleton
  exact (e₂.homToEquiv.trans (((O.smoothAdj (toPoint P) D hP).homEquiv O.unitObject _).trans
    ((O.nonempty_pushComp_eq g (toPoint P) (eq_toPoint _)).some.app _).homToEquiv)).subsingleton

/-- **Semipurity.** On a variety smooth of dimension `D`, the constant sheaf has no maps to the
constant object with supports in a closed set of dimension at most `e`, shifted by less than
`-2e`. -/
theorem subsingleton_hom_shift_of_vanishesOn (D : ℕ) [SmoothOfRelativeDimension D P.obj.hom]
    (Z : Closeds P.obj.left) {e : ℕ} (hdim : topologicalKrullDim (Z : Set P.obj.left) ≤ e)
    {b : ℤ} (hb : b + 2 * (e : ℤ) < 0) {K : H P} (κ : K ⟶ O.constant P)
    (hK : O.vanishesOn P Z.compl K)
    (hκ : ∀ x : point ⟶ P, pointImage x ∈ Z → IsIso ((O.pull x).map κ)) :
    Subsingleton ((O.constant P)⟦-(2 * D : ℤ)⟧ ⟶ K⟦b⟧) := by
  have := P.property.1
  have := P.property.2.2
  have := QuasiCompact.compactSpace_of_compactSpace P.obj.hom
  have := LocallyOfFiniteType.isLocallyNoetherian P.obj.hom
  have : IsNoetherian P.obj.left := ⟨⟩
  induction Z using WellFoundedLT.induction generalizing K with
  | ind Z ih =>
    rcases (Z : Set P.obj.left).eq_empty_or_nonempty with h0 | hne
    · have hz : IsZero K := O.isZero_of_point _ fun x =>
        O.isZero_pull_of_vanishesOn hK x fun h => (h0.subset h).elim
      exact subsingleton_of_forall_eq 0 fun f =>
        ((shiftFunctor (H P) b).map_isZero hz).eq_of_tgt f 0
    obtain ⟨U, S, g, r, hg, hS, hr, ⟨z, hzZ, hzU⟩, hrange⟩ :=
      exists_smooth_closedPiece P hne hdim
    let j := openInclusion P U
    obtain ⟨K', a, w, hT, hKU, ha⟩ := O.exists_supportPart U K
    let Z' : Closeds P.obj.left := ⟨(Z : Set P.obj.left) \ U, Z.2.sdiff U.isOpen⟩
    have hlt : Z' < Z := lt_of_le_not_ge (fun p hp => hp.1) fun h => (h hzZ).2 hzU
    have hK' : O.vanishesOn P Z'.compl K' := O.vanishesOn_of_points fun x hx => by
      by_cases hxU : pointImage x ∈ U
      · exact O.isZero_pull_of_vanishesOn hKU x hxU
      have hxZ : pointImage x ∈ Z.compl := fun h => hx ⟨h, hxU⟩
      have := ha x hxU
      exact (O.isZero_pull_of_vanishesOn hK x hxZ).of_iso (asIso ((O.pull x).map a))
    have h₁ : Subsingleton ((O.constant P)⟦-(2 * D : ℤ)⟧ ⟶ K'⟦b⟧) :=
      ih Z' hlt
        ((Topology.IsEmbedding.inclusion hlt.le).isInducing.topologicalKrullDim_le.trans hdim)
        (a ≫ κ) hK' fun x hx => by
        rw [Functor.map_comp]
        exact IsIso.comp_isIso' (ha x hx.2) (hκ x hx.1)
    refine subsingleton_hom_shift_of_distinguished hT _ b h₁ ?_
    -- the open part
    have hU : SmoothOfRelativeDimension D (restrictOpen P U).obj.hom := by
      have := smoothOfRelativeDimension_comp (n := 0) (m := D) U.ι P.obj.hom
      rwa [Nat.zero_add] at this
    let eU := (O.nonempty_pullComp_eq j (toPoint P) (eq_toPoint _)).some.app O.unitObject
    have : Subsingleton ((O.constant (restrictOpen P U))⟦-(2 * D : ℤ)⟧ ⟶
        ((O.pull j).obj K)⟦b⟧) := by
      refine O.subsingleton_hom_shift_of_closedPiece D r g (hS := hS) (by omega)
        ((O.pull j).map κ ≫ eU.hom) (fun x hx => ?_) fun x hx => ?_
      · exact (O.isZero_pull_of_vanishesOn hK (x ≫ j) fun h => hx (hrange.ge h)).of_iso
          ((O.pullComp x j).some.app K)
      · have h₁ : IsIso ((O.pull x).map ((O.pull j).map κ)) :=
          (NatIso.isIso_map_iff (O.pullComp x j).some κ).2 (hκ (x ≫ j) (hrange.le hx))
        rw [Functor.map_comp]
        exact IsIso.comp_isIso' h₁ ((O.pull x).mapIso eU).isIso_hom
    exact ((((O.push j).commShiftIso b).app _).symm.homToEquiv.trans
      (((O.openAdj j).homEquiv _ _).symm.trans
        ((((O.pull j).commShiftIso (-(2 * D : ℤ))).app _ ≪≫
          (shiftFunctor _ (-(2 * D : ℤ))).mapIso eU).homFromEquiv))).subsingleton

end TraceOperations

end SatakeTheory
