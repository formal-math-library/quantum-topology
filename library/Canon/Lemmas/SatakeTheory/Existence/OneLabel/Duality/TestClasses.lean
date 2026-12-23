import Canon.Lemmas.LanglandsSatake.ExactCodimension
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SelfDualIntermediate
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.SeparatingClasses

/-!
# The test class of an intermediate extension

Let `M` be the intermediate extension of the structure sheaf of an irreducible subvariety of
codimension `c` of a smooth variety.  It has no classes of degree less than `c` with values in the
functions, and a line of them in degree `c`: there is one by duality, and they are seen on each open
through the generic point, where `M` is a delta module.  The inverse images of a generator along
smooth maps detect endomorphisms.

## Main results

* `SatakeTheory.exists_testClass`: the test class.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry ClassicalLanglands DerivedCategory
  DerivedGeometry LanglandsSatake LanglandsStatement Semipurity TopologicalSpace

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

/-- Isomorphic objects have no classes at the same time. -/
private theorem subsingleton_ext_of_iso {𝒞 : Type*} [Category* 𝒞] [Abelian 𝒞] [HasExt.{u} 𝒞]
    {A B X : 𝒞} (r : A ≅ B) {i : ℕ} (h : Subsingleton (Ext.{u} B X i)) :
    Subsingleton (Ext.{u} A X i) :=
  subsingleton_of_forall_eq 0 fun x => by
    rw [← Ext.mk₀_id_comp x, ← r.hom_inv_id, ← Ext.mk₀_comp_mk₀_assoc,
      h.elim ((Ext.mk₀ r.inv).comp x (zero_add i)) 0, Ext.comp_zero]

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom]

omit [IsAlgClosed k] [IsSeparated Y.hom] in
/-- **Holonomic modules on a small closed subset have no classes of low degree** with values in the
functions. -/
theorem subsingleton_ext_structureModule_of_supported {D : Set Y.left} (hD : IsClosed D) {n d : ℕ}
    (hDn : D ⊆ dimensionLocus Y n) (hdim : topologicalKrullDim D ≤ (d : ℕ))
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hN : IsHolonomicDModule N)
    (hND : ∀ x, x ∉ D →
      IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Y) x).obj N)) {i : ℕ}
    (hi : i + d < n) : Subsingleton (Ext.{u} N (structureModule Y) i) := by
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : CompactSpace Y.left := compactSpace_of_quasiCompact Y
  have : IsNoetherian Y.left := { }
  have := isIso_restrictToClosed hD hND
  have h := subsingleton_ext_of_supported hD hDn hdim (isHolonomicDModule_iff.1 hN).1 hND hi
  obtain ⟨E⟩ := nonempty_linearEquiv_ext_structureModuleOfDim (M := N) hD.isLocallyClosed hDn i
  let r := asIso (restrictToClosed N hD)
  have := subsingleton_ext_of_iso r.symm h
  exact subsingleton_ext_of_iso r E.symm.toEquiv.subsingleton

section Line

variable {M : SheafOfModules.{u} (differentialOperatorSheaf Y)} {Z : Set Y.left}
  (hZ : IsLocallyClosed Z) (hZi : IsIrreducible Z) (hM : IsIntermediateExtensionOfStructure Y Z M)
  {n d q : ℕ} (hDn : closure Z ⊆ dimensionLocus Y n)
  (hdim : topologicalKrullDim (closure Z) ≤ (d : ℕ)) (hq : q + d ≤ n)

include hM hDn hdim in
omit [IsAlgClosed k] [IsSeparated Y.hom] in
/-- A module with a class of degree `q` living on the closure of `Z` has codimension at most `q`. -/
theorem le_add_of_ext_ne_zero {t : Ext.{u} M (structureModule Y) q} (ht : t ≠ 0) : n ≤ q + d :=
  not_lt.1 fun h => ht ((subsingleton_ext_structureModule_of_supported isClosed_closure hDn hdim
    (isHolonomic_of_isIntermediateExtension hM)
    (fun _ => isZero_stalkAb_of_isZeroOn (isZeroOn_of_isIntermediateExtension hM)) h).elim _ _)

include hZ hZi hM hDn hdim hq in
omit [IsSeparated Y.hom] in
/-- On a small open through the generic point the classes of least degree are a line. -/
theorem exists_ext_piece_line {t : Ext.{u} M (structureModule Y) q} (ht : t ≠ 0) :
    ∃ (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) (u : N ⟶ M), u ≠ 0 ∧
      (∀ x, x ∉ closure Z →
        IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Y) x).obj N)) ∧
      Nonempty (Ext.{u} N (structureModule Y) q ≃ₗ[k] k) := by
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : CompactSpace Y.left := compactSpace_of_quasiCompact Y
  have : IsNoetherian Y.left := { }
  let η := hZi.closure.genericPoint
  have hη : closure {η} = closure Z :=
    (hZi.closure.isGenericPoint_genericPoint isClosed_closure).def
  have hηZ : η ∈ Z := coborder_inter_closure.subset ⟨by
    obtain ⟨y, hy⟩ := hZi.nonempty
    exact (specializes_iff_mem_closure.2 (hη.ge (subset_closure hy))).mem_open
      hZ.isOpen_coborder (subset_coborder hy), hη ▸ subset_closure rfl⟩
  have hqd := le_add_of_ext_ne_zero hM hDn hdim ht
  have hZd : (d : WithBot ℕ∞) ≤ topologicalKrullDim Z := by
    refine le_trans (not_lt.1 fun h => ?_) ((topologicalKrullDim_le_inter_of_isOpen Y.hom
      isClosed_closure hZi.closure hZ.isOpen_coborder ⟨η, subset_closure hηZ,
        subset_coborder hηZ⟩).trans_eq (by rw [Set.inter_comm, coborder_inter_closure]))
    rcases d with _ | d
    · have : Nonempty (IrreducibleCloseds (closure Z)) :=
        ⟨⟨closure {⟨η, subset_closure hηZ⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
      exact h.not_ge Order.krullDim_nonneg
    · have := le_add_of_ext_ne_zero hM hDn (d := d)
        (ENat.WithBot.lt_add_one_iff.1 (by exact_mod_cast h)) ht
      omega
  have hdimZ : topologicalKrullDim Z ≤ (d : WithBot ℕ∞) :=
    (Topology.IsEmbedding.inclusion subset_closure).isInducing.topologicalKrullDim_le.trans hdim
  obtain ⟨O, hO, hηO, -, hpiece⟩ := exists_isOpen_piece_line
    (isHolonomicDModule_iff.1 (isHolonomic_of_isIntermediateExtension hM)).1 hZ (s := n - d)
     (fun x hx => (exists_hasDeltaChart_codimension hM hZ hZi
      (subset_closure.trans hDn) hdimZ hZd hx).2) hdimZ (q := q) (by omega) hηZ
    (by rwa [hη, Set.inter_eq_left.2 subset_closure])
  obtain ⟨O', hO'W, hO', hηO', hline⟩ := hpiece (O ∩ coborder Z) Set.inter_subset_left
    (hO.inter hZ.isOpen_coborder) ⟨hηO, subset_coborder hηZ⟩
  have hY : IsLocallyClosed (O' ∩ Z) := hO'.isLocallyClosed.inter hZ
  obtain ⟨E⟩ := hline hY
  obtain ⟨f, hf⟩ := exists_isCanonical_of_open hY isClosed_closure.isLocallyClosed
    (Set.inter_subset_right.trans subset_closure) hO' (subset_antisymm
      (fun x hx => ⟨hx.1, coborder_inter_closure.subset ⟨(hO'W hx.1).2, hx.2⟩⟩)
      (Set.inter_subset_inter_right _ subset_closure)) M
  have := isIso_restrictToClosed isClosed_closure fun _ =>
    isZero_stalkAb_of_isZeroOn (isZeroOn_of_isIntermediateExtension hM)
  refine ⟨_, f ≫ inv (restrictToClosed M isClosed_closure), fun h => ?_, fun x hx =>
    isZero_stalkAb_extendByZero hY M fun h => hx (subset_closure h.2), ⟨E⟩⟩
  have hf₀ : f = 0 := (cancel_mono (inv (restrictToClosed M isClosed_closure))).1
    (h.trans zero_comp.symm)
  have hz : IsZero ((extendByZero hY).obj M) := SheafOfModules.isZero_of_stalkAb _ fun x => by
    by_cases hx : x ∈ O' ∩ Z
    · have h := hf x hx (subset_closure hx.2)
      rw [hf₀, Functor.map_zero, zero_comp] at h
      exact (IsZero.iff_id_eq_zero _).2 (by
        rw [← (stalkExtendByZeroIso hY M hx).hom_inv_id, ← h, zero_comp])
    · exact isZero_stalkAb_extendByZero hY M hx
  refine one_ne_zero (α := k) (E.symm.injective ?_)
  rw [← Ext.mk₀_id_comp (E.symm 1), hz.eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.zero_comp, map_zero]

end Line

/-- Duality fixes the functions. -/
private theorem nonempty_duality_iso [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X))] :
    Nonempty ((duality Y).obj (Opposite.op ((singleFunctor _ 0).obj (structureModule Y))) ≅
      (singleFunctor _ 0).obj (structureModule Y)) := by
  obtain ⟨P, hP⟩ : ∃ P : ProperComparison.SmoothVariety k, P.obj = Y := ⟨⟨Y, ‹_›, ‹_›, ‹_›⟩, rfl⟩
  subst hP
  exact nonempty_duality_structureModule P

/-- **The test class** of a simple intermediate extension: in the least degree (the codimension)
there is one class `M ⟶ 𝒪[c]` up to scalars, and its inverse images along smooth maps detect
endomorphisms. -/
theorem exists_testClass {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {Z : Set Y.left} (hZ : IsLocallyClosed Z) (hZi : IsIrreducible Z)
    (hM : IsIntermediateExtensionOfStructure Y Z M) (hS : IsSimpleDModule M) :
    ∃ (c : ℕ) (t : Ext.{u} M (structureModule Y) c),
      (∀ i < c, Subsingleton (Ext.{u} M (structureModule Y) i)) ∧
      (∀ s : Ext.{u} M (structureModule Y) c, ∃ r : k, r • t = s) ∧
      ∀ {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]
        [Nonempty X.left] (f : X ⟶ Y) [Smooth f.left] [PreservesFiniteLimits (modulePullback f)]
        [PreservesFiniteColimits (modulePullback f)]
        (e : (modulePullback f).obj M ⟶ (modulePullback f).obj M),
        (Ext.mk₀ e).comp (t.mapExactFunctor (modulePullback f)) (zero_add c) = 0 → e = 0 := by
  obtain ⟨n, d, q, z, hz, hDn, hdim, hq⟩ := exists_ext_ne_zero_codimension hZ hZi hM
  have hM' := isHolonomic_of_isIntermediateExtension hM
  have hM₀' := isZeroOn_of_isIntermediateExtension hM
  have hM₀ (x) (hx : x ∉ closure Z) : IsZero ((SheafOfModules.stalkAb _ x).obj M) :=
    isZero_stalkAb_of_isZeroOn hM₀' hx
  have hlow (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) (hN : IsHolonomicDModule N)
      (hN₀ : ∀ x, x ∉ closure Z →
        IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Y) x).obj N)) (i : ℕ)
      (hi : i < q) : Subsingleton (Ext.{u} N (structureModule Y) i) :=
    subsingleton_ext_structureModule_of_supported isClosed_closure hDn hdim hN hN₀ (by omega)
  -- a class, by duality
  obtain ⟨t, ht⟩ : ∃ t : Ext.{u} M (structureModule Y) q, t ≠ 0 := by
    by_contra! h
    let : ∀ X : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
      fun _ => HasDerivedCategory.standard _
    have : CompactSpace Y.left := compactSpace_of_quasiCompact Y
    obtain ⟨eO⟩ := nonempty_duality_iso (Y := Y)
    obtain ⟨eM⟩ := nonempty_duality_iso_of_isIntermediateExtension hZ hZi hM
    refine hz (Ext.ext ((eq_zero_of_iso_duality hM' eO eM (j := q) (fun g => ?_) z.hom).trans
      (Ext.zero_hom _ _ _).symm))
    obtain ⟨t, rfl⟩ := Ext.homEquiv.surjective g
    rw [h t]
    exact Ext.zero_hom _ _ _
  refine ⟨q, t, fun i hi => hlow M hM' hM₀ i hi, fun s => ?_, fun f _ _ _ e he => ?_⟩
  · obtain ⟨N, u, hu, hN, ⟨E⟩⟩ := exists_ext_piece_line hZ hZi hM hDn hdim hq ht
    let ι := E.toLinearMap ∘ₗ LanglandsStatement.extPrecomp (k := k) u (structureModule Y) q
    have hι {x : Ext.{u} M (structureModule Y) q} (hx : ι x = 0) : x = 0 := by
      by_contra hx₀
      refine hu (eq_zero_of_comp_class isClosed_closure isHolonomicDModule_structureModule hS hM₀
        hlow hx₀ hN ?_)
      exact E.injective (hx.trans (map_zero _).symm)
    refine ⟨ι s / ι t, sub_eq_zero.1 (hι ?_)⟩
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ fun h => ht (hι h), sub_self]
  · exact eq_zero_of_comp_pullback_class_of_smooth f isClosed_closure
      isHolonomicDModule_structureModule hS hM₀ hlow ht (fun x hx => isZero_stalkAb_of_isZeroOn
        (isZeroOn_transferPullback f (isQuasicoherent_of_isHolonomic hM')
          (O := ⟨_, isClosed_closure.isOpen_compl⟩) hM₀') hx)
      he

end SatakeTheory

end
