import Canon.Lemmas.SatakeTheory.Package.SatakeCategory.SelfExtension

/-!
# Extensions of simple D-modules with supports that are not nested

Let `0 → A → M → B → 0` be an extension of simple quasi-coherent D-modules such that each of `A`
and `B` is non-zero on an open subset on which the other vanishes. The subsheaf of the sections
of `M` that vanish where `B` does maps isomorphically onto `B`, so the extension splits. The two
supports may meet.

## Main results

* `LanglandsSatake.exists_retraction_of_not_nested`: the splitting.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands Opposite TopologicalSpace

namespace SatakePackage.LanglandsSatake

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- In a short exact sequence a section of the middle term on an open where the outer two have
none but zero is zero. -/
theorem subsingleton_middle_of_shortExact
    {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))} (hS : S.ShortExact)
    {V : X.left.Opens} (h₁ : Subsingleton (S.X₁.val.obj (op V)))
    (h₃ : Subsingleton (S.X₃.val.obj (op V))) : Subsingleton (S.X₂.val.obj (op V)) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := (exact_sections_of_shortExact hS V x).1 (h₃.elim _ _)
  rw [h₁.elim y 0, map_zero]

variable {U W : X.left.Opens}
  (hW : ∀ V : X.left.Opens, IsAffineOpen V → IsCompact ((V ⊓ W : X.left.Opens) : Set X.left))

include hW in
/-- An extension of simple quasi-coherent D-modules splits if the quotient is non-zero on an open
`U` on which the submodule vanishes and the submodule is non-zero on an open `W` on which the
quotient vanishes. -/
theorem exists_retraction_of_not_nested {A B : DModule X} [Simple A] [Simple B]
    (hAU : IsZero (A.obj.over U)) (hBU : ¬ IsZero (B.obj.over U))
    (hAW : ¬ IsZero (A.obj.over W)) (hBW : IsZero (B.obj.over W))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : isQuasicoherentDModule X M) {i : A.obj ⟶ M} {q : M ⟶ B.obj} {w : i ≫ q = 0}
    (hS : (ShortComplex.mk i q w).ShortExact) :
    ∃ r : M ⟶ A.obj, i ≫ r = 𝟙 A.obj := by
  have : Mono i := hS.mono_f
  have : Epi q := hS.epi_g
  obtain ⟨Z, hZ⟩ : ∃ Z : SheafOfModules.{u} (differentialOperatorSheaf X), IsZero Z :=
    HasZeroObject.zero
  have hZW : IsZero (Z.over W) := (SheafOfModules.isZero_over_iff Z).2 fun V _ =>
    subsingleton_of_forall_eq 0 fun s =>
      congr(($((IsZero.iff_id_eq_zero Z).1 hZ)).val.app (op V) s)
  let s : Z.over W ⟶ M.over W := 0
  have : Mono s := ⟨fun g g' _ => hZW.eq_of_tgt g g'⟩
  let ι := SheafOfModules.extendRangeι s
  let N : DModule X := ⟨_, isQuasicoherentDModule_extendRange hW s
    ((isQuasicoherentDModule X).prop_of_isZero hZ) hM⟩
  let τ : N ⟶ B := ObjectProperty.homMk (ι ≫ q)
  have hι : ∀ {V : X.left.Opens} (m : (SheafOfModules.extendRange s).val.obj (op V)),
      M.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op (ι.val.app (op V) m) = 0 := fun m => by
    obtain ⟨x, hx⟩ := m.2
    exact hx.symm.trans rfl
  have : Mono (ι ≫ q) := by
    refine Preadditive.mono_of_cancel_zero _ fun {P} g hg => ?_
    obtain ⟨(a : P ⟶ A.obj), ha⟩ := KernelFork.IsLimit.lift' hS.fIsKernel (g ≫ ι) (by
      rw [Category.assoc]; exact hg)
    change a ≫ i = g ≫ ι at ha
    suffices a = 0 by rw [← cancel_mono ι, ← ha, this, zero_comp, zero_comp]
    ext ⟨V⟩ z
    refine injective_res_of_isSimple hW hAW V (Eq.trans ?_ (map_zero _).symm)
    refine app_injective_of_mono i (V ⊓ W) (Eq.trans ?_ (map_zero _).symm)
    refine (PresheafOfModules.naturality_apply i.val (homOfLE (inf_le_left : V ⊓ W ≤ V)).op
      (a.val.app (op V) z)).trans ?_
    exact (congrArg (M.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op).hom
      congr(($ha).val.app (op V) z)).trans (hι _)
  have hmono : Mono τ :=
    (isQuasicoherentDModule X).ι.mono_of_mono_map (inferInstanceAs (Mono (ι ≫ q)))
  have hτ : τ ≠ 0 := fun h0 => hBU <| by
    have h0' : ι ≫ q = 0 := congr(($h0).hom)
    have hid : 𝟙 (SheafOfModules.extendRange s) = 0 :=
      (cancel_mono (ι ≫ q)).1 (by rw [h0', comp_zero, comp_zero])
    have hι0 : ι = 0 := by rw [← Category.id_comp ι, hid, zero_comp]
    have hMU : IsZero (M.over U) := (SheafOfModules.isZero_over_iff M).2 fun V hV =>
      subsingleton_of_forall_eq 0 fun m => by
        have hsub : Subsingleton (M.val.obj (op (V ⊓ W))) :=
          subsingleton_middle_of_shortExact hS
            ((SheafOfModules.isZero_over_iff _).1 hAU _ (inf_le_left.trans hV))
            ((SheafOfModules.isZero_over_iff _).1 hBW _ inf_le_right)
        have hm : m ∈ (SheafOfModules.extendRangeSubmodule s).obj (op V) :=
          ⟨0, (SheafOfModules.overApp_zero s _).trans (hsub.elim _ _)⟩
        exact congr(($hι0).val.app (op V) (⟨m, hm⟩ :
          (SheafOfModules.extendRangeSubmodule s).obj (op V)))
    have : PreservesColimitsOfSize.{0, 0}
        (SheafOfModules.overFunctor.{u} (differentialOperatorSheaf X) U) :=
      (SheafOfModules.overPushforwardOverAdj.{u} (R := differentialOperatorSheaf X)
        U).leftAdjoint_preservesColimits
    have : Epi ((SheafOfModules.overFunctor.{u} (differentialOperatorSheaf X) U).map q) :=
      inferInstance
    exact IsZero.of_epi ((SheafOfModules.overFunctor.{u} (differentialOperatorSheaf X) U).map q)
      hMU
  have : IsIso τ := isIso_of_mono_of_nonzero hτ
  have hs : ((inv τ).hom ≫ ι) ≫ q = 𝟙 B.obj := by
    rw [Category.assoc]
    exact congr(($(IsIso.inv_hom_id τ)).hom)
  obtain ⟨(r : M ⟶ A.obj), hr⟩ :=
    KernelFork.IsLimit.lift' hS.fIsKernel (𝟙 M - q ≫ (inv τ).hom ≫ ι) (by
      change (𝟙 M - q ≫ (inv τ).hom ≫ ι) ≫ q = 0
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs, Category.comp_id, sub_self])
  refine ⟨r, (cancel_mono i).1 ?_⟩
  change r ≫ i = _ at hr
  rw [Category.assoc, hr, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, w, zero_comp,
    sub_zero, Category.id_comp]

end SatakePackage.LanglandsSatake
