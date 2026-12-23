import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# Duals in ind-completions of finite semisimple monoidal categories

When the compact objects have duals, cocontinuity of the tensor product in one variable follows
from cocontinuity in the other, and the existence of right duals of all compact objects gives
that of left duals.
-/

universe w v u

namespace Canon

open CategoryTheory Limits MonoidalCategory

/-- A pointwise colimit of cocontinuous functors is cocontinuous. -/
theorem preservesColimitsOfShape_of_isColimit {J : Type*} [Category J] {C : Type*} [Category C]
    {D : Type*} [Category D] {K : Type*} [Category K] [HasColimitsOfShape K D]
    {G : K ⥤ C ⥤ D} {c : Cocone G} (hc : IsColimit c)
    (h : ∀ a, PreservesColimitsOfShape J (G.obj a)) : PreservesColimitsOfShape J c.pt :=
  have : PreservesColimitsOfShape J G.flip := ⟨fun {F} ↦ ⟨fun {d} hd ↦
    ⟨evaluationJointlyReflectsColimits _ fun a ↦ isColimitOfPreserves (G.obj a) hd⟩⟩⟩
  preservesColimitsOfShape_of_natIso
    (NatIso.ofComponents
      (fun X ↦ (colimit.isColimit (G.flip.obj X)).coconePointUniqueUpToIso
        (isColimitOfPreserves ((evaluation C D).obj X) hc))
      (fun {X Y} g ↦ colimit.hom_ext fun a ↦ by simp) : G.flip ⋙ colim ≅ c.pt)

namespace IsIndFiniteSemisimple

section Mate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The right adjoint mate is a bijection. -/
theorem rightAdjointMate_bijective (X Y : C) [HasRightDual X] [HasRightDual Y] :
    Function.Bijective fun f : X ⟶ Y ↦ (fᘁ) := by
  have h : (fun f : X ⟶ Y ↦ (fᘁ)) = fun f ↦ (ρ_ (Yᘁ)).inv ≫
      (tensorLeftHomEquiv (𝟙_ C) Y (Yᘁ) (Xᘁ)).symm
        (tensorRightHomEquiv (𝟙_ C) X (Xᘁ) Y ((λ_ X).hom ≫ f)) := by
    funext f
    rw [← tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight (Y' := Xᘁ) f,
      Equiv.apply_symm_apply, tensorLeftHomEquiv_symm_coevaluation_comp_whiskerRight,
      Iso.inv_hom_id_assoc]
  rw [h]
  have h' := (Iso.homCongr (ρ_ (Yᘁ)) (Iso.refl (Xᘁ))).bijective.comp
    ((tensorLeftHomEquiv (𝟙_ C) Y (Yᘁ) (Xᘁ)).symm.bijective.comp
      ((tensorRightHomEquiv (𝟙_ C) X (Xᘁ) Y).bijective.comp
        (Iso.homCongr (λ_ X).symm (Iso.refl Y)).bijective))
  simpa [Function.comp_def] using h'

variable [Preadditive C] [MonoidalPreadditive C]

/-- The right adjoint mate of zero is zero. -/
theorem rightAdjointMate_zero (X Y : C) [HasRightDual X] [HasRightDual Y] :
    ((0 : X ⟶ Y)ᘁ) = 0 := by
  simp [rightAdjointMate]

/-- The right adjoint mate is additive. -/
theorem rightAdjointMate_add {X Y : C} [HasRightDual X] [HasRightDual Y] (f g : X ⟶ Y) :
    ((f + g)ᘁ) = (fᘁ) + (gᘁ) := by
  simp [rightAdjointMate, MonoidalPreadditive.add_whiskerRight,
    MonoidalPreadditive.whiskerLeft_add]

/-- The right adjoint mate, as an additive map. -/
noncomputable def rightAdjointMateHom (X Y : C) [HasRightDual X] [HasRightDual Y] :
    (X ⟶ Y) →+ (Yᘁ ⟶ Xᘁ) :=
  AddMonoidHom.mk' (fun f ↦ (fᘁ)) rightAdjointMate_add

end Mate

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [IsIndFiniteSemisimple k C]

include k

omit [MonoidalPreadditive C] in
/-- With left duals of simple objects, cocontinuity in the left variable gives cocontinuity in
the right one. -/
theorem preservesColimits_tensorLeft_of_tensorRight
    (hR : ∀ X : C, PreservesColimitsOfSize.{v, v} (tensorRight X))
    (hd : ∀ X : C, IsFinitelyPresentable.{v} X → Nonempty (HasLeftDual X)) (X : C) :
    PreservesColimitsOfSize.{v, v} (tensorLeft X) := by
  obtain ⟨ι, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := exists_simple_cofan (k := k) X
  have := hasColimits k (M := C)
  refine ⟨fun {J} _ ↦ ?_⟩
  let G := Discrete.functor f ⋙ curriedTensor C
  let c' : Cocone G := (curriedTensor C).mapCocone c
  have hc' : IsColimit c' := evaluationJointlyReflectsColimits _ fun Y ↦
    have := hR Y
    isColimitOfPreserves (tensorRight Y) hc
  have hG : ∀ i, PreservesColimitsOfShape J (G.obj i) := fun i ↦ by
    obtain ⟨_⟩ := hd _ (isFinitelyPresentable_simple (k := k) _ (hf i.as))
    have := (tensorLeftAdjunction (ᘁ(f i.as)) (f i.as)).leftAdjoint_preservesColimits
    exact (inferInstance : PreservesColimitsOfShape J (tensorLeft (f i.as)))
  have := preservesColimitsOfShape_of_isColimit hc' hG
  exact preservesColimitsOfShape_of_natIso (F := c'.pt) ((curriedTensor C).mapIso a)

omit [MonoidalPreadditive C] in
/-- With right duals of simple objects, cocontinuity in the right variable gives cocontinuity in
the left one. -/
theorem preservesColimits_tensorRight_of_tensorLeft
    (hL : ∀ X : C, PreservesColimitsOfSize.{v, v} (tensorLeft X))
    (hd : ∀ X : C, IsFinitelyPresentable.{v} X → Nonempty (HasRightDual X)) (X : C) :
    PreservesColimitsOfSize.{v, v} (tensorRight X) := by
  obtain ⟨ι, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := exists_simple_cofan (k := k) X
  have := hasColimits k (M := C)
  refine ⟨fun {J} _ ↦ ?_⟩
  let G := Discrete.functor f ⋙ (curriedTensor C).flip
  let c' : Cocone G := (curriedTensor C).flip.mapCocone c
  have hc' : IsColimit c' := evaluationJointlyReflectsColimits _ fun Y ↦
    have := hL Y
    isColimitOfPreserves (tensorLeft Y) hc
  have hG : ∀ i, PreservesColimitsOfShape J (G.obj i) := fun i ↦ by
    obtain ⟨_⟩ := hd _ (isFinitelyPresentable_simple (k := k) _ (hf i.as))
    have := (tensorRightAdjunction (f i.as) (f i.as)ᘁ).leftAdjoint_preservesColimits
    exact (inferInstance : PreservesColimitsOfShape J (tensorRight (f i.as)))
  have := preservesColimitsOfShape_of_isColimit hc' hG
  exact preservesColimitsOfShape_of_natIso (F := c'.pt) ((curriedTensor C).flip.mapIso a)

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- A coproduct that is compact has only finitely many nonzero summands. -/
theorem finite_nonzero_of_isFinitelyPresentable_cofan {ι : Type v} {f : ι → C} {c : Cofan f}
    (hc : IsColimit c) [IsFinitelyPresentable.{v} c.pt] : Finite {i // 𝟙 (f i) ≠ 0} := by
  classical
  have := hasCoproducts (k := k) (M := C)
  have := hasColimits k (M := C)
  obtain ⟨s, hs⟩ := exists_finset_eq_sum_cofanProj hc (𝟙 c.pt)
  have hmem : ∀ i, 𝟙 (f i) ≠ 0 → i ∈ s := fun i hi ↦ by
    by_contra his
    refine hi ?_
    have := congrArg (fun φ : c.pt ⟶ c.pt ↦ c.inj i ≫ φ ≫ cofanProj hc i) hs
    simp only [Category.id_comp, inj_cofanProj_self, Preadditive.sum_comp,
      Preadditive.comp_sum, Category.assoc] at this
    rw [this]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [inj_cofanProj_ne_assoc hc (show i ≠ j from fun e ↦ his (e ▸ hj)), zero_comp]
  exact Finite.of_injective (fun i ↦ (⟨i.1, hmem _ i.2⟩ : s))
    fun i j e ↦ Subtype.ext (congrArg (fun x : s ↦ x.1) e)

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- A nonzero compact object whose only idempotents are zero and the identity is simple. -/
theorem simple_of_idempotent {X : C} [hX : IsFinitelyPresentable.{v} X] (h0 : 𝟙 X ≠ 0)
    (h : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) : Simple X := by
  obtain ⟨ι, _, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := (isFinitelyPresentable_iff_exists_cofan k X).1 hX
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · exact absurd (by rw [← cancel_epi a.hom]; exact Cofan.IsColimit.hom_ext hc _ _ isEmptyElim) h0
  · have := hf i
    rcases h (a.inv ≫ cofanProj hc i ≫ c.inj i ≫ a.hom) (by simp) with he | he
    · exact absurd (by simpa using (c.inj i ≫ a.hom) ≫= he =≫ (a.inv ≫ cofanProj hc i))
        (id_nonzero (f i))
    · exact Simple.of_iso
        { hom := a.inv ≫ cofanProj hc i
          inv := c.inj i ≫ a.hom
          hom_inv_id := by simpa using he
          inv_hom_id := by simp }

variable (hL : ∀ X : C, PreservesColimitsOfSize.{v, v} (tensorLeft X))
  (hd : ∀ X : C, IsFinitelyPresentable.{v} X → Nonempty (HasRightDual X))

include hL hd

omit [MonoidalPreadditive C] in
/-- The unit object is compact. -/
theorem isFinitelyPresentable_unit : IsFinitelyPresentable.{v} (𝟙_ C) := by
  have : Fact (Cardinal.aleph0.{v}).IsRegular := Cardinal.fact_isRegular_aleph0
  obtain ⟨ι, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := exists_simple_cofan (k := k) (𝟙_ C)
  have := finite_simpleClass (k := k) (M := C)
  have hfin : ∀ s : SimpleClass C, Finite {i // 𝟙 (s.rep ⊗ f i) ≠ 0} := fun s ↦ by
    have := hL s.rep
    let hd' := Cofan.isColimitMapCoconeEquiv (tensorLeft s.rep) _ c (isColimitOfPreserves _ hc)
    have := isFinitelyPresentable_simple (k := k) _ (inferInstance : Simple s.rep)
    have : IsFinitelyPresentable.{v}
        (Cofan.mk ((tensorLeft s.rep).obj c.pt) fun i ↦ (tensorLeft s.rep).map (c.inj i)).pt :=
      isCardinalPresentable_of_iso ((ρ_ s.rep).symm ≪≫ whiskerLeftIso s.rep a.symm) _
    exact finite_nonzero_of_isFinitelyPresentable_cofan k (f := fun i ↦ s.rep ⊗ f i) hd'
  have hcover : ∀ i, ∃ s : SimpleClass C, 𝟙 (s.rep ⊗ f i) ≠ 0 := fun i ↦ by
    by_contra! h
    have := preservesColimits_tensorRight_of_tensorLeft k hL hd (f i)
    let hd' := Cofan.isColimitMapCoconeEquiv (tensorRight (f i)) _ c (isColimitOfPreserves _ hc)
    have h0 : 𝟙 (c.pt ⊗ f i) = 0 := Cofan.IsColimit.hom_ext hd' _ _ fun j ↦ by
      have := hf j
      obtain ⟨e⟩ := nonempty_iso_rep (f j)
      change c.inj j ▷ f i ≫ 𝟙 _ = c.inj j ▷ f i ≫ 0
      rw [← cancel_epi (e.hom ▷ f i), Category.comp_id, comp_zero, comp_zero,
        ← Category.id_comp (e.hom ▷ f i), h, zero_comp, zero_comp]
    have := hf i
    refine id_nonzero (f i) ?_
    simpa using ((λ_ (f i)).inv ≫ a.inv ▷ f i) ≫= h0 =≫ (a.hom ▷ f i ≫ (λ_ (f i)).hom)
  choose s hs using hcover
  have : Finite ι := Finite.of_injective
    (fun i ↦ (⟨s i, i, hs i⟩ : Σ t : SimpleClass C, {i // 𝟙 (t.rep ⊗ f i) ≠ 0}))
    fun i j e ↦ congrArg (fun x : Σ t : SimpleClass C, {i // 𝟙 (t.rep ⊗ f i) ≠ 0} ↦ x.2.1) e
  exact (isFinitelyPresentable_iff_exists_cofan k _).2 ⟨ι, ‹_›, f, c, hf, ⟨hc⟩, ⟨a⟩⟩

omit [MonoidalPreadditive C] in
/-- The right dual of a compact object is compact. -/
theorem isFinitelyPresentable_rightDual (X : C) [HasRightDual X] :
    IsFinitelyPresentable.{v} (Xᘁ) := by
  have : Fact (Cardinal.aleph0.{v}).IsRegular := Cardinal.fact_isRegular_aleph0
  have := isFinitelyPresentable_unit k hL hd
  have := hL X
  have : (tensorLeft X).IsCardinalAccessible Cardinal.aleph0.{v} := ⟨fun J _ _ ↦ inferInstance⟩
  have : IsFinitelyPresentable.{v} (Xᘁ ⊗ 𝟙_ C) :=
    (tensorLeftAdjunction X Xᘁ).isCardinalPresentable_leftAdjoint_obj _ (𝟙_ C)
  exact isCardinalPresentable_of_iso (ρ_ (Xᘁ)) _

/-- The right dual of a simple object is simple. -/
theorem simple_rightDual (X : C) [Simple X] [HasRightDual X] : Simple (Xᘁ) := by
  have := isFinitelyPresentable_rightDual k hL hd X
  have hb := rightAdjointMate_bijective X X
  refine simple_of_idempotent k (fun h ↦ id_nonzero X (hb.1 (a₂ := 0) ?_)) fun e he ↦ ?_
  · change ((𝟙 X)ᘁ) = ((0 : X ⟶ X)ᘁ)
    rw [rightAdjointMate_id, rightAdjointMate_zero, h]
  · obtain ⟨d, rfl⟩ := hb.2 e
    have hdd : d ≫ d = d := hb.1 (by change ((d ≫ d)ᘁ) = (dᘁ); rw [comp_rightAdjointMate]; exact he)
    by_cases hd0 : d = 0
    · left; subst hd0; exact rightAdjointMate_zero X X
    · right
      have := isIso_of_hom_simple hd0
      have : d = 𝟙 X := by rw [← cancel_epi d, Category.comp_id]; exact hdd
      subst this
      exact rightAdjointMate_id

/-- If all compact objects have right duals, they all have left duals. -/
theorem nonempty_hasLeftDual (X : C) [hX : IsFinitelyPresentable.{v} X] :
    Nonempty (HasLeftDual X) := by
  classical
  have : Fact (Cardinal.aleph0.{v}).IsRegular := Cardinal.fact_isRegular_aleph0
  have := finite_simpleClass (k := k) (M := C)
  have hrd : ∀ s : SimpleClass C, Nonempty (HasRightDual s.rep) := fun s ↦
    hd _ (isFinitelyPresentable_simple (k := k) _ inferInstance)
  let inst := fun s ↦ (hrd s).some
  have hs := fun s : SimpleClass C ↦
    @simple_rightDual k _ C _ _ _ _ _ _ hL hd s.rep _ (inst s)
  let φ : SimpleClass C → SimpleClass C := fun s ↦
    @SimpleClass.mk C _ _ (@HasRightDual.rightDual C _ _ s.rep (inst s)) (hs s)
  have hφ : Function.Injective φ := fun s t h ↦ by
    let := inst s
    let := inst t
    have := hs t
    obtain ⟨j⟩ : Nonempty (((s.rep)ᘁ : C) ≅ (t.rep)ᘁ) := Quotient.exact h
    obtain ⟨g, hg⟩ := (rightAdjointMate_bijective s.rep t.rep).2 j.inv
    have hg0 : g ≠ 0 := by
      rintro rfl
      refine id_nonzero ((t.rep)ᘁ) ?_
      rw [← j.inv_hom_id, show j.inv = 0 from hg.symm.trans (rightAdjointMate_zero _ _), zero_comp]
    have hiso := isIso_of_hom_simple (X := s.rep) (Y := t.rep) hg0
    exact (Quotient.out_eq s).symm.trans
      ((Quotient.sound (s := simpleObjectSetoid C) ⟨@asIso _ _ _ _ g hiso⟩).trans
          (Quotient.out_eq t))
  have hsimple : ∀ T : C, Simple T → Nonempty (HasLeftDual T) := fun T hT ↦ by
    obtain ⟨s, h⟩ := Finite.surjective_of_injective hφ (SimpleClass.mk T)
    let := inst s
    have := hs s
    obtain ⟨j⟩ : Nonempty (((s.rep)ᘁ : C) ≅ T) := Quotient.exact h
    exact ⟨{ leftDual := s.rep, exact := exactPairingCongrRight j.symm }⟩
  obtain ⟨ι, _, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := (isFinitelyPresentable_iff_exists_cofan k X).1 hX
  have := Fintype.ofFinite ι
  let instl := fun i ↦ (hsimple _ (hf i)).some
  let g : ι → C := fun i ↦ ᘁ(f i)
  have := hasCoproducts (k := k) (M := C)
  have := hasColimits k (M := C)
  have := Abelian.hasFiniteBiproducts (C := C)
  have hgc : ∀ i, IsFinitelyPresentable.{v} (g i) := fun i ↦ by
    obtain ⟨s, h⟩ := Finite.surjective_of_injective hφ (@SimpleClass.mk C _ _ (f i) (hf i))
    let := inst s
    have := hs s
    obtain ⟨j⟩ : Nonempty (((s.rep)ᘁ : C) ≅ f i) := Quotient.exact h
    let p : ExactPairing s.rep (f i) := exactPairingCongrRight j.symm
    have := isFinitelyPresentable_simple (k := k) _ (inferInstance : Simple s.rep)
    exact isCardinalPresentable_of_iso (leftDualIso p (instl i).exact) _
  have hgP : IsFinitelyPresentable.{v} (⨁ g) :=
    have := isFinitelyPresentable_of_cofan (coproductIsCoproduct g) hgc
    have : IsFinitelyPresentable.{v} (∐ g) := this
    isCardinalPresentable_of_iso (biproduct.isoCoproduct g).symm _
  obtain ⟨_⟩ := hd (⨁ g) hgP
  have hι : ∀ i j, ((biproduct.π g i)ᘁ) ≫ ((biproduct.ι g j)ᘁ) =
      if h : i = j then eqToHom (congrArg f h) else 0 := fun i j ↦ by
    rw [← comp_rightAdjointMate, biproduct.ι_π]
    by_cases h : i = j
    · subst h
      rw [dif_pos rfl, dif_pos rfl]
      exact rightAdjointMate_id
    · rw [dif_neg (Ne.symm h), dif_neg h]; exact rightAdjointMate_zero _ _
  let e : ((⨁ g)ᘁ : C) ≅ c.pt :=
    { hom := ∑ i, ((biproduct.ι g i)ᘁ : _ ⟶ f i) ≫ c.inj i
      inv := Cofan.IsColimit.desc hc fun i ↦ ((biproduct.π g i)ᘁ : f i ⟶ _)
      hom_inv_id := by
        simp only [Preadditive.sum_comp, Category.assoc, Cofan.IsColimit.fac]
        simp only [← comp_rightAdjointMate]
        exact (map_sum (rightAdjointMateHom (⨁ g) (⨁ g)) _ _).symm.trans
          ((congrArg (rightAdjointMateHom (⨁ g) (⨁ g)) (biproduct.hom_ext' _ _ fun i ↦ by
            simp [Preadditive.comp_sum, biproduct.ι_π_assoc, dite_comp])).trans rightAdjointMate_id)
      inv_hom_id := Cofan.IsColimit.hom_ext hc _ _ fun i ↦ by
        simp only [Category.comp_id, Preadditive.comp_sum, Cofan.IsColimit.fac_assoc]
        simp only [← Category.assoc, hι]
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [dif_neg (Ne.symm hj)]; exact zero_comp)
          (fun h ↦ absurd (Finset.mem_univ i) h), dif_pos rfl, eqToHom_refl, Category.id_comp] }
  exact ⟨{ leftDual := ⨁ g, exact := exactPairingCongrRight (a.symm ≪≫ e.symm) }⟩

end IsIndFiniteSemisimple

end Canon
