import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Basic
import Canon.Other.Proofs.Category.ScalarEnd
import Canon.Other.Proofs.Lemmas.Category.SplitSimpleFamily
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Finite powers of ind-completions of finite semisimple categories

For a finite index type `ι` and the ind-completion `N` of a finite semisimple category, the
category `Discrete ι ⥤ N` is again of this kind: its simple objects are those concentrated at one
index with a simple value there.
-/

universe w v u

namespace Canon

open CategoryTheory Limits Opposite

variable {N : Type u} [Category.{v} N] [HasCoproducts.{0} N] {ι : Type}

/-- The object concentrated at the index `i` with value `X`. -/
noncomputable def singleAt (i : ι) (X : N) : Discrete ι ⥤ N :=
  Discrete.functor fun j ↦ ∐ fun _ : PLift (j = i) ↦ X

/-- The inclusion of the value at the index. -/
noncomputable def singleAtInc (i : ι) (X : N) : X ⟶ (singleAt i X).obj ⟨i⟩ :=
  Sigma.ι (fun _ : PLift (i = i) ↦ X) ⟨rfl⟩

/-- Morphisms out of an object concentrated at one index are morphisms out of its value. -/
noncomputable def singleAtHomEquiv (i : ι) (X : N) (F : Discrete ι ⥤ N) :
    (singleAt i X ⟶ F) ≃ (X ⟶ F.obj ⟨i⟩) where
  toFun f := singleAtInc i X ≫ f.app ⟨i⟩
  invFun g := Discrete.natTrans fun j ↦ Sigma.desc fun h ↦
    g ≫ F.map (eqToHom (Discrete.ext h.down.symm))
  left_inv f := by
    ext ⟨j⟩
    refine Sigma.hom_ext _ _ fun h ↦ ?_
    obtain ⟨h⟩ := h
    subst h
    change Sigma.ι (fun _ : PLift (_ = _) ↦ X) _ ≫ Sigma.desc _ = _
    rw [Sigma.ι_desc]
    simp [singleAtInc]
    rfl
  right_inv g := by
    change Sigma.ι (fun _ : PLift (_ = _) ↦ X) _ ≫ Sigma.desc _ = _
    rw [Sigma.ι_desc]
    simp

@[simp]
lemma singleAtHomEquiv_apply (i : ι) (X : N) (F : Discrete ι ⥤ N) (f : singleAt i X ⟶ F) :
    singleAtHomEquiv i X F f = singleAtInc i X ≫ f.app ⟨i⟩ :=
  rfl

/-- Morphisms out of an object concentrated at one index agree if they agree on the value. -/
theorem singleAt_hom_ext {i : ι} {X : N} {F : Discrete ι ⥤ N} {f g : singleAt i X ⟶ F}
    (h : singleAtInc i X ≫ f.app ⟨i⟩ = singleAtInc i X ≫ g.app ⟨i⟩) : f = g :=
  (singleAtHomEquiv i X F).injective h

instance isIso_singleAtInc (i : ι) (X : N) : IsIso (singleAtInc i X) :=
  ⟨Sigma.desc (fun _ ↦ 𝟙 X), Sigma.ι_desc _ _,
    Sigma.hom_ext _ _ fun h ↦ by
      obtain ⟨⟨⟩⟩ := h
      refine (Sigma.ι_desc_assoc _ _ _).trans ?_
      exact (Category.id_comp _).trans (Category.comp_id _).symm⟩

/-- The values at the other indices are zero. -/
theorem isZero_singleAt_obj [Preadditive N] {i j : ι} (h : j ≠ i) (X : N) :
    IsZero ((singleAt i X).obj ⟨j⟩) :=
  (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun e ↦ absurd e.down h)

section

variable [Preadditive N]

/-- An object concentrated at one index with simple value is simple. -/
theorem simple_singleAt [HasPullbacks N] (i : ι) (S : N) [Simple S] :
    Simple (singleAt i S) where
  mono_isIso_iff_nonzero {Y} f _ := by
    have : Simple ((singleAt i S).obj ⟨i⟩) := Simple.of_iso (asIso (singleAtInc i S)).symm
    constructor
    · intro hf h0
      have : IsIso (f.app ⟨i⟩) := inferInstance
      refine id_nonzero S ?_
      rw [← cancel_mono (singleAtInc i S), zero_comp, Category.id_comp,
        ← cancel_mono (inv (f.app ⟨i⟩)), zero_comp]
      subst h0
      have h1 : inv ((0 : Y ⟶ singleAt i S).app ⟨i⟩) = 0 := by
        rw [← Category.id_comp (inv ((0 : Y ⟶ singleAt i S).app ⟨i⟩)),
          ← IsIso.inv_hom_id ((0 : Y ⟶ singleAt i S).app ⟨i⟩)]
        simp
      rw [h1, comp_zero]
    · intro hf
      have : ∀ j, IsIso (f.app j) := by
        rintro ⟨j⟩
        by_cases h : j = i
        · subst h
          refine isIso_of_mono_of_nonzero fun h0 ↦ hf ?_
          ext ⟨l⟩
          by_cases hl : l = j
          · subst hl
            simpa using h0
          · exact (isZero_singleAt_obj hl S).eq_of_tgt _ _
        · exact ⟨0, by
            rw [comp_zero, ← cancel_mono (f.app ⟨j⟩)]
            exact (isZero_singleAt_obj h S).eq_of_tgt _ _,
            (isZero_singleAt_obj h S).eq_of_tgt _ _⟩
      exact NatIso.isIso_of_isIso_app f

end

namespace IsIndFiniteSemisimple

variable (k : Type w) [Field k] [Finite ι]
  {M : Type u} [Category.{v} M] [Abelian M] [Linear k M] [IsIndFiniteSemisimple k M]

include k

omit [Finite ι] in
/-- Every object of the power is a coproduct of objects concentrated at one index with simple
values. -/
theorem exists_singleAt_cofan [HasCoproducts.{0} M] (F : Discrete ι ⥤ M) :
    ∃ (κ : Type v) (σ : κ → ι) (f : κ → M) (c : Cofan fun a ↦ singleAt (σ a) (f a)),
      (∀ a, Simple (f a)) ∧ Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ F) := by
  choose J f c hf hc a using fun i ↦ exists_simple_cofan (k := k) (F.obj ⟨i⟩)
  let κ : Type v := Σ i : ι, J i
  let g : κ → (Discrete ι ⥤ M) := fun x ↦ singleAt x.1 (f x.1 x.2)
  let inj : ∀ x : κ, g x ⟶ F := fun x ↦
    (singleAtHomEquiv x.1 _ F).symm ((c x.1).inj x.2 ≫ (a x.1).some.hom)
  have hinj : ∀ x : κ, singleAtInc x.1 (f x.1 x.2) ≫ (inj x).app ⟨x.1⟩ =
      (c x.1).inj x.2 ≫ (a x.1).some.hom := fun x ↦
    (singleAtHomEquiv x.1 _ F).apply_symm_apply _
  refine ⟨κ, fun x ↦ x.1, fun x ↦ f x.1 x.2, Cofan.mk F inj, fun x ↦ hf x.1 x.2, ⟨?_⟩,
    ⟨Iso.refl _⟩⟩
  refine Cofan.IsColimit.mk _
    (fun s ↦ Discrete.natTrans fun ⟨i⟩ ↦ (a i).some.inv ≫
      Cofan.IsColimit.desc (hc i).some fun b ↦ singleAtInc i (f i b) ≫ (s.inj ⟨i, b⟩).app ⟨i⟩)
    (fun s x ↦ singleAt_hom_ext ?_) fun s m hm ↦ ?_
  · obtain ⟨i, b⟩ := x
    simp [reassoc_of% (hinj ⟨i, b⟩), g]
  · ext ⟨i⟩
    rw [← cancel_epi (a i).some.hom]
    refine Cofan.IsColimit.hom_ext (hc i).some _ _ fun b ↦ ?_
    have := congrArg (fun t ↦ singleAtInc i (f i b) ≫ NatTrans.app t ⟨i⟩) (hm ⟨i, b⟩)
    simpa [reassoc_of% (hinj ⟨i, b⟩), g] using this

omit [Finite ι] in
/-- The simple objects of the power are concentrated at one index with simple value. -/
theorem exists_iso_singleAt [HasCoproducts.{0} M] (F : Discrete ι ⥤ M) [Simple F] :
    ∃ (i : ι) (S : M), Simple S ∧ Nonempty (singleAt i S ≅ F) := by
  obtain ⟨κ, σ, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := exists_singleAt_cofan k F
  obtain ⟨x⟩ : Nonempty κ := by
    by_contra h
    refine id_nonzero F ?_
    rw [← cancel_epi a.hom]
    exact Cofan.IsColimit.hom_ext hc _ _ fun x ↦ (h ⟨x⟩).elim
  have := hf x
  have := simple_singleAt (σ x) (f x)
  have hne : c.inj x ≫ a.hom ≠ 0 := fun h ↦ id_nonzero (singleAt (σ x) (f x)) (by
    rw [← inj_cofanProj_self hc x, show c.inj x = 0 by simpa using h =≫ a.inv, zero_comp])
  have := isIso_of_hom_simple hne
  exact ⟨σ x, f x, hf x, ⟨asIso (c.inj x ≫ a.hom)⟩⟩

/-- A finite power of the ind-completion of a finite semisimple category is one as well. -/
theorem discrete_functor : IsIndFiniteSemisimple k (Discrete ι ⥤ M) := by
  have := hasCoproducts (k := k) (M := M)
  have := hasColimits k (M := M)
  have := finite_simpleClass (k := k) (M := M)
  have : HasCoproducts.{0} M := fun J ↦
    hasColimitsOfShape_of_equivalence (Discrete.equivalence (Equiv.ulift.{v} (α := J)))
  refine ⟨fun J ↦ inferInstance, ?_, fun S T hS hT ↦ ?_, fun F hF ↦ ?_, fun F ↦ ?_⟩
  · have := fun s : SimpleClass M ↦ fun i : ι ↦ simple_singleAt i s.rep
    refine Finite.of_surjective
      (fun x : ι × SimpleClass M ↦ SimpleClass.mk (singleAt x.1 x.2.rep) (hX := this x.2 x.1))
      fun t ↦ ?_
    obtain ⟨i, S, hS, ⟨e⟩⟩ := exists_iso_singleAt k t.rep
    refine ⟨(i, SimpleClass.mk S), ?_⟩
    have he := (nonempty_iso_rep S).some
    have := hS
    have := simple_singleAt i S
    let f : singleAt i (SimpleClass.mk S).rep ⟶ singleAt i S :=
      (singleAtHomEquiv i _ _).symm (he.hom ≫ singleAtInc i S)
    have hf : f ≠ 0 := fun h ↦ id_nonzero S (by
      have h' : he.hom ≫ singleAtInc i S = 0 :=
        ((singleAtHomEquiv i _ _).apply_symm_apply _).symm.trans (by simp [f, h])
      simpa [← cancel_mono (singleAtInc i S)] using he.inv ≫= h')
    have := simple_singleAt i (SimpleClass.mk S).rep
    have := isIso_of_hom_simple hf
    refine ((SimpleClass.mk_eq_mk_iff).2 ⟨?_⟩).trans (SimpleClass.mk_rep t)
    exact asIso f ≪≫ e
  · obtain ⟨i, S', hS', ⟨e⟩⟩ := exists_iso_singleAt k S
    obtain ⟨j, T', hT', ⟨e'⟩⟩ := exists_iso_singleAt k T
    have hfin : Module.Finite k (S' ⟶ (singleAt j T').obj ⟨i⟩) := by
      by_cases h : i = j
      · subst h
        have := finiteDimensional_hom (k := k) S' T' hS' hT'
        exact Module.Finite.equiv (Linear.homCongr k (Iso.refl S') (asIso (singleAtInc i T')))
      · have : Subsingleton (S' ⟶ (singleAt j T').obj ⟨i⟩) :=
          ⟨(isZero_singleAt_obj h T').eq_of_tgt⟩
        infer_instance
    have : Module.Finite k (singleAt i S' ⟶ singleAt j T') := Module.Finite.of_injective
      ({ toFun := singleAtHomEquiv i S' _
         map_add' := fun f g ↦ by simp
         map_smul' := fun c f ↦ by simp } :
        (singleAt i S' ⟶ singleAt j T') →ₗ[k] (S' ⟶ (singleAt j T').obj ⟨i⟩))
      (singleAtHomEquiv i S' _).injective
    exact Module.Finite.equiv (Linear.homCongr k e e')
  · obtain ⟨i, S, hS, ⟨e⟩⟩ := exists_iso_singleAt k F
    have := isFinitelyPresentable_simple (k := k) S hS
    have : IsFinitelyPresentable.{v} (singleAt i S) := by
      rw [isFinitelyPresentable_iff_preservesFilteredColimits] at this ⊢
      exact ⟨fun J _ _ ↦ preservesColimitsOfShape_of_natIso
        (F := (evaluation (Discrete ι) M).obj ⟨i⟩ ⋙ coyoneda.obj (op S))
        (NatIso.ofComponents (fun G ↦ (singleAtHomEquiv i S G).symm.toIso) fun {G G'} f ↦ by
          ext g
          refine singleAt_hom_ext ?_
          have h1 := (singleAtHomEquiv i S G).apply_symm_apply g
          have h2 := (singleAtHomEquiv i S G').apply_symm_apply (g ≫ f.app ⟨i⟩)
          simp only [singleAtHomEquiv_apply] at h1 h2
          exact h2.trans (((reassoc_of% h1) (f.app ⟨i⟩)).symm.trans (by rfl)))⟩
    have : Fact (Cardinal.aleph0.{v}).IsRegular := Cardinal.fact_isRegular_aleph0
    exact isCardinalPresentable_of_iso e _
  · obtain ⟨κ, σ, f, c, hf, hc, ha⟩ := exists_singleAt_cofan k F
    exact ⟨κ, fun x ↦ singleAt (σ x) (f x), c, fun x ↦
      have := hf x
      simple_singleAt _ _, hc, ha⟩

end IsIndFiniteSemisimple

namespace IsSplitSimpleFamily

variable {k : Type w} [Field k] {M : Type u} [Category.{v} M] [Abelian M] [Linear k M]
  [IsIndFiniteSemisimple k M] [HasCoproducts.{0} M] {κ : Type} {r : κ → M}

/-- The objects concentrated at one index with values in a split family form a split family of
the power. -/
theorem singleAt (hr : IsSplitSimpleFamily k r) :
    IsSplitSimpleFamily k fun x : ι × κ ↦ Canon.singleAt x.1 (r x.2) where
  simple x :=
    have := hr.simple x.2
    simple_singleAt _ _
  hasScalarEnd := fun ⟨i, j⟩ ↦ ⟨by
    have := hr.hasScalarEnd j
    refine ⟨fun a b h ↦ (HasScalarEnd_o.bijective_smul_id (k := k) (X := r j)).1 ?_, fun f ↦ ?_⟩
    · have h' := congrArg (fun t ↦ singleAtHomEquiv i (r j) _ t ≫ inv (singleAtInc i (r j))) h
      simpa using h'
    · refine ⟨endScalar k (singleAtInc i (r j) ≫ f.app ⟨i⟩ ≫ inv (singleAtInc i (r j))),
        singleAt_hom_ext ?_⟩
      rw [← cancel_mono (inv (singleAtInc i (r j)))]
      simp⟩
  hom_eq_zero := fun ⟨i, j⟩ ⟨i', j'⟩ h f ↦ singleAt_hom_ext (by
    rw [NatTrans.app_zero, comp_zero]
    by_cases hi : i = i'
    · subst hi
      rw [← cancel_mono (inv (singleAtInc i (r j'))), zero_comp]
      exact hr.hom_eq_zero j j' (fun e ↦ h (by rw [e])) _
    · exact (isZero_singleAt_obj hi (r j')).eq_of_tgt _ _)
  exists_iso F hF := by
    obtain ⟨i, S, hS, ⟨e⟩⟩ := IsIndFiniteSemisimple.exists_iso_singleAt k F
    obtain ⟨j, ⟨a⟩⟩ := hr.exists_iso S hS
    have := hr.simple j
    have := simple_singleAt i (r j)
    have := simple_singleAt i S
    let f : Canon.singleAt i (r j) ⟶ Canon.singleAt i S :=
      (singleAtHomEquiv i _ _).symm (a.hom ≫ singleAtInc i S)
    have hf : f ≠ 0 := fun h0 ↦ id_nonzero S (by
      have h' : a.hom ≫ singleAtInc i S = 0 :=
        ((singleAtHomEquiv i _ _).apply_symm_apply _).symm.trans (by simp [f, h0])
      simpa [← cancel_mono (singleAtInc i S)] using a.inv ≫= h')
    have := isIso_of_hom_simple hf
    exact ⟨(i, j), ⟨asIso f ≪≫ e⟩⟩

end IsSplitSimpleFamily

end Canon
