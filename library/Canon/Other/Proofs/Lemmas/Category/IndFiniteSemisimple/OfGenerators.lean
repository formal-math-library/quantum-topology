import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Basic
import Canon.Other.Proofs.Lemmas.Category.RegularSemisimple
import Canon.Other.Proofs.Lemmas.Category.Semisimple
import Mathlib.CategoryTheory.Presentable.Retracts
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Recognising ind-completions of finite semisimple categories

An abelian linear category with small coproducts in which every morphism has a generalised inverse
is the ind-completion of a finite semisimple category as soon as it has finitely many compact
objects with finite-dimensional spaces of morphisms between them that detect nonzero morphisms.
-/

universe w v u

namespace Canon

open CategoryTheory Limits MulOpposite

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

omit [Linear k C] in
/-- An object is a coproduct of copies of finitely many non-isomorphic compact simple objects if
these detect nonzero morphisms. -/
theorem exists_cofan_of_simples [HasCoproducts.{v} C] {m : ℕ} (r : Fin m → C)
    (hr : ∀ s, Simple (r s)) (hrc : ∀ s, IsFinitelyPresentable.{v} (r s))
    (hne : ∀ s t, Nonempty (r s ≅ r t) → s = t)
    (hdet : ∀ {X Y : C} (f : X ⟶ Y), f ≠ 0 → ∃ s, ∃ h : r s ⟶ X, h ≫ f ≠ 0) (X : C) :
    ∃ (ι : Type v) (f : ι → C) (c : Cofan f),
      (∀ i, Simple (f i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ X) := by
  classical
  have : HasColimitsOfSize.{v, v} C := has_colimits_of_hasCoequalizers_and_coproducts
  let _ : ∀ s, Module (End (r s))ᵐᵒᵖ (r s ⟶ X) := fun s ↦
    { smul := fun d h ↦ (d.unop : r s ⟶ r s) ≫ h
      one_smul := fun h ↦ Category.id_comp h
      mul_smul := fun d d' h ↦ Category.assoc (d.unop : r s ⟶ r s) (d'.unop : r s ⟶ r s) h
      smul_zero := fun _ ↦ comp_zero
      smul_add := fun _ _ _ ↦ Preadditive.comp_add _ _ _ _ _ _
      add_smul := fun _ _ _ ↦ Preadditive.add_comp _ _ _ _ _ _
      zero_smul := fun _ ↦ zero_comp }
  let b := fun s ↦
    have := hr s
    Module.Basis.ofVectorSpace (End (r s))ᵐᵒᵖ (r s ⟶ X)
  let I := Σ s : Fin m, ↥(Module.Basis.ofVectorSpaceIndex (End (r s))ᵐᵒᵖ (r s ⟶ X))
  let f : I → C := fun i ↦ r i.1
  let hc : IsColimit (Cofan.mk (∐ f) (Sigma.ι f)) := coproductIsCoproduct f
  let Φ : ∐ f ⟶ X := Sigma.desc fun i ↦ b i.1 i.2
  have hsurj : ∀ s (h : r s ⟶ X), ∃ g, g ≫ Φ = h := fun s h ↦ by
    refine ⟨((b s).repr h).sum fun i d ↦ (d.unop : r s ⟶ r s) ≫ Sigma.ι f ⟨s, i⟩, ?_⟩
    conv_rhs => rw [← (b s).linearCombination_repr h, Finsupp.linearCombination_apply]
    simp only [Finsupp.sum, Preadditive.sum_comp, Category.assoc, Φ, Sigma.ι_desc]
    rfl
  have hinj : ∀ s (g : r s ⟶ ∐ f), g ≫ Φ = 0 → g = 0 := fun s g hg ↦ by
    have := hrc s
    obtain ⟨t, ht⟩ := exists_finset_eq_sum_cofanProj hc g
    have hzero : ∀ i : I, i.1 ≠ s → g ≫ cofanProj hc i = 0 := fun i hi ↦ by
      by_contra h
      have := hr s
      have := hr i.1
      let e : r s ⟶ r i.1 := g ≫ cofanProj hc i
      have := isIso_of_hom_simple (f := e) h
      exact hi (hne _ _ ⟨(asIso e).symm⟩)
    refine eq_zero_of_comp_cofanProj hc g fun i ↦ ?_
    by_cases hi : i ∈ t; swap
    · rw [ht, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Category.assoc, Category.assoc,
        inj_cofanProj_ne hc (show j ≠ i from fun e ↦ hi (e ▸ hj)), comp_zero, comp_zero]
    obtain ⟨s', i⟩ := i
    by_cases hs : s' = s; swap
    · exact hzero ⟨s', i⟩ hs
    subst hs
    let p := t.preimage (Sigma.mk s') sigma_mk_injective.injOn
    have hsum : ∑ j ∈ p, (op (g ≫ cofanProj hc ⟨s', j⟩) : (End (r s'))ᵐᵒᵖ) • b s' j = 0 := by
      have hp := Finset.sum_preimage (Sigma.mk s') t sigma_mk_injective.injOn
        (fun i : I ↦ (g ≫ cofanProj hc i) ≫ b i.1 i.2) (fun x _ hx ↦ by
          rw [hzero x fun e ↦ hx (by obtain ⟨a, x⟩ := x; subst e; exact ⟨x, rfl⟩), zero_comp])
      refine hp.trans ?_
      conv_rhs => rw [← hg, ht]
      rw [Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [Φ, f]
    exact congrArg unop (linearIndependent_iff'.1 (b s').linearIndependent p _ hsum i
      (Finset.mem_preimage.2 hi))
  have : Mono Φ := Preadditive.mono_of_cancel_zero _ fun {P} x hx ↦ by
    by_contra h
    obtain ⟨s, g, hg⟩ := hdet x h
    exact hg (hinj s _ (by rw [Category.assoc, hx, comp_zero]))
  have : Epi Φ := Preadditive.epi_of_cancel_zero _ fun {P} y hy ↦ by
    by_contra h
    obtain ⟨s, l, hl⟩ := hdet y h
    obtain ⟨g, rfl⟩ := hsurj s l
    exact hl (by rw [Category.assoc, hy, comp_zero])
  have := isIso_of_mono_of_epi Φ
  exact ⟨I, f, _, fun i ↦ hr i.1, ⟨hc⟩, ⟨asIso Φ⟩⟩

/-- An abelian linear category with small coproducts and generalised inverses is the ind-completion
of a finite semisimple category if finitely many compact objects with finite-dimensional spaces
of morphisms between them detect its nonzero morphisms. -/
theorem isIndFiniteSemisimple_of_generators [HasCoproducts.{v} C] {J : Type*} [Finite J] (G : J → C)
    (hGc : ∀ j, IsFinitelyPresentable.{v} (G j))
    (hGfin : ∀ i j, Module.Finite k (G i ⟶ G j))
    (hdet : ∀ {X Y : C} (f : X ⟶ Y), f ≠ 0 → ∃ j, ∃ h : G j ⟶ X, h ≫ f ≠ 0)
    (hinv : ∀ {X Y : C} (f : X ⟶ Y), ∃ g, f ≫ g ≫ f = f) : IsIndFiniteSemisimple k C := by
  classical
  choose n T p i hT hip htot using fun j ↦
    have := hGfin j j
    (isSemisimpleObject_of_generalisedInverse k hinv (G j)).exists_total
  have hret : ∀ j a, i j a ≫ p j a = 𝟙 (T j a) := hip
  have hdetT : ∀ {X Y : C} (f : X ⟶ Y), f ≠ 0 → ∃ j a, ∃ h : T j a ⟶ X, h ≫ f ≠ 0 :=
    fun {X Y} f hf ↦ by
      obtain ⟨j, h, hh⟩ := hdet f hf
      by_contra hall
      push Not at hall
      refine hh ?_
      rw [← Category.id_comp h, ← htot j, Preadditive.sum_comp, Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun a _ ↦ by
        rw [Category.assoc, Category.assoc, ← Category.assoc (i j a), hall, comp_zero]
  have hclass : ∀ S : C, Simple S → ∃ j a, Nonempty (T j a ≅ S) := fun S hS ↦ by
    obtain ⟨j, a, h, hh⟩ := hdetT (𝟙 S) (id_nonzero S)
    have := hT j a
    have := isIso_of_hom_simple (f := h) (by simpa using hh)
    exact ⟨j, a, ⟨asIso h⟩⟩
  have hfin : Finite (SimpleClass C) := by
    refine Finite.of_surjective
      (fun q : Σ j, Fin (n j) ↦ have := hT q.1 q.2; SimpleClass.mk (T q.1 q.2)) fun c ↦ ?_
    obtain ⟨S, hS, rfl⟩ := c.mk_surjective
    obtain ⟨j, a, he⟩ := hclass S hS
    have := hT j a
    exact ⟨⟨j, a⟩, SimpleClass.mk_eq_mk_iff.2 he⟩
  have hcpt : ∀ S : C, Simple S → IsFinitelyPresentable.{v} S := fun S hS ↦ by
    have : Fact (Cardinal.aleph0.{v}).IsRegular := Cardinal.fact_isRegular_aleph0
    obtain ⟨j, a, ⟨e⟩⟩ := hclass S hS
    have := hGc j
    have := (Retract.mk (i j a) (p j a) (hret j a)).isCardinalPresentable Cardinal.aleph0.{v}
    exact isCardinalPresentable_of_iso e _
  refine ⟨‹_›, hfin, fun S S' hS hS' ↦ ?_, hcpt, fun X ↦ ?_⟩
  · obtain ⟨j, a, ⟨e⟩⟩ := hclass S hS
    obtain ⟨j', a', ⟨e'⟩⟩ := hclass S' hS'
    have := hGfin j j'
    have : Module.Finite k (T j a ⟶ T j' a') := Module.Finite.of_injective
      ((Linear.leftComp k _ (p j a)) ∘ₗ (Linear.rightComp k _ (i j' a'))) fun x y h ↦ by
        simpa [reassoc_of% (hret j a), hret j' a'] using
          congrArg (fun l ↦ i j a ≫ l ≫ p j' a') h
    exact Module.Finite.equiv (Linear.homCongr k e e')
  · obtain ⟨m, ⟨E⟩⟩ := Finite.exists_equiv_fin (SimpleClass C)
    refine exists_cofan_of_simples (fun s ↦ (E.symm s).rep) (fun s ↦ inferInstance)
      (fun s ↦ hcpt _ inferInstance) (fun s t he ↦ E.symm.injective ?_) (fun {X Y} f hf ↦ ?_) X
    · rw [← SimpleClass.mk_rep (E.symm s), ← SimpleClass.mk_rep (E.symm t)]
      exact SimpleClass.mk_eq_mk_iff.2 he
    · obtain ⟨j, a, h, hh⟩ := hdetT f hf
      have := hT j a
      obtain ⟨e⟩ := SimpleClass.rep_mk (T j a)
      refine ⟨E (SimpleClass.mk (T j a)), ?_⟩
      rw [E.symm_apply_apply]
      exact ⟨e.hom ≫ h, fun h0 ↦ hh (by simpa using e.inv ≫= h0)⟩

end Canon
