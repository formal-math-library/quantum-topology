import Canon.Other.Proofs.Category.IndFiniteSemisimple
import Canon.Other.Proofs.Lemmas.Category.Semisimple.Adjoint
import Mathlib.CategoryTheory.Limits.Constructions.Filtered
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Basic properties of ind-completions of finite semisimple categories

In the ind-completion of a finite semisimple category all objects are projective, additive
functors that preserve coproducts preserve all colimits, and the compact objects are exactly the
finite coproducts of simple objects.
-/

universe w v v' u u'

namespace Canon

open CategoryTheory Limits

section Proj

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {ι : Type u'} {f : ι → C}
  {c : Cofan f}

open scoped Classical in
/-- The projection of a coproduct onto one of its summands, zero on the other summands. -/
noncomputable def cofanProj (hc : IsColimit c) (i : ι) : c.pt ⟶ f i :=
  Cofan.IsColimit.desc hc fun j ↦ if h : j = i then eqToHom (congrArg f h) else 0

/-- The projection onto a summand splits its inclusion. -/
@[reassoc (attr := simp)]
lemma inj_cofanProj_self (hc : IsColimit c) (i : ι) : c.inj i ≫ cofanProj hc i = 𝟙 (f i) := by
  simp [cofanProj]

/-- The projection onto a summand vanishes on the other summands. -/
@[reassoc]
lemma inj_cofanProj_ne (hc : IsColimit c) {i j : ι} (h : j ≠ i) :
    c.inj j ≫ cofanProj hc i = 0 := by
  simp [cofanProj, h]

end Proj

section Compact

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{v} C]
  [HasFiniteCoproducts C] [HasFilteredColimitsOfSize.{v, v} C]
  {ι : Type v} {f : ι → C} {c : Cofan f}

/-- A morphism from a compact object to a coproduct is the sum of finitely many of its
components. -/
theorem exists_finset_eq_sum_cofanProj (hc : IsColimit c) {X : C} [IsFinitelyPresentable.{v} X]
    (g : X ⟶ c.pt) : ∃ s : Finset ι, g = ∑ i ∈ s, g ≫ cofanProj hc i ≫ c.inj i := by
  classical
  obtain ⟨s, q, hq⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone f)
    (g ≫ Cofan.IsColimit.desc hc (Sigma.ι f) : X ⟶ ∐ f)
  refine ⟨s.image Discrete.as, ?_⟩
  let q' : X ⟶ ∐ fun x : s ↦ f x.1.as := q
  have hq' : q' ≫ Sigma.desc (fun x : s ↦ Sigma.ι f x.1.as) =
      g ≫ Cofan.IsColimit.desc hc (Sigma.ι f) := hq
  let d : (∐ fun x : s ↦ f x.1.as) ⟶ c.pt := Sigma.desc fun x ↦ c.inj x.1.as
  have hg : q' ≫ d = g := by
    have h := hq' =≫ Sigma.desc c.inj
    have he : Cofan.IsColimit.desc hc (Sigma.ι f) ≫ Sigma.desc c.inj = 𝟙 c.pt :=
      Cofan.IsColimit.hom_ext hc _ _ fun i ↦ by simp
    rw [Category.assoc, Category.assoc, he, Category.comp_id] at h
    rw [← h]
    congr 1
    exact Sigma.hom_ext _ _ fun x ↦ by simp [d]
  have hd : d = ∑ i ∈ s.image Discrete.as, d ≫ cofanProj hc i ≫ c.inj i :=
    Sigma.hom_ext _ _ fun x ↦ by
      rw [Preadditive.comp_sum, Finset.sum_eq_single x.1.as]
      · simp [d]
      · intro i _ hi
        simp [d, inj_cofanProj_ne_assoc hc (Ne.symm hi)]
      · exact fun hx ↦ absurd (Finset.mem_image_of_mem _ x.2) hx
  conv_lhs => rw [← hg, hd, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← hg, Category.assoc]

/-- A morphism from a compact object to a coproduct is zero if all its components are. -/
theorem eq_zero_of_comp_cofanProj (hc : IsColimit c) {X : C} [IsFinitelyPresentable.{v} X]
    (g : X ⟶ c.pt) (h : ∀ i, g ≫ cofanProj hc i = 0) : g = 0 := by
  obtain ⟨s, hs⟩ := exists_finset_eq_sum_cofanProj hc g
  rw [hs]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [reassoc_of% (h i), zero_comp]

/-- A finite coproduct of compact objects is compact. -/
theorem isFinitelyPresentable_of_cofan {C : Type u} [Category.{v} C] {ι : Type v} [Finite ι]
    {f : ι → C} {c : Cofan f} (hc : IsColimit c) (h : ∀ i, IsFinitelyPresentable.{v} (f i)) :
    IsFinitelyPresentable.{v} c.pt := by
  have : Fact (Cardinal.aleph0.{v}).IsRegular := Cardinal.fact_isRegular_aleph0
  have : ∀ i, IsCardinalPresentable ((Discrete.functor f).obj i) Cardinal.aleph0.{v} :=
    fun i ↦ h i.as
  exact isCardinalPresentable_of_isColimit.{v} c hc Cardinal.aleph0.{v}
    ((hasCardinalLT_aleph0_iff _).2 inferInstance)

/-- If a coproduct of nonzero objects is compact, it has finitely many summands. -/
theorem finite_of_isFinitelyPresentable_cofan (hc : IsColimit c)
    [IsFinitelyPresentable.{v} c.pt] (h : ∀ i, 𝟙 (f i) ≠ 0) : Finite ι := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_eq_sum_cofanProj hc (𝟙 c.pt)
  have hmem : ∀ i, i ∈ s := fun i ↦ by
    by_contra hi
    refine h i ?_
    have := congrArg (fun φ : c.pt ⟶ c.pt ↦ c.inj i ≫ φ ≫ cofanProj hc i) hs
    simp only [Category.id_comp, inj_cofanProj_self, Preadditive.sum_comp,
      Preadditive.comp_sum, Category.assoc] at this
    rw [this]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [inj_cofanProj_ne_assoc hc (show i ≠ j from fun e ↦ hi (e ▸ hj)), zero_comp]
  exact Finite.of_injective (fun i ↦ (⟨i, hmem i⟩ : s)) fun i j e ↦ congrArg Subtype.val e

end Compact

namespace IsIndFiniteSemisimple

variable (k : Type w) [Field k] {M : Type u} [Category.{v} M] [Abelian M] [Linear k M]
  [IsIndFiniteSemisimple k M]

omit [Linear k M] [IsIndFiniteSemisimple k M] in
/-- A simple object is isomorphic to the chosen representative of its class. -/
theorem nonempty_iso_rep (S : M) [Simple S] : Nonempty ((SimpleClass.mk S).rep ≅ S) :=
  Quotient.mk_out (s := simpleObjectSetoid M) ⟨S, ‹_›⟩

include k

/-- The ind-completion of a finite semisimple category has all small colimits. -/
theorem hasColimits : HasColimitsOfSize.{v, v} M :=
  have := hasCoproducts (k := k) (M := M)
  has_colimits_of_hasCoequalizers_and_coproducts

/-- Simple objects are projective. -/
theorem projective_simple (S : M) [Simple S] : Projective S where
  factors {E X} g e _ := by
    obtain ⟨ι, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := exists_simple_cofan (k := k) (pullback e g)
    obtain ⟨i, hi⟩ : ∃ i, c.inj i ≫ a.hom ≫ pullback.snd e g ≠ 0 := by
      by_contra! h
      have h0 : a.hom ≫ pullback.snd e g = 0 :=
        Cofan.IsColimit.hom_ext hc _ _ fun i ↦ by rw [h i, comp_zero]
      have : Epi (0 : c.pt ⟶ S) := h0 ▸ (inferInstance : Epi (a.hom ≫ pullback.snd e g))
      exact id_nonzero S ((cancel_epi (0 : c.pt ⟶ S)).1 (by simp))
    have := hf i
    have := isIso_of_hom_simple hi
    refine ⟨inv (c.inj i ≫ a.hom ≫ pullback.snd e g) ≫ c.inj i ≫ a.hom ≫ pullback.fst e g, ?_⟩
    simp only [Category.assoc, pullback.condition]
    rw [IsIso.inv_comp_eq]
    simp [Category.assoc]

/-- All objects are projective. -/
theorem projective (X : M) : Projective X where
  factors {E Y} g e _ := by
    obtain ⟨ι, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := exists_simple_cofan (k := k) X
    choose h hh using fun i ↦
      have := hf i
      (projective_simple k (f i)).factors (c.inj i ≫ a.hom ≫ g) e
    refine ⟨a.inv ≫ Cofan.IsColimit.desc hc h, ?_⟩
    rw [Category.assoc, Iso.inv_comp_eq]
    exact Cofan.IsColimit.hom_ext hc _ _ fun i ↦ by simp [hh]

/-- An additive functor that preserves small coproducts preserves all small colimits. -/
theorem preservesColimits_of_additive {E : Type u'} [Category.{v'} E] [Abelian E] (F : M ⥤ E)
    [F.Additive] (hF : ∀ J : Type v, PreservesColimitsOfShape (Discrete J) F) :
    PreservesColimitsOfSize.{v, v} F :=
  have := hasCoproducts (k := k) (M := M)
  have := preservesFiniteColimits_of_forall_projective (projective k) F
  preservesColimits_of_preservesCoequalizers_and_coproducts F

/-- The compact objects are the finite coproducts of simple objects. -/
theorem isFinitelyPresentable_iff_exists_cofan (X : M) :
    IsFinitelyPresentable.{v} X ↔ ∃ (ι : Type v) (_ : Finite ι) (f : ι → M) (c : Cofan f),
      (∀ i, Simple (f i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ X) := by
  have : Fact (Cardinal.aleph0.{v}).IsRegular := Cardinal.fact_isRegular_aleph0
  refine ⟨fun hX ↦ ?_, ?_⟩
  · have := hasCoproducts (k := k) (M := M)
    have := hasColimits k (M := M)
    obtain ⟨ι, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := exists_simple_cofan (k := k) X
    have : IsFinitelyPresentable.{v} c.pt := isCardinalPresentable_of_iso a.symm _
    refine ⟨ι, finite_of_isFinitelyPresentable_cofan hc fun i ↦ ?_, f, c, hf, ⟨hc⟩, ⟨a⟩⟩
    have := hf i
    exact id_nonzero _
  · rintro ⟨ι, _, f, c, hf, ⟨hc⟩, ⟨a⟩⟩
    have := isFinitelyPresentable_of_cofan hc fun i ↦
      isFinitelyPresentable_simple (k := k) _ (hf i)
    exact isCardinalPresentable_of_iso a _

/-- A morphism is an isomorphism if composition with it is bijective on morphisms out of each
simple object. -/
theorem isIso_of_bijective_simple {X Y : M} (φ : X ⟶ Y)
    (h : ∀ S : M, Simple S → Function.Bijective fun g : S ⟶ X ↦ g ≫ φ) : IsIso φ := by
  have key : ∀ Z : M, Function.Bijective fun g : Z ⟶ X ↦ g ≫ φ := by
    intro Z
    obtain ⟨ι, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := exists_simple_cofan (k := k) Z
    refine ⟨fun g g' e ↦ ?_, fun g ↦ ?_⟩
    · rw [← cancel_epi a.hom]
      exact Cofan.IsColimit.hom_ext hc _ _ fun i ↦ (h _ (hf i)).1
        (by simpa using congrArg (fun m ↦ c.inj i ≫ a.hom ≫ m) e)
    · choose g' hg' using fun i ↦ (h _ (hf i)).2 (c.inj i ≫ a.hom ≫ g)
      refine ⟨a.inv ≫ Cofan.IsColimit.desc hc g', ?_⟩
      change (a.inv ≫ Cofan.IsColimit.desc hc g') ≫ φ = g
      rw [Category.assoc, Iso.inv_comp_eq]
      exact Cofan.IsColimit.hom_ext hc _ _ fun i ↦ by simpa using hg' i
  obtain ⟨s, hs⟩ := (key Y).2 (𝟙 Y)
  exact ⟨s, (key X).1 (by simp [show s ≫ φ = 𝟙 Y from hs]), hs⟩

omit [IsIndFiniteSemisimple k M] in
/-- Morphisms out of a finite coproduct form a finite-dimensional space if those out of each
summand do. -/
theorem finite_hom_of_cofan {ι : Type v} [Finite ι] {f : ι → M} {c : Cofan f} (hc : IsColimit c)
    (Y : M) (h : ∀ i, Module.Finite k (f i ⟶ Y)) : Module.Finite k (c.pt ⟶ Y) :=
  Module.Finite.of_injective (LinearMap.pi fun i ↦ Linear.leftComp k Y (c.inj i))
    fun _ _ e ↦ Cofan.IsColimit.hom_ext hc _ _ fun i ↦ congrFun e i

/-- Between compact objects there are finite-dimensional spaces of morphisms. -/
theorem finite_hom (X Y : M) [hX : IsFinitelyPresentable.{v} X]
    [hY : IsFinitelyPresentable.{v} Y] : Module.Finite k (X ⟶ Y) := by
  obtain ⟨ι, _, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := (isFinitelyPresentable_iff_exists_cofan k X).1 hX
  obtain ⟨κ, _, g, d, hg, ⟨hd⟩, ⟨b⟩⟩ := (isFinitelyPresentable_iff_exists_cofan k Y).1 hY
  have := hasCoproducts (k := k) (M := M)
  have := hasColimits k (M := M)
  have h1 : ∀ i, Module.Finite k (f i ⟶ d.pt) := fun i ↦ by
    have := isFinitelyPresentable_simple (k := k) _ (hf i)
    have := fun j ↦ finiteDimensional_hom (k := k) _ _ (hf i) (hg j)
    refine Module.Finite.of_injective
      (LinearMap.pi fun j ↦ Linear.rightComp k (f i) (cofanProj hd j)) fun m m' e ↦ ?_
    refine sub_eq_zero.1 (eq_zero_of_comp_cofanProj hd _ fun j ↦ ?_)
    rw [Preadditive.sub_comp]
    exact sub_eq_zero.2 (congrFun e j)
  have := finite_hom_of_cofan k hc d.pt h1
  exact Module.Finite.equiv (Linear.homCongr k a b)

end IsIndFiniteSemisimple

end Canon
