import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.KernelSheaf
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Quotients of sheaves that vanish on an open part of a site

A property of the objects of a site that passes along every morphism to its source belongs to an
open part of the site. A sheaf has a quotient whose kernel consists of the sections that vanish off
the open part.

## Main definitions

* `WebsterWilliamson.supportSieve`: where a section vanishes or the object is in the open part.
* `WebsterWilliamson.IsOpenQuotient`: the quotient by the sections that vanish off the open part.

## Main results

* `WebsterWilliamson.exists_isOpenQuotient`: it exists.
* `WebsterWilliamson.IsOpenQuotient.comp`: the quotients for two open parts and their union.
-/

universe w v u

open CategoryTheory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [Ring R]

section Subsheaf

variable (P : Sheaf J (ModuleCat.{w} R)) {N : ∀ q : Cᵒᵖ, Submodule R (P.obj.obj q)}
  (hN : ∀ {q q' : Cᵒᵖ} (f : q ⟶ q'), N q ≤ (N q').comap (P.obj.map f).hom)

/-- The presheaf of the sections in a family of submodules. -/
def subPresheaf : Cᵒᵖ ⥤ ModuleCat.{w} R where
  obj q := .of R (N q)
  map f := ModuleCat.ofHom ((P.obj.map f).hom.restrict (hN f))
  map_id q := ModuleCat.hom_ext <| LinearMap.ext fun (x : N q) ↦
    Subtype.ext (ConcreteCategory.congr_hom (P.obj.map_id q) x.1)
  map_comp {q _ _} f g := ModuleCat.hom_ext <| LinearMap.ext fun (x : N q) ↦
    Subtype.ext (ConcreteCategory.congr_hom (P.obj.map_comp f g) x.1)

/-- The inclusion of the sections in a family of submodules. -/
def subPresheafι : subPresheaf P hN ⟶ P.obj where
  app q := ModuleCat.ofHom (N q).subtype

/-- The sections in a family of submodules form a sheaf, if sections that are locally in the
submodules are in the submodules. -/
theorem isSheaf_subPresheaf (h : ∀ (q : C) (x : P.obj.obj (op q)), ∀ T ∈ J q,
    (∀ ⦃q' : C⦄ (f : q' ⟶ q), T f → P.obj.map f.op x ∈ N (op q')) → x ∈ N (op q)) :
    Presheaf.IsSheaf J (subPresheaf P hN) := by
  intro E X T hT x hx
  let ι := subPresheafι P hN
  have hι (Y : Cᵒᵖ) : Mono (ι.app Y) := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  let x' {Y : C} (f : Y ⟶ X) (hf : T f) : E ⟶ (subPresheaf P hN).obj (.op Y) := x f hf
  obtain ⟨t, ht, htu⟩ : ∃ t : E ⟶ P.obj.obj (.op X),
      (∀ ⦃Y : C⦄ (f : Y ⟶ X) (hf : T f), t ≫ P.obj.map f.op = x' f hf ≫ ι.app _) ∧
        ∀ t' : E ⟶ P.obj.obj (.op X), (∀ ⦃Y : C⦄ (f : Y ⟶ X) (hf : T f),
          t' ≫ P.obj.map f.op = x' f hf ≫ ι.app _) → t' = t :=
    P.property E T hT (fun Y f hf ↦ x' f hf ≫ ι.app _) fun Y Y' Z g g' f f' hf hf' w ↦ by
      have h : x' f hf ≫ (subPresheaf P hN).map g.op = x' f' hf' ≫ (subPresheaf P hN).map g'.op :=
        hx g g' hf hf' w
      change (x' f hf ≫ ι.app _) ≫ P.obj.map g.op = (x' f' hf' ≫ ι.app _) ≫ P.obj.map g'.op
      rw [Category.assoc, Category.assoc, ← ι.naturality, ← ι.naturality, reassoc_of% h]
  let s : E ⟶ (subPresheaf P hN).obj (.op X) := ModuleCat.ofHom (t.hom.codRestrict _ fun e ↦
    h X _ T hT fun Y f hf ↦ by
      have := ConcreteCategory.congr_hom (ht f hf) e
      exact this ▸ (x' f hf e).2)
  have hs : s ≫ ι.app _ = t := rfl
  refine ⟨s, fun Y f hf ↦ (cancel_mono (ι.app _)).1 ?_, fun s' hs' ↦ (cancel_mono (ι.app _)).1 ?_⟩
  · change (s ≫ (subPresheaf P hN).map f.op) ≫ ι.app _ = x' f hf ≫ ι.app _
    rw [Category.assoc, ι.naturality, ← Category.assoc, hs, ht f hf]
  · refine (htu _ fun Y f hf ↦ ?_).trans hs.symm
    rw [Category.assoc, ← ι.naturality, ← Category.assoc]
    exact congrArg (· ≫ ι.app _) (hs' f hf)

end Subsheaf

variable {P Q : ObjectProperty C} (hP : ∀ ⦃X Y : C⦄, (X ⟶ Y) → P Y → P X)
  {X Y Z : Sheaf J (ModuleCat.{w} R)}

/-- The sieve where a section vanishes or the object has a property that passes to the sources of
morphisms. -/
def supportSieve {q : C} (x : X.obj.obj (op q)) : Sieve q where
  arrows q' f := P q' ∨ X.obj.map f.op x = 0
  downward_closed {q' q''} f h g := h.imp (hP g) fun h ↦ by
    rw [op_comp, Functor.map_comp]
    exact (congrArg (X.obj.map g.op) h).trans (map_zero (X.obj.map g.op).hom)

/-- The sections that vanish off the open part of a site. -/
def supportedSections (X : Sheaf J (ModuleCat.{w} R)) (q : Cᵒᵖ) : Submodule R (X.obj.obj q) where
  carrier := {x | supportSieve hP (q := q.unop) x ∈ J q.unop}
  zero_mem' := by
    refine J.superset_covering ?_ (J.top_mem q.unop)
    exact fun q' f _ ↦ .inr (map_zero (X.obj.map f.op).hom)
  add_mem' {x y} hx hy := by
    refine J.superset_covering ?_ (J.intersection_covering hx hy)
    exact fun q' f h ↦ h.1.elim .inl fun h₁ ↦ h.2.imp_right fun h₂ ↦
      (map_add (X.obj.map f.op).hom x y).trans ((congrArg₂ (· + ·) h₁ h₂).trans (add_zero _))
  smul_mem' c x hx := by
    refine J.superset_covering ?_ hx
    exact fun q' f h ↦ h.imp_right fun h ↦
      (map_smul (X.obj.map f.op).hom c x).trans ((congrArg (c • ·) h).trans (smul_zero c))

theorem supportedSections_le {q q' : Cᵒᵖ} (f : q ⟶ q') :
    supportedSections hP X q ≤ (supportedSections hP X q').comap (X.obj.map f).hom := fun x hx ↦ by
  refine J.superset_covering ?_ (J.pullback_stable f.unop hx)
  exact fun r g h ↦ h.imp_right fun h ↦
    (ConcreteCategory.congr_hom (X.obj.map_comp f g.op) x).symm.trans h

/-- A morphism of sheaves is the quotient by the sections that vanish off an open part. -/
structure IsOpenQuotient (s : X ⟶ Y) : Prop where
  epi : Epi s
  app_eq_zero_iff {q : C} (x : X.obj.obj (op q)) :
    s.hom.app (op q) x = 0 ↔ supportSieve hP x ∈ J q

namespace IsOpenQuotient

variable {hP}

/-- The quotient vanishes on the open part. -/
theorem app_eq_zero {s : X ⟶ Y} (hs : IsOpenQuotient hP s) {q : C} (hq : P q)
    (x : X.obj.obj (op q)) : s.hom.app (op q) x = 0 := by
  refine (hs.app_eq_zero_iff x).2 (J.superset_covering ?_ (J.top_mem q))
  exact fun _ f _ ↦ .inl (hP f hq)

/-- An isomorphism is the quotient for the empty open part. -/
theorem of_isIso (h : ∀ q, P q → ⊥ ∈ J q) (s : X ⟶ Y) [IsIso s] : IsOpenQuotient hP s where
  epi := inferInstance
  app_eq_zero_iff {q} x := by
    have : IsIso s.hom := inferInstanceAs (IsIso ((sheafToPresheaf J (ModuleCat.{w} R)).map s))
    refine (map_eq_zero_iff (s.hom.app (op q)).hom
      ((ConcreteCategory.isIso_iff_bijective (s.hom.app (op q))).1 inferInstance).1).trans
        ⟨?_, fun hx ↦ section_ext X hx fun q' f hf ↦ hf.elim (fun hq ↦ ?_) fun hf ↦
          hf.trans (map_zero (X.obj.map f.op).hom).symm⟩
    · rintro rfl
      exact J.superset_covering (fun _ f _ ↦ .inr (map_zero (X.obj.map f.op).hom)) (J.top_mem q)
    · exact section_ext X (h q' hq) fun _ _ h ↦ h.elim

/-- The quotients for two open parts and for their union. -/
theorem comp {Q P' : ObjectProperty C} {hQ : ∀ ⦃X Y : C⦄, (X ⟶ Y) → Q Y → Q X}
    {hP' : ∀ ⦃X Y : C⦄, (X ⟶ Y) → P' Y → P' X} {s : X ⟶ Y} {t : Y ⟶ Z} (hs : IsOpenQuotient hP s)
    (ht : IsOpenQuotient hQ t) (h₁ : P ≤ P') (h₂ : Q ≤ P')
    (h : ∀ q, P' q → ∃ T ∈ J q, ∀ ⦃q' : C⦄ (f : q' ⟶ q), T f → P q' ∨ Q q') :
    IsOpenQuotient hP' (s ≫ t) where
  epi := have := hs.epi; have := ht.epi; epi_comp s t
  app_eq_zero_iff {q} x := by
    have key {r : C} (f : r ⟶ q) : Y.obj.map f.op (s.hom.app (op q) x) = 0 ↔
        s.hom.app (op r) (X.obj.map f.op x) = 0 :=
      (Eq.congr_left (ConcreteCategory.congr_hom (s.hom.naturality f.op) x)).symm
    refine (ht.app_eq_zero_iff (s.hom.app (op q) x)).trans ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · refine J.transitive hx _ fun q' f hf ↦ hf.elim (fun hf ↦ ?_) fun hf ↦ ?_
      · exact J.superset_covering (fun r g _ ↦ .inl (h₂ _ (hQ g hf))) (J.top_mem q')
      · refine J.superset_covering ?_ ((hs.app_eq_zero_iff _).1 ((key f).1 hf))
        exact fun r g hg ↦ hg.imp (h₁ _) fun hg ↦
          (ConcreteCategory.congr_hom (X.obj.map_comp f.op g.op) x).trans hg
    · refine J.transitive hx _ fun q' f hf ↦ hf.elim (fun hf ↦ ?_) fun hf ↦ ?_
      · obtain ⟨T, hT, hT'⟩ := h q' hf
        exact J.superset_covering (fun r g hg ↦ (hT' g hg).symm.imp_right fun hr ↦
          (key (g ≫ f)).2 (hs.app_eq_zero hr _)) hT
      · refine J.superset_covering (fun r g _ ↦ .inr ((key (g ≫ f)).2 ?_)) (J.top_mem q')
        have h : X.obj.map (g ≫ f).op x = 0 :=
          (ConcreteCategory.congr_hom (X.obj.map_comp f.op g.op) x).trans
            ((congrArg _ hf).trans (map_zero (X.obj.map g.op).hom))
        exact (congrArg (s.hom.app (op r)) h).trans (map_zero (s.hom.app (op r)).hom)

/-- The quotient does not change under isomorphisms of the sheaf. -/
theorem iso_comp (s : X ⟶ Y) [IsIso s] {t : Y ⟶ Z} (ht : IsOpenQuotient hP t) :
    IsOpenQuotient hP (s ≫ t) :=
  (of_isIso (P := fun _ ↦ False) (hP := fun _ _ _ ↦ id) (fun _ h ↦ h.elim) s).comp ht
    (fun _ h ↦ h.elim) le_rfl fun q hq ↦ ⟨⊤, J.top_mem q, fun _ f _ ↦ .inr (hP f hq)⟩

end IsOpenQuotient

variable [HasSheafify J (ModuleCat.{w} R)]

/-- Every sheaf has a quotient by the sections that vanish off an open part. -/
theorem exists_isOpenQuotient (X : Sheaf J (ModuleCat.{w} R)) :
    ∃ (Y : Sheaf J (ModuleCat.{w} R)) (s : X ⟶ Y), IsOpenQuotient hP s := by
  let K : Sheaf J (ModuleCat.{w} R) := ⟨_, isSheaf_subPresheaf X (supportedSections_le hP)
    fun q x A hA h ↦ by
      refine J.transitive hA _ fun q' f hf ↦ ?_
      refine J.superset_covering ?_ (h f hf)
      exact fun r g h ↦ h.imp_right fun h ↦
        (ConcreteCategory.congr_hom (X.obj.map_comp f.op g.op) x).trans h⟩
  let i : K ⟶ X := ⟨subPresheafι X (supportedSections_le hP)⟩
  have : Mono i := mono_of_injective fun _ ↦ Subtype.val_injective
  refine ⟨cokernel i, cokernel.π i, coequalizer.π_epi, fun {q} x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · let Γ := sheafToPresheaf J (ModuleCat.{w} R) ⋙ (evaluation _ _).obj (op q)
    have h := (ShortComplex.exact_cokernel i).map_of_mono_of_preservesKernel Γ this inferInstance
    obtain ⟨y, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1 h x hx
    exact y.2
  · exact ConcreteCategory.congr_hom (congr(($(cokernel.condition i)).hom.app (op q))) ⟨x, hx⟩

end WebsterWilliamson
