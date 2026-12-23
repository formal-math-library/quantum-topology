import Canon.Lemmas.SatakeTheory.Existence.Strata.ExactFunctor
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Morphisms determined on strata

Let triangulated categories over the objects of a category have transports, exact along some of its
maps, the restrictions.  Each object has finitely many closed parts, whose restrictions have fully
faithful left adjoints, and some open ones, on which an object with zero restrictions to the closed
parts is determined.  So the restrictions to the open parts of all closed parts, the strata, are
jointly conservative.

Let `J` run through a class of objects without maps over the strata to negative shifts of the
objects `N` of another class, whose maps to `N` are determined on the open parts.  Then a map to `N`
from an object whose strata are retracts of those of one `J` is zero as soon as it is so on every
stratum.

## Main definitions and results

* `SatakeTheory.Stratification`: the setting.
* `SatakeTheory.Stratification.isZero_of_strata`: restrictions to strata are jointly conservative.
* `SatakeTheory.Stratification.IsRigid`: the hypotheses on the two classes.
* `SatakeTheory.Stratification.IsRigid.eq_zero_of_strata`: vanishing on strata.
-/

universe v v' u u'

open CategoryTheory Limits Pretriangulated

namespace SatakeTheory

variable {O : Type u} [Category.{v} O] (𝒯 : O → Type u') [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]

/-- Triangulated categories with transports, in which each object of the base has finitely many
closed parts and some open ones. -/
structure Stratification where
  /-- Transport along a map of the base. -/
  transport {X Y : O} (f : X ⟶ Y) : 𝒯 X ⥤ 𝒯 Y
  /-- Transport along a composite. -/
  nonempty_comp {X Y Z : O} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty (transport f ⋙ transport g ≅ transport (f ≫ g))
  /-- The restrictions. -/
  restriction : MorphismProperty O
  comp_mem {X Y Z : O} (f : X ⟶ Y) (g : Y ⟶ Z) (hf : restriction f) (hg : restriction g) :
    restriction (f ≫ g)
  isExact {X Y : O} (f : X ⟶ Y) (hf : restriction f) : IsExactFunctor (transport f)
  /-- The objects without closed parts. -/
  IsStratum : O → Prop
  /-- The closed parts of an object. -/
  closed (X : O) : List (Σ Y, X ⟶ Y)
  /-- A measure. -/
  size : O → ℕ
  size_lt {X : O} (e : Σ Y, X ⟶ Y) (he : e ∈ closed X) : size e.1 < size X
  restriction_closed {X : O} (e : Σ Y, X ⟶ Y) (he : e ∈ closed X) : restriction e.2
  /-- The indices of the open parts of an object. -/
  Part (X : O) : Type
  /-- The open parts. -/
  openPart {X : O} (a : Part X) : O
  /-- Restriction to an open part. -/
  toOpen {X : O} (a : Part X) : X ⟶ openPart a
  restriction_toOpen {X : O} (a : Part X) : restriction (toOpen a)
  isStratum_openPart {X : O} (a : Part X) : IsStratum (openPart a)
  /-- Objects supported on a closed part. -/
  exists_leftAdjoint {X : O} (e : Σ Y, X ⟶ Y) (he : e ∈ closed X) :
    ∃ (L : 𝒯 e.1 ⥤ 𝒯 X) (adj : L ⊣ transport e.2), IsIso adj.unit ∧
      ∀ {U : O} (r : X ⟶ U), restriction r → IsStratum U →
        (∃ r' : e.1 ⟶ U, restriction r' ∧ e.2 ≫ r' = r) ∨ ∀ B, IsZero ((transport r).obj (L.obj B))
  /-- Objects without restriction to the closed parts come from the open ones. -/
  bijective_toOpen {X : O} (G : 𝒯 X)
    (hG : ∀ e ∈ closed X, IsZero ((transport e.2).obj G)) (A : 𝒯 X) :
    Function.Bijective fun (φ : A ⟶ G) (a : Part X) => (transport (toOpen a)).map φ

namespace Stratification

variable {𝒯} (S : Stratification 𝒯)

/-- **Restrictions to strata are jointly conservative.** -/
theorem isZero_of_strata {X : O} (A : 𝒯 X)
    (hA : ∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
      IsZero ((S.transport r).obj A)) : IsZero A := by
  induction h : S.size X using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    subst h
    rw [IsZero.iff_id_eq_zero]
    refine (S.bijective_toOpen A (fun e he => ih _ (S.size_lt e he) _ (fun r hr hU => ?_) rfl) A).1
      (funext fun a => (hA _ (S.restriction_toOpen a) (S.isStratum_openPart a)).eq_of_src _ _)
    obtain ⟨i⟩ := S.nonempty_comp e.2 r
    exact (hA _ (S.comp_mem _ _ (S.restriction_closed e he) hr) hU).of_iso (i.app A)

/-- Two classes of objects are rigid when there are no maps over the strata from the first to
negative shifts of the second, and maps from the first to the second are determined on the open
parts. -/
structure IsRigid (𝒥 𝒩 : ∀ X, ObjectProperty (𝒯 X)) : Prop where
  source {X Y : O} (f : X ⟶ Y) (hf : S.restriction f) (J : 𝒯 X) (hJ : 𝒥 X J) :
    𝒥 Y ((S.transport f).obj J)
  target {X Y : O} (f : X ⟶ Y) (hf : S.restriction f) (N : 𝒯 X) (hN : 𝒩 X N) :
    𝒩 Y ((S.transport f).obj N)
  shift {X : O} (N : 𝒯 X) (hN : 𝒩 X N) : 𝒩 X (N⟦(-1 : ℤ)⟧)
  eq_zero_of_isStratum {U : O} (hU : S.IsStratum U) {J N : 𝒯 U} (hJ : 𝒥 U J) (hN : 𝒩 U N)
    (φ : J ⟶ N⟦(-1 : ℤ)⟧) : φ = 0
  eq_zero_of_toOpen {X : O} {J N : 𝒯 X} (hJ : 𝒥 X J) (hN : 𝒩 X N) (φ : J ⟶ N)
    (h : ∀ a, (S.transport (S.toOpen a)).map φ = 0) : φ = 0

/-- The restrictions of an object to the strata are retracts of those of one object of a class. -/
def IsRetractOnStrata (𝒥 : ∀ X, ObjectProperty (𝒯 X)) {X : O} (F : 𝒯 X) : Prop :=
  ∃ J, 𝒥 X J ∧ ∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
    Nonempty (Retract ((S.transport r).obj F) ((S.transport r).obj J))

/-- A morphism is zero on all strata. -/
def IsZeroOnStrata {X : O} {F N : 𝒯 X} (φ : F ⟶ N) : Prop :=
  ∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U → (S.transport r).map φ = 0

variable {S}

/-- Transport along a composite is zero on a morphism when the composite of the transports is. -/
theorem map_comp_eq_zero_iff {X Y Z : O} (f : X ⟶ Y) (g : Y ⟶ Z) {F N : 𝒯 X} (φ : F ⟶ N) :
    (S.transport (f ≫ g)).map φ = 0 ↔ (S.transport g).map ((S.transport f).map φ) = 0 := by
  obtain ⟨i⟩ := S.nonempty_comp f g
  have h := i.hom.naturality φ
  constructor <;> intro h0
  · rw [h0, comp_zero] at h
    exact (cancel_mono (i.hom.app N)).1 (h.trans zero_comp.symm)
  · rw [show (S.transport f ⋙ S.transport g).map φ = 0 from h0, zero_comp] at h
    exact (cancel_epi (i.hom.app F)).1 (h.symm.trans comp_zero.symm)

namespace IsRigid

variable {𝒥 𝒩 : ∀ X, ObjectProperty (𝒯 X)} (h : S.IsRigid 𝒥 𝒩)

include h

/-- Being a retract on strata passes to restrictions. -/
theorem isRetractOnStrata_transport {X Y : O} (f : X ⟶ Y) (hf : S.restriction f) {F : 𝒯 X}
    (hF : S.IsRetractOnStrata 𝒥 F) : S.IsRetractOnStrata 𝒥 ((S.transport f).obj F) := by
  obtain ⟨J, hJ, hρ⟩ := hF
  refine ⟨_, h.source f hf J hJ, fun r hr hU => ?_⟩
  obtain ⟨ρ⟩ := hρ (f ≫ r) (S.comp_mem f r hf hr) hU
  obtain ⟨i⟩ := S.nonempty_comp f r
  exact ⟨((Retract.ofIso (i.app F)).trans ρ).trans (Retract.ofIso (i.app J).symm)⟩

/-- There are no maps to negative shifts over the strata. -/
theorem eq_zero_of_retract {X : O} {F N : 𝒯 X} (hF : S.IsRetractOnStrata 𝒥 F) (hN : 𝒩 X N)
    (φ : F ⟶ N⟦(-1 : ℤ)⟧) : S.IsZeroOnStrata φ := by
  intro U r hr hU
  obtain ⟨J, hJ, hρ⟩ := hF
  obtain ⟨ρ⟩ := hρ r hr hU
  obtain ⟨i⟩ := (S.isExact r hr).nonempty_negShiftIso N
  have h₀ := h.eq_zero_of_isStratum hU (h.source r hr J hJ) (h.target r hr N hN)
    (ρ.r ≫ (S.transport r).map φ ≫ i.hom)
  rw [← cancel_mono i.hom, zero_comp, ← Category.id_comp ((S.transport r).map φ ≫ i.hom),
    ← ρ.retract, Category.assoc, h₀, comp_zero]

/-- **One closed part taken off.**  Let maps over it be determined on strata.  Then an object that
is a retract on strata has a morphism to one without values on the closed part, which is invertible
off it and through which the maps that are zero on strata factor uniquely. -/
theorem exists_cut {X : O} (e : Σ Y, X ⟶ Y) (he : e ∈ S.closed X)
    (ih : ∀ {F N : 𝒯 e.1}, S.IsRetractOnStrata 𝒥 F → 𝒩 e.1 N → ∀ φ : F ⟶ N,
      S.IsZeroOnStrata φ → φ = 0) (A : 𝒯 X) (hA : S.IsRetractOnStrata 𝒥 A) :
    ∃ (G : 𝒯 X) (g : A ⟶ G),
      (∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
        (∃ r' : e.1 ⟶ U, S.restriction r' ∧ e.2 ≫ r' = r) ∧ IsZero ((S.transport r).obj G) ∨
          IsIso ((S.transport r).map g)) ∧
      (∀ {U : O} (r : e.1 ⟶ U), S.restriction r → S.IsStratum U →
        IsZero ((S.transport (e.2 ≫ r)).obj G)) ∧
      ∀ {N : 𝒯 X}, 𝒩 X N →
        (∀ φ : A ⟶ N, S.IsZeroOnStrata φ → ∃ φ' : G ⟶ N, φ = g ≫ φ') ∧
          ∀ φ : G ⟶ N, g ≫ φ = 0 → φ = 0 := by
  obtain ⟨L, adj, hu, hL⟩ := S.exists_leftAdjoint e he
  have hT := S.isExact e.2 (S.restriction_closed e he)
  let C : 𝒯 X := L.obj ((S.transport e.2).obj A)
  let ε : C ⟶ A := adj.counit.app A
  obtain ⟨G, g, δ, hG⟩ := distinguished_cocone_triangle ε
  have hε : IsIso ((S.transport e.2).map ε) :=
    IsIso.of_isIso_fac_left (adj.right_triangle_components A)
  have hzero : ∀ {U : O} (r : e.1 ⟶ U), S.restriction r → S.IsStratum U →
      IsZero ((S.transport (e.2 ≫ r)).obj G) := fun {U} r hr hU => by
    obtain ⟨i⟩ := S.nonempty_comp e.2 r
    obtain ⟨δ', h'⟩ := hT _ hG
    exact ((S.isExact r hr).isZero (Triangle.isZero₃_of_isIso₁ _ h' hε)).of_iso (i.app G).symm
  have hC : S.IsRetractOnStrata 𝒥 C := by
    obtain ⟨J, hJ, hρ⟩ := hA
    refine ⟨J, hJ, fun {U} r hr hU => ?_⟩
    rcases hL r hr hU with ⟨r', hr', rfl⟩ | hr'
    · obtain ⟨i⟩ := S.nonempty_comp e.2 r'
      obtain ⟨ρ⟩ := hρ _ hr hU
      exact ⟨(Retract.ofIso ((i.app _).symm ≪≫ (S.transport r').mapIso
        (asIso ((S.transport e.2).map ε)) ≪≫ i.app A)).trans ρ⟩
    · exact ⟨0, 0, (hr' _).eq_of_src _ _⟩
  have hCz : ∀ {N : 𝒯 X}, 𝒩 X N → ∀ φ : C ⟶ N, S.IsZeroOnStrata φ → φ = 0 :=
    fun {N} hN φ hφ => by
      apply (adj.homEquiv _ _).injective
      rw [adj.homEquiv_unit, adj.homEquiv_unit, hT.map_zero, comp_zero]
      refine ih (h.isRetractOnStrata_transport e.2 (S.restriction_closed e he) hA)
        (h.target e.2 (S.restriction_closed e he) N hN) _ fun {U} r hr hU => ?_
      rw [Functor.map_comp, (map_comp_eq_zero_iff e.2 r φ).1
        (hφ _ (S.comp_mem _ _ (S.restriction_closed e he) hr) hU), comp_zero]
  refine ⟨G, g, fun {U} r hr hU => ?_, hzero, fun {N} hN => ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩⟩
  · rcases hL r hr hU with ⟨r', hr', rfl⟩ | hr'
    · exact Or.inl ⟨⟨r', hr', rfl⟩, hzero r' hr' hU⟩
    · obtain ⟨δ', h'⟩ := S.isExact r hr _ hG
      exact Or.inr ((Triangle.isZero₁_iff_isIso₂ _ h').1 (hr' _))
  · refine Triangle.yoneda_exact₂ _ hG φ (hCz hN (ε ≫ φ) fun {U} r hr hU => ?_)
    rw [Functor.map_comp, hφ r hr hU, comp_zero]
  · obtain ⟨χ, hχ⟩ : ∃ χ : C⟦(1 : ℤ)⟧ ⟶ N, φ = δ ≫ χ := Triangle.yoneda_exact₃ _ hG φ hφ
    rw [hχ, eq_zero_of_negShift (fun φ => hCz (h.shift N hN) φ (h.eq_zero_of_retract hC hN φ)) χ,
      comp_zero]

/-- **All closed parts taken off.** -/
theorem exists_cuts {X : O} (ih : ∀ e ∈ S.closed X, ∀ {F N : 𝒯 e.1}, S.IsRetractOnStrata 𝒥 F →
      𝒩 e.1 N → ∀ φ : F ⟶ N, S.IsZeroOnStrata φ → φ = 0)
    (l : List (Σ Y, X ⟶ Y)) (hl : ∀ e ∈ l, e ∈ S.closed X) (A : 𝒯 X)
    (hA : S.IsRetractOnStrata 𝒥 A) :
    ∃ (G : 𝒯 X) (g : A ⟶ G),
      (∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
        (∃ e ∈ l, ∃ r' : e.1 ⟶ U, S.restriction r' ∧ e.2 ≫ r' = r) ∧
            IsZero ((S.transport r).obj G) ∨ IsIso ((S.transport r).map g)) ∧
      (∀ e ∈ l, ∀ {U : O} (r : e.1 ⟶ U), S.restriction r → S.IsStratum U →
        IsZero ((S.transport (e.2 ≫ r)).obj G)) ∧
      ∀ {N : 𝒯 X}, 𝒩 X N →
        (∀ φ : A ⟶ N, S.IsZeroOnStrata φ → ∃ φ' : G ⟶ N, φ = g ≫ φ') ∧
          ∀ φ : G ⟶ N, g ≫ φ = 0 → φ = 0 := by
  induction l generalizing A with
  | nil =>
    exact ⟨A, 𝟙 A, fun r _ _ => Or.inr inferInstance, fun e he => (List.not_mem_nil he).elim,
      fun {N} _ => ⟨fun φ _ => ⟨φ, (Category.id_comp φ).symm⟩,
        fun φ hφ => (Category.id_comp φ).symm.trans hφ⟩⟩
  | cons e l hi =>
    obtain ⟨G, g, h₁, h₂, h₃⟩ := h.exists_cut e (hl e List.mem_cons_self)
      (ih e (hl e List.mem_cons_self)) A hA
    have hG : S.IsRetractOnStrata 𝒥 G := by
      obtain ⟨J, hJ, hρ⟩ := hA
      refine ⟨J, hJ, fun {U} r hr hU => ?_⟩
      rcases h₁ r hr hU with ⟨-, hz⟩ | hi
      · exact ⟨0, 0, hz.eq_of_src _ _⟩
      · exact (hρ r hr hU).map (Retract.ofIso (asIso ((S.transport r).map g)).symm).trans
    obtain ⟨G', g', h₁', h₂', h₃'⟩ := hi (fun e he => hl e (List.mem_cons_of_mem _ he)) G hG
    have hz : ∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
        IsZero ((S.transport r).obj G) → IsZero ((S.transport r).obj G') := fun r hr hU hz => by
      rcases h₁' r hr hU with ⟨-, hz'⟩ | hi'
      · exact hz'
      · exact hz.of_iso (asIso ((S.transport r).map g')).symm
    refine ⟨G', g ≫ g', fun {U} r hr hU => ?_, fun e' he' {U} r hr hU => ?_, fun {N} hN =>
      ⟨fun φ hφ => ?_, fun φ hφ =>
        (h₃' hN).2 φ ((h₃ hN).2 _ ((Category.assoc _ _ _).symm.trans hφ))⟩⟩
    · rcases h₁ r hr hU with ⟨⟨r', hr', rfl⟩, hz₀⟩ | hi₀
      · exact Or.inl ⟨⟨e, List.mem_cons_self, r', hr', rfl⟩, hz _ hr hU hz₀⟩
      rcases h₁' r hr hU with ⟨⟨e', he', r', hr', rfl⟩, hz₀⟩ | hi'
      · exact Or.inl ⟨⟨e', List.mem_cons_of_mem _ he', r', hr', rfl⟩, hz₀⟩
      · exact Or.inr (by rw [Functor.map_comp]; infer_instance)
    · rcases List.mem_cons.1 he' with rfl | he'
      · exact hz _ (S.comp_mem _ _ (S.restriction_closed _ (hl _ List.mem_cons_self)) hr) hU
          (h₂ r hr hU)
      · exact h₂' e' he' r hr hU
    · obtain ⟨φ', rfl⟩ := (h₃ hN).1 φ hφ
      obtain ⟨φ'', rfl⟩ := (h₃' hN).1 φ' fun {U} r hr hU => by
        rcases h₁ r hr hU with ⟨-, hz₀⟩ | hi₀
        · exact hz₀.eq_of_src _ _
        · rw [← cancel_epi ((S.transport r).map g), ← Functor.map_comp, hφ r hr hU, comp_zero]
      exact ⟨φ'', (Category.assoc _ _ _).symm⟩

/-- **Vanishing on strata.**  A morphism to an object of the second class, from an object whose
strata are retracts of those of objects of the first, is zero when it is so on every stratum. -/
theorem eq_zero_of_strata {X : O} {F N : 𝒯 X} (hF : S.IsRetractOnStrata 𝒥 F) (hN : 𝒩 X N)
    (φ : F ⟶ N) (hφ : S.IsZeroOnStrata φ) : φ = 0 := by
  induction hn : S.size X using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    subst hn
    have ih' : ∀ e ∈ S.closed X, ∀ {F N : 𝒯 e.1}, S.IsRetractOnStrata 𝒥 F →
        𝒩 e.1 N → ∀ φ : F ⟶ N, S.IsZeroOnStrata φ → φ = 0 := fun e he _ _ hF hN φ hφ =>
      ih _ (S.size_lt e he) hF hN φ hφ rfl
    have hopen : ∀ {G : 𝒯 X}, (∀ e ∈ S.closed X, ∀ {U : O} (r : e.1 ⟶ U), S.restriction r →
        S.IsStratum U → IsZero ((S.transport (e.2 ≫ r)).obj G)) → ∀ A, Function.Bijective
          fun (φ : A ⟶ G) (a : S.Part X) => (S.transport (S.toOpen a)).map φ := fun {G} hG =>
      S.bijective_toOpen G fun e he => S.isZero_of_strata _ fun {U} r hr hU => by
        obtain ⟨i⟩ := S.nonempty_comp e.2 r
        exact (hG e he r hr hU).of_iso (i.app G)
    obtain ⟨G, g, h₁, h₂, h₃⟩ := h.exists_cuts ih' (S.closed X) (fun _ => id) F hF
    obtain ⟨φ, rfl⟩ := (h₃ hN).1 φ hφ
    obtain ⟨J, hJ, hρ⟩ := hF
    obtain ⟨K, k, k₁, k₂, k₃⟩ := h.exists_cuts ih' (S.closed X) (fun _ => id) J
      ⟨J, hJ, fun _ _ _ => ⟨Retract.refl _⟩⟩
    -- on each open part the rest of `F` is a retract of the rest of `J`
    have key : ∀ a : S.Part X, ∃ ρ : Retract ((S.transport (S.toOpen a)).obj G)
        ((S.transport (S.toOpen a)).obj K),
        (S.transport (S.toOpen a)).map k ≫ ρ.r ≫ (S.transport (S.toOpen a)).map φ = 0 := fun a => by
      have hu := S.restriction_toOpen a
      have hU := S.isStratum_openPart a
      have hz : IsZero ((S.transport (S.toOpen a)).obj G) ∨
          IsIso ((S.transport (S.toOpen a)).map g) ∧ IsIso ((S.transport (S.toOpen a)).map k) := by
        rcases h₁ _ hu hU with ⟨-, hz⟩ | hg
        · exact Or.inl hz
        rcases k₁ _ hu hU with ⟨⟨e, he, r, hr, h⟩, -⟩ | hk
        · exact Or.inl (h ▸ h₂ e he r hr hU)
        · exact Or.inr ⟨hg, hk⟩
      rcases hz with hz | ⟨hg, hk⟩
      · exact ⟨⟨0, 0, hz.eq_of_src _ _⟩, by rw [zero_comp, comp_zero]⟩
      · obtain ⟨ρ⟩ := hρ _ hu hU
        refine ⟨((Retract.ofIso (asIso ((S.transport (S.toOpen a)).map g)).symm).trans ρ).trans
          (Retract.ofIso (asIso ((S.transport (S.toOpen a)).map k))), ?_⟩
        have := hφ _ hu hU
        rw [Functor.map_comp] at this
        simp [Retract.trans, Retract.ofIso, this]
    choose ρ hρ using key
    obtain ⟨i, hi⟩ := (hopen k₂ G).2 fun a => (ρ a).i
    obtain ⟨p, hp⟩ := (hopen h₂ K).2 fun a => (ρ a).r
    have hip : i ≫ p = 𝟙 G := (hopen h₂ G).1 (funext fun a => by
      have hi := congrFun hi a
      have hp := congrFun hp a
      dsimp only at hi hp ⊢
      rw [Functor.map_comp, hi, hp, (ρ a).retract, CategoryTheory.Functor.map_id])
    have hpφ : p ≫ φ = 0 := (k₃ hN).2 _ (h.eq_zero_of_toOpen hJ hN _ fun a => by
      have hp := congrFun hp a
      dsimp only at hp
      rw [Functor.map_comp, Functor.map_comp, hp, hρ])
    rw [← Category.id_comp φ, ← hip, Category.assoc, hpφ, comp_zero, comp_zero]

end IsRigid

end Stratification

end SatakeTheory
