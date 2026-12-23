import Canon.Lemmas.Supergeometry.Germs

/-!
# Pullbacks of functions along germs

## Main definitions

* `Supermanifold.Germ.IsPullback`: a function is the pullback of another one along a germ.

## Main results

* `Supermanifold.Germ.isPullback_mk_iff`: the pullback is computed by any morphism that represents
  the germ.
* `Supermanifold.Germ.IsPullback.unique`: the pullback along a germ that is defined everywhere is
  determined.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

variable {M N : Supermanifold.{u}}

theorem restrict_pullback_inclusion {D O W : Opens M.space} (h : O ≤ D) (k : Hom (M.sub D) N)
    {U : Opens N.space} (b : N.functions U)
    (h' : W ≤ subImage (Opens.comap k.toContinuousMap U)) {l : Hom (M.sub O) N}
    (hl : k.comp (M.inclusion h) = l) (h'' : W ≤ subImage (Opens.comap l.toContinuousMap U)) :
    M.restrict h' (k.pullback U b) = M.restrict h'' (l.pullback U b) := by
  subst hl
  exact ((congrArg (M.restrict _) (M.restrict_restrict _ _ _)).trans
    (M.restrict_restrict _ _ _)).symm

namespace Germ

/-- Near `A` the function `a` is the pullback of the function `b` along a germ. -/
def IsPullback {A : Set M.space} {B : Set N.space} (φ : Germ A B) {U : Opens N.space}
    (b : N.functions U) {V : Opens M.space} (a : M.functions V) : Prop :=
  ∃ κ, φ = Quot.mk _ κ ∧ ∃ (W : Opens M.space) (h : W ≤ V)
    (h' : W ≤ subImage (Opens.comap κ.1.map.toContinuousMap U)), A ⊆ W ∧
      M.restrict h a = M.restrict h' (κ.1.map.pullback U b)

variable {A : Set M.space} {B : Set N.space} {U : Opens N.space} {V : Opens M.space}
  {b : N.functions U} {a a' : M.functions V}

/-- The pullback along a germ, by any morphism that represents it. -/
theorem isPullback_mk_iff {κ : {φ : LocalHom M N // A ⊆ φ.domain ∧ φ.image A ⊆ B}} :
    IsPullback (Quot.mk _ κ : Germ A B) b a ↔ ∃ (W : Opens M.space) (h : W ≤ V)
      (h' : W ≤ subImage (Opens.comap κ.1.map.toContinuousMap U)), A ⊆ W ∧
        M.restrict h a = M.restrict h' (κ.1.map.pullback U b) := by
  refine ⟨fun ⟨κ', e, W, h, h', hA, e'⟩ => ?_, fun h => ⟨κ, rfl, h⟩⟩
  obtain ⟨O, h₁, h₂, hO, eO⟩ := mk_eq_mk_iff.1 e
  have h₃ : W ⊓ O ≤ subImage (Opens.comap (κ'.1.map.comp (M.inclusion h₂)).toContinuousMap U) := by
    rintro x ⟨hxW, hxO⟩
    obtain ⟨x', hx', rfl⟩ := h' hxW
    exact ⟨⟨x', hxO⟩, hx', rfl⟩
  have h₄ : W ⊓ O ≤ subImage (Opens.comap κ.1.map.toContinuousMap U) := fun x hx => by
    obtain ⟨x', hx', rfl⟩ := (eO ▸ h₃) hx
    exact ⟨⟨x', h₁ x'.2⟩, hx', rfl⟩
  refine ⟨W ⊓ O, inf_le_left.trans h, h₄, subset_inter hA hO, ?_⟩
  have e'' := congrArg (M.restrict (inf_le_left : W ⊓ O ≤ W)) e'
  rw [M.restrict_restrict, M.restrict_restrict] at e''
  exact e''.trans ((restrict_pullback_inclusion h₂ _ b _ rfl h₃).trans
    (restrict_pullback_inclusion h₁ _ b _ eO h₃).symm)

/-- The pullback of a function along a germ is determined near the subset. -/
theorem IsPullback.exists_restrict_eq {φ : Germ A B} (h : φ.IsPullback b a)
    (h' : φ.IsPullback b a') :
    ∃ (W : Opens M.space) (h : W ≤ V), A ⊆ W ∧ M.restrict h a = M.restrict h a' := by
  obtain ⟨κ, rfl⟩ := Quot.exists_rep φ
  obtain ⟨W, h₁, h₂, hA, e⟩ := isPullback_mk_iff.1 h
  obtain ⟨W', h₁', h₂', hA', e'⟩ := isPullback_mk_iff.1 h'
  refine ⟨W ⊓ W', inf_le_left.trans h₁, subset_inter hA hA', ?_⟩
  rw [← M.restrict_restrict inf_le_left h₁, e, M.restrict_restrict,
    ← M.restrict_restrict inf_le_right h₁', e', M.restrict_restrict]

/-- The pullback of a function along a germ that is defined everywhere is determined. -/
theorem IsPullback.unique {φ : Germ (univ : Set M.space) B} {a a' : M.functions ⊤}
    (h : φ.IsPullback b a) (h' : φ.IsPullback b a') : a = a' := by
  obtain ⟨W, hW, hA, e⟩ := h.exists_restrict_eq h'
  obtain rfl : W = ⊤ := top_unique hA
  rwa [M.restrict_refl, M.restrict_refl] at e

/-- The pullback of a function along the germ of a morphism. -/
theorem isPullback_ofHom {f : Hom M N}
    {h : univ ⊆ (LocalHom.ofHom f).domain.1 ∧ (LocalHom.ofHom f).image univ ⊆ B}
    (hU : ⊤ ≤ Opens.comap f.toContinuousMap U) (b : N.functions U) :
    IsPullback (Quot.mk _ ⟨.ofHom f, h⟩ : Germ univ B) b (M.restrict hU (f.pullback U b)) := by
  refine isPullback_mk_iff.2 ⟨⊤, le_rfl, fun x _ => ⟨⟨x, trivial⟩, hU trivial, rfl⟩, subset_rfl, ?_⟩
  exact (M.restrict_refl _ _).trans (M.restrict_restrict _ _ _).symm

theorem isPullback_ofSubset_comp {B' : Set N.space} (h : B ⊆ B') {φ : Germ A B} :
    ((ofSubset h).comp φ).IsPullback b a ↔ φ.IsPullback b a := by
  obtain ⟨κ, rfl⟩ := Quot.exists_rep φ
  rw [ofSubset_comp_mk, isPullback_mk_iff, isPullback_mk_iff]

end Germ

end Supermanifold

end
