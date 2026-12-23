/-
The types of thick surfaces and the signs of their mapping classes.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Basic
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Isotopies
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.SmoothTheory

/-!
# Types of thick surfaces

Thick surfaces are of the same type if they are smoothly isomorphic. A mapping class of a surface
keeps both orientations of its determinant line or exchanges them.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.ThickType`: the types of thick surfaces.
* `StatementNotions.OpenModuli.SurfaceFamily.ThickType.surface`: a surface of a type.
* `StatementNotions.OpenModuli.OrientationTheory.parity`: the action on orientations.
-/

open ChainFactorization Function
open scoped Manifold

universe u

noncomputable section

namespace StatementNotions.OpenModuli

attribute [local instance] inhabitedExtendedSimplex

open SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L}

namespace SurfaceFamily

theorem IsSmoothIso.exists_symm {n : ℕ} {X Y : SurfaceFamily α β n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsSmoothIso X Y φ) :
    ∃ ψ, IsSmoothIso Y X ψ ∧ (∀ b x, ψ b (φ b x) = x) ∧ ∀ b y, φ b (ψ b y) = y := by
  let e : ∀ b, X.carrier ≃ Y.carrier := fun b => .ofBijective (φ b) ⟨h.injective b, h.surjective b⟩
  exact ⟨fun b => (e b).symm, h.symm fun b => (e b).symm_apply_apply,
    fun b => (e b).symm_apply_apply, fun b => (e b).apply_symm_apply⟩

/-- The surface as a family of complex structures on itself. -/
theorem isSmoothIso_family_default (Y : SurfaceFamily α β 0) :
    IsSmoothIso (family (default : Y.Structures 0)) Y fun _ x => x := by
  have h := IsSmoothIso.refl Y
  refine ⟨⟨.refl _, fun b => ?_, fun b => ?_⟩, fun _ => surjective_id, fun i b => ?_, fun j b => ?_⟩
    <;> obtain rfl : b = default := Subsingleton.elim _ _
  exacts [h.isSmoothEmbedding.oriented default, h.isSmoothEmbedding.label default,
    h.incoming i default, h.outgoing j default]

variable (α β) in
/-- Thick surfaces are of the same type if they are smoothly isomorphic. -/
def thickSetoid : Setoid {Y : SurfaceFamily α β 0 // Y.IsThick} where
  r Y Y' := ∃ φ, IsSmoothIso Y.1 Y'.1 φ
  iseqv := ⟨fun Y => ⟨_, .refl Y.1⟩, fun ⟨_, h⟩ => h.exists_symm.imp fun _ h => h.1,
    fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.trans h'⟩⟩

variable (α β) in
/-- The types of thick surfaces. -/
abbrev ThickType : Type _ := Quotient (thickSetoid α β)

namespace ThickType

/-- A surface of a given type. -/
def surface (i : ThickType α β) : SurfaceFamily α β 0 := i.out.1

theorem isThick_surface (i : ThickType α β) : i.surface.IsThick := i.out.2

theorem exists_isSmoothIso {Y : SurfaceFamily α β 0} (hY : Y.IsThick) :
    ∃ φ, IsSmoothIso (surface ⟦⟨Y, hY⟩⟧) Y φ :=
  Quotient.exact (Quotient.out_eq (⟦⟨Y, hY⟩⟧ : ThickType α β))

/-- Surfaces of types that are smoothly isomorphic are of the same type. -/
theorem eq_of_isSmoothIso {i j : ThickType α β} {φ} (h : IsSmoothIso i.surface j.surface φ) :
    i = j := by
  rw [← Quotient.out_eq i, ← Quotient.out_eq j]
  exact Quotient.sound ⟨φ, h⟩

end ThickType

end SurfaceFamily

namespace OrientationTheory

variable {T : OrientationTheory L} {Y : SurfaceFamily α β 0}

namespace IsSmooth

variable (hT : T.IsSmooth)

include hT

/-- Diffeomorphisms isotopic to the identity keep all orientations. -/
theorem carries_of_mem_isotopyGroup {φ : Equiv.Perm Y.carrier}
    (hφ : φ ∈ isotopyGroup (𝓡∂ 2) Y.collars) (a : T.Or Y) : T.Carries (fun _ x => φ x) a a := by
  have h := isSmoothIso_family_default Y
  have h' := h.symm (ψ := fun _ x => x) fun _ _ => rfl
  obtain ⟨b, hb⟩ := hT.exists_carries h' a
  have h₁ := hT.carries_isotopy (default : Y.Structures 0) (isSimplex_const ⟨φ, hφ⟩) b
  have h₂ := isSmoothIso_of_isSimplex (isSimplex_const ⟨φ, hφ⟩) (default : Y.Structures 0) default
  have h₃ := hT.carries_symm h' h (fun _ _ => rfl) hb
  have h₄ := hT.carries_trans h' h₂ hb h₁
  have h₅ := hT.carries_trans (h'.trans h₂) h h₄ h₃
  exact h₅

/-- A diffeomorphism keeps both orientations or none. -/
theorem carries_self_iff {γ : Y.diffeomorphisms} (a b : T.Or Y) :
    T.Carries (fun _ => γ.1) a a ↔ T.Carries (fun _ => γ.1) b b := by
  have key : ∀ a b : T.Or Y, T.Carries (fun _ => γ.1) a a → T.Carries (fun _ => γ.1) b b :=
    fun a b h => by
      rcases hT.eq_or_eq_neg b a with rfl | rfl
      exacts [h, T.carries_neg h]
  exact ⟨key a b, key b a⟩

end IsSmooth

variable (T) in
open Classical in
/-- The action of a mapping class on orientations: `0` if it keeps them, `1` if it exchanges
them. -/
def parity (g : Y.MappingClassGroup) : ℤ :=
  if ∃ γ : Y.diffeomorphisms, γ = g ∧ ∀ a : T.Or Y, T.Carries (fun _ => γ.1) a a then 0 else 1

namespace IsSmooth

variable (hT : T.IsSmooth)

include hT

theorem even_parity_iff (γ : Y.diffeomorphisms) (a : T.Or Y) :
    Even (T.parity (γ : Y.MappingClassGroup)) ↔ T.Carries (fun _ => γ.1) a a := by
  have h : (∃ γ' : Y.diffeomorphisms, (γ' : Y.MappingClassGroup) = γ ∧
      ∀ a : T.Or Y, T.Carries (fun _ => γ'.1) a a) ↔ T.Carries (fun _ => γ.1) a a := by
    refine ⟨fun ⟨γ', h, h'⟩ => ?_, fun h => ⟨γ, rfl, fun b => (hT.carries_self_iff a b).1 h⟩⟩
    have hφ : γ'⁻¹ * γ ∈ Y.isotopies := QuotientGroup.eq.1 h
    have h₁ := hT.carries_trans (γ'⁻¹ * γ).2 γ'.2 (hT.carries_of_mem_isotopyGroup hφ a) (h' a)
    have e : γ'.1 ∘ (γ'⁻¹ * γ).1 = γ.1 := funext fun x => γ'.1.apply_symm_apply (γ.1 x)
    rwa [e] at h₁
  rw [← h, parity]
  split_ifs with h' <;> simp [h']

/-- The action of a diffeomorphism on orientations. -/
theorem carries_parity (γ : Y.diffeomorphisms) (a : T.Or Y) : T.Carries (fun _ => γ.1) a
    (if Even (T.parity (γ : Y.MappingClassGroup)) then a else T.neg a) := by
  split_ifs with h
  · exact (hT.even_parity_iff γ a).1 h
  · obtain ⟨b, hb⟩ := hT.exists_carries γ.2 a
    rcases hT.eq_or_eq_neg b a with rfl | rfl
    exacts [(h ((hT.even_parity_iff γ _).2 hb)).elim, hb]

end IsSmooth

end OrientationTheory

end StatementNotions.OpenModuli
