import Canon.Lemmas.SatakeTheory.Existence.Strata.Vanishing

/-!
# Closed parts removed one after the other

Let triangulated categories over the objects of a category have transports and strata.  From an
object over one of them the parts supported on its closed parts are taken off one after the other,
and what is left comes from the open parts.  So a property of objects that holds for those from the
open parts holds for all, if it passes through triangles whose first object is supported on a closed
part.

## Main definitions and results

* `SatakeTheory.Stratification.IsPartOf`: the strata of an object are those of another one, or zero.
* `SatakeTheory.Stratification.IsPartOf.induction`: the induction.
-/

universe v v' u u'

open CategoryTheory Limits Pretriangulated

namespace SatakeTheory.Stratification

/-- **Maps from an object without maps to the first term of a triangle**, nor to its shift. -/
theorem bijective_comp_of_triangle {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {J A B D : C}
    {f : A ⟶ B} {g : B ⟶ D} {δ : D ⟶ A⟦(1 : ℤ)⟧} (h : Triangle.mk f g δ ∈ distTriang C)
    (h₁ : ∀ φ : J ⟶ A, φ = 0) (h₂ : ∀ φ : J ⟶ A⟦(1 : ℤ)⟧, φ = 0) :
    Function.Bijective fun φ : J ⟶ B => φ ≫ g := by
  refine ⟨fun φ ψ hφ => ?_, fun φ => ?_⟩
  · rw [← sub_eq_zero]
    obtain ⟨χ, hχ⟩ : ∃ χ : J ⟶ A, φ - ψ = χ ≫ f :=
      Triangle.coyoneda_exact₂ _ h (φ - ψ) ((Preadditive.sub_comp _ _ _).trans
        (sub_eq_zero.2 hφ))
    rw [hχ, h₁ χ, zero_comp]
  · obtain ⟨ψ, hψ⟩ : ∃ ψ : J ⟶ B, φ = ψ ≫ g := Triangle.coyoneda_exact₃ _ h φ (h₂ _)
    exact ⟨ψ, hψ.symm⟩

variable {O : Type u} [Category.{v} O] {𝒯 : O → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  (S : Stratification 𝒯) {X : O}

/-- The strata of an object are those of another one, or zero. -/
def IsPartOf (G N : 𝒯 X) : Prop :=
  ∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
    Nonempty ((S.transport r).obj G ≅ (S.transport r).obj N) ∨ IsZero ((S.transport r).obj G)

variable {S}

theorem IsPartOf.trans {A B N : 𝒯 X} (h : S.IsPartOf A B) (h' : S.IsPartOf B N) :
    S.IsPartOf A N := fun r hr hU => by
  rcases h r hr hU with ⟨⟨i⟩⟩ | hz
  · exact (h' r hr hU).imp (fun ⟨j⟩ => ⟨i ≪≫ j⟩) fun hz => hz.of_iso i
  · exact .inr hz

/-- **The part supported on a closed part.** -/
theorem exists_triangle {e : Σ Y, X ⟶ Y} (he : e ∈ S.closed X) (N : 𝒯 X) :
    ∃ (G N' : 𝒯 X) (g : G ⟶ N) (n : N ⟶ N') (δ : N' ⟶ G⟦(1 : ℤ)⟧),
      Triangle.mk g n δ ∈ distTriang (𝒯 X) ∧ IsZero ((S.transport e.2).obj N') ∧
        ∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
          (∃ r' : e.1 ⟶ U, S.restriction r' ∧ e.2 ≫ r' = r) ∧ IsIso ((S.transport r).map g) ∨
            IsZero ((S.transport r).obj G) ∧ IsIso ((S.transport r).map n) := by
  obtain ⟨L, adj, hu, hL⟩ := S.exists_leftAdjoint e he
  have hT := S.isExact e.2 (S.restriction_closed e he)
  let g : L.obj ((S.transport e.2).obj N) ⟶ N := adj.counit.app N
  obtain ⟨N', n, δ, h⟩ := distinguished_cocone_triangle g
  have hg : IsIso ((S.transport e.2).map g) :=
    IsIso.of_isIso_fac_left (adj.right_triangle_components N)
  refine ⟨_, N', g, n, δ, h, (hT _ h).elim fun _ h' => Triangle.isZero₃_of_isIso₁ _ h' hg,
    fun {U} r hr hU => ?_⟩
  rcases hL r hr hU with ⟨r', hr', rfl⟩ | hr'
  · obtain ⟨i⟩ := S.nonempty_comp e.2 r'
    exact .inl ⟨⟨r', hr', rfl⟩, (NatIso.isIso_map_iff i g).1
      (inferInstanceAs (IsIso ((S.transport r').map ((S.transport e.2).map g))))⟩
  · obtain ⟨δ', h'⟩ := S.isExact r hr _ h
    exact .inr ⟨hr' _, (Triangle.isZero₁_iff_isIso₂ _ h').1 (hr' _)⟩

/-- **Removal of closed parts.** -/
theorem IsPartOf.induction {N₀ : 𝒯 X} {P : 𝒯 X → Prop}
    (h₀ : ∀ {G : 𝒯 X}, S.IsPartOf G N₀ →
      (∀ e ∈ S.closed X, IsZero ((S.transport e.2).obj G)) → P G)
    (h₁ : ∀ {e : Σ Y, X ⟶ Y}, e ∈ S.closed X → ∀ {G N N' : 𝒯 X} {g : G ⟶ N} {n : N ⟶ N'}
      {δ : N' ⟶ G⟦(1 : ℤ)⟧}, Triangle.mk g n δ ∈ distTriang (𝒯 X) → S.IsPartOf G N₀ →
        (∀ {U : O} (r : X ⟶ U), S.restriction r → S.IsStratum U →
          (∃ r' : e.1 ⟶ U, S.restriction r' ∧ e.2 ≫ r' = r) ∨
            IsZero ((S.transport r).obj G) ∧ IsIso ((S.transport r).map n)) → P N' → P N)
    {N : 𝒯 X} (hN : S.IsPartOf N N₀) : P N := by
  suffices ∀ (l : List (Σ Y, X ⟶ Y)), (∀ e ∈ l, e ∈ S.closed X) → ∀ {N : 𝒯 X}, S.IsPartOf N N₀ →
      (∀ e ∈ S.closed X, e ∈ l ∨ IsZero ((S.transport e.2).obj N)) → P N from
    this _ (fun _ => id) hN fun e he => .inl he
  intro l
  induction l with
  | nil => exact fun _ N hN hl => h₀ hN fun e he => (hl e he).resolve_left List.not_mem_nil
  | cons e l ih =>
    intro hl' N hN hl
    obtain ⟨G, N', g, n, δ, h, hz, hr⟩ := exists_triangle (hl' e List.mem_cons_self) N
    have hG : S.IsPartOf G N := fun r h hU => (hr r h hU).imp
      (fun h => ⟨@asIso _ _ _ _ _ h.2⟩) And.left
    have hN' : S.IsPartOf N' N := fun r h hU => by
      rcases hr r h hU with ⟨⟨r', hr', rfl⟩, -⟩ | h'
      · obtain ⟨i⟩ := S.nonempty_comp e.2 r'
        exact .inr (((S.isExact r' hr').isZero hz).of_iso (i.app N').symm)
      · exact .inl ⟨(@asIso _ _ _ _ _ h'.2).symm⟩
    refine h₁ (hl' e List.mem_cons_self) h (hG.trans hN) (fun r h hU => (hr r h hU).imp_left
      And.left) (ih (fun e he => hl' e (List.mem_cons_of_mem _ he)) (hN'.trans hN) fun e' he' => ?_)
    rcases hl e' he' with h' | h'
    · rcases List.mem_cons.1 h' with rfl | h'
      exacts [.inr hz, .inl h']
    · refine .inr (S.isZero_of_strata _ fun {U} r h hU => ?_)
      obtain ⟨i⟩ := S.nonempty_comp e'.2 r
      have hr' := S.restriction_closed e' he'
      rcases hN' _ (S.comp_mem _ _ hr' h) hU with ⟨⟨j⟩⟩ | hz'
      · exact ((S.isExact r h).isZero h').of_iso (i.app N' ≪≫ j ≪≫ (i.app N).symm)
      · exact hz'.of_iso (i.app N')

end SatakeTheory.Stratification
