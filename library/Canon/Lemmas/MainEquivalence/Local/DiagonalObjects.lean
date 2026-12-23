import Canon.Lemmas.SatakeTheory.Existence.Duals.RigidStrata
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Objects supported on the diagonal of two labels

In a triangulated category with strata the objects over two labels that vanish where the labels are
apart are those over one label: transport to the diagonal has a left adjoint with these values, and
it is bijective on the maps out of them.

## Main definition and results

* `SatakeTheory.MainEquivalence.IsDiagonal`: the objects.
* `SatakeTheory.MainEquivalence.exists_diagonalFunctor`: the left adjoint.
* `SatakeTheory.MainEquivalence.IsDiagonal.bijective_map`: maps out of them.
* `SatakeTheory.MainEquivalence.exists_map_comp_eq_of_apart`: maps that vanish where the labels are
  apart.
-/

universe w v v' u u'

open CategoryTheory Limits Pretriangulated InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory.MainEquivalence

variable {𝒯 : FactorisationOperad.{w} → Type u} [∀ X, Category.{v} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y}

variable (T) in
/-- An object over two labels is supported on the diagonal. -/
@[reducible] def IsDiagonal (G : 𝒯 (single twoLabels)) : Prop :=
  IsSupportedOnDiagonal T (X := single twoLabels) (a := (0 : Fin 1)) (0 : Fin 2) (1 : Fin 2) G

/-- The map that joins two labels is the restriction to their diagonal. -/
theorem restrictsTo_mergeLabels_one : RestrictsTo (mergeLabels.{w} 1) (0 : Fin 1)
    (pairSetoid (0 : Fin 2) (1 : Fin 2)) ⊤ := by
  have h : pairSetoid (0 : Fin 2) 1 = ⊤ := top_le_iff.1 fun {x y} _ => by
    have key : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    exact .inr ⟨key x, key y⟩
  exact h.symm ▸ restrictsTo_mergeLabels 1

variable (h : HasColourStrata T)

include h

/-- **Objects over one label** give objects supported on the diagonal. -/
theorem exists_diagonalFunctor :
    ∃ (L : 𝒯 (steps 1) ⥤ 𝒯 (single twoLabels)) (adj : L ⊣ T (mergeLabels 1)),
      L.Additive ∧ IsIso adj.unit ∧ ∀ B, IsDiagonal T (L.obj B) := by
  obtain ⟨L, adj, hu, hL⟩ := h.exists_leftAdjoint (X := single twoLabels) (a := (0 : Fin 1))
    (fun _ => Subsingleton.elim (α := Fin 1) _ _) (i := (0 : Fin 2)) (j := (1 : Fin 2)) trivial
    (show (0 : Fin 2) ≠ 1 by decide) restrictsTo_mergeLabels_one
  have := (h.isExact restrictsTo_mergeLabels_one.toIsUnaryMap).additive
  exact ⟨L, adj, adj.left_adjoint_additive, hu, fun B _ _ _ _ hr hC => hL hr hC B⟩

/-- **Maps out of an object supported on the diagonal** are those on the diagonal. -/
theorem IsDiagonal.bijective_map {G : 𝒯 (single twoLabels)} (hG : IsDiagonal T G)
    (N : 𝒯 (single twoLabels)) : Function.Bijective ((T (mergeLabels 1)).map : (G ⟶ N) → _) := by
  obtain ⟨L, adj, -, hu, hL⟩ := exists_diagonalFunctor h
  have : IsIso (adj.counit.app G) := by
    obtain ⟨C, g, δ, hC⟩ := distinguished_cocone_triangle (adj.counit.app G)
    refine (Triangle.isZero₃_iff_isIso₁ _ hC).1 (h.isZero (a := (0 : Fin 1))
      (fun _ => Subsingleton.elim (α := Fin 1) _ _) fun {U r R} hr => ?_)
    by_cases hR : R (0 : Fin 2) (1 : Fin 2)
    · obtain ⟨r', hr', rfl⟩ :=
        restrictsTo_mergeLabels_one.exists_factor hr (pairSetoid_le.2 hR) le_top
      obtain ⟨e⟩ := h.nonempty_comp (mergeLabels 1) r'
      obtain ⟨δ', h'⟩ := h.isExact restrictsTo_mergeLabels_one.toIsUnaryMap _ hC
      have : IsIso ((T (mergeLabels 1)).map (adj.counit.app G)) :=
        IsIso.of_isIso_fac_left (adj.right_triangle_components G)
      exact ((h.isExact hr').isZero (Triangle.isZero₃_of_isIso₁ _ h' this)).of_iso (e.app C).symm
    · obtain ⟨δ', h'⟩ := h.isExact hr.toIsUnaryMap _ hC
      exact Triangle.isZero₃_of_isZero₁₂ _ h' (hL _ hr hR) (hG hr hR)
  have key : ((T (mergeLabels 1)).map : (G ⟶ N) → _) =
      adj.homEquiv _ _ ∘ fun φ => adj.counit.app G ≫ φ :=
    funext fun φ => by simp [adj.homEquiv_unit]
  rw [key]
  exact (adj.homEquiv _ _).bijective.comp
    ⟨fun φ ψ e => (cancel_epi _).1 e, fun φ => ⟨inv (adj.counit.app G) ≫ φ, by simp⟩⟩

variable {𝒯' : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯' X)]
  [∀ X, HasZeroObject (𝒯' X)] [∀ X, HasShift (𝒯' X) ℤ] [∀ X, Preadditive (𝒯' X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯' X) n).Additive] [∀ X, Pretriangulated (𝒯' X)]
  {T' : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯' X ⥤ 𝒯' Y}

/-- **Maps that vanish where the labels are apart** come from the diagonal: let `S` be a functor
between two categories with strata such that all maps from `S J` to objects on the diagonal with the
value of `K` go through `S t`. -/
theorem exists_map_comp_eq_of_apart (h' : HasColourStrata T')
    (S : ∀ X, 𝒯 X ⥤ 𝒯' X) (hS : ∀ X, IsExactFunctor (S X))
    (hc : ∀ {X Y : FactorisationOperad.{w}} (f : X ⟶ Y), Nonempty (T f ⋙ S Y ≅ S X ⋙ T' f))
    {J J₁ K : 𝒯 (single twoLabels)} {t : J ⟶ J₁} (hJ₁ : IsDiagonal T J₁)
    (ht : ∀ {G : 𝒯 (single twoLabels)}, IsDiagonal T G →
      Nonempty ((T (mergeLabels 1)).obj G ≅ (T (mergeLabels 1)).obj K) →
        Function.Surjective fun g : (S _).obj J₁ ⟶ (S _).obj G => (S _).map t ≫ g)
    (hf : Function.Surjective ((S (steps 1)).map :
      ((T (mergeLabels 1)).obj J₁ ⟶ (T (mergeLabels 1)).obj K) → _))
    (φ : (S _).obj J ⟶ (S _).obj K) (hφ : (T' (separateLabels 1)).map φ = 0) :
    ∃ g : J₁ ⟶ K, (S _).map (t ≫ g) = φ := by
  obtain ⟨L, adj, -, hu, hL⟩ := exists_diagonalFunctor h
  have hm := restrictsTo_mergeLabels_one.{w}
  let γ : L.obj ((T (mergeLabels 1)).obj K) ⟶ K := adj.counit.app K
  have hγ : IsIso ((T (mergeLabels 1)).map γ) :=
    IsIso.of_isIso_fac_left (adj.right_triangle_components K)
  obtain ⟨C, c, δ, hC⟩ := distinguished_cocone_triangle γ
  -- maps to the image of the cone are seen where the labels are apart
  have hz : IsZero ((T' (mergeLabels 1)).obj ((S _).obj C)) := by
    obtain ⟨δ', h₁⟩ := h.isExact hm.toIsUnaryMap _ hC
    exact ((hS _).isZero (Triangle.isZero₃_of_isIso₁ _ h₁ hγ)).of_iso ((hc _).some.app C).symm
  have hφ₀ : φ ≫ (S _).map c = 0 := by
    refine (h'.bijective_map (fun _ => Subsingleton.elim (α := Fin 1) _ _)
      (restrictsTo_separateLabels 1) (fun {Y f i j} hij hne hf => ?_) _).1 ?_
    · have key : ∀ i j x : Fin 2, i ≠ j → x = i ∨ x = j := by decide
      obtain ⟨r, hr, rfl⟩ := hm.exists_factor hf
        (pairSetoid_le.2 (.inr ⟨key i j 0 hne, key i j 1 hne⟩)) le_top
      exact ((h'.isExact hr).isZero hz).of_iso ((h'.nonempty_comp _ r).some.app _).symm
    · have := (h'.isExact (restrictsTo_separateLabels.{w} 1).toIsUnaryMap).additive
      rw [Functor.map_comp, hφ, zero_comp, Functor.map_zero]
  obtain ⟨δ', h₂⟩ := hS _ _ hC
  obtain ⟨φ', rfl⟩ : ∃ φ', φ = φ' ≫ (S _).map γ := Triangle.coyoneda_exact₂ _ h₂ φ hφ₀
  obtain ⟨g', rfl⟩ := ht (hL _) ⟨@asIso _ _ _ _ _ hγ⟩ φ'
  obtain ⟨e⟩ := hc (mergeLabels.{w} 1)
  obtain ⟨u, hu'⟩ := hf (e.hom.app J₁ ≫ (T' (mergeLabels 1)).map g' ≫ e.inv.app _ ≫
    (S _).map ((T (mergeLabels 1)).map γ))
  obtain ⟨g, hg⟩ := (hJ₁.bijective_map h _).2 (u ≫ inv ((T (mergeLabels 1)).map γ))
  obtain rfl : (S _).map g = g' := by
    refine (IsDiagonal.bijective_map h' (fun hr hC => ((hS _).isZero (hJ₁ hr hC)).of_iso
      ((hc _).some.app J₁).symm) _).1 ((cancel_epi (e.hom.app J₁)).1 ?_)
    have h₃ : (S _).map ((T (mergeLabels 1)).map g) =
        e.hom.app J₁ ≫ (T' (mergeLabels 1)).map g' ≫ e.inv.app _ := by
      rw [hg, Functor.map_comp, hu']
      simp
    exact (e.hom.naturality g).symm.trans (by simp [h₃])
  exact ⟨g ≫ γ, by simp⟩

end SatakeTheory.MainEquivalence
