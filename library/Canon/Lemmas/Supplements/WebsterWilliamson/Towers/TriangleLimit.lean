import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Distinguished triangles in a limit of triangulated categories

Let the maps between the objects of a triangulated category be the compatible sequences of maps
between their members in a sequence of triangulated categories. If there are finitely many maps
between the members, then a triangle is distinguished, if its members are.

## Main results

* `Supplements.Towers.exists_compatible`
* `Supplements.Towers.distinguished_of_members`
-/

open CategoryTheory Limits Pretriangulated Opposite

noncomputable section

namespace Supplements.Towers

universe v

/-- A sequence of finite nonempty sets with maps to the sets before has a compatible sequence of
elements. -/
theorem exists_compatible {H : ℕ → Type v} [∀ n, Finite (H n)] [∀ n, Nonempty (H n)]
    (r : ∀ n, H (n + 1) → H n) : ∃ k : ∀ n, H n, ∀ n, r n (k (n + 1)) = k n := by
  let G : ℕᵒᵖ ⥤ Type v := Functor.ofOpSequence (X := H) fun n ↦ TypeCat.ofHom (r n)
  have (n : ℕᵒᵖ) : Finite (G.obj n) := inferInstanceAs (Finite (H n.unop))
  have (n : ℕᵒᵖ) : Nonempty (G.obj n) := inferInstanceAs (Nonempty (H n.unop))
  obtain ⟨k, hk⟩ := nonempty_sections_of_finite_inverse_system G
  refine ⟨fun n ↦ k (op n), fun n ↦ ?_⟩
  have h := hk (homOfLE n.le_succ).op
  rw [Functor.ofOpSequence_map_homOfLE_succ] at h
  exact h

variable {T : Type*} [Category* T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ i : ℤ, (shiftFunctor T i).Additive] [Pretriangulated T] {D : ℕ → Type*}
  [∀ n, Category.{v} (D n)] [∀ n, Preadditive (D n)] [∀ n, HasZeroObject (D n)]
  [∀ n, HasShift (D n) ℤ] [∀ n (i : ℤ), (shiftFunctor (D n) i).Additive]
  [∀ n, Pretriangulated (D n)] {M : ∀ n, T ⥤ D n} [∀ n, (M n).CommShift ℤ]
  [∀ n, (M n).IsTriangulated] {I : ∀ n, D n ⥤ D (n + 1)} {t : ∀ n, M (n + 1) ⟶ M n ⋙ I n}
  {P : ObjectProperty T} [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

/-- Let the maps between the objects of a triangulated category be the compatible sequences of maps
between their members, and let these form finite groups. Then a triangle is distinguished, if its
members are. -/
theorem distinguished_of_members
    (h : ∀ ⦃K L⦄, P K → P L → ∀ f : ∀ n, (M n).obj K ⟶ (M n).obj L,
      (∀ n, (t n).app K ≫ (I n).map (f n) = f (n + 1) ≫ (t n).app L) →
        ∃! g : K ⟶ L, ∀ n, (M n).map g = f n)
    (h' : ∀ ⦃K L⦄, P K → P L → ∀ n, Finite ((M n).obj K ⟶ (M n).obj L) ∧ Function.Bijective
      fun f : (M n).obj K ⟶ (M n).obj L ↦ (t n).app K ≫ (I n).map f)
    (hM : ∀ ⦃K L⦄ (f : K ⟶ L), (∀ n, IsIso ((M n).map f)) → IsIso f) {Δ : Triangle T}
    (h₁ : P Δ.obj₁) (h₂ : P Δ.obj₂) (h₃ : P Δ.obj₃)
    (hΔ : ∀ n, (M n).mapTriangle.obj Δ ∈ distTriang (D n)) : Δ ∈ distTriang T := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle Δ.mor₁
  have hZ : P Z := P.ext_of_isTriangulatedClosed₃ _ hT h₁ h₂
  -- the maps between the members of the triangles
  let H (n : ℕ) : Type v := {k : (M n).obj Z ⟶ (M n).obj Δ.obj₃ //
    (M n).map g ≫ k = (M n).map Δ.mor₂ ∧ k ≫ (M n).map Δ.mor₃ = (M n).map δ}
  have (n : ℕ) : Finite (H n) := have := (h' hZ h₃ n).1; inferInstance
  have (n : ℕ) : Nonempty (H n) := by
    obtain ⟨k, hk, hk'⟩ := complete_distinguished_triangle_morphism _ _
      ((M n).map_distinguished _ hT) (hΔ n) (𝟙 ((M n).obj Δ.obj₁)) (𝟙 ((M n).obj Δ.obj₂))
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    refine ⟨k, hk.trans (Category.id_comp _),
      (cancel_mono (((M n).commShiftIso (1 : ℤ)).hom.app Δ.obj₁)).1 ?_⟩
    exact (Category.assoc _ _ _).trans (hk'.symm.trans
      ((congrArg (_ ≫ ·) ((shiftFunctor (D n) (1 : ℤ)).map_id _)).trans (Category.comp_id _)))
  have hr (n : ℕ) (k : H (n + 1)) :
      ∃ k' : H n, (t n).app Z ≫ (I n).map k'.1 = k.1 ≫ (t n).app _ := by
    obtain ⟨k', hk'⟩ := (h' hZ h₃ n).2.2 (k.1 ≫ (t n).app _)
    dsimp only at hk'
    have ht {X Y : T} (f : X ⟶ Y) : (t n).app X ≫ (I n).map ((M n).map f) =
        (M (n + 1)).map f ≫ (t n).app Y := ((t n).naturality f).symm
    refine ⟨⟨k', (h' h₂ h₃ n).2.1 ?_, (h' hZ (P.le_shift (1 : ℤ) _ h₁) n).2.1 ?_⟩, hk'⟩
    · dsimp only
      rw [Functor.map_comp, reassoc_of% (ht g), hk', ← Category.assoc, k.2.1, ht]
    · dsimp only
      rw [Functor.map_comp, reassoc_of% hk', ht, ← Category.assoc, k.2.2, ht]
  choose r hr using hr
  obtain ⟨k, hk⟩ := exists_compatible r
  obtain ⟨f, hf, -⟩ := h hZ h₃ (fun n ↦ (k n).1) fun n ↦ by rw [← hk, hr]
  have hom_ext {K L : T} (hK : P K) (hL : P L) {a b : K ⟶ L}
      (hab : ∀ n, (M n).map a = (M n).map b) : a = b :=
    (h hK hL (fun n ↦ (M n).map b) fun n ↦ ((t n).naturality b).symm).unique hab fun _ ↦ rfl
  have hf₂ : g ≫ f = Δ.mor₂ := hom_ext h₂ h₃ fun n ↦ by rw [Functor.map_comp, hf, (k n).2.1]
  have hf₃ : f ≫ Δ.mor₃ = δ := hom_ext hZ (P.le_shift (1 : ℤ) _ h₁) fun n ↦ by
    rw [Functor.map_comp, hf, (k n).2.2]
  let φ : Triangle.mk Δ.mor₁ g δ ⟶ Δ :=
    { hom₁ := 𝟙 _
      hom₂ := 𝟙 _
      hom₃ := f
      comm₁ := (Category.comp_id _).trans (Category.id_comp _).symm
      comm₂ := hf₂.trans (Category.id_comp _).symm
      comm₃ := (congrArg (_ ≫ ·) ((shiftFunctor T (1 : ℤ)).map_id _)).trans
        ((Category.comp_id _).trans hf₃.symm) }
  have : IsIso f := hM f fun n ↦ isIso₃_of_isIso₁₂ ((M n).mapTriangle.map φ)
    ((M n).map_distinguished _ hT) (hΔ n) (inferInstanceAs (IsIso ((M n).map (𝟙 Δ.obj₁))))
      (inferInstanceAs (IsIso ((M n).map (𝟙 Δ.obj₂))))
  let e : Z ≅ Δ.obj₃ := asIso f
  exact isomorphic_distinguished _ hT _ (Triangle.isoMk (Triangle.mk Δ.mor₁ g δ) Δ (Iso.refl _)
    (Iso.refl _) e φ.comm₁ φ.comm₂ φ.comm₃).symm

end Supplements.Towers
