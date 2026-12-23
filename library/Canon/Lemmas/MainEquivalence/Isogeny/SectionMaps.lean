import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Couniversal arrows and direct summands

A map `v : F.obj N ⟶ Y` is couniversal if maps `F.obj Z ⟶ Y` are maps `Z ⟶ N`, that is, if `N` is
the direct image of `Y`.  Direct images of a sum are sums, and a splitting of the identity of an
object goes to its direct image.

## Main results

* `SatakeTheory.MainEquivalence.exists_couniversal_biproduct`
* `SatakeTheory.MainEquivalence.exists_splitting_of_couniversal`
-/

open CategoryTheory Limits

namespace SatakeTheory.MainEquivalence

variable {G L ι : Type*} [Category* G] [Preadditive G] [Category* L] {F : G ⥤ L}

/-- **A sum of direct images from points** `s j` is the direct image of an object to which maps are
families of maps at these points. -/
theorem exists_couniversal_biproduct {P : Type*} [Category* P] {s : ι → L ⥤ P} {O : P} {M : ι → G}
    [HasBiproduct M] {θ : ∀ j, (s j).obj (F.obj (M j)) ⟶ O}
    (hθ : ∀ j Z, Function.Bijective fun f : Z ⟶ M j => (s j).map (F.map f) ≫ θ j) {Y : L}
    {w : ∀ j, (s j).obj Y ⟶ O}
    (hw : ∀ Z, Function.Bijective fun (f : Z ⟶ Y) j => (s j).map f ≫ w j) :
    ∃ τ : F.obj (⨁ M) ⟶ Y, ∀ Z, Function.Bijective fun f : Z ⟶ ⨁ M => F.map f ≫ τ := by
  obtain ⟨τ, hτ⟩ := (hw (F.obj (⨁ M))).2 fun j => (s j).map (F.map (biproduct.π M j)) ≫ θ j
  refine ⟨τ, fun Z => (Function.Bijective.of_comp_iff' (hw (F.obj Z)) _).1 ?_⟩
  have h : Function.Bijective fun (f : Z ⟶ ⨁ M) j => f ≫ biproduct.π M j :=
    ⟨fun f g h => biproduct.hom_ext _ _ (congrFun h), fun f => ⟨biproduct.lift f, by simp⟩⟩
  refine (congrArg Function.Bijective (funext fun f => funext fun j => ?_)).mp
    ((Function.Bijective.piMap fun j => hθ j Z).comp h)
  have h₁ := congrFun hτ j
  dsimp only at h₁
  simp [h₁]

/-- **Splittings of the identity go to direct images.** -/
theorem exists_splitting_of_couniversal [Fintype ι] [Preadditive L] [F.Additive] {B : Type*}
    [Category* B] [Preadditive B] {E : B ⥤ L} [E.Additive] {O R : B} {i : O ⟶ R} {p : R ⟶ O}
    (hip : i ≫ p = 𝟙 O) {W : ι → B} {a : ∀ l, R ⟶ W l} {b : ∀ l, W l ⟶ R}
    (hab : p ≫ i + ∑ l, a l ≫ b l = 𝟙 R) {N M : G} {V : ι → G} {v : F.obj N ⟶ E.obj O}
    (hv : ∀ Z, Function.Bijective fun f : Z ⟶ N => F.map f ≫ v) {τ : F.obj M ⟶ E.obj R}
    (hτ : ∀ Z, Function.Bijective fun f : Z ⟶ M => F.map f ≫ τ)
    {ω : ∀ l, F.obj (V l) ⟶ E.obj (W l)}
    (hω : ∀ l Z, Function.Bijective fun f : Z ⟶ V l => F.map f ≫ ω l) :
    ∃ (g : N ⟶ M) (ρ : M ⟶ N) (α : ∀ l, M ⟶ V l) (β : ∀ l, V l ⟶ M),
      g ≫ ρ = 𝟙 N ∧ ρ ≫ g + ∑ l, α l ≫ β l = 𝟙 M := by
  obtain ⟨g, hg⟩ := (hτ N).2 (v ≫ E.map i)
  obtain ⟨ρ, hρ⟩ := (hv M).2 (τ ≫ E.map p)
  choose α hα using fun l => (hω l M).2 (τ ≫ E.map (a l))
  choose β hβ using fun l => (hτ (V l)).2 (ω l ≫ E.map (b l))
  dsimp only at hg hρ hα hβ
  refine ⟨g, ρ, α, β, (hv N).1 ?_, (hτ M).1 ?_⟩
  · dsimp only
    rw [F.map_comp, Category.assoc, hρ, reassoc_of% hg, ← E.map_comp, hip]
    simp
  · dsimp only
    simp only [F.map_add, F.map_sum, F.map_comp, Preadditive.add_comp, Preadditive.sum_comp,
      Category.assoc, hg, hβ, reassoc_of% hρ, reassoc_of% hα, ← E.map_comp]
    rw [← Preadditive.comp_sum, ← Preadditive.comp_add, ← E.map_sum, ← E.map_add, hab]
    simp

end SatakeTheory.MainEquivalence
