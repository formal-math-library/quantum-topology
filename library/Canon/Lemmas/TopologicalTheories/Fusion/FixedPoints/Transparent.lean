/-
Central 2-morphisms at a point of the unit come from the source.
-/
import Canon.Lemmas.Bicategory.Presemisimple.SimpleFactor
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.Invisible
import Canon.Lemmas.TopologicalTheories.Fusion.NondegenerateDetection

/-!
# Central 2-morphisms at the unit

Let `A` be an endomorphism of the unit of a nondegenerate braided monoidal 2-category whose only
points are the multiples of a unit `η`, and let `r : K A ⟶ K 1` be a point of its image that sees
all 2-morphisms, `η` followed by `r` being the identity.  Then every central `K f ⟶ K 1` is an
image: the simple summands of `f` that it meets have no monodromy, so are units.

## Main results

* `FarTopology.Fusion.exists_map₂_eq_of_central`: central 2-morphisms at the unit are images.
-/

universe x w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {k : Type x} [Field k] {Z : Type u₁} [Bicategory.{w₁, v₁} Z]
  [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)] {M : Type u₂}
  [Bicategory.{w₂, v₂} M] {MZ : MonoidalBicategory Z} {C : MonoidalBicategory M}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {K : CentralHomomorphism Br C}

omit [∀ a b : Z, Linear k (a ⟶ b)] in
/-- A nonzero morphism out of a simple object of a presemisimple category has a retraction. -/
theorem exists_retraction_of_simple_source {C₀ : Type*} [Category C₀] [Preadditive C₀]
    [IsPresemisimple C₀] {V X : C₀} [Simple V] {ψ : V ⟶ X} (hψ : ψ ≠ 0) :
    ∃ q : X ⟶ V, ψ ≫ q = 𝟙 V := by
  obtain ⟨T, _, p, hp⟩ := IsPresemisimple.exists_comp_simple_ne_zero hψ
  have := IsPresemisimple.isIso_of_simple hp
  exact ⟨p ≫ inv (ψ ≫ p), by rw [← Category.assoc, IsIso.hom_inv_id]⟩

/-- Relative to an object of the centre with no simple compatible endomorphism but the identity,
central 2-morphisms are images. -/
theorem exists_map₂_eq_of_central_obj {a : SyllepticCentre Br} [IsPresemisimple (a.obj ⟶ a.obj)]
    (ha : ∀ f : a ⟶ a, Simple f.1 → Nonempty (f.1 ≅ 𝟙 a.obj)) {A : a.obj ⟶ a.obj}
    {η : 𝟙 a.obj ⟶ A} (hη : ∀ ψ : 𝟙 a.obj ⟶ A, ∃ c : k, ψ = c • η)
    {r : K.map A ⟶ K.map (𝟙 a.obj)} (η_r : K.map₂ η ≫ r = 𝟙 _)
    {f : a.obj ⟶ a.obj} (h₁ : Function.Surjective fun φ : f ⟶ A => K.map₂ φ ≫ r)
    (hinj : ∀ (g : a.obj ⟶ a.obj) y ζ, Transported K r (𝟙 (K.map (𝟙 y))) ζ →
      Function.Injective fun ψ : MZ.tensorHom g (𝟙 y) ⟶ MZ.tensorHom A (𝟙 y) => K.map₂ ψ ≫ ζ)
    {θ : K.map f ⟶ K.map (𝟙 a.obj)}
    (hθ : CellCompatible (K.cell f) (K.cell (𝟙 a.obj)) θ) : ∃ π, K.map₂ π = θ := by
  obtain ⟨φ, rfl⟩ := h₁ θ
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject f
  have hj : ∀ j, ∃ π : S j ⟶ 𝟙 a.obj, π ≫ η = (b.ι j ≫ e.hom) ≫ φ := fun j => by
    by_cases h0 : (b.ι j ≫ e.hom) ≫ φ = 0
    · exact ⟨0, by rw [zero_comp, h0]⟩
    have := hS j
    obtain ⟨q, hq⟩ := exists_retraction_of_simple_source h0
    have hc : CellCompatible (K.cell (S j)) (K.cell (𝟙 a.obj))
        (K.map₂ ((b.ι j ≫ e.hom) ≫ φ) ≫ r) := by
      have h := (K.cell_map₂ (b.ι j ≫ e.hom)).comp hθ
      rwa [← Category.assoc, ← K.map₂_comp] at h
    obtain ⟨i⟩ := ha ⟨S j, isCompatible_of_central_point (SyllepticCentre.isCompatible_id a) _
      hq hc (hinj (S j))⟩ (hS j)
    obtain ⟨c, hc'⟩ := hη (i.inv ≫ (b.ι j ≫ e.hom) ≫ φ)
    refine ⟨c • i.hom, ?_⟩
    rw [Linear.smul_comp, ← Linear.comp_smul, ← hc', Iso.hom_inv_id_assoc]
  choose π hπ using hj
  refine ⟨∑ j, (e.inv ≫ b.π j) ≫ π j, ?_⟩
  have hφ : (∑ j, (e.inv ≫ b.π j) ≫ π j) ≫ η = φ := by
    have ht : e.inv ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.hom = 𝟙 f := by
      rw [IsBilimit.total hb, Category.id_comp, Iso.inv_hom_id]
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc] at ht ⊢
    refine Eq.trans ?_ (Category.id_comp φ)
    rw [← ht, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun j _ => by rw [hπ j]; simp
  show _ = K.map₂ φ ≫ r
  rw [← hφ, K.map₂_comp, Category.assoc, η_r, Category.comp_id]

/-- **Central 2-morphisms at the unit come from the source.** -/
theorem exists_map₂_eq_of_central [IsAlgClosed k] (hnd : IsNondegenerate k Br)
    [IsPresemisimple (MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit)]
    [Simple (𝟙 MZ.tensorUnit.unit)]
    [HasKernels (MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit)]
    {A : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit} {η : 𝟙 _ ⟶ A}
    (hη : ∀ ψ : 𝟙 MZ.tensorUnit.unit ⟶ A, ∃ c : k, ψ = c • η)
    {r : K.map A ⟶ K.map (𝟙 MZ.tensorUnit.unit)} (η_r : K.map₂ η ≫ r = 𝟙 _)
    {f : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit}
    (h₁ : Function.Surjective fun φ : f ⟶ A => K.map₂ φ ≫ r)
    (hinj : ∀ (g : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit) y ζ,
      Transported K r (𝟙 (K.map (𝟙 y))) ζ →
        Function.Injective fun ψ : MZ.tensorHom g (𝟙 y) ⟶ MZ.tensorHom A (𝟙 y) => K.map₂ ψ ≫ ζ)
    {θ : K.map f ⟶ K.map (𝟙 MZ.tensorUnit.unit)}
    (hθ : CellCompatible (K.cell f) (K.cell (𝟙 MZ.tensorUnit.unit)) θ) :
    ∃ π, K.map₂ π = θ := by
  obtain ⟨a, ha₀, ha⟩ := exists_centre_unit_endomorphisms hnd
  revert A
  generalize MZ.tensorUnit.unit = I at *
  subst ha₀
  intro A η hη r η_r h₁ hinj
  exact exists_map₂_eq_of_central_obj ha hη η_r h₁ hinj hθ

end FarTopology.Fusion

end
