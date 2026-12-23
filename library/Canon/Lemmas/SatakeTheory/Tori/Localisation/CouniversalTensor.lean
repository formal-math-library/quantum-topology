import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionFormula
import Canon.Lemmas.SatakeTheory.Tori.Localisation.UniversalCounits

/-!
# Couniversal arrows tensored with values of the functor

Let `F` be a monoidal left adjoint that satisfies the projection formula.  An arrow out of a value
of `F` through which all such arrows factor uniquely keeps this property when it is tensored with a
value of `F`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `SatakeTheory.bijective_whiskerRight_of_couniversal`: couniversal arrows.
* `SatakeTheory.hasUniversalCounit_tensor`: arrows that are universal to another functor as well.
* `SatakeTheory.isUniversalArrowTo_map_tensor`: universal arrows with an extra factor, restricted.
-/

namespace SatakeTheory

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal LanglandsSpectral

variable {B C D : Type*} [Category* B] [Category* C] [Category* D] [MonoidalCategory B]
  [MonoidalCategory C] [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} (adj : F ⊣ G)

include adj in
/-- **A couniversal arrow tensored with a value of the functor is couniversal**, by the projection
formula. -/
theorem bijective_whiskerRight_of_couniversal {V : C} {A : D} {θ : F.obj V ⟶ A}
    (hθ : ∀ Z, Function.Bijective fun φ : Z ⟶ V => F.map φ ≫ θ) (P : C)
    [IsIso (adj.projectionMapRight A P)] (Z : C) :
    Function.Bijective fun φ : Z ⟶ V ⊗ P => F.map φ ≫ δ F V P ≫ θ ▷ F.obj P := by
  have := (isUniversalArrowTo_op_iff adj θ).1 ((isUniversalArrowTo_op_iff_bijective θ).2 hθ)
  refine (isUniversalArrowTo_op_iff_bijective _).1 ((isUniversalArrowTo_op_iff adj _).2 ?_) Z
  have ht : F.map (adj.homEquiv V A θ) ≫ adj.counit.app A = θ :=
    (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  have h : adj.homEquiv (V ⊗ P) (A ⊗ F.obj P) (δ F V P ≫ θ ▷ F.obj P) =
      adj.homEquiv V A θ ▷ P ≫ adj.projectionMapRight A P := by
    rw [Adjunction.projectionMapRight, ← adj.homEquiv_naturality_left, ← δ_natural_left_assoc]
    exact congrArg (fun x => adj.homEquiv _ _ (δ F V P ≫ x))
      ((congrArg (· ▷ F.obj P) ht).symm.trans (comp_whiskerRight _ _ _))
  rw [h]
  infer_instance

include adj in
/-- **Universal counits of tensor products** with an object whose value is also one of the left
adjoint. -/
theorem hasUniversalCounit_tensor {Q : B ⥤ D} [Q.Monoidal] {V : C} {M : D} (x : F.obj V ≅ M)
    {E K : B} {θ : M ⟶ Q.obj E}
    (hθ : ∀ Z, Function.Bijective fun φ : Z ⟶ V => F.map φ ≫ x.hom ≫ θ)
    (hu : Q.IsUniversalArrowTo (θ ▷ Q.obj K ≫ μ Q E K)) {P : C} (e : F.obj P ≅ Q.obj K)
    [IsIso (adj.projectionMapRight (Q.obj E) P)] : HasUniversalCounit F Q (E ⊗ K) := by
  let i : Q.obj E ⊗ F.obj P ≅ Q.obj (E ⊗ K) := whiskerLeftIso _ e ≪≫ Functor.Monoidal.μIso Q E K
  refine ⟨V ⊗ P, (δ F V P ≫ (x.hom ≫ θ) ▷ F.obj P) ≫ i.hom,
    bijective_map_comp_iso (bijective_whiskerRight_of_couniversal adj hθ P) _, ?_⟩
  have h : (δ F V P ≫ (x.hom ≫ θ) ▷ F.obj P) ≫ i.hom =
      (δ F V P ≫ (x.hom ⊗ₘ e.hom)) ≫ θ ▷ Q.obj K ≫ μ Q E K := by
    simp [i, whisker_exchange_assoc, tensorHom_def]
  rw [h]
  exact (Functor.IsUniversalArrowTo.precomp_iff _ _).2 hu

/-- **Universal arrows with an extra factor pass along a monoidal functor** that is bijective on the
maps from their source to values. -/
theorem isUniversalArrowTo_map_tensor {F : B ⥤ C} [F.Monoidal] {G : C ⥤ D} [G.Monoidal] {M : C}
    {R K : B} {v : M ⟶ F.obj R} (hv : F.IsUniversalArrowTo (v ▷ F.obj K ≫ μ F R K))
    (hG : ∀ N, Function.Bijective (G.map : (M ⊗ F.obj K ⟶ F.obj N) → _)) :
    (F ⋙ G).IsUniversalArrowTo (G.map v ▷ (F ⋙ G).obj K ≫ μ (F ⋙ G) R K) := by
  have h : G.map v ▷ (F ⋙ G).obj K ≫ μ (F ⋙ G) R K =
      μ G M (F.obj K) ≫ G.map (v ▷ F.obj K ≫ μ F R K) := by
    simp [Functor.LaxMonoidal.comp_μ]
  rw [h]
  refine (Functor.IsUniversalArrowTo.precomp_iff _ _).2 fun N => ?_
  have h' := (hG N).comp (hv N)
  exact (congrArg Function.Bijective (funext fun φ => G.map_comp _ _)).mp h'

end SatakeTheory
