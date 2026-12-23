/-
Functors that send compact projective generators to compact projective objects send every
compact projective object to one.
-/
import Canon.Lemmas.PrTensor.GeneratorDuals
import Canon.Lemmas.PrTensor.CompactGenerators

/-!
# Compact projective objects under linear functors

* `PrTensorLemmas.isCompactProjective_of_sum_comp_eq_id`: a retract of a finite sum of compact
  projective objects is compact projective.
* `PrTensorLemmas.isCompactProjective_obj_of_generators`: an additive functor that sends the
  members of a generating family to compact projective objects sends every compact
  projective object to one.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits Opposite PrTensor

variable (k : Type u) [Field k]
variable {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
variable {B : Type (u + 1)} [Category.{u} B] [Preadditive B] [Linear k B]

/-- A retract of a finite sum of compact projective objects is compact projective. -/
theorem isCompactProjective_of_sum_comp_eq_id {n : ℕ} (z : Fin n → A)
    (hz : ∀ j, IsCompactProjective k (z j)) {y : A} (s : ∀ j, y ⟶ z j) (p : ∀ j, z j ⟶ y)
    (h : ∑ j, s j ≫ p j = 𝟙 y) : IsCompactProjective k y := by
  let Y := (linearCoyoneda k A).obj (op y)
  let Z := fun j => (linearCoyoneda k A).obj (op (z j))
  let σ : ∀ j, Y ⟶ Z j := fun j => (linearCoyoneda k A).map (p j).op
  let π : ∀ j, Z j ⟶ Y := fun j => (linearCoyoneda k A).map (s j).op
  have key : ∀ X : A, ∑ j, (σ j).app X ≫ (π j).app X = 𝟙 (Y.obj X) := fun X => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    rw [ModuleCat.hom_sum, LinearMap.coe_sum, Finset.sum_apply]
    have hg : ∀ g' : y ⟶ X, ∑ j, s j ≫ p j ≫ g' = g' := fun g' => by
      simp_rw [← Category.assoc, ← Preadditive.sum_comp, h, Category.id_comp]
    exact hg g
  refine ⟨fun {J} _ => ⟨fun {K} => ⟨fun {c} hc => ?_⟩⟩⟩
  have hZ : ∀ j, PreservesColimitsOfSize.{u, u} (Z j) := hz
  let hcj : ∀ j, IsColimit ((Z j).mapCocone c) := fun j => isColimitOfPreserves (Z j) hc
  let t' : ∀ (t : Cocone (K ⋙ Y)) (j : Fin n), Cocone (K ⋙ Z j) := fun t j =>
    { pt := t.pt
      ι := Functor.whiskerLeft K (π j) ≫ t.ι }
  refine ⟨{
    desc := fun t => ∑ j, (σ j).app c.pt ≫ (hcj j).desc (t' t j)
    fac := fun t i => ?_
    uniq := fun t m hm => ?_ }⟩
  · rw [Preadditive.comp_sum]
    have e : ∀ j, (Y.mapCocone c).ι.app i ≫ (σ j).app c.pt ≫ (hcj j).desc (t' t j) =
        ((σ j).app (K.obj i) ≫ (π j).app (K.obj i)) ≫ t.ι.app i := fun j => by
      rw [Functor.mapCocone_ι_app, (σ j).naturality_assoc, Category.assoc]
      congr 1
      exact (hcj j).fac (t' t j) i
    rw [Finset.sum_congr rfl fun j _ => e j, ← Preadditive.sum_comp, key]
    exact Category.id_comp _
  · have e : ∀ j, (hcj j).desc (t' t j) = (π j).app c.pt ≫ m := fun j => by
      refine ((hcj j).uniq (t' t j) ((π j).app c.pt ≫ m) fun i => ?_).symm
      rw [Functor.mapCocone_ι_app, (π j).naturality_assoc]
      congr 1
      exact hm i
    simp_rw [e, ← Category.assoc, ← Preadditive.sum_comp, key]
    exact (Category.id_comp m).symm

/-- An additive functor out of a cocomplete category that sends the members of a family
generating it under colimits to compact projective objects sends every compact projective
object to a compact projective object. -/
theorem isCompactProjective_obj_of_generators [HasColimitsOfSize.{u, u} A] (F : A ⥤ B)
    [F.Additive] {ι : Type u} (G : ι → A)
    (hgen : (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤)
    (h : ∀ i, IsCompactProjective k (F.obj (G i))) {x : A} (hx : IsCompactProjective k x) :
    IsCompactProjective k (F.obj x) := by
  obtain ⟨n, a, s, p, hsp⟩ := exists_retract_biproduct_of_colimitsClosure_eq_top k G hgen x hx
  refine isCompactProjective_of_sum_comp_eq_id k _ (fun j => h (a j)) (fun j => F.map (s j))
    (fun j => F.map (p j)) ?_
  simp_rw [← F.map_comp, ← F.map_sum, hsp, F.map_id]

end PrTensorLemmas
