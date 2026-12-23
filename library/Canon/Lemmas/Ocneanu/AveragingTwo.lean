/-
The averaging homotopy in degree two: first-order changes of a tensor structure on the identity
functor of a multifusion category.
-/
import Canon.Lemmas.Ocneanu.MonoidalGauge
import Canon.Lemmas.Ocneanu.Weights

/-!
# Vanishing of the second cohomology of the identity functor

A natural family `n X Y : X ⊗ Y ⟶ X ⊗ Y` with
`n X Y ▷ Z ≫ α + n (X ⊗ Y) Z ≫ α = α ≫ X ◁ n Y Z + α ≫ n X (Y ⊗ Z)` is a first-order change of
a tensor structure on the identity functor: a 2-cocycle.  In a multifusion category over an
algebraically closed field of characteristic zero every 2-cocycle is the coboundary of a natural
endomorphism of the identity functor.

## Main results

* `TensorCat.Ocneanu.AveragingData.exists_primitive_two`: the averaging theorem in degree two,
  for a frame of simple objects with weights.
* `TensorCat.Ocneanu.exists_natEnd_of_twoCocycle`: a 2-cocycle is
  `η X ▷ Y + X ◁ η Y - η (X ⊗ Y)` for a natural family `η X : X ⟶ X`.
* `TensorCat.Ocneanu.Gauge.twoCocycle_of_forall_out`: the 2-cocycle identity at the
  representatives of the classes of simple objects gives it at all objects.
* `TensorCat.Ocneanu.exists_end_of_twoCocycle`: the form used for the tangent space of the
  tensor structures on the identity functor.
-/

namespace TensorCat.Ocneanu

open CategoryTheory MonoidalCategory

universe w v u

namespace AveragingData

attribute [local instance] AveragingData.fintype AveragingData.pairing AveragingData.pairing'

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (d : AveragingData k C)

/-- **Averaging in degree two.**  For a natural family `n` satisfying the 2-cocycle identity the
weighted partial traces `η Y = ∑ i, w i • ptr_{S i} (n (S i) Y)` form a natural family with
`η X ▷ Y + X ◁ η Y = ζ ≫ n X Y + η (X ⊗ Y)`: the four terms are the weighted partial traces of
the four terms of the 2-cocycle identity at `(U, X, Y)`, conjugated by the associator. -/
theorem exists_primitive_two (n : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    (hn : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      (f ⊗ₘ g) ≫ n Y₁ Y₂ = n X₁ X₂ ≫ (f ⊗ₘ g))
    (hc : ∀ X Y Z : C,
      n X Y ▷ Z ≫ (α_ X Y Z).hom + n (X ⊗ Y) Z ≫ (α_ X Y Z).hom =
        (α_ X Y Z).hom ≫ X ◁ n Y Z + (α_ X Y Z).hom ≫ n X (Y ⊗ Z)) :
    ∃ η : ∀ X : C, X ⟶ X, (∀ {X Y : C} (f : X ⟶ Y), f ≫ η Y = η X ≫ f) ∧
      ∀ X Y : C, η X ▷ Y + X ◁ η Y = d.zeta (X ⊗ Y) ≫ n X Y + η (X ⊗ Y) := by
  have hnat : ∀ (Y : C) {U U' : C} (g : U ⟶ U'), g ▷ Y ≫ n U' Y = n U Y ≫ g ▷ Y := by
    intro Y U U' g
    have := hn g (𝟙 Y)
    simpa only [tensorHom_id] using this
  have hnat' : ∀ (U : C) {Y Y' : C} (g : Y ⟶ Y'), U ◁ g ≫ n U Y' = n U Y ≫ U ◁ g := by
    intro U Y Y' g
    have := hn (𝟙 U) g
    simpa only [id_tensorHom] using this
  refine ⟨fun Y => d.avg (fun U => n U Y), fun {X Y} f => ?_, fun X Y => ?_⟩
  · rw [← d.avg_comp_left, ← d.avg_comp_right]
    congr 1
    funext U
    exact hnat' U f
  · have h1 : d.avg (fun U => n U X) ▷ Y =
        d.avg (fun U => (α_ U X Y).inv ≫ n U X ▷ Y ≫ (α_ U X Y).hom) :=
      (d.avg_whiskerRight (fun U => n U X) Y).symm
    have h2 : X ◁ d.avg (fun U => n U Y) =
        d.avg (fun U => (α_ U X Y).inv ≫ n (U ⊗ X) Y ≫ (α_ U X Y).hom) :=
      (d.slide X (fun U => n U Y) (fun g => hnat Y g)).symm
    have h3 : d.zeta (X ⊗ Y) ≫ n X Y = d.avg (fun U => U ◁ n X Y) := by
      rw [zeta_eq_avg, ← d.avg_comp_right]
      congr 1
      funext U
      simp
    rw [h1, h2, h3, ← d.avg_add, ← d.avg_add]
    congr 1
    funext U
    rw [← Preadditive.comp_add, hc U X Y, Preadditive.comp_add, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id_assoc]

end AveragingData

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- **Vanishing of the second cohomology of the identity functor.**  In a multifusion category
over an algebraically closed field of characteristic zero every natural family
`n X Y : X ⊗ Y ⟶ X ⊗ Y` satisfying the 2-cocycle identity is the coboundary
`η X ▷ Y + X ◁ η Y - η (X ⊗ Y)` of a natural family `η X : X ⟶ X`. -/
theorem exists_natEnd_of_twoCocycle (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    [Linear k C] [MonoidalPreadditive C] [IsMultifusion k C] (n : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    (hn : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      (f ⊗ₘ g) ≫ n Y₁ Y₂ = n X₁ X₂ ≫ (f ⊗ₘ g))
    (hc : ∀ X Y Z : C,
      n X Y ▷ Z ≫ (α_ X Y Z).hom + n (X ⊗ Y) Z ≫ (α_ X Y Z).hom =
        (α_ X Y Z).hom ≫ X ◁ n Y Z + (α_ X Y Z).hom ≫ n X (Y ⊗ Z)) :
    ∃ η : ∀ X : C, X ⟶ X, (∀ {X Y : C} (f : X ⟶ Y), f ≫ η Y = η X ≫ f) ∧
      ∀ X Y : C, n X Y = η X ▷ Y + X ◁ η Y - η (X ⊗ Y) := by
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  obtain ⟨d, hd⟩ := exists_averagingData k C
  obtain ⟨η, hη, h⟩ := d.exists_primitive_two n hn hc
  have := hd
  have hinv : ∀ {B B' : C} (f : B ⟶ B'), f ≫ inv (d.zeta B') = inv (d.zeta B) ≫ f := by
    intro B B' f
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, d.zeta_naturality]
  refine ⟨fun X => inv (d.zeta X) ≫ η X, fun {X Y} f => ?_, fun X Y => ?_⟩
  · rw [reassoc_of% (hinv f), hη, Category.assoc]
  · have e1 : inv (d.zeta (X ⊗ Y)) = inv (d.zeta X) ▷ Y := by
      refine IsIso.inv_eq_of_hom_inv_id ?_
      rw [d.zeta_tensor, ← comp_whiskerRight, IsIso.hom_inv_id, id_whiskerRight]
    have e2 : inv (d.zeta (X ⊗ Y)) = X ◁ inv (d.zeta Y) := by
      refine IsIso.inv_eq_of_hom_inv_id ?_
      rw [d.zeta_tensor', ← MonoidalCategory.whiskerLeft_comp, IsIso.hom_inv_id,
        MonoidalCategory.whiskerLeft_id]
    have h' := congrArg (fun t => inv (d.zeta (X ⊗ Y)) ≫ t) (h X Y)
    simp only [Preadditive.comp_add, IsIso.inv_hom_id_assoc] at h'
    rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, ← e1, ← e2, h']
    abel

/-- In a semisimple locally finite category a gauge that satisfies the 2-cocycle identity at the
representatives of the classes of simple objects satisfies it at all objects: the two sides are
natural in the three variables. -/
theorem Gauge.twoCocycle_of_forall_out (k : Type w) [Field k] [Linear k C]
    [IsLocallyFinite k C] [MonoidalPreadditive C] [IsSemisimple C] (n : Gauge C)
    (hcoc : ∀ a b c : SimpleClass C,
      n.m a.out b.out ▷ c.out ≫ (α_ a.out b.out c.out).hom +
          n.m (a.out ⊗ b.out) c.out ≫ (α_ a.out b.out c.out).hom =
        (α_ a.out b.out c.out).hom ≫ a.out ◁ n.m b.out c.out +
          (α_ a.out b.out c.out).hom ≫ n.m a.out (b.out ⊗ c.out)) (X Y Z : C) :
    n.m X Y ▷ Z ≫ (α_ X Y Z).hom + n.m (X ⊗ Y) Z ≫ (α_ X Y Z).hom =
      (α_ X Y Z).hom ≫ X ◁ n.m Y Z + (α_ X Y Z).hom ≫ n.m X (Y ⊗ Z) := by
  refine eq_of_forall_out₃ k
    (fun P Q R => n.m P Q ▷ R ≫ (α_ P Q R).hom + n.m (P ⊗ Q) R ≫ (α_ P Q R).hom)
    (fun P Q R => (α_ P Q R).hom ≫ P ◁ n.m Q R + (α_ P Q R).hom ≫ n.m P (Q ⊗ R))
    (fun f₁ f₂ f₃ => ?_) (fun f₁ f₂ f₃ => ?_) hcoc X Y Z
  · simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    rw [reassoc_of% (n.tensorHom_comp_m_whiskerRight f₁ f₂ f₃), associator_naturality,
      reassoc_of% (n.m_naturality (f₁ ⊗ₘ f₂) f₃), associator_naturality]
  · simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    rw [associator_naturality_assoc, associator_naturality_assoc,
      n.tensorHom_comp_whiskerLeft_m f₁ f₂ f₃, n.m_naturality f₁ (f₂ ⊗ₘ f₃)]

/-- **The tangent vectors of the tensor structures on the identity functor.**  In a multifusion
category over an algebraically closed field of characteristic zero a gauge `n` that satisfies the
2-cocycle identity at the representatives of the classes of simple objects is the coboundary of
an endomorphism `η` of the identity functor:
`n.m X Y = η (X ⊗ Y) - η X ▷ Y - X ◁ η Y`, with `η X` the component `idApp η X`. -/
theorem exists_end_of_twoCocycle (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [Linear k C]
    [MonoidalPreadditive C] [IsMultifusion k C] (n : Gauge C)
    (hcoc : ∀ a b c : SimpleClass C,
      n.m a.out b.out ▷ c.out ≫ (α_ a.out b.out c.out).hom +
          n.m (a.out ⊗ b.out) c.out ≫ (α_ a.out b.out c.out).hom =
        (α_ a.out b.out c.out).hom ≫ a.out ◁ n.m b.out c.out +
          (α_ a.out b.out c.out).hom ≫ n.m a.out (b.out ⊗ c.out)) :
    ∃ η : End (𝟭 C), ∀ X Y : C, n.m X Y = idApp η (X ⊗ Y) - idApp η X ▷ Y - X ◁ idApp η Y := by
  have hss : IsSemisimple C := IsMultifusion.toIsSemisimple (k := k)
  obtain ⟨η, hη, h⟩ := exists_natEnd_of_twoCocycle k n.m n.m_naturality
    (n.twoCocycle_of_forall_out k hcoc)
  refine ⟨{ app := fun X => -η X, naturality := fun X Y f => ?_ }, fun X Y => ?_⟩
  · simp only [Functor.id_obj, Functor.id_map, Preadditive.comp_neg, Preadditive.neg_comp, hη f]
  · have h1 : (-η X) ▷ Y = -(η X ▷ Y) := (tensorRight Y).map_neg
    have h2 : X ◁ (-η Y) = -(X ◁ η Y) := (tensorLeft X).map_neg
    change n.m X Y = -η (X ⊗ Y) - (-η X) ▷ Y - X ◁ (-η Y)
    rw [h X Y, h1, h2]
    abel

end TensorCat.Ocneanu
