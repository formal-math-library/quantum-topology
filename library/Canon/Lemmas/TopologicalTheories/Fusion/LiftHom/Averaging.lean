/-
Averaging 2-morphisms between 1-morphisms of the centre of twisted graded 2-vector spaces.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.PointConjugation
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Averaging over conjugations

When the order of `G` is invertible, the mean of the conjugates of a 2-morphism between
1-morphisms of the centre of `2Vect_G^ω` is compatible with the cells; so a central 2-morphism with
a one-sided inverse has a central one.

* `FarTopology.Fusion.PointConjugation.average`: the projection onto compatible 2-morphisms.
* `FarTopology.Fusion.PointConjugation.exists_retraction`: central retractions.
-/

universe z

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion.PointConjugation

open HigherFusion HigherFusion.GradedTwoVect

variable {k : Type z} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {a a' : GradedTwoVect k G}
  {h : TwoHalfBraiding (monoidal ω hω) a} {h' : TwoHalfBraiding (monoidal ω hω) a'}
  {F H K : TwoHalfBraiding.Hom h h'}

/-- Relations are linear. -/
theorem related_add_smul {X : GradedTwoVect k G} {η η' θ θ' : F.hom ⟶ H.hom} (r : k)
    (h₁ : Related F.cell H.cell X η η') (h₂ : Related F.cell H.cell X θ θ') :
    Related F.cell H.cell X (η + r • θ) (η' + r • θ') := by
  have eR : rightMap₂ (S := (monoidal ω hω).toTensorAssociator) (η + r • θ) X =
      rightMap₂ η X + r • rightMap₂ θ X :=
    (monoidal_isLinear ω hω).map₂_add_smul_left η θ (𝟙 (𝟙 X)) r
  have eL : leftMap₂ (S := (monoidal ω hω).toTensorAssociator) X (η' + r • θ') =
      leftMap₂ X η' + r • leftMap₂ X θ' :=
    (monoidal_isLinear ω hω).map₂_add_smul_right (𝟙 (𝟙 X)) η' θ' r
  unfold Related LegsComm at *
  rw [eR, eL, LocallyLinear.add_whiskerRight (k := k), LocallyLinear.smul_whiskerRight,
    LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.whiskerLeft_smul,
    Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul, h₁, h₂]

/-- Zero is related to zero. -/
theorem related_zero (X : GradedTwoVect k G) :
    Related F.cell H.cell X (0 : F.hom ⟶ H.hom) 0 := by
  have eR : rightMap₂ (S := (monoidal ω hω).toTensorAssociator) (0 : F.hom ⟶ H.hom) X = 0 := by
    ext b c
    exact zero_mul _
  have eL : leftMap₂ (S := (monoidal ω hω).toTensorAssociator) X (0 : F.hom ⟶ H.hom) = 0 := by
    ext b c
    exact mul_zero _
  unfold Related LegsComm
  rw [eR, eL]
  ext b c
  simp [comp_mat, whiskerLeft_mat, whiskerRight_mat]

variable (F H) in
/-- The conjugation at a point, as a linear map. -/
def conj (x : G) : (F.hom ⟶ H.hom) →ₗ[k] (F.hom ⟶ H.hom) :=
  let c := fun η => (existsUnique F H x η).exists.choose
  let hc := fun η => (existsUnique F H x η).exists.choose_spec
  { toFun := c
    map_add' := fun η θ => unique (hc (η + θ))
      (by simpa using related_add_smul 1 (hc η) (hc θ))
    map_smul' := fun r η => unique (hc (r • η))
      (by simpa using related_add_smul r (related_zero (F := F) (H := H) (point x)) (hc η)) }

/-- The conjugate is related. -/
theorem related_conj (x : G) (η : F.hom ⟶ H.hom) :
    Related F.cell H.cell (point x) η (conj F H x η) :=
  (existsUnique F H x η).exists.choose_spec

/-- Conjugation is an action. -/
theorem conj_conj (x y : G) (η : F.hom ⟶ H.hom) :
    conj F H y (conj F H x η) = conj F H (x * y) η :=
  unique (Related.point_mul (related_conj x η) (related_conj y _)) (related_conj _ η)

/-- Conjugation at the unit is trivial. -/
theorem conj_one (η : F.hom ⟶ H.hom) : conj F H 1 η = η :=
  eq_of_related_one (related_conj 1 η)

/-- The compatible 2-morphisms are the fixed ones. -/
theorem cellCompatible_iff_conj {η : F.hom ⟶ H.hom} :
    CellCompatible F.cell H.cell η ↔ ∀ x, conj F H x η = η :=
  ⟨fun h x => unique (related_conj x η) (h (point x)),
    fun h => cellCompatible_of_points fun x => by
      have := related_conj x η
      rwa [h x] at this⟩

/-- Conjugation respects composites. -/
theorem conj_comp (x : G) (η : F.hom ⟶ H.hom) (θ : H.hom ⟶ K.hom) :
    conj F K x (η ≫ θ) = conj F H x η ≫ conj H K x θ :=
  unique (related_conj x _) ((related_conj x η).comp (related_conj x θ))

/-- A conjugate followed by a 2-morphism is a conjugate of the composite with a conjugate. -/
theorem conj_comp_eq (x : G) (η : F.hom ⟶ H.hom) (θ : H.hom ⟶ K.hom) :
    conj F H x η ≫ θ = conj F K x (η ≫ conj H K x⁻¹ θ) := by
  rw [conj_comp (H := H), conj_conj, inv_mul_cancel, conj_one]

variable [Fintype G]

variable (F H) in
/-- The mean of the conjugates. -/
def average : (F.hom ⟶ H.hom) →ₗ[k] (F.hom ⟶ H.hom) :=
  (Fintype.card G : k)⁻¹ • ∑ x : G, conj F H x

/-- The mean, evaluated. -/
theorem average_apply (η : F.hom ⟶ H.hom) :
    average F H η = (Fintype.card G : k)⁻¹ • ∑ x : G, conj F H x η := by
  simp [average]

/-- The mean is compatible. -/
theorem cellCompatible_average (η : F.hom ⟶ H.hom) :
    CellCompatible F.cell H.cell (average F H η) :=
  cellCompatible_iff_conj.2 fun y => by
    rw [average_apply, map_smul, map_sum]
    simp only [conj_conj]
    exact congrArg _ (Fintype.sum_equiv (Equiv.mulRight y) _ _ fun _ => rfl)

/-- The mean passes a compatible 2-morphism on the left. -/
theorem average_comp_left {η : F.hom ⟶ H.hom} (hη : CellCompatible F.cell H.cell η)
    (θ : H.hom ⟶ K.hom) : average F K (η ≫ θ) = η ≫ average H K θ := by
  rw [average_apply, average_apply, Linear.comp_smul, Preadditive.comp_sum]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => by
    rw [conj_comp, cellCompatible_iff_conj.1 hη x])

/-- The mean passes a compatible 2-morphism on the right. -/
theorem average_comp_right (η : F.hom ⟶ H.hom) {θ : H.hom ⟶ K.hom}
    (hθ : CellCompatible H.cell K.cell θ) : average F K (η ≫ θ) = average F H η ≫ θ := by
  rw [average_apply, average_apply, Linear.smul_comp, Preadditive.sum_comp]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => by
    rw [conj_comp, cellCompatible_iff_conj.1 hθ x])

variable (F H) in
/-- The sum of all conjugates is compatible. -/
theorem cellCompatible_sum_conj (θ : F.hom ⟶ H.hom) :
    CellCompatible F.cell H.cell (∑ x, conj F H x θ) :=
  cellCompatible_iff_conj.2 fun y => by
    simp only [map_sum, conj_conj]
    exact Fintype.sum_equiv (Equiv.mulRight y) _ _ fun _ => rfl

/-- The sum of all conjugates of `e ≫ d` followed by `r` is `e` when the conjugates of `d` are
dual to `r`. -/
theorem sum_conj_comp (e : F.hom ⟶ H.hom) (d : H.hom ⟶ K.hom) (r : K.hom ⟶ H.hom)
    (hd : ∀ x : G, conj H K x d ≫ r = if x = 1 then 𝟙 _ else 0) :
    (∑ x : G, conj F K x (e ≫ d)) ≫ r = e := by
  rw [Preadditive.sum_comp]
  refine (Finset.sum_eq_single (1 : G) (fun x _ hx => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans ?_
  · rw [conj_comp, Category.assoc, hd x, if_neg hx, Limits.comp_zero]
  · rw [conj_comp, Category.assoc, hd 1, if_pos rfl, Category.comp_id, conj_one]

/-- The sum of all conjugates of `e ≫ d` followed by `r` is a multiple of `e` when the conjugates
of `d` meet `r` in the indicator of a set of degrees that fix `e`. -/
theorem sum_conj_comp_of_fixed (e : F.hom ⟶ H.hom) (d : H.hom ⟶ K.hom) (r : K.hom ⟶ H.hom)
    (p : G → Prop) (hd : ∀ x : G, conj H K x d ≫ r = if p x then 𝟙 _ else 0)
    (he : ∀ x, p x → conj F H x e = e) :
    (∑ x : G, conj F K x (e ≫ d)) ≫ r = ((Finset.univ.filter p).card : k) • e := by
  rw [Preadditive.sum_comp, Nat.cast_smul_eq_nsmul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conj_comp, Category.assoc, hd x]
  split_ifs with hx
  · rw [Category.comp_id, he x hx]
  · exact Limits.comp_zero

variable (hG : (Fintype.card G : k) ≠ 0)

include hG in
/-- A compatible 2-morphism is its own mean. -/
theorem average_eq_self {η : F.hom ⟶ H.hom} (hη : CellCompatible F.cell H.cell η) :
    average F H η = η := by
  rw [average_apply, Finset.sum_congr rfl fun x _ => cellCompatible_iff_conj.1 hη x,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ hG, one_smul]

include hG in
/-- **A central 2-morphism with a retraction has a central one.** -/
theorem exists_retraction {i : F.hom ⟶ H.hom} (hi : CellCompatible F.cell H.cell i)
    {r : H.hom ⟶ F.hom} (hr : i ≫ r = 𝟙 _) :
    ∃ r', CellCompatible H.cell F.cell r' ∧ i ≫ r' = 𝟙 _ :=
  ⟨average H F r, cellCompatible_average r, by
    rw [← average_comp_left hi, hr, average_eq_self hG (CellCompatible.id _)]⟩

end FarTopology.Fusion.PointConjugation

end
