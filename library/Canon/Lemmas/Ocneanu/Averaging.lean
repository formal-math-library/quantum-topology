/-
The averaging homotopy for the third Davydov-Yetter cohomology.
-/
import Canon.Lemmas.Ocneanu.KeyLemma
import Canon.Lemmas.Ocneanu.Sliding
import Canon.Lemmas.Pivotal.Trace
import Canon.Lemmas.SquaredNorm.Decomp
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# Averaging over a frame of simple objects with two-sided duals

`TensorCat.Ocneanu.AveragingData`: a finite frame `S` with two-sided duals `S'` and weights `w`
subject to the link condition.  `AveragingData.slide`: the sliding lemma.
`AveragingData.exists_primitive`: the averaging theorem, the contracting homotopy in degree three
of the complex of first-order changes of the associativity constraint.
-/

namespace TensorCat.Ocneanu

open CategoryTheory MonoidalCategory

universe w v u

/-- A finite family `S` of split, pairwise disjoint objects with two-sided duals `S'`, such
that every object is a direct sum of copies of the `S i` and of copies of the `S' i`, with
weights `w i` that are proportional to the right traces of the identities on linked members:
whenever `S j` maps nontrivially to some `S i ⊗ X` and `s • tr (S i) = t • tr (S j)` then
`w i * s = w j * t`. -/
structure AveragingData (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] where
  /-- the index type -/
  I : Type u
  /-- finiteness -/
  [fintype : Fintype I]
  /-- the members -/
  S : I → C
  /-- the duals -/
  S' : I → C
  /-- first pairings -/
  [pairing : ∀ i, ExactPairing (S i) (S' i)]
  /-- second pairings -/
  [pairing' : ∀ i, ExactPairing (S' i) (S i)]
  frame : SquaredNorm.IsFrame k S
  frame' : SquaredNorm.IsFrame k S'
  decomp : ∀ V : C, Nonempty (SquaredNorm.Decomp S V)
  decomp' : ∀ V : C, Nonempty (SquaredNorm.Decomp S' V)
  /-- the weights -/
  w : I → k
  link : ∀ (i j : I) (X : C) (f : S j ⟶ S i ⊗ X), f ≠ 0 → ∀ s t : k,
    s • Pivotal.rightTrace (S i) (S' i) (𝟙 (S i)) = t • Pivotal.rightTrace (S j) (S' j) (𝟙 (S j)) →
      w i * s = w j * t

section Fam

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (c : Change C)

/-- The family `U ↦ α⁻¹ ≫ a U X Y` of endomorphisms of `U ⊗ (X ⊗ Y)` attached to a change of
the associator. -/
def Change.fam (X Y U : C) : U ⊗ (X ⊗ Y) ⟶ U ⊗ (X ⊗ Y) :=
  (α_ U X Y).inv ≫ c.a U X Y

/-- The family attached to a change of the associator is natural in the first factor. -/
theorem Change.fam_naturality (X Y : C) {U U' : C} (g : U ⟶ U') :
    g ▷ (X ⊗ Y) ≫ c.fam X Y U' = c.fam X Y U ≫ g ▷ (X ⊗ Y) := by
  have h := c.a_naturality g (𝟙 X) (𝟙 Y)
  simp only [tensorHom_id, id_whiskerRight] at h
  rw [Change.fam, Change.fam, associator_inv_naturality_left_assoc, h, Category.assoc]

/-- The family attached to a change of the associator is natural in the last two factors. -/
theorem Change.whiskerLeft_comp_fam (U : C) {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    U ◁ (f ⊗ₘ g) ≫ c.fam X' Y' U = c.fam X Y U ≫ U ◁ (f ⊗ₘ g) := by
  have h := c.a_naturality (𝟙 U) f g
  rw [Change.fam, Change.fam, ← id_tensorHom, associator_inv_naturality_assoc, h, Category.assoc]

end Fam

namespace AveragingData

attribute [local instance] AveragingData.fintype AveragingData.pairing AveragingData.pairing'

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (d : AveragingData k C)

/-- The weighted partial trace over the first tensor factor: for a family
`t U : U ⊗ B ⟶ U ⊗ B'` the morphism `∑ i, w i • ptr_{S i} (t (S i)) : B ⟶ B'`. -/
noncomputable def avg {B B' : C} (t : ∀ U : C, U ⊗ B ⟶ U ⊗ B') : B ⟶ B' :=
  ∑ i, d.w i • Pivotal.leftPartialTrace (d.S i) (d.S' i) (t (d.S i))

/-- The natural endomorphism of the identity functor attached to the weights: the weighted sum
of the left traces of the identities of the members, acting on the left of `B`. -/
noncomputable def zeta (B : C) : B ⟶ B :=
  ∑ i, d.w i • ((λ_ B).inv ≫
    Pivotal.leftTrace (d.S i) (d.S' i) (𝟙 (d.S i)) ▷ B ≫ (λ_ B).hom)

/-- **Sliding lemma.**  For a family `t U : U ⊗ B ⟶ U ⊗ B'` natural in
`U`, the weighted partial trace of `t (S i ⊗ X)` over `S i` is `X ◁` the weighted partial
trace of `t (S j)`. -/
theorem slide (X : C) {B B' : C} (t : ∀ U : C, U ⊗ B ⟶ U ⊗ B')
    (ht : ∀ {U U' : C} (g : U ⟶ U'), g ▷ B ≫ t U' = t U ≫ g ▷ B') :
    d.avg (fun U => (α_ U X B).inv ≫ t (U ⊗ X) ≫ (α_ U X B').hom) = X ◁ d.avg t :=
  sum_smul_leftPartialTrace_tensor d.S d.S' d.frame d.frame' d.w d.link X (fun _ => d.decomp _)
    (fun _ => d.decomp' _) t ht

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- `zeta` is the weighted partial trace of the family of identities. -/
theorem zeta_eq_avg (B : C) : d.zeta B = d.avg (fun U => 𝟙 (U ⊗ B)) := by
  simp only [zeta, avg, Pivotal.leftPartialTrace_id]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The weighted partial trace commutes with composition on the source side. -/
theorem avg_comp_left {B₀ B B' : C} (g : B₀ ⟶ B) (t : ∀ U : C, U ⊗ B ⟶ U ⊗ B') :
    d.avg (fun U => U ◁ g ≫ t U) = g ≫ d.avg t := by
  simp only [avg, Pivotal.leftPartialTrace_comp_left, Preadditive.comp_sum, Linear.comp_smul]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The weighted partial trace commutes with composition on the target side. -/
theorem avg_comp_right {B B' B₁ : C} (t : ∀ U : C, U ⊗ B ⟶ U ⊗ B') (g : B' ⟶ B₁) :
    d.avg (fun U => t U ≫ U ◁ g) = d.avg t ≫ g := by
  simp only [avg, Pivotal.leftPartialTrace_comp_right, Preadditive.sum_comp, Linear.smul_comp]

omit [MonoidalLinear k C] in
/-- The weighted partial trace is additive. -/
theorem avg_add {B B' : C} (s t : ∀ U : C, U ⊗ B ⟶ U ⊗ B') :
    d.avg (fun U => s U + t U) = d.avg s + d.avg t := by
  simp only [avg, Pivotal.leftPartialTrace_add, smul_add, Finset.sum_add_distrib]

/-- The weighted partial trace commutes with right whiskering. -/
theorem avg_whiskerRight {B B' : C} (t : ∀ U : C, U ⊗ B ⟶ U ⊗ B') (Z : C) :
    d.avg (fun U => (α_ U B Z).inv ≫ t U ▷ Z ≫ (α_ U B' Z).hom) = d.avg t ▷ Z := by
  simp only [avg, Pivotal.leftPartialTrace_whiskerRight, sum_whiskerRight,
    MonoidalLinear.smul_whiskerRight]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- `zeta` is natural. -/
theorem zeta_naturality {B B' : C} (f : B ⟶ B') : f ≫ d.zeta B' = d.zeta B ≫ f := by
  simp only [zeta, Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Category.assoc, Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc,
    leftUnitor_inv_naturality_assoc]

/-- `zeta` on a tensor product acts on the left factor. -/
theorem zeta_tensor (X B : C) : d.zeta (X ⊗ B) = d.zeta X ▷ B := by
  simp only [zeta, sum_whiskerRight]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MonoidalLinear.smul_whiskerRight]
  congr 1
  monoidal

/-- `zeta` is balanced: on a tensor product it also acts on the right factor (the sliding
lemma for the identity family). -/
theorem zeta_tensor' (X B : C) : d.zeta (X ⊗ B) = X ◁ d.zeta B := by
  rw [zeta_eq_avg, zeta_eq_avg, ← d.slide X (fun U => 𝟙 (U ⊗ B)) (fun g => by simp)]
  congr 1
  funext U
  simp

/-- **Averaging theorem.**  For a change `c` of the constraints satisfying
the linearised pentagon identity, the weighted partial traces
`m X Y = ∑ i, w i • ptr_{S i} (α⁻¹ ≫ a (S i) X Y)` form a natural family with
`m X Y ▷ Z ≫ α + m (X ⊗ Y) Z ≫ α + ζ ≫ a X Y Z = α ≫ X ◁ m Y Z + α ≫ m X (Y ⊗ Z)`. -/
theorem exists_primitive (c : Change C)
    (hc : ∀ W X Y Z : C,
      c.a W X Y ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom +
        (α_ W X Y).hom ▷ Z ≫ c.a W (X ⊗ Y) Z ≫ W ◁ (α_ X Y Z).hom +
        (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ c.a X Y Z =
      c.a (W ⊗ X) Y Z ≫ (α_ W X (Y ⊗ Z)).hom + (α_ (W ⊗ X) Y Z).hom ≫ c.a W X (Y ⊗ Z)) :
    ∃ m : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y,
      (∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
        (f ⊗ₘ g) ≫ m Y₁ Y₂ = m X₁ X₂ ≫ (f ⊗ₘ g)) ∧
      ∀ X Y Z : C,
        m X Y ▷ Z ≫ (α_ X Y Z).hom + m (X ⊗ Y) Z ≫ (α_ X Y Z).hom +
            d.zeta ((X ⊗ Y) ⊗ Z) ≫ c.a X Y Z =
          (α_ X Y Z).hom ≫ X ◁ m Y Z + (α_ X Y Z).hom ≫ m X (Y ⊗ Z) := by
  refine ⟨fun X Y => d.avg (c.fam X Y), fun {X₁ X₂ Y₁ Y₂} f g => ?_, fun X Y Z => ?_⟩
  · rw [← d.avg_comp_left, ← d.avg_comp_right]
    congr 1
    funext U
    exact c.whiskerLeft_comp_fam U f g
  · -- the five terms are the weighted partial traces of the five terms of the linearised
    -- pentagon at `(U, X, Y, Z)`, precomposed with `α⁻¹ ≫ α⁻¹ ▷ Z`
    have hp : ∀ U : C, (α_ U (X ⊗ Y) Z).inv ≫ (α_ U X Y).inv ▷ Z =
        U ◁ (α_ X Y Z).hom ≫ (α_ U X (Y ⊗ Z)).inv ≫ (α_ (U ⊗ X) Y Z).inv := fun U => by
      rw [← pentagon_inv]; simp
    have h1 : d.avg (c.fam X Y) ▷ Z ≫ (α_ X Y Z).hom =
        d.avg (fun U => ((α_ U (X ⊗ Y) Z).inv ≫ (α_ U X Y).inv ▷ Z) ≫
          c.a U X Y ▷ Z ≫ (α_ U (X ⊗ Y) Z).hom ≫ U ◁ (α_ X Y Z).hom) := by
      rw [← d.avg_whiskerRight, ← d.avg_comp_right]
      congr 1
      funext U
      simp [Change.fam]
    have h2 : d.avg (c.fam (X ⊗ Y) Z) ≫ (α_ X Y Z).hom =
        d.avg (fun U => ((α_ U (X ⊗ Y) Z).inv ≫ (α_ U X Y).inv ▷ Z) ≫
          (α_ U X Y).hom ▷ Z ≫ c.a U (X ⊗ Y) Z ≫ U ◁ (α_ X Y Z).hom) := by
      rw [← d.avg_comp_right]
      congr 1
      funext U
      simp [Change.fam]
    have h3 : d.zeta ((X ⊗ Y) ⊗ Z) ≫ c.a X Y Z =
        d.avg (fun U => ((α_ U (X ⊗ Y) Z).inv ≫ (α_ U X Y).inv ▷ Z) ≫
          (α_ U X Y).hom ▷ Z ≫ (α_ U (X ⊗ Y) Z).hom ≫ U ◁ c.a X Y Z) := by
      rw [zeta_eq_avg, ← d.avg_comp_right]
      congr 1
      funext U
      simp
    have h4 : (α_ X Y Z).hom ≫ X ◁ d.avg (c.fam Y Z) =
        d.avg (fun U => ((α_ U (X ⊗ Y) Z).inv ≫ (α_ U X Y).inv ▷ Z) ≫
          c.a (U ⊗ X) Y Z ≫ (α_ U X (Y ⊗ Z)).hom) := by
      rw [← d.slide X (c.fam Y Z) (fun g => c.fam_naturality Y Z g), ← d.avg_comp_left]
      congr 1
      funext U
      rw [hp]
      simp [Change.fam]
    have h5 : (α_ X Y Z).hom ≫ d.avg (c.fam X (Y ⊗ Z)) =
        d.avg (fun U => ((α_ U (X ⊗ Y) Z).inv ≫ (α_ U X Y).inv ▷ Z) ≫
          (α_ (U ⊗ X) Y Z).hom ≫ c.a U X (Y ⊗ Z)) := by
      rw [← d.avg_comp_left]
      congr 1
      funext U
      rw [hp]
      simp [Change.fam]
    rw [h1, h2, h3, h4, h5, ← d.avg_add, ← d.avg_add, ← d.avg_add]
    congr 1
    funext U
    rw [← Preadditive.comp_add, ← Preadditive.comp_add, ← Preadditive.comp_add, hc U X Y Z]

end AveragingData

end TensorCat.Ocneanu
