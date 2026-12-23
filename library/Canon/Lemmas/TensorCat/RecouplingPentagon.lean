/-
The pentagon equation for the coefficients of a recoupling rule in a linear monoidal category.
-/
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# The pentagon equation of recoupling coefficients

Let `V` be a family of objects of a linear monoidal category and `B` a family of morphisms
`V_c ⟶ V_a ⊗ V_b`, indexed by types `ι a b c`.  Suppose that the composites
`V_l ⟶ V_n ⊗ V_k ⟶ (V_i ⊗ V_j) ⊗ V_k`, followed by the associativity isomorphism, are
combinations, with coefficients `W`, of the composites `V_l ⟶ V_i ⊗ V_m ⟶ V_i ⊗ (V_j ⊗ V_k)`
(the recoupling rule), and that the composites of the second kind have coordinates.  Then the
coefficients `W` solve the pentagon equation: the two ways to rebracket a fourfold product,
which agree by the pentagon axiom, are compared coefficient by coefficient.

* `TensorCat.sum_sum_smul_map_comp_whiskerLeft`, `TensorCat.sum_sum_mul_map_comp_whiskerLeft`:
  the value of a coordinate map on a combination of composites.
* `TensorCat.pentagon_of_recoupling`: the pentagon equation.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {k : Type*} [CommRing k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {I : Type*} [Fintype I] (V : I → C) {ι : I → I → I → Type*} [∀ a b c, Fintype (ι a b c)]
  (B : ∀ a b c, ι a b c → (V c ⟶ V a ⊗ V b))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A coordinate map `φ` of `C'`, from the morphisms `V_p ⟶ V_a ⊗ Y` to the morphisms
`V_h ⟶ Y`, on a combination of composites `C'' ≫ (V_a ◁ u)`: the result is the combination of
the morphisms `u` that stand behind `C'`. -/
theorem sum_sum_smul_map_comp_whiskerLeft {a p h : I} {Y : C} [DecidableEq (ι a h p)]
    {C' : ι a h p} {φ : (V p ⟶ V a ⊗ Y) →ₗ[k] (V h ⟶ Y)}
    (h1 : ∀ (C'' : ι a h p) (u : V h ⟶ Y), φ (B a h p C'' ≫ V a ◁ u) = if C'' = C' then u else 0)
    (h2 : ∀ h', h' ≠ h → ∀ (C'' : ι a h' p) (u : V h' ⟶ Y), φ (B a h' p C'' ≫ V a ◁ u) = 0)
    {J : I → Type*} [∀ h', Fintype (J h')] (w : ∀ h', ι a h' p → J h' → k)
    (u : ∀ h', J h' → (V h' ⟶ Y)) :
    ∑ h', ∑ x : ι a h' p × J h', w h' x.1 x.2 • φ (B a h' p x.1 ≫ V a ◁ u h' x.2) =
      ∑ j : J h, w h C' j • u h j := by
  rw [Finset.sum_eq_single h]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single C']
    · exact Finset.sum_congr rfl fun j _ => by rw [h1, if_pos rfl]
    · intro C'' _ hC
      exact Finset.sum_eq_zero fun j _ => by rw [h1, if_neg hC, smul_zero]
    · intro hC
      exact absurd (Finset.mem_univ _) hC
  · intro h' _ hh'
    exact Finset.sum_eq_zero fun x _ => by rw [h2 h' hh', smul_zero]
  · intro hh
    exact absurd (Finset.mem_univ _) hh

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A scalar coordinate `φ` of the pair `(C', D)`, on the morphisms
`V_{i₄} ⟶ V_{i₁} ⊗ (V_{i₂} ⊗ V_{i₃})`, on a combination of the composites
`C'' ≫ (V_{i₁} ◁ D'')`: the result is the coefficient of the pair `(C', D)`. -/
theorem sum_sum_mul_map_comp_whiskerLeft {i₁ i₂ i₃ i₄ m : I} [DecidableEq (ι i₁ m i₄)]
    [DecidableEq (ι i₂ i₃ m)] {C' : ι i₁ m i₄} {D : ι i₂ i₃ m}
    {φ : (V i₄ ⟶ V i₁ ⊗ (V i₂ ⊗ V i₃)) →ₗ[k] k}
    (h1 : ∀ (C'' : ι i₁ m i₄) (D'' : ι i₂ i₃ m),
      φ (B i₁ m i₄ C'' ≫ V i₁ ◁ B i₂ i₃ m D'') = if C'' = C' ∧ D'' = D then 1 else 0)
    (h2 : ∀ m', m' ≠ m → ∀ (C'' : ι i₁ m' i₄) (D'' : ι i₂ i₃ m'),
      φ (B i₁ m' i₄ C'' ≫ V i₁ ◁ B i₂ i₃ m' D'') = 0)
    (w : ∀ m', ι i₁ m' i₄ → ι i₂ i₃ m' → k) :
    ∑ m', ∑ x : ι i₁ m' i₄ × ι i₂ i₃ m',
      w m' x.1 x.2 * φ (B i₁ m' i₄ x.1 ≫ V i₁ ◁ B i₂ i₃ m' x.2) = w m C' D := by
  rw [Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single (C', D)]
    · rw [h1, if_pos ⟨rfl, rfl⟩, mul_one]
    · rintro ⟨C'', D''⟩ _ hx
      rw [h1, if_neg fun hh => hx (Prod.ext hh.1 hh.2), mul_zero]
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · intro m' _ hm'
    exact Finset.sum_eq_zero fun x _ => by rw [h2 m' hm', mul_zero]
  · intro hh
    exact absurd (Finset.mem_univ _) hh

/-- The pentagon equation of recoupling coefficients.  If the morphisms
`A ≫ (B' ▷ V_{i₃}) ≫ α`, for `A : V_{i₄} ⟶ V_n ⊗ V_{i₃}` and `B' : V_n ⟶ V_{i₁} ⊗ V_{i₂}` in the
family `B`, are the combinations with coefficients `W` of the morphisms `C' ≫ (V_{i₁} ◁ D)`,
for `C' : V_{i₄} ⟶ V_{i₁} ⊗ V_m` and `D : V_m ⟶ V_{i₂} ⊗ V_{i₃}` in the family, and the
morphisms of the second kind have coordinates, then `W` solves the pentagon equation. -/
theorem pentagon_of_recoupling
    (W : ∀ i₁ i₂ i₃ i₄ n m, ι n i₃ i₄ → ι i₁ i₂ n → ι i₁ m i₄ → ι i₂ i₃ m → k)
    (tr : ∀ (i₁ i₂ i₃ i₄ n : I) (A : ι n i₃ i₄) (B' : ι i₁ i₂ n),
      B n i₃ i₄ A ≫ B i₁ i₂ n B' ▷ V i₃ ≫ (α_ (V i₁) (V i₂) (V i₃)).hom =
        ∑ m, ∑ x : ι i₁ m i₄ × ι i₂ i₃ m,
          W i₁ i₂ i₃ i₄ n m A B' x.1 x.2 • (B i₁ m i₄ x.1 ≫ V i₁ ◁ B i₂ i₃ m x.2))
    (c₁ : ∀ (a p h : I) (Y : C) [DecidableEq (ι a h p)] (C' : ι a h p),
      ∃ φ : (V p ⟶ V a ⊗ Y) →ₗ[k] (V h ⟶ Y),
        (∀ (C'' : ι a h p) (u : V h ⟶ Y),
          φ (B a h p C'' ≫ V a ◁ u) = if C'' = C' then u else 0) ∧
        ∀ h', h' ≠ h → ∀ (C'' : ι a h' p) (u : V h' ⟶ Y), φ (B a h' p C'' ≫ V a ◁ u) = 0)
    (c₂ : ∀ (i₁ i₂ i₃ i₄ m : I) [DecidableEq (ι i₁ m i₄)] [DecidableEq (ι i₂ i₃ m)]
      (C' : ι i₁ m i₄) (D : ι i₂ i₃ m),
      ∃ φ : (V i₄ ⟶ V i₁ ⊗ (V i₂ ⊗ V i₃)) →ₗ[k] k,
        (∀ (C'' : ι i₁ m i₄) (D'' : ι i₂ i₃ m),
          φ (B i₁ m i₄ C'' ≫ V i₁ ◁ B i₂ i₃ m D'') = if C'' = C' ∧ D'' = D then 1 else 0) ∧
        ∀ m', m' ≠ m → ∀ (C'' : ι i₁ m' i₄) (D'' : ι i₂ i₃ m'),
          φ (B i₁ m' i₄ C'' ≫ V i₁ ◁ B i₂ i₃ m' D'') = 0)
    (a b c d p e f g h : I) (X : ι e d p) (Y : ι f c e) (Z : ι a b f) (C' : ι a h p)
    (D' : ι b g h) (D : ι c d g) :
    ∑ Cm : ι f g p, W f c d p e g X Y Cm D * W a b g p f h Cm Z C' D' =
      ∑ q, ∑ U : ι a q e, ∑ V' : ι b c q, ∑ R : ι q d h,
        W a b c e f q Y Z U V' * W a q d p e h X U C' R * W b c d h q g R V' D' D := by
  classical
  -- the path through `V_a ⊗ V_b ⊗ (V_c ⊗ V_d)`
  have hL : B e d p X ≫ B f c e Y ▷ V d ≫ (B a b f Z ▷ V c) ▷ V d ≫
      (α_ (V a ⊗ V b) (V c) (V d)).hom ≫ (α_ (V a) (V b) (V c ⊗ V d)).hom =
      ∑ g', ∑ x : ι f g' p × ι c d g', W f c d p e g' X Y x.1 x.2 •
        ∑ h', ∑ y : ι a h' p × ι b g' h', W a b g' p f h' x.1 Z y.1 y.2 •
          (B a h' p y.1 ≫ V a ◁ (B b g' h' y.2 ≫ V b ◁ B c d g' x.2)) := by
    calc B e d p X ≫ B f c e Y ▷ V d ≫ (B a b f Z ▷ V c) ▷ V d ≫
          (α_ (V a ⊗ V b) (V c) (V d)).hom ≫ (α_ (V a) (V b) (V c ⊗ V d)).hom
        = (B e d p X ≫ B f c e Y ▷ V d ≫ (α_ (V f) (V c) (V d)).hom) ≫
            B a b f Z ▷ (V c ⊗ V d) ≫ (α_ (V a) (V b) (V c ⊗ V d)).hom := by
          rw [associator_naturality_left_assoc]
          simp only [Category.assoc]
      _ = ∑ g', ∑ x : ι f g' p × ι c d g', W f c d p e g' X Y x.1 x.2 •
            ((B f g' p x.1 ≫ B a b f Z ▷ V g' ≫ (α_ (V a) (V b) (V g')).hom) ≫
              V a ◁ V b ◁ B c d g' x.2) := by
          rw [tr, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun g' _ => ?_
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Linear.smul_comp, Category.assoc, whisker_exchange_assoc,
            associator_naturality_right]
          simp only [Category.assoc]
      _ = _ := by
          refine Finset.sum_congr rfl fun g' _ => Finset.sum_congr rfl fun x _ => ?_
          rw [tr, Preadditive.sum_comp]
          refine congrArg _ (Finset.sum_congr rfl fun h' _ => ?_)
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Linear.smul_comp, Category.assoc, ← whiskerLeft_comp]
  -- the path through `V_a ⊗ (V_b ⊗ V_c) ⊗ V_d`
  have hR : B e d p X ≫ B f c e Y ▷ V d ≫ (B a b f Z ▷ V c) ▷ V d ≫
      (α_ (V a) (V b) (V c)).hom ▷ V d ≫ (α_ (V a) (V b ⊗ V c) (V d)).hom ≫
        V a ◁ (α_ (V b) (V c) (V d)).hom =
      ∑ q, ∑ x : ι a q e × ι b c q, W a b c e f q Y Z x.1 x.2 •
        ∑ h', ∑ y : ι a h' p × ι q d h', W a q d p e h' X x.1 y.1 y.2 •
          (B a h' p y.1 ≫ V a ◁ (B q d h' y.2 ≫ B b c q x.2 ▷ V d ≫
            (α_ (V b) (V c) (V d)).hom)) := by
    calc B e d p X ≫ B f c e Y ▷ V d ≫ (B a b f Z ▷ V c) ▷ V d ≫
          (α_ (V a) (V b) (V c)).hom ▷ V d ≫ (α_ (V a) (V b ⊗ V c) (V d)).hom ≫
            V a ◁ (α_ (V b) (V c) (V d)).hom
        = B e d p X ≫ (B f c e Y ≫ B a b f Z ▷ V c ≫ (α_ (V a) (V b) (V c)).hom) ▷ V d ≫
            (α_ (V a) (V b ⊗ V c) (V d)).hom ≫ V a ◁ (α_ (V b) (V c) (V d)).hom := by
          simp only [comp_whiskerRight, Category.assoc]
      _ = ∑ q, ∑ x : ι a q e × ι b c q, W a b c e f q Y Z x.1 x.2 •
            ((B e d p X ≫ B a q e x.1 ▷ V d ≫ (α_ (V a) (V q) (V d)).hom) ≫
              V a ◁ (B b c q x.2 ▷ V d ≫ (α_ (V b) (V c) (V d)).hom)) := by
          rw [tr, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
            comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
            ← whiskerLeft_comp]
          simp only [Category.assoc]
      _ = _ := by
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x _ => ?_
          rw [tr, Preadditive.sum_comp]
          refine congrArg _ (Finset.sum_congr rfl fun h' _ => ?_)
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Linear.smul_comp, Category.assoc, ← whiskerLeft_comp]
  -- the two paths agree by the pentagon axiom
  rw [← pentagon, hR] at hL
  -- coordinates of `C'`
  obtain ⟨φ₁, h11, h12⟩ := c₁ a p h (V b ⊗ (V c ⊗ V d)) C'
  have key₁ : ∑ q, ∑ x : ι a q e × ι b c q, W a b c e f q Y Z x.1 x.2 •
        ∑ R : ι q d h, W a q d p e h X x.1 C' R •
          (B q d h R ≫ B b c q x.2 ▷ V d ≫ (α_ (V b) (V c) (V d)).hom) =
      ∑ g', ∑ x : ι f g' p × ι c d g', W f c d p e g' X Y x.1 x.2 •
        ∑ D₁ : ι b g' h, W a b g' p f h x.1 Z C' D₁ • (B b g' h D₁ ≫ V b ◁ B c d g' x.2) := by
    have h₁ := congrArg φ₁ hL
    simp only [map_sum, map_smul] at h₁
    refine (Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x _ => congrArg _ ?_).trans
      (h₁.trans (Finset.sum_congr rfl fun g' _ => Finset.sum_congr rfl fun x _ => congrArg _ ?_))
    · exact (sum_sum_smul_map_comp_whiskerLeft V B h11 h12 (fun h' => W a q d p e h' X x.1)
        (fun h' R => B q d h' R ≫ B b c q x.2 ▷ V d ≫ (α_ (V b) (V c) (V d)).hom)).symm
    · exact sum_sum_smul_map_comp_whiskerLeft V B h11 h12 (fun h' => W a b g' p f h' x.1 Z)
        (fun h' D₁ => B b g' h' D₁ ≫ V b ◁ B c d g' x.2)
  -- coordinates of the pair `(D', D)`
  obtain ⟨φ₂, h21, h22⟩ := c₂ b c d h g D' D
  have hφ₂ : ∀ (q : I) (R : ι q d h) (V' : ι b c q),
      φ₂ (B q d h R ≫ B b c q V' ▷ V d ≫ (α_ (V b) (V c) (V d)).hom) =
        W b c d h q g R V' D' D := fun q R V' => by
    rw [tr]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact sum_sum_mul_map_comp_whiskerLeft V B h21 h22 fun m' => W b c d h q m' R V'
  have key₂ := congrArg φ₂ key₁
  simp only [map_sum, map_smul, smul_eq_mul, hφ₂] at key₂
  have hL₂ : ∑ g', ∑ x : ι f g' p × ι c d g', W f c d p e g' X Y x.1 x.2 *
        ∑ D₁ : ι b g' h, W a b g' p f h x.1 Z C' D₁ * φ₂ (B b g' h D₁ ≫ V b ◁ B c d g' x.2) =
      ∑ Cm : ι f g p, W f c d p e g X Y Cm D * W a b g p f h Cm Z C' D' := by
    refine (Finset.sum_congr rfl fun g' _ => ?_).trans
      (sum_sum_mul_map_comp_whiskerLeft V B h21 h22 fun g' D₁ D₂ =>
        ∑ Cm : ι f g' p, W f c d p e g' X Y Cm D₂ * W a b g' p f h Cm Z C' D₁)
    simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    exact (Finset.sum_congr rfl fun Cm _ => Finset.sum_comm).trans (Finset.sum_comm.trans
      (Finset.sum_congr rfl fun D₁ _ => Finset.sum_comm.trans
        (Finset.sum_congr rfl fun D₂ _ => Finset.sum_congr rfl fun Cm _ =>
          (mul_assoc _ _ _).symm)))
  rw [← hL₂, ← key₂]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V' _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun R _ => (mul_assoc _ _ _).symm

end TensorCat
