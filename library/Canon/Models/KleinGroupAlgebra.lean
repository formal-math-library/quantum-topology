import Canon.Models.PointedFusion
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# A group algebra in a pointed braided category

The lines graded by the Klein group, braided by the bicharacter `(x, y) ↦ (-1) ^ (x₁ y₂)`, form a
braided category that is not symmetric, and the group algebra is a monoid object in it.

* `KleinGroupAlgebra.algebra`: the group algebra.
* `KleinGroupAlgebra.coeff_mul_left`, `KleinGroupAlgebra.coeff_mul_right`: the coefficients of a
  morphism `(U ⊗ A) ⊗ V ⟶ A` that commutes with crossed multiplications from either side.
-/

noncomputable section

namespace KleinGroupAlgebra

open CategoryTheory MonoidalCategory MonObj PointedFusion
open scoped PointedFusion.HMat PointedFusion.GMat

/-- The Klein group. -/
abbrev K : Type := ZMod 2 × ZMod 2

/-- The bicharacter `(-1) ^ (x₁ y₂)`. -/
def form : SignForm K where
  b x y := if x.1 * y.2 = 1 then -1 else 1
  add_left := by decide
  add_right := by decide
  sq := by decide
  two := by decide

/-- The line of degree `g`. -/
abbrev line (g : K) : GMat form := GMat.simpleObj form g

/-- The regular object: one line in every degree. -/
abbrev algebra : GMat form := ⟨⟨K⟩, id⟩

/-- The group algebra. -/
instance monObjAlgebra : MonObj algebra where
  one := GMat.wp (fun _ => (0 : K)) (fun _ => rfl) (fun _ => 1)
  mul := GMat.wp (X := algebra ⊗ algebra) (fun p => ((p.1 + p.2 : K))) (fun _ => rfl) (fun _ => 1)
  one_mul := Subtype.ext (by
    change HMat.kron (HMat.wperm _ _) (𝟙 _) ≫ HMat.wperm _ _ = HMat.perm _
    simp only [HMat.perm_eq_wperm, HMat.id_eq_wperm, HMat.kron_wperm, HMat.wperm_comp]
    exact HMat.wperm_congr (fun p => zero_add _) (fun p => by simp))
  mul_one := Subtype.ext (by
    change HMat.kron (𝟙 _) (HMat.wperm _ _) ≫ HMat.wperm _ _ = HMat.perm _
    simp only [HMat.perm_eq_wperm, HMat.id_eq_wperm, HMat.kron_wperm, HMat.wperm_comp]
    exact HMat.wperm_congr (fun p => add_zero _) (fun p => by simp))
  mul_assoc := Subtype.ext (by
    change HMat.kron (HMat.wperm _ _) (𝟙 _) ≫ HMat.wperm _ _ =
      HMat.perm _ ≫ HMat.kron (𝟙 _) (HMat.wperm _ _) ≫ HMat.wperm _ _
    simp only [HMat.perm_eq_wperm, HMat.id_eq_wperm, HMat.kron_wperm, HMat.wperm_comp]
    exact HMat.wperm_congr (fun p => add_assoc _ _ _) (fun p => by simp))

theorem braiding_inv_val (X Y : GMat form) : (β_ X Y).inv.1 =
    HMat.wperm (X := HMat.tensorObj Y.X X.X) (Y := HMat.tensorObj X.X Y.X) Prod.swap
      (fun p => GMat.bc form (X.deg p.2) (Y.deg p.1)) :=
  rfl

variable {u v : K}

/-- The source of a morphism out of an induced bimodule. -/
abbrev src (u v : K) : GMat form := (line u ⊗ algebra) ⊗ line v

/-- The coefficient of a morphism out of an induced bimodule at a group element. -/
def coeff (f : src u v ⟶ algebra) (a : K) : ℂ :=
  f.1 ((PUnit.unit, a), PUnit.unit) (u + a + v : K)

/-- A morphism out of an induced bimodule is determined by its coefficients. -/
theorem hom_ext_coeff {f g : src u v ⟶ algebra} (h : ∀ a, coeff f a = coeff g a) : f = g := by
  refine Subtype.ext (HMat.hom_ext ?_)
  rintro ⟨⟨⟨⟩, a⟩, ⟨⟩⟩ k
  by_cases hk : (u + a + v : K) = k
  · subst hk; exact h a
  · have hk' : (src u v).deg ((PUnit.unit, a), PUnit.unit) ≠ algebra.deg k := hk
    rw [GMat.hom_zero f hk', GMat.hom_zero g hk']

/-- The morphism with all coefficients one. -/
def total (u v : K) : src u v ⟶ algebra :=
  GMat.wp (X := src u v) (fun p => (u + p.1.2 + v : K)) (fun _ => rfl) (fun _ => 1)

theorem coeff_total (u v : K) (a : K) : coeff (total u v) a = 1 :=
  if_pos rfl

theorem coeff_smul (c : ℂ) (f : src u v ⟶ algebra) (a : K) : coeff (c • f) a = c * coeff f a :=
  rfl

theorem total_ne_zero (u v : K) : total u v ≠ 0 := fun h =>
  one_ne_zero ((coeff_total u v 0).symm.trans (congrArg (fun f => coeff f 0) h))

/-- An entry of `1 ⊗ f` followed by a map given on basis vectors. -/
theorem kron_id_left_comp_wperm_apply {X Y Z W : HMat} (f : X ⟶ Y) (e : Z.ι × Y.ι → W.ι)
    (a : Z.ι) (x : X.ι) (k : W.ι) :
    (HMat.kron (𝟙 Z) f ≫ HMat.wperm (X := HMat.tensorObj Z Y) e (fun _ => 1)) (a, x) k =
      ∑ b, if e (a, b) = k then f x b else 0 := by
  rw [HMat.comp_apply, HMat.sum_tensorObj,
    Finset.sum_eq_single a (fun c _ hc => by simp [HMat.id_apply, Ne.symm hc]) (by simp)]
  exact Finset.sum_congr rfl fun b _ => by simp [HMat.id_apply, HMat.wperm]

/-- An entry of `f ⊗ 1` followed by a map given on basis vectors. -/
theorem kron_id_right_comp_wperm_apply {X Y Z W : HMat} (f : X ⟶ Y) (e : Y.ι × Z.ι → W.ι)
    (a : Z.ι) (x : X.ι) (k : W.ι) :
    (HMat.kron f (𝟙 Z) ≫ HMat.wperm (X := HMat.tensorObj Y Z) e (fun _ => 1)) (x, a) k =
      ∑ b, if e (b, a) = k then f x b else 0 := by
  rw [HMat.comp_apply, HMat.sum_tensorObj]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single a (fun c _ hc => by simp [HMat.id_apply, Ne.symm hc]) (by simp)]
  simp [HMat.id_apply, HMat.wperm]

/-- The multiplication on basis vectors. -/
theorem mul_val : μ[algebra].1 = HMat.wperm (X := HMat.tensorObj algebra.X algebra.X)
    (Y := algebra.X) (fun p => (p.1 + p.2 : K)) (fun _ => 1) :=
  rfl

/-- Multiplication after a morphism on the right factor, at an entry. -/
theorem whiskerLeft_mul_apply (f : src u v ⟶ algebra) (a : K) (x : (src u v).X.ι) (k : K) :
    (algebra ◁ f ≫ μ[algebra]).1 (a, x) k = f.1 x (k - a : K) := by
  have h : (algebra ◁ f ≫ μ[algebra]).1 = HMat.kron (𝟙 algebra.X) f.1 ≫ μ[algebra].1 := rfl
  rw [h, mul_val]
  refine (kron_id_left_comp_wperm_apply (Z := algebra.X) (W := algebra.X) f.1
    (fun p => (p.1 + p.2 : K)) a x k).trans ?_
  rw [Finset.sum_eq_single (k - a : K)]
  · simp
  · intro b _ hb
    exact if_neg fun h : a + b = k => hb (eq_sub_of_add_eq' h)
  · simp

/-- Multiplication after a morphism on the left factor, at an entry. -/
theorem whiskerRight_mul_apply (f : src u v ⟶ algebra) (a : K) (x : (src u v).X.ι) (k : K) :
    (f ▷ algebra ≫ μ[algebra]).1 (x, a) k = f.1 x (k - a : K) := by
  have h : (f ▷ algebra ≫ μ[algebra]).1 = HMat.kron f.1 (𝟙 algebra.X) ≫ μ[algebra].1 := rfl
  rw [h, mul_val]
  refine (kron_id_right_comp_wperm_apply (Z := algebra.X) (W := algebra.X) f.1
    (fun p => (p.1 + p.2 : K)) a x k).trans ?_
  rw [Finset.sum_eq_single (k - a : K)]
  · simp
  · intro b _ hb
    exact if_neg fun h : b + a = k => hb (eq_sub_of_add_eq h)
  · simp

/-- The crossed multiplication from the left. -/
def leftMul (L : algebra ⊗ line u ≅ line u ⊗ algebra) : algebra ⊗ src u v ⟶ src u v :=
  (α_ algebra (line u ⊗ algebra) (line v)).inv ≫ ((α_ algebra (line u) algebra).inv ≫
    L.hom ▷ algebra ≫ (α_ (line u) algebra algebra).hom ≫ line u ◁ μ[algebra]) ▷ line v

/-- The crossed multiplication from the right. -/
def rightMul (R : line v ⊗ algebra ≅ algebra ⊗ line v) : src u v ⊗ algebra ⟶ src u v :=
  (α_ (line u ⊗ algebra) (line v) algebra).hom ≫ (line u ⊗ algebra) ◁ R.hom ≫
    (α_ (line u ⊗ algebra) algebra (line v)).inv ≫
    ((α_ (line u) algebra algebra).hom ≫ line u ◁ μ[algebra]) ▷ line v

/-- Commuting with a crossed multiplication from the left fixes the ratios of the coefficients. -/
theorem coeff_mul_left {L : algebra ⊗ line u ≅ line u ⊗ algebra} {w : K → ℂ}
    (hL : L.hom.1 = HMat.wperm (X := HMat.tensorObj algebra.X (line u).X)
      (Y := HMat.tensorObj (line u).X algebra.X) Prod.swap (fun p => w p.1))
    {f : src u v ⟶ algebra} (h : algebra ◁ f ≫ μ[algebra] = leftMul L ≫ f) (a b : K) :
    coeff f b = w a * coeff f (a + b) := by
  have h0 := congrFun (congrFun (congrArg Subtype.val h) (a, ((PUnit.unit, b), PUnit.unit)))
    (a + (u + b + v) : K)
  rw [whiskerLeft_mul_apply, add_sub_cancel_left] at h0
  refine h0.trans ?_
  change ((HMat.perm _ ≫ HMat.kron (HMat.perm _ ≫ HMat.kron L.hom.1 (𝟙 _) ≫ HMat.perm _ ≫
    HMat.kron (𝟙 _) (HMat.wperm _ _)) (𝟙 _)) ≫ f.1) _ _ = _
  rw [hL]
  simp only [HMat.perm_eq_wperm, HMat.id_eq_wperm, HMat.kron_wperm, HMat.wperm_comp]
  rw [HMat.wperm_comp_apply]
  simp only [coeff, Prod.map, Function.comp, Prod.swap, id]
  rw [show (a + (u + b + v) : K) = u + (a + b) + v by abel]
  ring

/-- Commuting with a crossed multiplication from the right fixes the ratios of the
coefficients. -/
theorem coeff_mul_right {R : line v ⊗ algebra ≅ algebra ⊗ line v} {w : K → ℂ}
    (hR : R.hom.1 = HMat.wperm (X := HMat.tensorObj (line v).X algebra.X)
      (Y := HMat.tensorObj algebra.X (line v).X) Prod.swap (fun p => w p.2))
    {f : src u v ⟶ algebra} (h : f ▷ algebra ≫ μ[algebra] = rightMul R ≫ f) (a b : K) :
    coeff f b = w a * coeff f (b + a) := by
  have h0 := congrFun (congrFun (congrArg Subtype.val h) (((PUnit.unit, b), PUnit.unit), a))
    (u + b + v + a : K)
  rw [whiskerRight_mul_apply, add_sub_cancel_right] at h0
  refine h0.trans ?_
  change ((HMat.perm _ ≫ HMat.kron (𝟙 _) R.hom.1 ≫ HMat.perm _ ≫
    HMat.kron (HMat.perm _ ≫ HMat.kron (𝟙 _) (HMat.wperm _ _)) (𝟙 _)) ≫ f.1) _ _ = _
  rw [hR]
  simp only [HMat.perm_eq_wperm, HMat.id_eq_wperm, HMat.kron_wperm, HMat.wperm_comp]
  rw [HMat.wperm_comp_apply]
  simp only [coeff, Prod.map, Function.comp, Prod.swap, id]
  rw [show (u + b + v + a : K) = u + (b + a) + v by abel]
  ring

/-- If the crossings have weight one, the morphism with all coefficients one commutes with both
crossed multiplications. -/
theorem total_commutes {L : algebra ⊗ line u ≅ line u ⊗ algebra}
    (hL : L.hom.1 = HMat.wperm (X := HMat.tensorObj algebra.X (line u).X)
      (Y := HMat.tensorObj (line u).X algebra.X) Prod.swap (fun _ => 1))
    {R : line v ⊗ algebra ≅ algebra ⊗ line v}
    (hR : R.hom.1 = HMat.wperm (X := HMat.tensorObj (line v).X algebra.X)
      (Y := HMat.tensorObj algebra.X (line v).X) Prod.swap (fun _ => 1)) :
    algebra ◁ total u v ≫ μ[algebra] = leftMul L ≫ total u v ∧
      total u v ▷ algebra ≫ μ[algebra] = rightMul R ≫ total u v := by
  constructor <;> refine Subtype.ext ?_
  · change HMat.kron (𝟙 _) (HMat.wperm _ _) ≫ HMat.wperm _ _ =
      (HMat.perm _ ≫ HMat.kron (HMat.perm _ ≫ HMat.kron L.hom.1 (𝟙 _) ≫ HMat.perm _ ≫
        HMat.kron (𝟙 _) (HMat.wperm _ _)) (𝟙 _)) ≫ HMat.wperm _ _
    rw [hL]
    simp only [HMat.perm_eq_wperm, HMat.id_eq_wperm, HMat.kron_wperm, HMat.wperm_comp]
    refine HMat.wperm_congr (fun p => ?_) (fun p => by simp)
    obtain ⟨a, ⟨⟨⟩, b⟩, ⟨⟩⟩ := p
    exact show (a + (u + b + v) : K) = u + (a + b) + v by abel
  · change HMat.kron (HMat.wperm _ _) (𝟙 _) ≫ HMat.wperm _ _ =
      (HMat.perm _ ≫ HMat.kron (𝟙 _) R.hom.1 ≫ HMat.perm _ ≫
        HMat.kron (HMat.perm _ ≫ HMat.kron (𝟙 _) (HMat.wperm _ _)) (𝟙 _)) ≫ HMat.wperm _ _
    rw [hR]
    simp only [HMat.perm_eq_wperm, HMat.id_eq_wperm, HMat.kron_wperm, HMat.wperm_comp]
    refine HMat.wperm_congr (fun p => ?_) (fun p => by simp)
    obtain ⟨⟨⟨⟨⟩, b⟩, ⟨⟩⟩, a⟩ := p
    exact show (u + b + v + a : K) = u + (b + a) + v by abel

end KleinGroupAlgebra
