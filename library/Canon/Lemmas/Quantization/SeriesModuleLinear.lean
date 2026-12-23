/-
The linear structure of the category of modules and series of linear maps.
-/
import Canon.Lemmas.Quantization.SeriesModule
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Series of linear maps form a linear symmetric monoidal category

The category `FormalHom.SeriesModule k` of topologically free modules over `k⟦ħ⟧` is linear over
`k⟦ħ⟧`, and its tensor product is linear in both factors.  A morphism is determined by its
coefficients; the file also has the rules for the order of vanishing of a morphism in `ħ`, with
which equations between morphisms are checked one order at a time.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.SeriesModule.VanishesBelow`: the coefficients of degree less than
  `n` vanish.

## Main results

* `FurtherTheorems.EtingofKazhdan.SeriesModule.linear`: the category is linear over `k⟦ħ⟧`.
* `FurtherTheorems.EtingofKazhdan.SeriesModule.vanishesBelow_iff_exists_smul`: a morphism that
  vanishes below degree `n` is a multiple of `ħ ^ n`.
* `FurtherTheorems.EtingofKazhdan.SeriesModule.VanishesBelow.comp`: orders of vanishing add up under
  composition.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u w

open FormalHom FormalHom.SeriesModule

namespace FurtherTheorems.EtingofKazhdan.SeriesModule

variable {k : Type u} [CommRing k] {X Y Z : SeriesModule.{u, w} k}

/-- A morphism of topologically free modules and its series of coefficients. -/
def seriesEquiv : (X ⟶ Y) ≃ (ℕ → X.carrier →ₗ[k] Y.carrier) where
  toFun := Hom.series
  invFun := Hom.mk
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance addCommGroupHom : AddCommGroup (X ⟶ Y) :=
  seriesEquiv.addCommGroup

/-- The coefficients of a sum. -/
@[simp]
theorem series_add (f g : X ⟶ Y) : (f + g).series = f.series + g.series :=
  rfl

/-- The coefficients of zero. -/
@[simp]
theorem series_zero : Hom.series (0 : X ⟶ Y) = 0 :=
  rfl

/-- The coefficients of the opposite. -/
@[simp]
theorem series_neg (f : X ⟶ Y) : (-f).series = -f.series :=
  rfl

/-- The coefficients of a difference. -/
@[simp]
theorem series_sub (f g : X ⟶ Y) : (f - g).series = f.series - g.series :=
  rfl

noncomputable instance preadditive : Preadditive (SeriesModule.{u, w} k) where
  homGroup _ _ := addCommGroupHom
  add_comp _ _ _ f f' g := hom_ext (comp_add g.series f.series f'.series)
  comp_add _ _ _ f g g' := hom_ext (add_comp g.series g'.series f.series)

/-- A power series acts on a morphism by multiplication of its values. -/
noncomputable instance moduleHom : Module (PowerSeries k) (X ⟶ Y) where
  smul c f := ⟨FormalHom.comp (scalar Y.carrier c) f.series⟩
  one_smul f := hom_ext <| by
    change FormalHom.comp (scalar Y.carrier 1) f.series = f.series
    rw [scalar_one, const_id_comp]
  mul_smul c d f := hom_ext <| by
    change FormalHom.comp (scalar Y.carrier (c * d)) f.series =
      FormalHom.comp (scalar Y.carrier c) (FormalHom.comp (scalar Y.carrier d) f.series)
    rw [scalar_mul, comp_assoc]
  smul_zero c := hom_ext (comp_zero _)
  smul_add c f g := hom_ext (comp_add _ f.series g.series)
  add_smul c d f := hom_ext <| by
    change FormalHom.comp (scalar Y.carrier (c + d)) f.series = _
    rw [scalar_add, add_comp]
    rfl
  zero_smul f := hom_ext <| by
    change FormalHom.comp (scalar Y.carrier 0) f.series = _
    rw [scalar_zero, zero_comp]
    rfl

/-- The coefficients of a multiple by a power series. -/
theorem series_smul (c : PowerSeries k) (f : X ⟶ Y) :
    (c • f).series = FormalHom.comp (scalar Y.carrier c) f.series :=
  rfl

/-- The coefficient of degree `n` of a multiple by a power series. -/
theorem series_smul_apply (c : PowerSeries k) (f : X ⟶ Y) (n : ℕ) :
    (c • f).series n =
      ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 c • f.series p.2 := by
  rw [series_smul, FormalHom.comp_apply]
  rfl

noncomputable instance linear : Linear (PowerSeries k) (SeriesModule.{u, w} k) where
  homModule _ _ := moduleHom
  smul_comp X Y Z c f g := hom_ext <| by
    change FormalHom.comp g.series (FormalHom.comp (scalar Y.carrier c) f.series) =
      FormalHom.comp (scalar Z.carrier c) (FormalHom.comp g.series f.series)
    rw [← comp_assoc, comp_scalar, comp_assoc]
  comp_smul X Y Z f c g := hom_ext (comp_assoc _ g.series f.series)

noncomputable instance monoidalPreadditive : MonoidalPreadditive (SeriesModule.{u, w} k) where
  whiskerLeft_zero := hom_ext (funext fun _ => LinearMap.lTensor_zero _)
  zero_whiskerRight := hom_ext (funext fun _ => LinearMap.rTensor_zero _)
  whiskerLeft_add f g := hom_ext (funext fun n => LinearMap.lTensor_add _ (f.series n) (g.series n))
  add_whiskerRight f g :=
    hom_ext (funext fun n => LinearMap.rTensor_add _ (f.series n) (g.series n))

noncomputable instance monoidalLinear :
    MonoidalLinear (PowerSeries k) (SeriesModule.{u, w} k) where
  whiskerLeft_smul X Y Z c f := hom_ext <| funext fun n => by
    simp only [series_whiskerLeft, lTensor, series_smul_apply]
    rw [← LinearMap.coe_lTensorHom, map_sum]
    exact Finset.sum_congr rfl fun p _ => map_smul _ _ _
  smul_whiskerRight c Y Z f X := hom_ext <| funext fun n => by
    simp only [series_whiskerRight, rTensor, series_smul_apply]
    rw [← LinearMap.coe_rTensorHom, map_sum]
    exact Finset.sum_congr rfl fun p _ => map_smul _ _ _

noncomputable instance symmetricCategory : SymmetricCategory (SeriesModule.{u, w} k) where
  symmetry X Y := hom_ext <| by
    change FormalHom.comp (const (TensorProduct.comm k Y.carrier X.carrier).toLinearMap)
      (const (TensorProduct.comm k X.carrier Y.carrier).toLinearMap) = const LinearMap.id
    rw [const_comp_const]
    congr 1
    ext
    simp

/-! ### The order of vanishing -/

/-- The coefficients of the morphism `f` of degree less than `n` vanish. -/
def VanishesBelow (n : ℕ) (f : X ⟶ Y) : Prop :=
  ∀ m < n, f.series m = 0

/-- Every morphism vanishes below degree `0`. -/
theorem vanishesBelow_zero (f : X ⟶ Y) : VanishesBelow 0 f :=
  fun _ h => absurd h (Nat.not_lt_zero _)

/-- A morphism vanishes below degree `n + 1` when it vanishes below degree `n` and in degree
`n`. -/
theorem vanishesBelow_succ_iff {n : ℕ} {f : X ⟶ Y} :
    VanishesBelow (n + 1) f ↔ VanishesBelow n f ∧ f.series n = 0 := by
  refine ⟨fun h => ⟨fun m hm => h m (by omega), h n (by omega)⟩, fun h m hm => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
  exacts [h.1 m hm, h.2]

/-- A morphism that vanishes below every degree is zero. -/
theorem eq_zero_of_vanishesBelow {f : X ⟶ Y}
    (h : ∀ n, VanishesBelow n f → VanishesBelow (n + 1) f) : f = 0 := by
  have key : ∀ n, VanishesBelow n f := fun n => by
    induction n with
    | zero => exact vanishesBelow_zero f
    | succ n ih => exact h n ih
  exact hom_ext (funext fun n => key (n + 1) n (Nat.lt_succ_self n))

namespace VanishesBelow

variable {m n : ℕ}

/-- A morphism that vanishes below a degree vanishes below every smaller one. -/
theorem mono {f : X ⟶ Y} (h : VanishesBelow n f) (hmn : m ≤ n) : VanishesBelow m f :=
  fun i hi => h i (hi.trans_le hmn)

/-- The sum of two morphisms that vanish below degree `n`. -/
theorem add {f g : X ⟶ Y} (hf : VanishesBelow n f) (hg : VanishesBelow n g) :
    VanishesBelow n (f + g) := fun i hi => by
  rw [series_add, Pi.add_apply, hf i hi, hg i hi, add_zero]

/-- The opposite of a morphism that vanishes below degree `n`. -/
theorem neg {f : X ⟶ Y} (hf : VanishesBelow n f) : VanishesBelow n (-f) := fun i hi => by
  rw [series_neg, Pi.neg_apply, hf i hi, neg_zero]

/-- The difference of two morphisms that vanish below degree `n`. -/
theorem sub {f g : X ⟶ Y} (hf : VanishesBelow n f) (hg : VanishesBelow n g) :
    VanishesBelow n (f - g) := fun i hi => by
  rw [series_sub, Pi.sub_apply, hf i hi, hg i hi, sub_zero]

/-- Orders of vanishing add up under composition. -/
theorem comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : VanishesBelow m f) (hg : VanishesBelow n g) :
    VanishesBelow (m + n) (f ≫ g) := fun i hi => by
  rw [series_comp, FormalHom.comp_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rcases Nat.lt_or_ge p.1 n with h | h
  · rw [hg _ h, LinearMap.zero_comp]
  · rw [hf _ (by omega), LinearMap.comp_zero]

/-- The first coefficient of a composite is the composite of the first coefficients. -/
theorem series_comp_add {f : X ⟶ Y} {g : Y ⟶ Z} (hf : VanishesBelow m f)
    (hg : VanishesBelow n g) : (f ≫ g).series (m + n) = g.series n ∘ₗ f.series m := by
  rw [series_comp, FormalHom.comp_apply]
  refine Finset.sum_eq_single (n, m) (fun p hp hne => ?_)
    fun h => absurd (Finset.mem_antidiagonal.mpr (add_comm n m)) h
  rw [Finset.mem_antidiagonal] at hp
  rcases Nat.lt_trichotomy p.1 n with h | h | h
  · rw [hg _ h, LinearMap.zero_comp]
  · exact absurd (Prod.ext h (by omega)) hne
  · rw [hf _ (by omega), LinearMap.comp_zero]

/-- The first coefficient of a composite with a second morphism. -/
theorem series_comp_left {f : X ⟶ Y} (hf : VanishesBelow n f) (g : Y ⟶ Z) :
    (f ≫ g).series n = g.series 0 ∘ₗ f.series n :=
  series_comp_add hf (vanishesBelow_zero g)

/-- The first coefficient of a composite with a first morphism. -/
theorem series_comp_right (f : X ⟶ Y) {g : Y ⟶ Z} (hg : VanishesBelow n g) :
    (f ≫ g).series n = g.series n ∘ₗ f.series 0 := by
  have h := series_comp_add (vanishesBelow_zero f) hg
  rwa [zero_add] at h

/-- A composite vanishes below the order of its first morphism. -/
theorem comp_left {f : X ⟶ Y} (hf : VanishesBelow n f) (g : Y ⟶ Z) : VanishesBelow n (f ≫ g) :=
  hf.comp (vanishesBelow_zero g)

/-- A composite vanishes below the order of its second morphism. -/
theorem comp_right (f : X ⟶ Y) {g : Y ⟶ Z} (hg : VanishesBelow n g) : VanishesBelow n (f ≫ g) :=
  ((vanishesBelow_zero f).comp hg).mono (Nat.zero_add n).ge

/-- Tensoring with an object on the left keeps the order of vanishing. -/
theorem whiskerLeft (Z : SeriesModule.{u, w} k) {f : X ⟶ Y} (hf : VanishesBelow n f) :
    VanishesBelow n (Z ◁ f) := fun i hi => by
  rw [series_whiskerLeft, lTensor, hf i hi, LinearMap.lTensor_zero]

/-- Tensoring with an object on the right keeps the order of vanishing. -/
theorem whiskerRight {f : X ⟶ Y} (hf : VanishesBelow n f) (Z : SeriesModule.{u, w} k) :
    VanishesBelow n (f ▷ Z) := fun i hi => by
  rw [series_whiskerRight, rTensor, hf i hi, LinearMap.rTensor_zero]

end VanishesBelow

/-- A morphism vanishes below degree `n` when it is a multiple of `ħ ^ n`. -/
theorem vanishesBelow_iff_exists_smul {n : ℕ} {f : X ⟶ Y} :
    VanishesBelow n f ↔ ∃ g : X ⟶ Y, f = (PowerSeries.X ^ n : PowerSeries k) • g := by
  have key : ∀ (g : X ⟶ Y) (m : ℕ), ((PowerSeries.X ^ n : PowerSeries k) • g).series m =
      if n ≤ m then g.series (m - n) else 0 := by
    intro g m
    rw [series_smul_apply]
    simp only [PowerSeries.coeff_X_pow, ite_smul, one_smul, zero_smul]
    split_ifs with h
    · rw [Finset.sum_eq_single (n, m - n) _ fun h' =>
        absurd (Finset.mem_antidiagonal.mpr (Nat.add_sub_cancel' h)) h', if_pos rfl]
      intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      exact if_neg fun h' => hne (Prod.ext h' (by omega))
    · refine Finset.sum_eq_zero fun p hp => if_neg fun h' => ?_
      rw [Finset.mem_antidiagonal] at hp
      omega
  constructor
  · intro h
    refine ⟨⟨fun m => f.series (m + n)⟩, hom_ext (funext fun m => ?_)⟩
    rw [key]
    split_ifs with h'
    · exact congrArg f.series (Nat.sub_add_cancel h').symm
    · exact h m (by omega)
  · rintro ⟨g, rfl⟩ m hm
    rw [key, if_neg (by omega)]

end FurtherTheorems.EtingofKazhdan.SeriesModule
