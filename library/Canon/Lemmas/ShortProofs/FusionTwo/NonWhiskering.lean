import Canon.HigherFusion.FusionTwo.Classification.GrayCat
import Canon.Lemmas.ShortProofs.FusionTwo.NumberLines

/-!
# Functors that preserve composition but not whiskering

The strict 2-category with one object, the natural numbers as 1-morphisms, composed by addition,
and the rationals as the 2-morphisms between any two of them.  Rescaling a 2-morphism from `p` to
`q` by `a q / a p` is a linear functor on 1-morphisms that fixes identities and composites.  For
`a n = 2 ^ n` it is a strict linear 2-functor, and for `a n = 2 ^ (n ^ 2)` it respects neither
whiskering, so it is none.
-/

open CategoryTheory Bicategory HigherFusion

namespace ShortProofs.FusionTwo.NonWhiskering

/-- The linear strict 2-category of natural numbers with rational 2-morphisms. -/
abbrev twoCat : LinearTwoCat.{0, 0} ℚ where Obj := Pt

section Rescale

variable (a : ℕ → ℚ) (ha : ∀ n, a n ≠ 0)

/-- The rescaling on the only category of 1-morphisms of the 2-category. -/
def data (x y : twoCat) : (x ⟶ y) ⥤ (id x ⟶ id y) := rescale a ha

/-- The rescaling is linear. -/
theorem data_linear (x y : twoCat) :
    (data a ha x y).Additive ∧ (data a ha x y).Linear ℚ := by
  refine ⟨⟨fun {_ _ η θ} => ?_⟩, ⟨fun {_ _} η r => ?_⟩⟩
  · exact mul_add (_ : ℚ) (val η) (val θ)
  · exact mul_left_comm (_ : ℚ) r (val η)

/-- The rescaling fixes identity 1-morphisms. -/
theorem data_id (x : twoCat) : (data a ha x x).obj (𝟙 x) = 𝟙 x := rfl

/-- The rescaling fixes composites of 1-morphisms. -/
theorem data_comp {x y z : twoCat} (p : x ⟶ y) (q : y ⟶ z) :
    (data a ha x z).obj (p ≫ q) = (data a ha x y).obj p ≫ (data a ha y z).obj q := rfl

/-- For a multiplicative `a` the rescaling is a strict linear 2-functor. -/
def ofMul (hm : ∀ m n, a (m + n) = a m * a n) : LinearTwoFun twoCat twoCat id where
  map := data a ha
  linear := data_linear a ha
  map_id := data_id a ha
  map_comp := data_comp a ha
  map_whiskerLeft := @fun _ _ _ p q q' θ => val_ext (by
    change a (Line.deg p + Line.deg q') / a (Line.deg p + Line.deg q) * val θ =
      val (eqToHom _) * (a (Line.deg q') / a (Line.deg q) * val θ * val (eqToHom _))
    rw [val_eqToHom, val_eqToHom, one_mul, mul_one, hm, hm, mul_div_mul_left _ _ (ha _)])
  map_whiskerRight := @fun _ _ _ p p' η q => val_ext (by
    change a (Line.deg p' + Line.deg q) / a (Line.deg p + Line.deg q) * val η =
      val (eqToHom _) * (a (Line.deg p') / a (Line.deg p) * val η * val (eqToHom _))
    rw [val_eqToHom, val_eqToHom, one_mul, mul_one, hm, hm, mul_div_mul_right _ _ (ha _)])

end Rescale

/-- The object of the 2-category. -/
abbrev pt : twoCat := Pt.pt

/-- The 1-morphism `n`. -/
abbrev line (n : ℕ) : pt ⟶ pt := (⟨n⟩ : Line)

/-- The 2-morphism `1` from the 1-morphism `0` to the 1-morphism `1`. -/
abbrev gen : line 0 ⟶ line 1 := cell 1

/-- A strict linear 2-functor that is not the identity: it doubles the 2-morphism from `0` to
`1`. -/
theorem exists_linearTwoFun_double :
    ∃ F : LinearTwoFun twoCat twoCat id, val ((F.map pt pt).map gen) = 2 :=
  ⟨ofMul (fun n => 2 ^ n) (fun n => pow_ne_zero n two_ne_zero) fun m n => pow_add 2 m n, by
    change ((2 : ℚ) ^ 1 / 2 ^ 0 * 1) = 2
    norm_num⟩

/-- The exponents are not zero. -/
theorem two_pow_sq_ne_zero (n : ℕ) : (2 : ℚ) ^ (n ^ 2) ≠ 0 := pow_ne_zero _ two_ne_zero

/-- Rescaling by `2 ^ (n ^ 2)`. -/
abbrev quadratic := data (fun n => (2 : ℚ) ^ (n ^ 2)) two_pow_sq_ne_zero

/-- Rescaling by `2 ^ (n ^ 2)` is linear and fixes identities and composites of 1-morphisms. -/
theorem quadratic_laws :
    (∀ x y, (quadratic x y).Additive ∧ (quadratic x y).Linear ℚ) ∧
      (∀ x, (quadratic x x).obj (𝟙 x) = 𝟙 x) ∧
      ∀ (x y z : twoCat) (p : x ⟶ y) (q : y ⟶ z),
        (quadratic x z).obj (p ≫ q) = (quadratic x y).obj p ≫ (quadratic y z).obj q :=
  ⟨data_linear _ _, data_id _ _, fun _ _ _ => data_comp _ _⟩

/-- Whiskering `gen` by `1` and then rescaling gives `8`, on either side; rescaling `gen` first
gives `2`. -/
theorem quadratic_values :
    val ((quadratic pt pt).map (line 1 ◁ gen)) = 8 ∧
      val ((quadratic pt pt).map (gen ▷ line 1)) = 8 ∧
      val ((quadratic pt pt).map gen) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · change ((2 : ℚ) ^ ((1 + 1) ^ 2) / 2 ^ ((1 + 0) ^ 2) * 1) = 8
    norm_num
  · change ((2 : ℚ) ^ ((1 + 1) ^ 2) / 2 ^ ((0 + 1) ^ 2) * 1) = 8
    norm_num
  · change ((2 : ℚ) ^ (1 ^ 2) / 2 ^ (0 ^ 2) * 1) = 2
    norm_num

/-- The rescaling by `2 ^ (n ^ 2)` violates left whiskering. -/
theorem quadratic_whiskerLeft_ne :
    (quadratic pt pt).map (line 1 ◁ gen) ≠ eqToHom (data_comp _ _ (line 1) (line 0)) ≫
      ((quadratic pt pt).obj (line 1) ◁ (quadratic pt pt).map gen) ≫
      eqToHom (data_comp _ _ (line 1) (line 1)).symm := by
  intro h
  have h' : (8 : ℚ) = 1 * (2 * 1) := by
    rw [← quadratic_values.1, ← quadratic_values.2.2, h]
    rfl
  norm_num at h'

/-- The rescaling by `2 ^ (n ^ 2)` violates right whiskering. -/
theorem quadratic_whiskerRight_ne :
    (quadratic pt pt).map (gen ▷ line 1) ≠ eqToHom (data_comp _ _ (line 0) (line 1)) ≫
      ((quadratic pt pt).map gen ▷ (quadratic pt pt).obj (line 1)) ≫
      eqToHom (data_comp _ _ (line 1) (line 1)).symm := by
  intro h
  have h' : (8 : ℚ) = 1 * (2 * 1) := by
    rw [← quadratic_values.2.1, ← quadratic_values.2.2, h]
    rfl
  norm_num at h'

/-- Linear functors on the categories of 1-morphisms that fix identities and composites need not
form a strict linear 2-functor. -/
theorem not_exists_map_eq_quadratic :
    ¬ ∃ F : LinearTwoFun twoCat twoCat id, F.map = quadratic := by
  rintro ⟨⟨P, _, _, hc, hl, _⟩, rfl⟩
  exact quadratic_whiskerLeft_ne (hl (line 1) gen)

end ShortProofs.FusionTwo.NonWhiskering
