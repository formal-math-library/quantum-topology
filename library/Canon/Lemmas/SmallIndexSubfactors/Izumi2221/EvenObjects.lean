import Canon.Lemmas.Semisimple.HaagerupFusionIso
import Canon.Lemmas.Semisimple.HaagerupInduced
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.Bimodules

/-!
# The four even objects of 2221 from bounds on spaces of morphisms

In a Frobenius class with generator `G`, let `S` have order three and no morphisms from `𝟙` or to
`G`, let `G` be `𝟙` and one further object, and let `S ⊗ G` map non-trivially to `G`. Then
`G ≅ 𝟙 ⊞ X` with `X` absorbing `S` on both sides, and `S` is a summand of `G ⊗ G`
(`Bounds.exists_complement`). If moreover the class has an induction and `End (G ⊗ G)` has
dimension at most `31`, then `X` occurs twice or three times in `X ⊗ X` and `G ⊗ G` is the sum of
`𝟙`, `X`, `S`, `S ⊗ S` with the multiplicities this gives (`Complement.sq_cases`); three times
gives the table of 2221 (`Complement.isEvenObjects`).

## Main definitions

* `SmallIndexSubfactors.Izumi2221.Bounds`: the numbers assumed.
* `SmallIndexSubfactors.Izumi2221.Complement`: the complement of the unit in the generator.
* `SmallIndexSubfactors.Izumi2221.family`: the four objects.
-/

open CategoryTheory Limits Module MonoidalCategory
open CategoryTheory.ObjectProperty.IsSchurClass (finrank_hom_congr)
open CategoryTheory.HaagerupCount (IsInduction whiskerLeftBiprodIso biprodWhiskerRightIso)

universe v' u' v u

namespace SmallIndexSubfactors

namespace Izumi2221

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [HasBinaryBiproducts C]

/-- The numbers of morphisms assumed of the generator `G` and of the object `S` of order
three. -/
structure Bounds (G S : C) : Prop where
  /-- `S` has order three. -/
  cube : Nonempty ((S ⊗ S) ⊗ S ≅ 𝟙_ C)
  /-- The unit occurs once in `G`. -/
  hom_unit_G : finrank ℂ (𝟙_ C ⟶ G) = 1
  /-- `G` has at most two summands. -/
  hom_G_G : finrank ℂ (G ⟶ G) ≤ 2
  /-- The bound for the square of `G`. -/
  hom_GG_GG : finrank ℂ (G ⊗ G ⟶ G ⊗ G) ≤ 31
  /-- `S` does not occur in `G`. -/
  hom_S_G : finrank ℂ (S ⟶ G) = 0
  /-- `S ⊗ S` does not occur in `G`. -/
  hom_SS_G : finrank ℂ (S ⊗ S ⟶ G) = 0
  /-- `S` is not the unit. -/
  hom_unit_S : finrank ℂ (𝟙_ C ⟶ S) = 0
  /-- `S ⊗ G` and `G` have a common summand. -/
  hom_SG_G : finrank ℂ (S ⊗ G ⟶ G) ≠ 0

/-- The four objects, in the order of the even vertices `0`, `2`, `4`, `6`. -/
def family (S X : C) : Fin 4 → C :=
  ![𝟙_ C, X, S, S ⊗ S]

/-- `X` is the complement of the unit in `G`, and it absorbs `S` on both sides. -/
structure Complement (K : ObjectProperty C) (G S X : C) : Prop where
  /-- `S` is a member. -/
  prop_S : K S
  /-- `X` is a member. -/
  prop_X : K X
  /-- It is the complement. -/
  gen : Nonempty (G ≅ 𝟙_ C ⊞ X)
  /-- The four objects are orthonormal. -/
  orth : ∀ a b, finrank ℂ (family S X a ⟶ family S X b) = if a = b then 1 else 0
  /-- It absorbs `S` on the left. -/
  absorb_left : Nonempty (S ⊗ X ≅ X)
  /-- It absorbs `S` on the right. -/
  absorb_right : Nonempty (X ⊗ S ≅ X)
  /-- `S` occurs once in `X ⊗ X`. -/
  hom_S_XX : finrank ℂ (S ⟶ X ⊗ X) = 1
  /-- `S ⊗ S` occurs once in `X ⊗ X`. -/
  hom_SS_XX : finrank ℂ (S ⊗ S ⟶ X ⊗ X) = 1

variable [MonoidalPreadditive C] {K : ObjectProperty C} {G S X : C}
  (hK : K.IsFrobeniusClass ℂ G)

include hK

omit hK [Linear ℂ C] in
/-- Tensoring with a summand `X` of the generator whose complement is the unit. -/
theorem nonempty_tensor_gen_iso (hg : Nonempty (G ≅ 𝟙_ C ⊞ X)) (A : C) :
    Nonempty (A ⊗ G ≅ A ⊞ A ⊗ X) ∧ Nonempty (G ⊗ A ≅ A ⊞ X ⊗ A) := by
  obtain ⟨e⟩ := hg
  exact ⟨⟨whiskerLeftIso A e ≪≫ whiskerLeftBiprodIso A (𝟙_ C) X ≪≫
      biprod.mapIso (ρ_ A) (Iso.refl _)⟩,
    ⟨whiskerRightIso e A ≪≫ biprodWhiskerRightIso (𝟙_ C) X A ≪≫
      biprod.mapIso (λ_ A) (Iso.refl _)⟩⟩

/-- Morphisms out of and into products with the generator. -/
theorem finrank_gen_split (hX : K X) (hg : Nonempty (G ≅ 𝟙_ C ⊞ X)) {A B : C} (hA : K A)
    (hB : K B) :
    finrank ℂ (A ⊗ G ⟶ B) = finrank ℂ (A ⟶ B) + finrank ℂ (A ⊗ X ⟶ B) ∧
    finrank ℂ (G ⊗ A ⟶ B) = finrank ℂ (A ⟶ B) + finrank ℂ (X ⊗ A ⟶ B) ∧
    finrank ℂ (A ⟶ B ⊗ G) = finrank ℂ (A ⟶ B) + finrank ℂ (A ⟶ B ⊗ X) ∧
    finrank ℂ (A ⟶ G ⊗ B) = finrank ℂ (A ⟶ B) + finrank ℂ (A ⟶ X ⊗ B) := by
  obtain ⟨⟨eA⟩, ⟨fA⟩⟩ := nonempty_tensor_gen_iso hg A
  obtain ⟨⟨eB⟩, ⟨fB⟩⟩ := nonempty_tensor_gen_iso hg B
  rw [finrank_hom_congr (k := ℂ) eA (Iso.refl B), finrank_hom_congr (k := ℂ) fA (Iso.refl B),
    finrank_hom_congr (k := ℂ) (Iso.refl A) eB, finrank_hom_congr (k := ℂ) (Iso.refl A) fB,
    hK.finrank_biprod_hom hA (hK.prop_tensor hA hX) hB,
    hK.finrank_biprod_hom hA (hK.prop_tensor hX hA) hB,
    hK.finrank_hom_biprod hB (hK.prop_tensor hB hX) hA,
    hK.finrank_hom_biprod hB (hK.prop_tensor hX hB) hA]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Frobenius reciprocity for the complement of the unit in the generator. -/
theorem finrank_tensor_complement (hX : K X) (hg : Nonempty (G ≅ 𝟙_ C ⊞ X)) {A B : C}
    (hA : K A) (hB : K B) :
    finrank ℂ (A ⊗ X ⟶ B) = finrank ℂ (A ⟶ B ⊗ X) ∧
    finrank ℂ (X ⊗ A ⟶ B) = finrank ℂ (A ⟶ X ⊗ B) := by
  obtain ⟨h1, h2, h3, h4⟩ := finrank_gen_split hK hX hg hA hB
  have h5 := hK.finrank_tensorRight hA hB
  have h6 := hK.finrank_tensorLeft hA hB
  omega

/-- **The generator is the unit and an object that absorbs `S`.** -/
theorem Bounds.exists_complement [MonoidalLinear ℂ C] (h : Bounds G S) (hS : K S) :
    (∃ X, Complement K G S X) ∧ finrank ℂ (S ⟶ G ⊗ G) ≠ 0 := by
  have h1 := hK.prop_unit
  obtain ⟨X, hX, hg⟩ := hK.exists_iso_biprod h1 hK.prop_gen hK.finrank_end_unit
    (by rw [h.hom_unit_G]; exact one_ne_zero)
  obtain ⟨eg⟩ := hg
  have hSS := hK.prop_tensor hS hS
  have hom_G : ∀ {W}, K W → finrank ℂ (W ⟶ G) = finrank ℂ (W ⟶ 𝟙_ C) + finrank ℂ (W ⟶ X) :=
    fun hW => by
      rw [finrank_hom_congr (k := ℂ) (Iso.refl _) eg, hK.finrank_hom_biprod h1 hX hW]
  have hom_G' : ∀ {W}, K W → finrank ℂ (G ⟶ W) = finrank ℂ (𝟙_ C ⟶ W) + finrank ℂ (X ⟶ W) :=
    fun hW => by
      rw [finrank_hom_congr (k := ℂ) eg (Iso.refl _), hK.finrank_biprod_hom h1 hX hW]
  -- `S` and `S ⊗ S` are inverse to each other
  obtain ⟨cube⟩ := h.cube
  let i : (S ⊗ S) ⊗ S ≅ 𝟙_ C := cube
  let i' : S ⊗ (S ⊗ S) ≅ 𝟙_ C := (α_ S S S).symm ≪≫ cube
  have cl : ∀ A B : C, finrank ℂ (S ⊗ A ⟶ S ⊗ B) = finrank ℂ (A ⟶ B) :=
    finrank_tensorLeft_hom i i'
  have cr : ∀ A B : C, finrank ℂ (A ⊗ S ⟶ B ⊗ S) = finrank ℂ (A ⟶ B) :=
    finrank_tensorRight_hom i' i
  have eS : finrank ℂ (S ⟶ S) = 1 := by
    rw [finrank_hom_congr (k := ℂ) (ρ_ S).symm (ρ_ S).symm, cl, hK.finrank_end_unit]
  have eSS : finrank ℂ (S ⊗ S ⟶ S ⊗ S) = 1 := (cl S S).trans eS
  have u_SS : finrank ℂ (𝟙_ C ⟶ S ⊗ S) = 0 := by
    rw [← cl, finrank_hom_congr (k := ℂ) (ρ_ S) i', hK.finrank_comm hS h1, h.hom_unit_S]
  have S_SS : finrank ℂ (S ⟶ S ⊗ S) = 0 := by
    rw [finrank_hom_congr (k := ℂ) (ρ_ S).symm (Iso.refl _), cl, h.hom_unit_S]
  have u_X : finrank ℂ (𝟙_ C ⟶ X) = 0 := by
    have := hom_G h1
    have := h.hom_unit_G
    have := hK.finrank_end_unit
    omega
  have S_X : finrank ℂ (S ⟶ X) = 0 := by
    have := hom_G hS
    have := h.hom_S_G
    omega
  have SS_X : finrank ℂ (S ⊗ S ⟶ X) = 0 := by
    have := hom_G hSS
    have := h.hom_SS_G
    omega
  have hSX := hK.prop_tensor hS hX
  have hsplit := finrank_gen_split hK hX ⟨eg⟩ hS hK.prop_gen
  have SX_unit : finrank ℂ (S ⊗ X ⟶ 𝟙_ C) = 0 := by
    rw [finrank_hom_congr (k := ℂ) (Iso.refl _) i'.symm, cl, hK.finrank_comm hX hSS, SS_X]
  have hSXX : finrank ℂ (S ⊗ X ⟶ X) ≠ 0 := by
    have := hom_G hSX
    have := h.hom_SG_G
    have := h.hom_S_G
    omega
  have eX : finrank ℂ (X ⟶ X) = 1 := by
    have e1 := hom_G hK.prop_gen
    have e2 := hom_G' h1
    have e3 := hom_G' hX
    have := h.hom_G_G
    have := hK.finrank_end_unit
    have := hK.finrank_comm hX h1
    have hne : finrank ℂ (X ⟶ X) ≠ 0 := fun h0 => by
      have hz := hK.isZero_of_finrank_end_eq_zero hX h0
      have : Subsingleton (S ⊗ X ⟶ X) := ⟨fun f g => hz.eq_of_tgt f g⟩
      exact hSXX finrank_zero_of_subsingleton
    omega
  obtain ⟨al⟩ := hK.toIsSchurClass.nonempty_iso_of_finrank_ne_zero hSX hX ((cl X X).trans eX) eX
    hSXX
  let al' : (S ⊗ S) ⊗ X ≅ X := α_ S S X ≪≫ whiskerLeftIso S al ≪≫ al
  have hF := fun {A B : C} (hA : K A) (hB : K B) =>
    finrank_tensor_complement hK hX ⟨eg⟩ hA hB
  have S_XX : finrank ℂ (S ⟶ X ⊗ X) = 1 := by
    rw [← (hF hS hX).1, finrank_hom_congr (k := ℂ) al (Iso.refl X), eX]
  have SS_XX : finrank ℂ (S ⊗ S ⟶ X ⊗ X) = 1 := by
    rw [← (hF hSS hX).1, finrank_hom_congr (k := ℂ) al' (Iso.refl X), eX]
  obtain ⟨ar⟩ := hK.toIsSchurClass.nonempty_iso_of_finrank_ne_zero (hK.prop_tensor hX hS) hX
    ((cr X X).trans eX) eX (by rw [(hF hS hX).2, S_XX]; exact one_ne_zero)
  refine ⟨⟨X, hS, hX, ⟨eg⟩, ?_, ⟨al⟩, ⟨ar⟩, S_XX, SS_XX⟩, ?_⟩
  · intro a b
    fin_cases a <;> fin_cases b <;>
      first
      | exact hK.finrank_end_unit | exact eX | exact eS | exact eSS | exact u_X
      | exact h.hom_unit_S | exact u_SS | exact S_X | exact SS_X | exact S_SS
      | exact (hK.finrank_comm hX h1).trans u_X | exact (hK.finrank_comm hS h1).trans h.hom_unit_S
      | exact (hK.finrank_comm hSS h1).trans u_SS | exact (hK.finrank_comm hX hS).trans S_X
      | exact (hK.finrank_comm hX hSS).trans SS_X | exact (hK.finrank_comm hSS hS).trans S_SS
  · obtain ⟨-, -, h3, -⟩ := finrank_gen_split hK hX ⟨eg⟩ hS hK.prop_gen
    obtain ⟨-, -, -, h4⟩ := finrank_gen_split hK hX ⟨eg⟩ hS hX
    have hGX : finrank ℂ (S ⟶ G ⊗ X) = 1 := by omega
    omega

variable (hc : Complement K G S X)

include hc

omit [MonoidalPreadditive C] in
/-- The four objects are members. -/
theorem Complement.prop_family : ∀ a, K (family S X a)
  | 0 => hK.prop_unit
  | 1 => hc.prop_X
  | 2 => hc.prop_S
  | 3 => hK.prop_tensor hc.prop_S hc.prop_S

omit hK [MonoidalPreadditive C] in
/-- Products of the four objects with `X` on either side, apart from `X ⊗ X`, are `X`. -/
theorem Complement.nonempty_absorb (a : Fin 4) (ha : a ≠ 1) :
    Nonempty (family S X a ⊗ X ≅ X) ∧ Nonempty (X ⊗ family S X a ≅ X) := by
  obtain ⟨l⟩ := hc.absorb_left
  obtain ⟨r⟩ := hc.absorb_right
  fin_cases a
  · exact ⟨⟨λ_ X⟩, ⟨ρ_ X⟩⟩
  · exact absurd rfl ha
  · exact ⟨⟨l⟩, ⟨r⟩⟩
  · exact ⟨⟨α_ S S X ≪≫ whiskerLeftIso S l ≪≫ l⟩,
      ⟨(α_ X S S).symm ≪≫ whiskerRightIso r S ≪≫ r⟩⟩

/-- Morphisms out of the products of the four objects with the generator. -/
theorem Complement.finrank_family_tensor (a : Fin 4) {W : C} (hW : K W) :
    (finrank ℂ (family S X a ⊗ G ⟶ W) = finrank ℂ (family S X a ⟶ W) +
      if a = 1 then finrank ℂ (X ⊗ X ⟶ W) else finrank ℂ (family S X 1 ⟶ W)) ∧
    finrank ℂ (G ⊗ family S X a ⟶ W) = finrank ℂ (family S X a ⟶ W) +
      if a = 1 then finrank ℂ (X ⊗ X ⟶ W) else finrank ℂ (family S X 1 ⟶ W) := by
  obtain ⟨h1, h2, -, -⟩ := finrank_gen_split hK hc.prop_X hc.gen (hc.prop_family hK a) hW
  rw [h1, h2]
  by_cases ha : a = 1
  · subst ha
    exact ⟨rfl, rfl⟩
  · obtain ⟨⟨l⟩, ⟨r⟩⟩ := hc.nonempty_absorb a ha
    rw [if_neg ha, finrank_hom_congr (k := ℂ) l (Iso.refl W),
      finrank_hom_congr (k := ℂ) r (Iso.refl W)]
    exact ⟨rfl, rfl⟩

/-- The four objects in `X ⊗ X`. -/
theorem Complement.hom_sq : finrank ℂ (family S X 0 ⟶ X ⊗ X) = 1 ∧
    finrank ℂ (family S X 2 ⟶ X ⊗ X) = 1 ∧ finrank ℂ (family S X 3 ⟶ X ⊗ X) = 1 := by
  refine ⟨?_, hc.hom_S_XX, hc.hom_SS_XX⟩
  change finrank ℂ (𝟙_ C ⟶ X ⊗ X) = 1
  rw [← (finrank_tensor_complement hK hc.prop_X hc.gen hK.prop_unit hc.prop_X).1,
    finrank_hom_congr (k := ℂ) (λ_ X) (Iso.refl X)]
  exact hc.orth 1 1

/-- The four objects in `G ⊗ G`. -/
theorem Complement.hom_gen_sq (a : Fin 4) :
    finrank ℂ (family S X a ⟶ G ⊗ G) =
      ![2, 2 + finrank ℂ (X ⟶ X ⊗ X), 1, 1] a := by
  have hT := hc.prop_family hK
  obtain ⟨-, -, h3, -⟩ := finrank_gen_split hK hc.prop_X hc.gen (hT a) hK.prop_gen
  obtain ⟨-, -, -, h4⟩ := finrank_gen_split hK hc.prop_X hc.gen (hT a) hc.prop_X
  obtain ⟨eg⟩ := hc.gen
  have hG : finrank ℂ (family S X a ⟶ G) =
      finrank ℂ (family S X a ⟶ family S X 0) + finrank ℂ (family S X a ⟶ family S X 1) := by
    rw [finrank_hom_congr (k := ℂ) (Iso.refl _) eg,
      hK.finrank_hom_biprod hK.prop_unit hc.prop_X (hT a)]
    rfl
  have hG1 : finrank ℂ (family S X a ⟶ X) = finrank ℂ (family S X a ⟶ family S X 1) := rfl
  obtain ⟨q0, q2, q3⟩ := hc.hom_sq hK
  have q1 : finrank ℂ (family S X 1 ⟶ X ⊗ X) = finrank ℂ (X ⟶ X ⊗ X) := rfl
  rw [h3, hG, h4, hG1, hc.orth, hc.orth]
  obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 :=
    (by decide : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) a
  all_goals simp [q0, q1, q2, q3]
  omega

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear ℂ D] [HasBinaryBiproducts D]
  {L : ObjectProperty D} {I : C ⥤ D} {F : D ⥤ D} (hI : IsInduction ℂ K G L I F)

include hI

/-- **`X` occurs twice or three times in its square**, and `G ⊗ G` is then the sum of the four
objects. Inducing to bimodules over the larger algebra, three simple summands of the induced
`X` force it to occur twice; the bound on `End (G ⊗ G)` allows at most three times, with nothing
left over. If it occurred twice the induced `X` would be the sum of the three. -/
theorem Complement.sq_cases (h31 : finrank ℂ (G ⊗ G ⟶ G ⊗ G) ≤ 31) :
    (finrank ℂ (X ⟶ X ⊗ X) = 2 ∨ finrank ℂ (X ⟶ X ⊗ X) = 3) ∧
      finrank ℂ (G ⊗ G ⟶ G ⊗ G) = ∑ a, finrank ℂ (family S X a ⟶ G ⊗ G) ^ 2 := by
  have hT := hc.prop_family hK
  have hGG := hK.prop_tensor hK.prop_gen hK.prop_gen
  have hXX := hK.prop_tensor hc.prop_X hc.prop_X
  -- the induced objects of the unit, `S` and `S ⊗ S` in the induced `X`
  let U : Fin 3 → D := fun j => I.obj (family S X (![0, 2, 3] j))
  let Z := I.obj X
  have hU : ∀ j, L (U j) := fun j => hI.prop_ind (hT _)
  have ind : ∀ a {W : C}, K W → finrank ℂ (I.obj (family S X a) ⟶ I.obj W) =
      finrank ℂ (family S X a ⟶ W) +
        if a = 1 then finrank ℂ (X ⊗ X ⟶ W) else finrank ℂ (family S X 1 ⟶ W) := fun a W hW => by
    rw [hI.finrank_ind (hT a) hW, ← hK.finrank_tensorLeft (hT a) hW,
      (hc.finrank_family_tensor hK a hW).2]
  have hUU : ∀ i j, finrank ℂ (U i ⟶ U j) = if i = j then 1 else 0 := by
    intro i j
    rw [ind _ (hT _), hc.orth, hc.orth]
    fin_cases i <;> fin_cases j <;> simp
  have hUZ : ∀ j, finrank ℂ (U j ⟶ Z) = 1 := by
    intro j
    rw [ind _ hc.prop_X]
    change finrank ℂ (family S X (![0, 2, 3] j) ⟶ family S X 1) + ite _ _
      (finrank ℂ (family S X 1 ⟶ family S X 1)) = 1
    rw [hc.orth, hc.orth]
    fin_cases j <;> simp
  have hm : finrank ℂ (X ⊗ X ⟶ X) = finrank ℂ (X ⟶ X ⊗ X) :=
    hK.finrank_comm hXX hc.prop_X
  have hZZ : finrank ℂ (Z ⟶ Z) = 1 + finrank ℂ (X ⟶ X ⊗ X) := by
    refine (ind 1 hc.prop_X).trans ?_
    rw [if_pos rfl, hm, show finrank ℂ (family S X 1 ⟶ X) = _ from hc.orth 1 1, if_pos rfl]
  obtain ⟨R, hR, hform, hend⟩ :=
    hI.schur.exists_remainder_finrank_end hU hUU (hI.prop_ind hc.prop_X : L Z)
  rw [show finrank ℂ (I.obj X ⟶ I.obj X) = _ from hZZ] at hend
  have hUX : ∀ j, finrank ℂ (U j ⟶ I.obj X) = 1 := hUZ
  simp only [hUX, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at hend
  -- the bound on the square of the generator
  obtain ⟨R', hR', hform', hend'⟩ := hK.toIsSchurClass.exists_remainder_finrank_end hT hc.orth hGG
  simp only [hc.hom_gen_sq hK, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hend'
  have hle : finrank ℂ (X ⟶ X ⊗ X) ≤ 3 := by nlinarith
  refine ⟨by omega, ?_⟩
  simp only [hc.hom_gen_sq hK, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rcases (show finrank ℂ (X ⟶ X ⊗ X) = 2 ∨ finrank ℂ (X ⟶ X ⊗ X) = 3 by omega) with h2 | h3
  · -- nothing is left of the induced `X`, so the products with the generator are known
    have hR0 := hI.schur.isZero_of_finrank_end_eq_zero hR (by omega)
    have key : ∀ {W : C}, K W → finrank ℂ (X ⊗ X ⟶ W) =
        finrank ℂ (family S X 0 ⟶ W) + 2 * finrank ℂ (family S X 1 ⟶ W) +
          finrank ℂ (family S X 2 ⟶ W) +
          finrank ℂ (family S X 3 ⟶ W) := by
      intro W hW
      have : Subsingleton (R ⟶ I.obj W) := ⟨fun f g => hR0.eq_of_src f g⟩
      have h := hform (I.obj W) (hI.prop_ind hW)
      simp only [hUX, one_mul, finrank_zero_of_subsingleton, add_zero, Fin.sum_univ_three] at h
      have h' : finrank ℂ (I.obj (family S X 1) ⟶ I.obj W) =
          finrank ℂ (I.obj (family S X 0) ⟶ I.obj W) + finrank ℂ (I.obj (family S X 2) ⟶ I.obj W) +
            finrank ℂ (I.obj (family S X 3) ⟶ I.obj W) := h
      rw [ind 1 hW, ind _ hW, ind _ hW, ind _ hW, if_pos rfl, if_neg (by decide),
        if_neg (by decide), if_neg (by decide)] at h'
      omega
    obtain ⟨hl, -⟩ := hc.finrank_family_tensor hK 1 hGG
    have hGGG : finrank ℂ (G ⊗ G ⟶ G ⊗ G) =
        finrank ℂ (G ⟶ G ⊗ G) + finrank ℂ (X ⊗ G ⟶ G ⊗ G) := by
      obtain ⟨⟨eg⟩⟩ := hc.gen, hc.gen
      rw [finrank_hom_congr (k := ℂ) (whiskerRightIso eg G ≪≫ biprodWhiskerRightIso (𝟙_ C) X G ≪≫
          biprod.mapIso (λ_ G) (Iso.refl _)) (Iso.refl _),
        hK.finrank_biprod_hom hK.prop_gen (hK.prop_tensor hc.prop_X hK.prop_gen) hGG]
    have hGGX : finrank ℂ (G ⟶ G ⊗ G) =
        finrank ℂ (family S X 0 ⟶ G ⊗ G) + finrank ℂ (family S X 1 ⟶ G ⊗ G) := by
      obtain ⟨eg⟩ := hc.gen
      rw [finrank_hom_congr (k := ℂ) eg (Iso.refl _),
        hK.finrank_biprod_hom hK.prop_unit hc.prop_X hGG]
      rfl
    rw [hGGG, hGGX]
    rw [show X ⊗ G = family S X 1 ⊗ G from rfl, hl, if_pos rfl, key hGG]
    simp only [hc.hom_gen_sq hK, h2]
    rfl
  · rw [h3] at hend' ⊢
    omega

omit hI

/-- **The table of 2221** when `X` occurs three times in its square. -/
theorem Complement.isEvenObjects (h3 : finrank ℂ (X ⟶ X ⊗ X) = 3)
    (hsq : finrank ℂ (G ⊗ G ⟶ G ⊗ G) = ∑ a, finrank ℂ (family S X a ⟶ G ⊗ G) ^ 2) :
    IsEvenObjects K G (family S X) := by
  have hT := hc.prop_family hK
  have hGG := hK.prop_tensor hK.prop_gen hK.prop_gen
  have key : ∀ {W : C}, K W → finrank ℂ (X ⊗ X ⟶ W) =
      finrank ℂ (family S X 0 ⟶ W) + 3 * finrank ℂ (family S X 1 ⟶ W) +
        finrank ℂ (family S X 2 ⟶ W) + finrank ℂ (family S X 3 ⟶ W) := by
    intro W hW
    have hexact := hK.toIsSchurClass.finrank_hom_eq_sum_of_finrank_end_eq hT hc.orth hGG hsq hW
    simp only [hc.hom_gen_sq hK, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h3] at hexact
    obtain ⟨hl, -⟩ := hc.finrank_family_tensor hK 1 hW
    obtain ⟨hl₀, -⟩ := hc.finrank_family_tensor hK 0 hW
    obtain ⟨eg⟩ := hc.gen
    have hGW : finrank ℂ (G ⊗ G ⟶ W) =
        finrank ℂ (family S X 0 ⊗ G ⟶ W) + finrank ℂ (family S X 1 ⊗ G ⟶ W) := by
      rw [finrank_hom_congr (k := ℂ) (whiskerRightIso eg G ≪≫ biprodWhiskerRightIso (𝟙_ C) X G)
          (Iso.refl _),
        hK.finrank_biprod_hom (hK.prop_tensor hK.prop_unit hK.prop_gen)
          (hK.prop_tensor hc.prop_X hK.prop_gen) hW]
      rfl
    rw [if_pos rfl] at hl
    rw [if_neg (by decide)] at hl₀
    omega
  refine ⟨hT, hc.orth, ⟨Iso.refl _⟩, fun a => ⟨hK.prop_tensor (hT a) hK.prop_gen, fun W hW => ?_⟩,
    fun a b => ?_⟩
  · rw [(hc.finrank_family_tensor hK a hW).1, key hW, Fin.sum_univ_four]
    have ht : evenPathTable a =
        ![![1, 1, 0, 0], ![1, 4, 1, 1], ![0, 1, 1, 0], ![0, 1, 0, 1]] a := by
      funext c
      revert a c
      decide +kernel
    rw [ht]
    obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 :=
      (by decide : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) a
    all_goals simp
    all_goals omega
  · rw [(hc.finrank_family_tensor hK a (hT b)).2, key (hT b),
      hc.orth, hc.orth, hc.orth, hc.orth, hc.orth]
    revert a b
    decide +kernel

end Izumi2221

end SmallIndexSubfactors
