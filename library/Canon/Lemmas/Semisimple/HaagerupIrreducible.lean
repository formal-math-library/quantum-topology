import Canon.Lemmas.Semisimple.FrobeniusClass
import Canon.Lemmas.Semisimple.HaagerupFusionIso

/-!
# The Haagerup fusion rules force irreducibility

Let `K` be a Frobenius class with generator `G` in a linear monoidal category, and let `G`, `S`,
`Y` satisfy the Haagerup fusion rules (`CategoryTheory.HaagerupCount.Rules`) with `S ≇ 𝟙`. Then
`S`, `Y` and the six objects `S^g`, `S^g ⊗ Y` are in `K`, the powers of `S` have one-dimensional
endomorphisms and admit no non-zero morphisms between two of them, and there is no non-zero
morphism `𝟙 ⟶ Y` (`CategoryTheory.HaagerupCount.Rules.finrank_unit_hom_eq_zero`). For a
subfactor this says that the relative commutant is trivial.

Write `⟨A, B⟩` for the dimension of the space of morphisms `A ⟶ B`. By `S ⊗ Y ≅ Y ⊗ S ⊗ S` and
cancellation of the invertible object `S`, the number `⟨S^g, Y⟩` does not depend on `g`. If it
is not zero, then `Y ≅ 𝟙 ⊞ S ⊞ S ⊗ S ⊞ Z`, and comparing the two decompositions of `Y ⊗ Y`
gives `⟨Z ⊗ Y, W⟩ = ⟨𝟙, W⟩` for all `W` in `K`, so that `⟨Z ⊗ Y, Z ⊗ Y⟩ = 1`. But
`Z ⊗ Y ≅ Z ⊗ 𝟙 ⊞ Z ⊗ S ⊞ Z ⊗ S ⊗ S ⊞ Z ⊗ Z` has three summands with `⟨Z, Z⟩`-dimensional
endomorphisms, so `Z` is zero, and then `Z ⊗ Y` is zero: a contradiction.
-/

open CategoryTheory Limits Module MonoidalCategory

universe v u

namespace CategoryTheory.HaagerupCount

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasBinaryBiproducts C]
  {K : ObjectProperty C} {G S Y : C}

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The endomorphisms of a direct sum contain those of the summands. -/
theorem _root_.CategoryTheory.ObjectProperty.IsSchurClass.finrank_end_add_le
    (hS : K.IsSchurClass k) {A B : C} (hA : K A) (hB : K B) :
    finrank k (A ⟶ A) + finrank k (B ⟶ B) ≤ finrank k (A ⊞ B ⟶ A ⊞ B) := by
  rw [hS.finrank_biprod_hom hA hB (hS.prop_biprod hA hB), hS.finrank_hom_biprod hA hB hA,
    hS.finrank_hom_biprod hA hB hB]
  omega

namespace Rules

variable (hK : K.IsFrobeniusClass k G) (h : Rules G S Y)

include hK h

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- `Y` belongs to the class. -/
theorem prop_Y : K Y := by
  obtain ⟨r⟩ := h.nonempty_retract_gen
  exact hK.prop_of_retract r hK.prop_gen

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- `S` belongs to the class. -/
theorem prop_S : K S := by
  have hY : K Y := h.prop_Y hK
  obtain ⟨r⟩ := h.nonempty_retract_square
  obtain ⟨r'⟩ := h.nonempty_retract_tensor_square
  exact hK.prop_of_retract r'
    (hK.prop_tensor (hK.prop_of_retract r (hK.prop_tensor hY hY)) hY)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The powers of `S` belong to the class. -/
theorem prop_pow3 (g : Fin 3) : K (pow3 S g) := by
  have hS : K S := h.prop_S hK
  fin_cases g
  · exact hK.prop_unit
  · exact hS
  · exact hK.prop_tensor hS hS

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The six objects belong to the class. -/
theorem prop_six (u : Fin 3 ⊕ Fin 3) : K (six S Y u) := by
  rcases u with g | g
  · exact h.prop_pow3 hK g
  · exact hK.prop_tensor (h.prop_pow3 hK g) (h.prop_Y hK)

omit hK in
/-- Tensoring on the left with a power of `S` does not change dimensions. -/
theorem finrank_pow3_tensor_hom (g : Fin 3) (A B : C) :
    finrank k (pow3 S g ⊗ A ⟶ pow3 S g ⊗ B) = finrank k (A ⟶ B) := by
  obtain ⟨e⟩ := h.pow3_neg_tensor g
  obtain ⟨e'⟩ := h.pow3_tensor_neg g
  exact finrank_tensorLeft_hom e e' A B

omit hK in
/-- Tensoring on the right with a power of `S` does not change dimensions. -/
theorem finrank_tensor_pow3_hom (g : Fin 3) (A B : C) :
    finrank k (A ⊗ pow3 S g ⟶ B ⊗ pow3 S g) = finrank k (A ⟶ B) := by
  obtain ⟨e⟩ := h.pow3_tensor_neg g
  obtain ⟨e'⟩ := h.pow3_neg_tensor g
  exact finrank_tensorRight_hom e e' A B

/-- The powers of `S` have one-dimensional endomorphisms. -/
theorem finrank_end_pow3 (a : Fin 3) : finrank k (pow3 S a ⟶ pow3 S a) = 1 := by
  obtain ⟨e⟩ := h.pow3_neg_tensor a
  rw [← h.finrank_pow3_tensor_hom (k := k) (-a) (pow3 S a) (pow3 S a),
    ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) e e]
  exact hK.finrank_end_unit

omit hK [Linear k C] [MonoidalLinear k C] [MonoidalPreadditive C] in
/-- If `S ≇ 𝟙`, no non-trivial power of `S` is isomorphic to the unit object. -/
theorem isEmpty_pow3_iso_unit (h5 : IsEmpty (S ≅ 𝟙_ C)) {c : Fin 3} (hc : c ≠ 0) :
    IsEmpty (pow3 S c ≅ 𝟙_ C) := by
  obtain ⟨cube⟩ := h.cube
  fin_cases c
  · exact absurd rfl hc
  · exact h5
  · exact ⟨fun e : S ⊗ S ≅ 𝟙_ C => h5.false ((ρ_ S).symm ≪≫ whiskerLeftIso S e.symm ≪≫ cube)⟩

/-- If `S ≇ 𝟙`, there is no non-zero morphism from a non-trivial power of `S` to the unit
object. -/
theorem finrank_pow3_hom_unit (h5 : IsEmpty (S ≅ 𝟙_ C)) (c : Fin 3) :
    finrank k (pow3 S c ⟶ 𝟙_ C) = if c = 0 then 1 else 0 := by
  by_cases hc : c = 0
  · subst hc
    rw [if_pos rfl]
    exact hK.finrank_end_unit
  · rw [if_neg hc]
    by_contra hne
    obtain ⟨e⟩ := hK.toIsSchurClass.nonempty_iso_of_finrank_ne_zero (h.prop_pow3 hK c)
      hK.prop_unit (h.finrank_end_pow3 hK c) hK.finrank_end_unit hne
    exact (h.isEmpty_pow3_iso_unit h5 hc).false e

/-- The powers of `S` have one-dimensional endomorphisms and, when `S ≇ 𝟙`, there are no
non-zero morphisms between different powers. -/
theorem finrank_pow3_hom_pow3 (h5 : IsEmpty (S ≅ 𝟙_ C)) (a b : Fin 3) :
    finrank k (pow3 S a ⟶ pow3 S b) = if a = b then 1 else 0 := by
  obtain ⟨e⟩ := h.pow3_tensor (-b) a
  obtain ⟨e'⟩ := h.pow3_neg_tensor b
  rw [← h.finrank_pow3_tensor_hom (k := k) (-b) (pow3 S a) (pow3 S b),
    ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) e e',
    h.finrank_pow3_hom_unit hK h5]
  exact if_congr (neg_add_eq_zero.trans eq_comm) rfl rfl

omit hK in
/-- `⟨S^a, S^b ⊗ Y⟩ = ⟨S^(-b + a), Y⟩`, by cancellation on the left. -/
theorem finrank_pow3_hom_pow3_tensor_left (a b : Fin 3) :
    finrank k (pow3 S a ⟶ pow3 S b ⊗ Y) = finrank k (pow3 S (-b + a) ⟶ Y) := by
  obtain ⟨e⟩ := h.pow3_tensor (-b) a
  obtain ⟨e'⟩ := h.pow3_neg_tensor b
  rw [← h.finrank_pow3_tensor_hom (k := k) (-b) (pow3 S a) (pow3 S b ⊗ Y)]
  exact ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) e
    ((α_ (pow3 S (-b)) (pow3 S b) Y).symm ≪≫ whiskerRightIso e' Y ≪≫ λ_ Y)

omit hK in
/-- `⟨S^a, S^b ⊗ Y⟩ = ⟨S^(a + b), Y⟩`, by `S^b ⊗ Y ≅ Y ⊗ S^(-b)` and cancellation on the
right. -/
theorem finrank_pow3_hom_pow3_tensor_right (a b : Fin 3) :
    finrank k (pow3 S a ⟶ pow3 S b ⊗ Y) = finrank k (pow3 S (a + b) ⟶ Y) := by
  obtain ⟨e⟩ := h.pow3_tensor a b
  obtain ⟨e'⟩ := h.pow3_neg_tensor b
  obtain ⟨t⟩ := h.tensor_pow3 (-b)
  rw [neg_neg] at t
  rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl (pow3 S a)) t.symm,
    ← h.finrank_tensor_pow3_hom (k := k) b (pow3 S a) (Y ⊗ pow3 S (-b))]
  exact ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) e
    (α_ Y (pow3 S (-b)) (pow3 S b) ≪≫ whiskerLeftIso Y e' ≪≫ ρ_ Y)

omit hK in
/-- The dimension of `Hom (S^c, Y)` does not depend on `c`. -/
theorem finrank_pow3_hom (c : Fin 3) : finrank k (pow3 S c ⟶ Y) = finrank k (𝟙_ C ⟶ Y) := by
  have h1 := fun a b => (h.finrank_pow3_hom_pow3_tensor_left (k := k) a b).symm.trans
    (h.finrank_pow3_hom_pow3_tensor_right (k := k) a b)
  fin_cases c
  · rfl
  · exact h1 2 1
  · exact (h1 1 1).symm

omit hK in
/-- The dimension of `Hom (S^a, S^b ⊗ Y)` does not depend on `a` and `b`. -/
theorem finrank_pow3_hom_pow3_tensor (a b : Fin 3) :
    finrank k (pow3 S a ⟶ pow3 S b ⊗ Y) = finrank k (𝟙_ C ⟶ Y) :=
  (h.finrank_pow3_hom_pow3_tensor_left a b).trans (h.finrank_pow3_hom _)

/-- **No central vectors.** Under the Haagerup fusion rules with `S ≇ 𝟙`, there is no non-zero
morphism from the unit object to `Y`. -/
theorem finrank_unit_hom_eq_zero (h5 : IsEmpty (S ≅ 𝟙_ C)) : finrank k (𝟙_ C ⟶ Y) = 0 := by
  by_contra hne
  have hS := hK.toIsSchurClass
  have hY : K Y := h.prop_Y hK
  have hp : ∀ g, K (pow3 S g) := h.prop_pow3 hK
  have hpY : ∀ g, K (pow3 S g ⊗ Y) := fun g => hK.prop_tensor (hp g) hY
  have hκ : ∀ c, finrank k (pow3 S c ⟶ Y) ≠ 0 := fun c => by
    rw [h.finrank_pow3_hom c]
    exact hne
  -- split off the three powers of `S`
  obtain ⟨Z₁, hZ₁, ⟨e₁⟩⟩ := hS.exists_iso_biprod (hp 0) hY (h.finrank_end_pow3 hK 0) (hκ 0)
  have h1 : finrank k (pow3 S 1 ⟶ Z₁) ≠ 0 := by
    have := hκ 1
    rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl _) e₁,
      hS.finrank_hom_biprod (hp 0) hZ₁ (hp 1), h.finrank_pow3_hom_pow3 hK h5 1 0] at this
    simpa using this
  obtain ⟨Z₂, hZ₂, ⟨e₂⟩⟩ := hS.exists_iso_biprod (hp 1) hZ₁ (h.finrank_end_pow3 hK 1) h1
  have h2 : finrank k (pow3 S 2 ⟶ Z₂) ≠ 0 := by
    have := hκ 2
    rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl _)
        (e₁ ≪≫ biprod.mapIso (Iso.refl _) e₂),
      hS.finrank_hom_biprod (hp 0) (hS.prop_biprod (hp 1) hZ₂) (hp 2),
      hS.finrank_hom_biprod (hp 1) hZ₂ (hp 2), h.finrank_pow3_hom_pow3 hK h5 2 0,
      h.finrank_pow3_hom_pow3 hK h5 2 1] at this
    simpa using this
  obtain ⟨Z, hZ, ⟨e₃⟩⟩ := hS.exists_iso_biprod (hp 2) hZ₂ (h.finrank_end_pow3 hK 2) h2
  -- `Y ≅ 𝟙 ⊞ S ⊞ S ⊗ S ⊞ Z`
  let e : Y ≅ 𝟙_ C ⊞ (S ⊞ ((S ⊗ S) ⊞ Z)) :=
    e₁ ≪≫ biprod.mapIso (Iso.refl _) (e₂ ≪≫ biprod.mapIso (Iso.refl _) e₃)
  have hZY : K (Z ⊗ Y) := hK.prop_tensor hZ hY
  have hSY : K (S ⊗ Y) := hpY 1
  have hSSY : K ((S ⊗ S) ⊗ Y) := hpY 2
  -- the two decompositions of `Y ⊗ Y`
  have key : ∀ W, K W → finrank k (Z ⊗ Y ⟶ W) = finrank k (𝟙_ C ⟶ W) := fun W hW => by
    obtain ⟨sq⟩ := h.square
    have hl : finrank k (Y ⊗ Y ⟶ W) = finrank k (𝟙_ C ⟶ W) + finrank k (Y ⟶ W) +
        (finrank k (S ⊗ Y ⟶ W) + finrank k ((S ⊗ S) ⊗ Y ⟶ W)) := by
      rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) sq (Iso.refl W),
        hS.finrank_biprod_hom (hS.prop_biprod hK.prop_unit hY)
          (hS.prop_biprod hSY hSSY) hW,
        hS.finrank_biprod_hom hK.prop_unit hY hW, hS.finrank_biprod_hom hSY hSSY hW]
    have hr : finrank k (Y ⊗ Y ⟶ W) = finrank k (Y ⟶ W) +
        (finrank k (S ⊗ Y ⟶ W) + (finrank k ((S ⊗ S) ⊗ Y ⟶ W) +
          finrank k (Z ⊗ Y ⟶ W))) := by
      rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := k)
          (whiskerRightIso e Y ≪≫ biprodWhiskerRightIso _ _ Y ≪≫
            biprod.mapIso (λ_ Y) (biprodWhiskerRightIso _ _ Y ≪≫
              biprod.mapIso (Iso.refl _) (biprodWhiskerRightIso _ _ Y))) (Iso.refl W),
        hS.finrank_biprod_hom hY (hS.prop_biprod hSY (hS.prop_biprod hSSY hZY)) hW,
        hS.finrank_biprod_hom hSY (hS.prop_biprod hSSY hZY) hW,
        hS.finrank_biprod_hom hSSY hZY hW]
    omega
  -- so `Z ⊗ Y` has one-dimensional endomorphisms
  have hend : finrank k (Z ⊗ Y ⟶ Z ⊗ Y) = 1 := by
    rw [key _ hZY, hS.finrank_comm hK.prop_unit hZY, key _ hK.prop_unit]
    exact hK.finrank_end_unit
  -- but it contains three copies of the endomorphisms of `Z`
  have hZp : ∀ g, K (Z ⊗ pow3 S g) := fun g => hK.prop_tensor hZ (hp g)
  have hZZ : K (Z ⊗ Z) := hK.prop_tensor hZ hZ
  have hge : 3 * finrank k (Z ⟶ Z) ≤ finrank k (Z ⊗ Y ⟶ Z ⊗ Y) := by
    let f : Z ⊗ Y ≅ Z ⊗ pow3 S 0 ⊞ (Z ⊗ pow3 S 1 ⊞ (Z ⊗ pow3 S 2 ⊞ Z ⊗ Z)) :=
      whiskerLeftIso Z e ≪≫ whiskerLeftBiprodIso Z _ _ ≪≫
        biprod.mapIso (Iso.refl _) (whiskerLeftBiprodIso Z _ _ ≪≫
          biprod.mapIso (Iso.refl _) (whiskerLeftBiprodIso Z _ _))
    rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) f f]
    have a1 := hS.finrank_end_add_le (hZp 0)
      (hS.prop_biprod (hZp 1) (hS.prop_biprod (hZp 2) hZZ))
    have a2 := hS.finrank_end_add_le (hZp 1) (hS.prop_biprod (hZp 2) hZZ)
    have a3 := hS.finrank_end_add_le (hZp 2) hZZ
    have c0 := h.finrank_tensor_pow3_hom (k := k) 0 Z Z
    have c1 := h.finrank_tensor_pow3_hom (k := k) 1 Z Z
    have c2 := h.finrank_tensor_pow3_hom (k := k) 2 Z Z
    omega
  have hzero : IsZero Z := hS.isZero_of_finrank_end_eq_zero hZ (by omega)
  have hzero' : IsZero (Z ⊗ Y) := by
    rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, hzero.eq_of_src (𝟙 Z) 0,
      MonoidalPreadditive.zero_whiskerRight]
  have : Subsingleton (Z ⊗ Y ⟶ Z ⊗ Y) := ⟨fun f g => hzero'.eq_of_src f g⟩
  rw [Module.finrank_zero_of_subsingleton] at hend
  exact zero_ne_one hend

end Rules

end CategoryTheory.HaagerupCount
