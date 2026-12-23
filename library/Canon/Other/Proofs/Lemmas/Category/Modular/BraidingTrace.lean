import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace

/-!
# Traces of self-braidings

The twist of an absolutely simple object from the trace of its self-braiding, the scalar by which
a braiding acts on a simple product, and the eighth power of the twist of a simple object whose
square is the unit and a fermion.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]

section Linear

variable [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C]
  [HasScalarEnd_o k (𝟙_ C)]

/-- The trace of the self-braiding is the twist times the dimension. -/
theorem endScalar_catTrace_braiding (X : C) [HasScalarEnd_o k X] :
    endScalar k (catTrace (β_ X X).hom) = twistScalar k X * qdim k X := by
  rw [catTrace_tensor_eq, rightPartialTrace_braiding, endScalar_catTrace_twist]

/-- The double braiding on a product with scalar endomorphisms is its trace divided by the
dimension of the product. -/
theorem monodromy_eq_smul (X Y : C) [HasScalarEnd_o k (X ⊗ Y)] {c : k}
    (hd : qdim k (X ⊗ Y) ≠ 0) (h : hopfLinkScalar k X Y = c * qdim k (X ⊗ Y)) :
    (β_ X Y).hom ≫ (β_ Y X).hom = c • 𝟙 (X ⊗ Y) := by
  rw [← endScalar_eq_iff]
  refine mul_right_cancel₀ hd ?_
  rw [← h, hopfLinkScalar, ← catTrace_eq_smul_qdim, endScalar_smul_id]

/-- On a simple square of dimension equal to that of the object the self-braiding is the twist. -/
theorem braiding_self_eq_smul (X : C) [HasScalarEnd_o k X] [HasScalarEnd_o k (X ⊗ X)]
    (hd : qdim k X ≠ 0) (h : qdim k (X ⊗ X) = qdim k X) :
    (β_ X X).hom = twistScalar k X • 𝟙 (X ⊗ X) := by
  rw [← endScalar_eq_iff]
  refine mul_right_cancel₀ hd ?_
  rw [← endScalar_catTrace_braiding X]
  conv_rhs => rw [← endScalar_smul_id (k := k) (β_ X X).hom, catTrace_eq_smul_qdim, h]

end Linear

section Summands

variable [Abelian C] [Linear k C]

/-- An endomorphism of a sum of two objects without morphisms from the first to the second acts
on the first by a scalar if that has scalar endomorphisms. -/
theorem inl_comp_eq_smul {A B W : C} [HasScalarEnd_o k A] (e : W ≅ A ⊞ B)
    (hAB : ∀ g : A ⟶ B, g = 0) (φ : W ⟶ W) :
    biprod.inl ≫ e.inv ≫ φ =
      endScalar k (biprod.inl ≫ e.inv ≫ φ ≫ e.hom ≫ biprod.fst) • (biprod.inl ≫ e.inv) := by
  rw [← cancel_mono e.hom]
  apply biprod.hom_ext
  · simp
  · simp [hAB]

end Summands

section Ising

variable [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [HasScalarEnd_o k (𝟙_ C)]

open RibbonCategory (twist twist_naturality twist_tensor twist_tensorUnit)

/-- The twist times the dimension of an object whose square is the unit and an object `f`: the
sum of the scalars by which the self-braiding acts on the two summands, weighted by dimensions. -/
theorem twistScalar_mul_qdim_eq_add {X f : C} [HasScalarEnd_o k X] [HasScalarEnd_o k f]
    (hhom : ∀ g : 𝟙_ C ⟶ f, g = 0) (hhom' : ∀ g : f ⟶ 𝟙_ C, g = 0) (e : X ⊗ X ≅ 𝟙_ C ⊞ f)
    {u : 𝟙_ C ⟶ X ⊗ X} (hu : u ≠ 0) {R : k} (hR : u ≫ (β_ X X).hom = R • u)
    {v : f ⟶ X ⊗ X} (hv : v ≠ 0) {S : k} (hS : v ≫ (β_ X X).hom = S • v) :
    twistScalar k X * qdim k X = R + S * qdim k f := by
  set c := (β_ X X).hom with hc
  let i := biprod.inl ≫ e.inv
  let j := biprod.inr ≫ e.inv
  have hi : u = endScalar k (u ≫ e.hom ≫ biprod.fst) • i := by
    rw [← cancel_mono e.hom]
    apply biprod.hom_ext <;> simp [i, hhom]
  have hj : v = endScalar k (v ≫ e.hom ≫ biprod.snd) • j := by
    rw [← cancel_mono e.hom]
    apply biprod.hom_ext <;> simp [j, hhom']
  have hiR : i ≫ c = R • i := by
    rw [hi, Linear.smul_comp, smul_comm R] at hR
    refine smul_right_injective _ (fun h0 => hu ?_) hR
    rw [hi, h0, zero_smul]
  have hjS : j ≫ c = S • j := by
    rw [hj, Linear.smul_comp, smul_comm S] at hS
    refine smul_right_injective _ (fun h0 => hv ?_) hS
    rw [hj, h0, zero_smul]
  have htot : 𝟙 (X ⊗ X) = (e.hom ≫ biprod.fst) ≫ i + (e.hom ≫ biprod.snd) ≫ j := by
    simp only [i, j, Category.assoc]
    rw [← Preadditive.comp_add, ← Category.assoc biprod.fst, ← Category.assoc biprod.snd,
      ← Preadditive.add_comp, biprod.total, Category.id_comp, e.hom_inv_id]
  have ip : i ≫ e.hom ≫ biprod.fst = 𝟙 _ := by simp [i]
  have jq : j ≫ e.hom ≫ biprod.snd = 𝟙 _ := by simp [j]
  clear_value i j
  rw [← endScalar_catTrace_braiding X, ← hc]
  conv_lhs => rw [← Category.id_comp c, htot, Preadditive.add_comp, Category.assoc,
    Category.assoc, Category.assoc, Category.assoc, hiR, hjS]
  simp only [Linear.comp_smul, catTrace_add, catTrace_smul]
  rw [← Category.assoc e.hom, ← Category.assoc e.hom, catTrace_comp_comm _ i,
    catTrace_comp_comm _ j, ip, jq, catTrace_id, catTrace_id, catDim_unit,
    endScalar_add (k := k) (R • 𝟙 (𝟙_ C)), endScalar_smul, endScalar_smul, endScalar_id, mul_one,
    qdim]

/-- If the square of an object of squared dimension two is the unit and an object of dimension
one and twist `-1`, the twist of the object has eighth power `-1`. -/
theorem twistScalar_pow_eight {X f : C} [HasScalarEnd_o k X] [HasScalarEnd_o k f] (h2 : (2 : k) ≠ 0)
    (hX : qdim k X ^ 2 = 2) (hf : qdim k f = 1) (hθ : twistScalar k f = -1)
    (hhom : ∀ g : 𝟙_ C ⟶ f, g = 0) (hhom' : ∀ g : f ⟶ 𝟙_ C, g = 0)
    (e : X ⊗ X ≅ 𝟙_ C ⊞ f) : twistScalar k X ^ 8 = -1 := by
  set θ := twistScalar k X with hθX
  set c := (β_ X X).hom with hc
  let e' : X ⊗ X ≅ f ⊞ 𝟙_ C := e ≪≫ biprod.braiding _ _
  set R := endScalar k (biprod.inl ≫ e.inv ≫ c ≫ e.hom ≫ biprod.fst)
  set S := endScalar k (biprod.inl ≫ e'.inv ≫ c ≫ e'.hom ≫ biprod.fst)
  set i := biprod.inl ≫ e.inv with hi
  set j := biprod.inl ≫ e'.inv with hj
  have hR : i ≫ c = R • i := by rw [hi, Category.assoc]; exact inl_comp_eq_smul e hhom c
  have hS : j ≫ c = S • j := by rw [hj, Category.assoc]; exact inl_comp_eq_smul e' hhom' c
  have ip : i ≫ e.hom ≫ biprod.fst = 𝟙 _ := by simp [hi]
  have jq : j ≫ e'.hom ≫ biprod.fst = 𝟙 _ := by simp [hj]
  clear_value i j R S
  have hne : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) ≠ 0 := fun h => by
    simpa [endScalar_id] using endScalar_eq_iff.2 (h.trans (zero_smul k _).symm)
  have hsum : R + S = θ * qdim k X := by
    rw [hθX, twistScalar_mul_qdim_eq_add hhom hhom' e
      (u := i) (fun h => hne (by rw [← ip, h, zero_comp])) hR
      (v := j) (fun h => ?_) hS, hf, mul_one]
    exact one_ne_zero (α := k) <| by
      rw [← endScalar_id (k := k) (X := f), endScalar_eq_iff, ← jq, h, zero_comp, zero_smul]
  have htw : (twist (X ⊗ X)).hom = (θ * θ) • (c ≫ c) := by
    rw [twist_tensor, twist_eq_smul (k := k) X, ← hθX]
    simp [tensorHom_def, smul_smul, hc]
  have hi2 : (θ * θ * (R * R)) • i = i := by
    calc _ = i ≫ (twist (X ⊗ X)).hom := by
          rw [htw, Linear.comp_smul, reassoc_of% hR, Linear.smul_comp, hR, smul_smul, smul_smul,
            mul_assoc (θ * θ)]
      _ = i := by rw [twist_naturality, twist_tensorUnit]; simp
  have hj2 : (θ * θ * (S * S)) • j = (-1 : k) • j := by
    calc _ = j ≫ (twist (X ⊗ X)).hom := by
          rw [htw, Linear.comp_smul, reassoc_of% hS, Linear.smul_comp, hS, smul_smul, smul_smul,
            mul_assoc (θ * θ)]
      _ = _ := by rw [twist_naturality, twist_eq_smul (k := k) f, hθ]; simp
  have hR2 : (θ * R) ^ 2 = 1 := by
    have h := congrArg (fun g => endScalar k (g ≫ e.hom ≫ biprod.fst)) hi2
    simp only [Linear.smul_comp, ip, endScalar_smul, endScalar_id, mul_one] at h
    linear_combination h
  have hS2 : (θ * S) ^ 2 = -1 := by
    have h := congrArg (fun g => endScalar k (g ≫ e'.hom ≫ biprod.fst)) hj2
    simp only [Linear.smul_comp, jq, endScalar_smul, endScalar_id, mul_one] at h
    linear_combination h
  have hprod : θ * R * (θ * S) = θ ^ 4 := by
    refine mul_left_cancel₀ h2 ?_
    linear_combination (θ * (R + S) + θ * (θ * qdim k X)) * θ * hsum + θ ^ 4 * hX - hR2 - hS2
  calc θ ^ 8 = (θ * R * (θ * S)) ^ 2 := by rw [hprod, ← pow_mul]
    _ = -1 := by rw [mul_pow, hR2, hS2, one_mul]

end Ising

end Canon
