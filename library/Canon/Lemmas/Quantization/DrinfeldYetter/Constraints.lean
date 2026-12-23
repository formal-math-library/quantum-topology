/-
Associativity constraint and braiding of dimodules from a Drinfeld associator.
-/
import Canon.Lemmas.Quantization.DrinfeldYetter.Legs
import Canon.Lemmas.Quantization.EvalIntertwine

/-!
# The constraints of the category of Drinfeld–Yetter modules

For a Drinfeld associator `Φ` with parameter `1` and dimodules `U`, `V`, `W` the associativity
constraint is the reassociation after `Φ(ħ t₁₂, ħ t₂₃)` and the braiding is the exchange after
`exp(ħ t / 2)`, where `t` is the infinitesimal braiding.  This file proves the pentagon, the two
hexagons, the triangle and naturality for these series of linear maps.

## Main definitions

* `LieBialgebra.Dimodule.assocSeries`, `LieBialgebra.Dimodule.assocInvSeries`,
  `LieBialgebra.Dimodule.braidSeries`, `LieBialgebra.Dimodule.braidInvSeries`.

## Main results

* `LieBialgebra.Dimodule.pentagon`, `LieBialgebra.Dimodule.hexagon_forward`,
  `LieBialgebra.Dimodule.hexagon_reverse`, `LieBialgebra.Dimodule.triangle`.
-/

open TensorProduct Associator

universe u v v' w₁ w₂ w₃ w₄ w₁' w₂' w₃'

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option maxSynthPendingDepth 3

namespace LieBialgebra.Dimodule

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {L : LieBialgebra k g}
  {A : Type w₁} [AddCommGroup A] [Module k A] {B : Type w₂} [AddCommGroup B] [Module k B]
  {C : Type w₃} [AddCommGroup C] [Module k C] {D : Type w₄} [AddCommGroup D] [Module k D]

/-- The structure of the first of three factors. -/
noncomputable abbrev fst₃ (a : Dimodule L A) (B : Type w₂) [AddCommGroup B] [Module k B]
    (C : Type w₃) [AddCommGroup C] [Module k C] : Dimodule L ((A ⊗[k] B) ⊗[k] C) :=
  (a.rTensor B).rTensor C

/-- The structure of the second of three factors. -/
noncomputable abbrev snd₃ (b : Dimodule L B) (A : Type w₁) [AddCommGroup A] [Module k A]
    (C : Type w₃) [AddCommGroup C] [Module k C] : Dimodule L ((A ⊗[k] B) ⊗[k] C) :=
  (b.lTensor A).rTensor C

/-- The structure of the third of three factors. -/
noncomputable abbrev trd₃ (c : Dimodule L C) (A : Type w₁) [AddCommGroup A] [Module k A]
    (B : Type w₂) [AddCommGroup B] [Module k B] : Dimodule L ((A ⊗[k] B) ⊗[k] C) :=
  c.lTensor (A ⊗[k] B)

/-- The structures of the first and second of three factors commute. -/
theorem commutes₁₂ (a : Dimodule L A) (b : Dimodule L B) :
    Commutes (fst₃ a B C) (snd₃ b A C) :=
  (commutes_rTensor_lTensor a b).rTensor

/-- The structures of the first and third of three factors commute. -/
theorem commutes₁₃ (a : Dimodule L A) (c : Dimodule L C) :
    Commutes (fst₃ a B C) (trd₃ c A B) :=
  commutes_rTensor_lTensor _ c

/-- The structures of the second and third of three factors commute. -/
theorem commutes₂₃ (b : Dimodule L B) (c : Dimodule L C) :
    Commutes (snd₃ b A C) (trd₃ c A B) :=
  commutes_rTensor_lTensor _ c

/-- A triple tensor product is the sum of the structures of its three factors. -/
theorem tensor_tensor (a : Dimodule L A) (b : Dimodule L B) (c : Dimodule L C) :
    (a.tensor b).tensor c =
      ((fst₃ a B C).add (snd₃ b A C) (commutes₁₂ a b)).add (trd₃ c A B)
        ((commutes₁₂ a b).add_left (commutes₁₃ a c) (commutes₂₃ b c)) :=
  ext' (by simp [tensor, add_rTensor]) (by simp [tensor, add_rTensor])

variable [Algebra ℚ k] (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2)))
  (a : Dimodule L A) (b : Dimodule L B) (c : Dimodule L C) (d : Dimodule L D)

/-- The series `Φ(ħ t₁₂, ħ t₂₃)` on three factors. -/
noncomputable def assocEval : PowerSeries (Module.End k ((A ⊗[k] B) ⊗[k] C)) :=
  eval Φ (casimir (fst₃ a B C) (snd₃ b A C)) (casimir (snd₃ b A C) (trd₃ c A B))

/-- The associativity constraint. -/
noncomputable def assocSeries : ℕ → (A ⊗[k] B) ⊗[k] C →ₗ[k] A ⊗[k] (B ⊗[k] C) :=
  FormalHom.comp (FormalHom.const (TensorProduct.assoc k A B C).toLinearMap)
    (FormalHom.ofSeries (assocEval Φ a b c))

/-- The inverse associativity constraint. -/
noncomputable def assocInvSeries : ℕ → A ⊗[k] (B ⊗[k] C) →ₗ[k] (A ⊗[k] B) ⊗[k] C :=
  FormalHom.comp
    (FormalHom.ofSeries
      (eval Φ (casimir (snd₃ b A C) (trd₃ c A B)) (casimir (fst₃ a B C) (snd₃ b A C))))
    (FormalHom.const (TensorProduct.assoc k A B C).symm.toLinearMap)

/-- The braiding. -/
noncomputable def braidSeries : ℕ → A ⊗[k] B →ₗ[k] B ⊗[k] A :=
  FormalHom.comp (FormalHom.const (TensorProduct.comm k A B).toLinearMap)
    (FormalHom.ofSeries (PowerSeries.halfExp k (casimir (a.rTensor B) (b.lTensor A))))

/-- The inverse braiding. -/
noncomputable def braidInvSeries : ℕ → B ⊗[k] A →ₗ[k] A ⊗[k] B :=
  FormalHom.comp
    (FormalHom.ofSeries (PowerSeries.halfExp k (-casimir (a.rTensor B) (b.lTensor A))))
    (FormalHom.const (TensorProduct.comm k A B).symm.toLinearMap)

variable {Φ}

/-- The inverse constraint is a left inverse of the associativity constraint. -/
theorem assocInvSeries_comp (hΦ : IsDrinfeldAssociator (1 : k) Φ) :
    FormalHom.comp (assocInvSeries Φ a b c) (assocSeries Φ a b c) =
      FormalHom.const LinearMap.id := by
  rw [assocInvSeries, assocSeries, FormalHom.comp_assoc, ← FormalHom.comp_assoc (FormalHom.const _),
    FormalHom.const_comp_const, LinearEquiv.symm_comp, FormalHom.const_id_comp, ← FormalHom.ofSeries_mul,
    assocEval, hΦ.eval_swap_mul, FormalHom.ofSeries_one]

/-- The inverse constraint is a right inverse of the associativity constraint. -/
theorem assocSeries_comp_inv (hΦ : IsDrinfeldAssociator (1 : k) Φ) :
    FormalHom.comp (assocSeries Φ a b c) (assocInvSeries Φ a b c) =
      FormalHom.const LinearMap.id := by
  rw [assocInvSeries, assocSeries, FormalHom.comp_assoc, ← FormalHom.comp_assoc (FormalHom.ofSeries _),
    ← FormalHom.ofSeries_mul, assocEval, hΦ.eval_swap_mul, FormalHom.ofSeries_one,
    FormalHom.const_id_comp, FormalHom.const_comp_const, LinearEquiv.comp_symm]

/-- The inverse braiding is a left inverse of the braiding. -/
theorem braidInvSeries_comp :
    FormalHom.comp (braidInvSeries a b) (braidSeries a b) = FormalHom.const LinearMap.id := by
  rw [braidInvSeries, braidSeries, FormalHom.comp_assoc, ← FormalHom.comp_assoc (FormalHom.const _),
    FormalHom.const_comp_const, LinearEquiv.symm_comp, FormalHom.const_id_comp, ← FormalHom.ofSeries_mul,
    PowerSeries.halfExp_neg_mul, FormalHom.ofSeries_one]

/-- The inverse braiding is a right inverse of the braiding. -/
theorem braidSeries_comp_inv :
    FormalHom.comp (braidSeries a b) (braidInvSeries a b) = FormalHom.const LinearMap.id := by
  rw [braidInvSeries, braidSeries, FormalHom.comp_assoc, ← FormalHom.comp_assoc (FormalHom.ofSeries _),
    ← FormalHom.ofSeries_mul, PowerSeries.halfExp_mul_neg, FormalHom.ofSeries_one,
    FormalHom.const_id_comp, FormalHom.const_comp_const, LinearEquiv.comp_symm]

variable (Φ)

omit [Algebra ℚ k] in
/-- The braiding of the first two factors is an endomorphism of the triple product. -/
theorem casimir₁₂_mem :
    casimir (fst₃ a B C) (snd₃ b A C) ∈ endomorphisms ((a.tensor b).tensor c) := by
  rw [tensor_tensor]
  exact (isHom_casimir_add (commutes₁₂ a b)).add_structure
    (isHom_casimir_of_commutes (commutes₁₃ a c).symm (commutes₂₃ b c).symm)

omit [Algebra ℚ k] in
/-- The braiding of the last two factors is an endomorphism of the triple product. -/
theorem casimir₂₃_mem :
    casimir (snd₃ b A C) (trd₃ c A B) ∈ endomorphisms ((a.tensor b).tensor c) := by
  rw [tensor_tensor, add_assoc' (commutes₁₂ a b) (commutes₁₃ a c) (commutes₂₃ b c)]
  exact (isHom_casimir_of_commutes (commutes₁₂ a b) (commutes₁₃ a c)).add_structure
    (isHom_casimir_add (commutes₂₃ b c))

omit [Algebra ℚ k] in
/-- Reassociation is a morphism of dimodules. -/
theorem isHom_assoc :
    IsHom LinearMap.id ((a.tensor b).tensor c) (a.tensor (b.tensor c))
      (TensorProduct.assoc k A B C).toLinearMap := by
  have h : a.tensor (b.tensor c) = (a.rTensor (B ⊗[k] C)).add
      (((b.rTensor C).lTensor A).add ((c.lTensor B).lTensor A)
        (commutes_rTensor_lTensor b c).lTensor)
      (by
        rw [← add_lTensor (commutes_rTensor_lTensor b c)]
        exact commutes_rTensor_lTensor _ _) :=
    ext' (by simp [tensor, add_lTensor]) (by simp [tensor, add_lTensor])
  rw [h, tensor_tensor, add_assoc' (commutes₁₂ a b) (commutes₁₃ a c) (commutes₂₃ b c)]
  exact (isHom_assoc_fst a).add_structure ((isHom_assoc_snd b).add_structure (isHom_assoc_trd c))

omit [Algebra ℚ k] in
/-- Exchanging two factors is a morphism of dimodules. -/
theorem isHom_comm_tensor :
    IsHom LinearMap.id (a.tensor b) (b.tensor a) (TensorProduct.comm k A B).toLinearMap := by
  have h : b.tensor a = (a.lTensor B).add (b.rTensor A) (commutes_rTensor_lTensor b a).symm :=
    ext' (by simp [tensor, _root_.add_comm]) (by simp [tensor, _root_.add_comm])
  rw [h]
  exact (isHom_comm a).add_structure (isHom_comm' b)

omit [Algebra ℚ k] in
/-- Every coefficient of the associativity constraint is a morphism. -/
theorem isHom_assocSeries (n : ℕ) :
    IsHom LinearMap.id ((a.tensor b).tensor c) (a.tensor (b.tensor c))
      (assocSeries Φ a b c n) := by
  rw [assocSeries, FormalHom.const_comp]
  exact (isHom_assoc a b c).comp (coeff_eval_mem Φ (endomorphisms _) (casimir₁₂_mem a b c)
    (casimir₂₃_mem a b c) n)

omit [Algebra ℚ k] in
/-- Every coefficient of the inverse constraint is a morphism. -/
theorem isHom_assocInvSeries (n : ℕ) :
    IsHom LinearMap.id (a.tensor (b.tensor c)) ((a.tensor b).tensor c)
      (assocInvSeries Φ a b c n) := by
  rw [assocInvSeries, FormalHom.comp_const]
  exact IsHom.comp (φ := LinearMap.id) (ψ := LinearMap.id)
    (coeff_eval_mem Φ (endomorphisms _) (casimir₂₃_mem a b c) (casimir₁₂_mem a b c) n)
    (isHom_assoc a b c).symm

/-- The coefficients of the half exponential of an element of a subalgebra lie in it. -/
theorem halfExp_coeff_mem (S : Subalgebra k (Module.End k A)) {T : Module.End k A} (hT : T ∈ S)
    (n : ℕ) : PowerSeries.coeff n (PowerSeries.halfExp k T) ∈ S := by
  rw [PowerSeries.coeff_halfExp]
  exact S.smul_mem (S.pow_mem hT n) _

/-- Every coefficient of the braiding is a morphism. -/
theorem isHom_braidSeries (n : ℕ) :
    IsHom LinearMap.id (a.tensor b) (b.tensor a) (braidSeries a b n) := by
  rw [braidSeries, FormalHom.const_comp]
  exact (isHom_comm_tensor a b).comp
    (halfExp_coeff_mem (endomorphisms (a.tensor b))
      (isHom_casimir_add (commutes_rTensor_lTensor a b)) n)

/-- Every coefficient of the inverse braiding is a morphism. -/
theorem isHom_braidInvSeries (n : ℕ) :
    IsHom LinearMap.id (b.tensor a) (a.tensor b) (braidInvSeries a b n) := by
  rw [braidInvSeries, FormalHom.comp_const]
  exact IsHom.comp (φ := LinearMap.id) (ψ := LinearMap.id)
    (halfExp_coeff_mem (endomorphisms (a.tensor b))
      ((endomorphisms (a.tensor b)).neg_mem (isHom_casimir_add (commutes_rTensor_lTensor a b))) n)
    (isHom_comm_tensor a b).symm

section Natural

variable {g' : Type v'} [LieRing g'] [LieAlgebra k g'] {L' : LieBialgebra k g'}
  {φ : g →ₗ[k] g'}
  {A' : Type w₁'} [AddCommGroup A'] [Module k A'] {B' : Type w₂'} [AddCommGroup B'] [Module k B']
  {C' : Type w₃'} [AddCommGroup C'] [Module k C']
  (a' : Dimodule L' A') (b' : Dimodule L' B') (c' : Dimodule L' C')

omit [Algebra ℚ k] in
/-- A series that respects the three legs intertwines the values of `Φ`. -/
theorem comp_assocEval {f : ℕ → (A ⊗[k] B) ⊗[k] C →ₗ[k] (A' ⊗[k] B') ⊗[k] C'}
    (h₁ : ∀ n, IsHom φ (fst₃ a B C) (fst₃ a' B' C') (f n))
    (h₂ : ∀ n, IsHom φ (snd₃ b A C) (snd₃ b' A' C') (f n))
    (h₃ : ∀ n, IsHom φ (trd₃ c A B) (trd₃ c' A' B') (f n)) :
    FormalHom.comp f (FormalHom.ofSeries (assocEval Φ a b c)) =
      FormalHom.comp (FormalHom.ofSeries (assocEval Φ a' b' c')) f :=
  FormalHom.comp_ofSeries_eval (fun n => (h₁ n).casimir (h₂ n)) (fun n => (h₂ n).casimir (h₃ n)) Φ

/-- A series that respects the two legs intertwines the exponential series. -/
theorem comp_halfExp {f : ℕ → A ⊗[k] B →ₗ[k] A' ⊗[k] B'}
    (h₁ : ∀ n, IsHom φ (a.rTensor B) (a'.rTensor B') (f n))
    (h₂ : ∀ n, IsHom φ (b.lTensor A) (b'.lTensor A') (f n)) :
    FormalHom.comp f
        (FormalHom.ofSeries (PowerSeries.halfExp k (casimir (a.rTensor B) (b.lTensor A)))) =
      FormalHom.comp
        (FormalHom.ofSeries (PowerSeries.halfExp k (casimir (a'.rTensor B') (b'.lTensor A')))) f :=
  FormalHom.comp_ofSeries_halfExp fun n => (h₁ n).casimir (h₂ n)

end Natural

variable {Φ}

/-- The pentagon equation of the values of `Φ` on four pairwise commuting structures. -/
theorem casimir_pentagon {V : Type w₁} [AddCommGroup V] [Module k V]
    (hΦ : IsDrinfeldAssociator (1 : k) Φ) {p q r s : Dimodule L V} (hpq : Commutes p q)
    (hpr : Commutes p r) (hps : Commutes p s) (hqr : Commutes q r) (hqs : Commutes q s)
    (hrs : Commutes r s) :
    eval Φ (casimir q r) (casimir r s) *
          eval Φ (casimir p q + casimir p r) (casimir q s + casimir r s) *
        eval Φ (casimir p q) (casimir q r) =
      eval Φ (casimir p q) (casimir q r + casimir q s) *
        eval Φ (casimir p r + casimir q r) (casimir r s) := by
  let P : Fin 4 → Dimodule L V := ![p, q, r, s]
  have hc : ∀ i j, i ≠ j → Commutes (P i) (P j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [P] at hij ⊢ <;>
      first | assumption | exact Commutes.symm (by assumption)
  exact hΦ.eval_pentagon (fun i j => casimir (P i) (P j)) (fun i j => casimir_comm _ _)
    (fun i j l hij hil hjl => (commute_casimir_add (hc i j hij) (hc i l hil) (hc j l hjl)).eq)
    (fun i j l m _ _ hil him hjl hjm =>
      (commute_casimir_casimir (hc i l hil) (hc i m him) (hc j l hjl) (hc j m hjm)).eq)

/-- The structure of the fourth of four factors. -/
noncomputable abbrev fth₄ (d : Dimodule L D) (A : Type w₁) [AddCommGroup A] [Module k A]
    (B : Type w₂) [AddCommGroup B] [Module k B] (C : Type w₃) [AddCommGroup C] [Module k C] :
    Dimodule L (((A ⊗[k] B) ⊗[k] C) ⊗[k] D) :=
  d.lTensor ((A ⊗[k] B) ⊗[k] C)

omit [Algebra ℚ k] in
/-- Tensoring the value of `Φ` on three factors with a fourth gives its value on the first three. -/
theorem rTensor_assocEval :
    FormalHom.rTensor D (FormalHom.ofSeries (assocEval Φ a b c)) =
      FormalHom.ofSeries (eval Φ
        (casimir ((fst₃ a B C).rTensor D) ((snd₃ b A C).rTensor D))
        (casimir ((snd₃ b A C).rTensor D) ((trd₃ c A B).rTensor D))) := by
  rw [FormalHom.rTensor_ofSeries, PowerSeries.mapAlgHom_apply, assocEval,
    ← AlgHom.toRingHom_eq_coe, map_eval]
  simp only [casimir_rTensor]
  rfl

omit [Algebra ℚ k] in
/-- The value of `Φ` with a doubled first argument expands by additivity of the braidings. -/
theorem assocEval_tensor_left :
    assocEval Φ (a.tensor b) c d = eval Φ
      (casimir ((fst₃ a B C).rTensor D) ((trd₃ c A B).rTensor D) +
        casimir ((snd₃ b A C).rTensor D) ((trd₃ c A B).rTensor D))
      (casimir ((trd₃ c A B).rTensor D) (fth₄ d A B C)) := by
  rw [← casimir_add_left _ _ _ (commutes₁₂ a b).rTensor, assocEval]
  simp only [fst₃, tensor, add_rTensor]

omit [Algebra ℚ k] in
/-- Reassociation turns the value of `Φ` with a doubled middle argument into the expanded one. -/
theorem assocEval_tensor_middle :
    FormalHom.comp (FormalHom.const ((TensorProduct.assoc k A B C).toLinearMap.rTensor D))
        (FormalHom.ofSeries (eval Φ
          (casimir ((fst₃ a B C).rTensor D) ((snd₃ b A C).rTensor D) +
            casimir ((fst₃ a B C).rTensor D) ((trd₃ c A B).rTensor D))
          (casimir ((snd₃ b A C).rTensor D) (fth₄ d A B C) +
            casimir ((trd₃ c A B).rTensor D) (fth₄ d A B C)))) =
      FormalHom.comp (FormalHom.ofSeries (assocEval Φ a (b.tensor c) d))
        (FormalHom.const ((TensorProduct.assoc k A B C).toLinearMap.rTensor D)) := by
  have h12 : Commutes ((snd₃ b A C).rTensor D) ((trd₃ c A B).rTensor D) :=
    (commutes₂₃ b c).rTensor
  have hA : IsHom LinearMap.id ((fst₃ a B C).rTensor D) (fst₃ a (B ⊗[k] C) D)
      ((TensorProduct.assoc k A B C).toLinearMap.rTensor D) :=
    (isHom_assoc_fst a).rTensor LinearMap.id
  have hBC : IsHom LinearMap.id (((snd₃ b A C).rTensor D).add ((trd₃ c A B).rTensor D) h12)
      (snd₃ (b.tensor c) A D) ((TensorProduct.assoc k A B C).toLinearMap.rTensor D) := by
    simp only [snd₃, tensor, add_lTensor, add_rTensor]
    exact ((isHom_assoc_snd b).rTensor LinearMap.id).add_structure
      ((isHom_assoc_trd c).rTensor LinearMap.id)
  have hD : IsHom LinearMap.id (fth₄ d A B C) (trd₃ d A (B ⊗[k] C))
      ((TensorProduct.assoc k A B C).toLinearMap.rTensor D) :=
    (IsHom.id d).lTensor (TensorProduct.assoc k A B C).toLinearMap
  rw [← casimir_add_right _ _ _ h12, ← casimir_add_left _ _ _ h12]
  exact FormalHom.const_comp_ofSeries_eval (hA.casimir hBC) (hBC.casimir hD) Φ

omit [Algebra ℚ k] in
/-- Reassociation turns the value of `Φ` with a doubled last argument into the expanded one. -/
theorem assocEval_tensor_right :
    FormalHom.comp (FormalHom.const (TensorProduct.assoc k (A ⊗[k] B) C D).toLinearMap)
        (FormalHom.ofSeries (eval Φ
          (casimir ((fst₃ a B C).rTensor D) ((snd₃ b A C).rTensor D))
          (casimir ((snd₃ b A C).rTensor D) ((trd₃ c A B).rTensor D) +
            casimir ((snd₃ b A C).rTensor D) (fth₄ d A B C)))) =
      FormalHom.comp (FormalHom.ofSeries (assocEval Φ a b (c.tensor d)))
        (FormalHom.const (TensorProduct.assoc k (A ⊗[k] B) C D).toLinearMap) := by
  have h23 : Commutes ((trd₃ c A B).rTensor D) (fth₄ d A B C) := commutes_rTensor_lTensor _ d
  have hA : IsHom LinearMap.id ((fst₃ a B C).rTensor D) (fst₃ a B (C ⊗[k] D))
      (TensorProduct.assoc k (A ⊗[k] B) C D).toLinearMap := isHom_assoc_fst (a.rTensor B)
  have hB : IsHom LinearMap.id ((snd₃ b A C).rTensor D) (snd₃ b A (C ⊗[k] D))
      (TensorProduct.assoc k (A ⊗[k] B) C D).toLinearMap := isHom_assoc_fst (b.lTensor A)
  have hCD : IsHom LinearMap.id (((trd₃ c A B).rTensor D).add (fth₄ d A B C) h23)
      (trd₃ (c.tensor d) A B) (TensorProduct.assoc k (A ⊗[k] B) C D).toLinearMap := by
    simp only [trd₃, tensor, add_lTensor]
    exact (isHom_assoc_snd c).add_structure (isHom_assoc_trd d)
  rw [← casimir_add_right _ _ _ h23]
  exact FormalHom.const_comp_ofSeries_eval (hA.casimir hB) (hB.casimir hCD) Φ

omit [Algebra ℚ k] in
/-- Reassociation turns the value of `Φ` on the last three of four factors into a tensored one. -/
theorem lTensor_assocEval :
    FormalHom.comp
        (FormalHom.const ((TensorProduct.assoc k A (B ⊗[k] C) D).toLinearMap ∘ₗ
          (TensorProduct.assoc k A B C).toLinearMap.rTensor D))
        (FormalHom.ofSeries (eval Φ
          (casimir ((snd₃ b A C).rTensor D) ((trd₃ c A B).rTensor D))
          (casimir ((trd₃ c A B).rTensor D) (fth₄ d A B C)))) =
      FormalHom.comp (FormalHom.lTensor A (FormalHom.ofSeries (assocEval Φ b c d)))
        (FormalHom.const ((TensorProduct.assoc k A (B ⊗[k] C) D).toLinearMap ∘ₗ
          (TensorProduct.assoc k A B C).toLinearMap.rTensor D)) := by
  rw [FormalHom.lTensor_ofSeries, PowerSeries.mapAlgHom_apply, assocEval,
    ← AlgHom.toRingHom_eq_coe, map_eval]
  have hB : IsHom LinearMap.id ((snd₃ b A C).rTensor D) ((fst₃ b C D).lTensor A)
      ((TensorProduct.assoc k A (B ⊗[k] C) D).toLinearMap ∘ₗ
        (TensorProduct.assoc k A B C).toLinearMap.rTensor D) :=
    IsHom.comp (φ := LinearMap.id) (ψ := LinearMap.id) (isHom_assoc_snd (b.rTensor C))
      ((isHom_assoc_snd b).rTensor LinearMap.id)
  have hC : IsHom LinearMap.id ((trd₃ c A B).rTensor D) ((snd₃ c B D).lTensor A)
      ((TensorProduct.assoc k A (B ⊗[k] C) D).toLinearMap ∘ₗ
        (TensorProduct.assoc k A B C).toLinearMap.rTensor D) :=
    IsHom.comp (φ := LinearMap.id) (ψ := LinearMap.id) (isHom_assoc_snd (c.lTensor B))
      ((isHom_assoc_trd c).rTensor LinearMap.id)
  have hD : IsHom LinearMap.id (fth₄ d A B C) ((trd₃ d B C).lTensor A)
      ((TensorProduct.assoc k A (B ⊗[k] C) D).toLinearMap ∘ₗ
        (TensorProduct.assoc k A B C).toLinearMap.rTensor D) :=
    IsHom.comp (φ := LinearMap.id) (ψ := LinearMap.id) (isHom_assoc_trd d)
      ((IsHom.id d).lTensor (TensorProduct.assoc k A B C).toLinearMap)
  refine FormalHom.const_comp_ofSeries_eval ?_ ?_ Φ
  · exact (hB.casimir hC).trans (congrArg (· ∘ₗ _) (casimir_lTensor _ _))
  · exact (hC.casimir hD).trans (congrArg (· ∘ₗ _) (casimir_lTensor _ _))

/-- The pentagon identity. -/
theorem pentagon (hΦ : IsDrinfeldAssociator (1 : k) Φ) :
    FormalHom.comp
        (FormalHom.comp (FormalHom.lTensor A (assocSeries Φ b c d))
          (assocSeries Φ a (b.tensor c) d))
        (FormalHom.rTensor D (assocSeries Φ a b c)) =
      FormalHom.comp (assocSeries Φ a b (c.tensor d)) (assocSeries Φ (a.tensor b) c d) := by
  have hp := casimir_pentagon hΦ (commutes₁₂ (C := C) a b).rTensor (commutes₁₃ (B := B) a c).rTensor
    (commutes_rTensor_lTensor (fst₃ a B C) d) (commutes₂₃ (A := A) b c).rTensor
    (commutes_rTensor_lTensor (snd₃ b A C) d) (commutes_rTensor_lTensor (trd₃ c A B) d)
  simp only [assocSeries, FormalHom.lTensor_comp, FormalHom.rTensor_comp, FormalHom.comp_assoc]
  rw [rTensor_assocEval, FormalHom.rTensor_const, assocEval_tensor_left]
  rw [← FormalHom.comp_assoc (FormalHom.ofSeries (assocEval Φ a (b.tensor c) d)),
    ← assocEval_tensor_middle, FormalHom.comp_assoc]
  rw [← FormalHom.comp_assoc (FormalHom.const (TensorProduct.assoc k A (B ⊗[k] C) D).toLinearMap),
    FormalHom.const_comp_const]
  rw [← FormalHom.comp_assoc (FormalHom.lTensor A (FormalHom.ofSeries _)), ← lTensor_assocEval,
    FormalHom.comp_assoc, ← FormalHom.ofSeries_mul, ← FormalHom.ofSeries_mul, ← mul_assoc, hp,
    ← FormalHom.comp_assoc (FormalHom.ofSeries (assocEval Φ a b (c.tensor d))),
    ← assocEval_tensor_right, FormalHom.comp_assoc, ← FormalHom.ofSeries_mul,
    FormalHom.lTensor_const, ← FormalHom.comp_assoc, FormalHom.const_comp_const,
    ← FormalHom.comp_assoc, FormalHom.const_comp_const]
  congr 2
  apply TensorProduct.ext_fourfold
  intro x y z w
  simp

/-- The first hexagon identity. -/
theorem hexagon_forward (hΦ : IsDrinfeldAssociator (1 : k) Φ) :
    FormalHom.comp
        (FormalHom.comp (assocSeries Φ b c a) (braidSeries a (b.tensor c)))
        (assocSeries Φ a b c) =
      FormalHom.comp
        (FormalHom.comp (FormalHom.lTensor B (braidSeries a c)) (assocSeries Φ b a c))
        (FormalHom.rTensor C (braidSeries a b)) := by
  have h12 := commutes₁₂ (C := C) a b
  have h13 := commutes₁₃ (B := B) a c
  have h23 := commutes₂₃ (A := A) b c
  let t₁₂ : Module.End k ((A ⊗[k] B) ⊗[k] C) := casimir (fst₃ a B C) (snd₃ b A C)
  let t₂₃ : Module.End k ((A ⊗[k] B) ⊗[k] C) := casimir (snd₃ b A C) (trd₃ c A B)
  let t₁₃ : Module.End k ((A ⊗[k] B) ⊗[k] C) := casimir (fst₃ a B C) (trd₃ c A B)
  let σ : (A ⊗[k] B) ⊗[k] C →ₗ[k] (B ⊗[k] C) ⊗[k] A :=
    (TensorProduct.comm k A (B ⊗[k] C)).toLinearMap ∘ₗ (TensorProduct.assoc k A B C).toLinearMap
  let τ : (A ⊗[k] B) ⊗[k] C →ₗ[k] (B ⊗[k] A) ⊗[k] C :=
    (TensorProduct.comm k A B).toLinearMap.rTensor C
  let τ' := (TensorProduct.assoc k B A C).toLinearMap ∘ₗ τ
  have e₁ : FormalHom.comp (FormalHom.const (TensorProduct.assoc k A B C).toLinearMap)
        (FormalHom.ofSeries (PowerSeries.halfExp k (t₁₂ + t₁₃))) =
      FormalHom.comp
        (FormalHom.ofSeries
          (PowerSeries.halfExp k (casimir (a.rTensor (B ⊗[k] C)) ((b.tensor c).lTensor A))))
        (FormalHom.const (TensorProduct.assoc k A B C).toLinearMap) := by
    refine FormalHom.const_comp_ofSeries_halfExp ?_
    rw [← casimir_add_right _ _ _ h23, tensor, add_lTensor]
    exact (isHom_assoc_fst a).casimir ((isHom_assoc_snd b).add_structure (isHom_assoc_trd c))
  have e₂ : FormalHom.comp (FormalHom.const σ) (FormalHom.ofSeries (eval Φ t₂₃ t₁₃)) =
      FormalHom.comp (FormalHom.ofSeries (assocEval Φ b c a)) (FormalHom.const σ) := by
    have hA : IsHom LinearMap.id (fst₃ a B C) (trd₃ a B C) σ :=
      IsHom.comp (φ := LinearMap.id) (ψ := LinearMap.id) (isHom_comm a) (isHom_assoc_fst a)
    have hB : IsHom LinearMap.id (snd₃ b A C) (fst₃ b C A) σ :=
      IsHom.comp (φ := LinearMap.id) (ψ := LinearMap.id) (isHom_comm' (b.rTensor C))
        (isHom_assoc_snd b)
    have hC : IsHom LinearMap.id (trd₃ c A B) (snd₃ c B A) σ :=
      IsHom.comp (φ := LinearMap.id) (ψ := LinearMap.id) (isHom_comm' (c.lTensor B))
        (isHom_assoc_trd c)
    refine FormalHom.const_comp_ofSeries_eval (hB.casimir hC) ?_ Φ
    rw [show t₁₃ = casimir (trd₃ c A B) (fst₃ a B C) from casimir_comm _ _]
    exact hC.casimir hA
  have e₃ : FormalHom.rTensor C
        (FormalHom.ofSeries (PowerSeries.halfExp k (casimir (a.rTensor B) (b.lTensor A)))) =
      FormalHom.ofSeries (PowerSeries.halfExp k t₁₂) := by
    rw [FormalHom.rTensor_ofSeries, PowerSeries.mapAlgHom_apply, ← AlgHom.toRingHom_eq_coe, PowerSeries.map_halfExp]
    simp only [t₁₂, casimir_rTensor]
    rfl
  have e₄ : FormalHom.comp (FormalHom.const τ) (FormalHom.ofSeries (eval Φ t₁₂ t₁₃)) =
      FormalHom.comp (FormalHom.ofSeries (assocEval Φ b a c)) (FormalHom.const τ) := by
    have hA : IsHom LinearMap.id (fst₃ a B C) (snd₃ a B C) τ :=
      (isHom_comm a).rTensor LinearMap.id
    have hB : IsHom LinearMap.id (snd₃ b A C) (fst₃ b A C) τ :=
      (isHom_comm' b).rTensor LinearMap.id
    have hC : IsHom LinearMap.id (trd₃ c A B) (trd₃ c B A) τ :=
      (IsHom.id c).lTensor (TensorProduct.comm k A B).toLinearMap
    refine FormalHom.const_comp_ofSeries_eval ?_ (hA.casimir hC) Φ
    rw [show t₁₂ = casimir (snd₃ b A C) (fst₃ a B C) from casimir_comm _ _]
    exact hB.casimir hA
  have e₅ : FormalHom.comp (FormalHom.const τ')
        (FormalHom.ofSeries (PowerSeries.halfExp k t₁₃)) =
      FormalHom.comp (FormalHom.lTensor B
        (FormalHom.ofSeries (PowerSeries.halfExp k (casimir (a.rTensor C) (c.lTensor A)))))
        (FormalHom.const τ') := by
    rw [FormalHom.lTensor_ofSeries, PowerSeries.mapAlgHom_apply, ← AlgHom.toRingHom_eq_coe, PowerSeries.map_halfExp]
    have hA : IsHom LinearMap.id (fst₃ a B C) ((a.rTensor C).lTensor B) τ' :=
      IsHom.comp (φ := LinearMap.id) (ψ := LinearMap.id) (isHom_assoc_snd a)
        ((isHom_comm a).rTensor LinearMap.id)
    have hC : IsHom LinearMap.id (trd₃ c A B) ((c.lTensor A).lTensor B) τ' :=
      IsHom.comp (φ := LinearMap.id) (ψ := LinearMap.id) (isHom_assoc_trd c)
        ((IsHom.id c).lTensor (TensorProduct.comm k A B).toLinearMap)
    exact FormalHom.const_comp_ofSeries_halfExp
      ((hA.casimir hC).trans (congrArg (· ∘ₗ τ') (casimir_lTensor _ _)))
  have r₁ : Commute (t₁₂ + t₂₃ + t₁₃) t₁₂ := by
    have h := commute_casimir_add h12 h13 h23
    rw [show t₁₂ + t₂₃ + t₁₃ = t₁₂ + (t₁₃ + t₂₃) by abel]
    exact (Commute.refl _).add_left h.symm
  have r₂ : Commute (t₁₂ + t₂₃ + t₁₃) t₂₃ := by
    have h := commute_casimir_add h23 h12.symm h13.symm
    rw [casimir_comm (snd₃ b A C) (fst₃ a B C), casimir_comm (trd₃ c A B) (fst₃ a B C)] at h
    rw [show t₁₂ + t₂₃ + t₁₃ = t₂₃ + (t₁₂ + t₁₃) by abel]
    exact (Commute.refl _).add_left h.symm
  have r₃ : Commute (t₁₂ + t₂₃ + t₁₃) t₁₃ := by
    have h := commute_casimir_add h13 h12 h23.symm
    rw [casimir_comm (trd₃ c A B) (snd₃ b A C)] at h
    rw [show t₁₂ + t₂₃ + t₁₃ = t₁₃ + (t₁₂ + t₂₃) by abel]
    exact (Commute.refl _).add_left h.symm
  have hex := hΦ.eval_hexagon _ _ _ r₁ r₂ r₃
  have ht : assocEval Φ a b c = eval Φ t₁₂ t₂₃ := rfl
  simp only [assocSeries, braidSeries, FormalHom.lTensor_comp, FormalHom.rTensor_comp,
    FormalHom.comp_assoc]
  rw [e₃, ht, FormalHom.rTensor_const]
  rw [← FormalHom.comp_assoc (FormalHom.ofSeries (PowerSeries.halfExp k
      (casimir (a.rTensor (B ⊗[k] C)) _))), ← e₁, FormalHom.comp_assoc,
    ← FormalHom.comp_assoc (FormalHom.const (TensorProduct.comm k A (B ⊗[k] C)).toLinearMap),
    FormalHom.const_comp_const,
    ← FormalHom.comp_assoc (FormalHom.ofSeries (assocEval Φ b c a)), ← e₂, FormalHom.comp_assoc,
    ← FormalHom.ofSeries_mul, ← FormalHom.ofSeries_mul, ← mul_assoc, hex]
  rw [← FormalHom.comp_assoc (FormalHom.ofSeries (assocEval Φ b a c)), ← e₄, FormalHom.comp_assoc,
    ← FormalHom.comp_assoc (FormalHom.const (TensorProduct.assoc k B A C).toLinearMap),
    FormalHom.const_comp_const,
    ← FormalHom.comp_assoc (FormalHom.lTensor B (FormalHom.ofSeries _)), ← e₅,
    FormalHom.comp_assoc, ← FormalHom.ofSeries_mul, ← FormalHom.ofSeries_mul, ← mul_assoc,
    FormalHom.lTensor_const, ← FormalHom.comp_assoc, FormalHom.const_comp_const,
    ← FormalHom.comp_assoc, FormalHom.const_comp_const]
  congr 2
  apply TensorProduct.ext_threefold
  intro x y z
  simp [σ, τ, τ']

/-- The second hexagon identity. -/
theorem hexagon_reverse (hΦ : IsDrinfeldAssociator (1 : k) Φ) :
    FormalHom.comp
        (FormalHom.comp (assocInvSeries Φ c a b) (braidSeries (a.tensor b) c))
        (assocInvSeries Φ a b c) =
      FormalHom.comp
        (FormalHom.comp (FormalHom.rTensor B (braidSeries a c)) (assocInvSeries Φ a c b))
        (FormalHom.lTensor A (braidSeries b c)) := by
  have h12 := commutes₁₂ (C := C) a b
  have h13 := commutes₁₃ (B := B) a c
  have h23 := commutes₂₃ (A := A) b c
  let t₁₂ : Module.End k ((A ⊗[k] B) ⊗[k] C) := casimir (fst₃ a B C) (snd₃ b A C)
  let t₂₃ : Module.End k ((A ⊗[k] B) ⊗[k] C) := casimir (snd₃ b A C) (trd₃ c A B)
  let t₁₃ : Module.End k ((A ⊗[k] B) ⊗[k] C) := casimir (fst₃ a B C) (trd₃ c A B)
  let σ : (A ⊗[k] B) ⊗[k] C →ₗ[k] (C ⊗[k] A) ⊗[k] B :=
    (TensorProduct.assoc k C A B).symm.toLinearMap ∘ₗ
      (TensorProduct.comm k (A ⊗[k] B) C).toLinearMap
  let τ : (A ⊗[k] B) ⊗[k] C →ₗ[k] (A ⊗[k] C) ⊗[k] B :=
    (TensorProduct.assoc k A C B).symm.toLinearMap ∘ₗ
      (TensorProduct.comm k B C).toLinearMap.lTensor A ∘ₗ
        (TensorProduct.assoc k A B C).toLinearMap
  have e₁ : FormalHom.ofSeries
        (PowerSeries.halfExp k (casimir ((a.tensor b).rTensor C) (c.lTensor (A ⊗[k] B)))) =
      FormalHom.ofSeries (PowerSeries.halfExp k (t₂₃ + t₁₃)) := by
    rw [add_comm t₂₃, ← casimir_add_left _ _ _ h12]
    simp only [fst₃, tensor, add_rTensor]
  have e₂ : FormalHom.comp (FormalHom.const σ) (FormalHom.ofSeries (eval Φ t₁₂ t₁₃)) =
      FormalHom.comp
        (FormalHom.ofSeries (eval Φ (casimir (snd₃ a C B) (trd₃ b C A))
          (casimir (fst₃ c A B) (snd₃ a C B))))
        (FormalHom.const σ) := by
    have hA : IsHom LinearMap.id (fst₃ a B C) (snd₃ a C B) σ :=
      IsHom.comp (φ := LinearMap.id) (ψ := LinearMap.id) (isHom_assoc_snd a).symm
        (isHom_comm (a.rTensor B))
    have hB : IsHom LinearMap.id (snd₃ b A C) (trd₃ b C A) σ :=
      IsHom.comp (φ := LinearMap.id) (ψ := LinearMap.id) (isHom_assoc_trd b).symm
        (isHom_comm (b.lTensor A))
    have hC : IsHom LinearMap.id (trd₃ c A B) (fst₃ c A B) σ :=
      IsHom.comp (φ := LinearMap.id) (ψ := LinearMap.id) (isHom_assoc_fst c).symm
        (isHom_comm' c)
    refine FormalHom.const_comp_ofSeries_eval (hA.casimir hB) ?_ Φ
    rw [show t₁₃ = casimir (trd₃ c A B) (fst₃ a B C) from casimir_comm _ _]
    exact hC.casimir hA
  have hA' : IsHom LinearMap.id (fst₃ a B C) (fst₃ a C B) τ :=
    IsHom.comp (φ := LinearMap.id) (ψ := LinearMap.id) (isHom_assoc_fst a).symm
      (IsHom.comp (φ := LinearMap.id) (ψ := LinearMap.id)
        ((IsHom.id a).rTensor (TensorProduct.comm k B C).toLinearMap) (isHom_assoc_fst a))
  have hB' : IsHom LinearMap.id (snd₃ b A C) (trd₃ b A C) τ :=
    IsHom.comp (φ := LinearMap.id) (ψ := LinearMap.id) (isHom_assoc_trd b).symm
      (IsHom.comp (φ := LinearMap.id) (ψ := LinearMap.id)
        ((isHom_comm b).lTensor LinearMap.id) (isHom_assoc_snd b))
  have hC' : IsHom LinearMap.id (trd₃ c A B) (snd₃ c A B) τ :=
    IsHom.comp (φ := LinearMap.id) (ψ := LinearMap.id) (isHom_assoc_snd c).symm
      (IsHom.comp (φ := LinearMap.id) (ψ := LinearMap.id)
        ((isHom_comm' c).lTensor LinearMap.id) (isHom_assoc_trd c))
  have e₃ : FormalHom.comp (FormalHom.const (TensorProduct.assoc k A B C).toLinearMap)
        (FormalHom.ofSeries (PowerSeries.halfExp k t₂₃)) =
      FormalHom.comp (FormalHom.lTensor A
        (FormalHom.ofSeries (PowerSeries.halfExp k (casimir (b.rTensor C) (c.lTensor B)))))
        (FormalHom.const (TensorProduct.assoc k A B C).toLinearMap) := by
    rw [FormalHom.lTensor_ofSeries, PowerSeries.mapAlgHom_apply, ← AlgHom.toRingHom_eq_coe,
      PowerSeries.map_halfExp]
    exact FormalHom.const_comp_ofSeries_halfExp
      (((isHom_assoc_snd b).casimir (isHom_assoc_trd c)).trans
        (congrArg (· ∘ₗ _) (casimir_lTensor _ _)))
  have e₄ : FormalHom.comp (FormalHom.const τ) (FormalHom.ofSeries (eval Φ t₂₃ t₁₃)) =
      FormalHom.comp
        (FormalHom.ofSeries (eval Φ (casimir (snd₃ c A B) (trd₃ b A C))
          (casimir (fst₃ a C B) (snd₃ c A B))))
        (FormalHom.const τ) := by
    refine FormalHom.const_comp_ofSeries_eval ?_ (hA'.casimir hC') Φ
    rw [show t₂₃ = casimir (trd₃ c A B) (snd₃ b A C) from casimir_comm _ _]
    exact hC'.casimir hB'
  have e₅ : FormalHom.comp (FormalHom.const τ)
        (FormalHom.ofSeries (PowerSeries.halfExp k t₁₃)) =
      FormalHom.comp (FormalHom.rTensor B
        (FormalHom.ofSeries (PowerSeries.halfExp k (casimir (a.rTensor C) (c.lTensor A)))))
        (FormalHom.const τ) := by
    rw [FormalHom.rTensor_ofSeries, PowerSeries.mapAlgHom_apply, ← AlgHom.toRingHom_eq_coe,
      PowerSeries.map_halfExp]
    exact FormalHom.const_comp_ofSeries_halfExp
      ((hA'.casimir hC').trans (congrArg (· ∘ₗ _) (casimir_rTensor _ _)))
  have r₁ : Commute (t₂₃ + t₁₂ + t₁₃) t₂₃ := by
    have h := commute_casimir_add h23 h12.symm h13.symm
    rw [casimir_comm (snd₃ b A C) (fst₃ a B C), casimir_comm (trd₃ c A B) (fst₃ a B C)] at h
    rw [show t₂₃ + t₁₂ + t₁₃ = t₂₃ + (t₁₂ + t₁₃) by abel]
    exact (Commute.refl _).add_left h.symm
  have r₂ : Commute (t₂₃ + t₁₂ + t₁₃) t₁₂ := by
    have h := commute_casimir_add h12 h13 h23
    rw [show t₂₃ + t₁₂ + t₁₃ = t₁₂ + (t₁₃ + t₂₃) by abel]
    exact (Commute.refl _).add_left h.symm
  have r₃ : Commute (t₂₃ + t₁₂ + t₁₃) t₁₃ := by
    have h := commute_casimir_add h13 h12 h23.symm
    rw [casimir_comm (trd₃ c A B) (snd₃ b A C)] at h
    rw [show t₂₃ + t₁₂ + t₁₃ = t₁₃ + (t₁₂ + t₂₃) by abel]
    exact (Commute.refl _).add_left h.symm
  have hex := hΦ.eval_hexagon _ _ _ r₁ r₂ r₃
  simp only [assocInvSeries, braidSeries, FormalHom.lTensor_comp, FormalHom.rTensor_comp,
    FormalHom.comp_assoc]
  rw [FormalHom.lTensor_const, FormalHom.rTensor_const, e₁]
  -- everything moves to `(A ⊗ B) ⊗ C`
  have c₁ : FormalHom.lTensor A
        (FormalHom.ofSeries (PowerSeries.halfExp k (casimir (b.rTensor C) (c.lTensor B)))) =
      FormalHom.comp (FormalHom.const (TensorProduct.assoc k A B C).toLinearMap)
        (FormalHom.comp (FormalHom.ofSeries (PowerSeries.halfExp k t₂₃))
          (FormalHom.const (TensorProduct.assoc k A B C).symm.toLinearMap)) := by
    rw [← FormalHom.comp_assoc, e₃, FormalHom.comp_assoc, FormalHom.const_comp_const,
      LinearEquiv.comp_symm, FormalHom.comp_const_id]
  rw [← FormalHom.comp_assoc (FormalHom.const (TensorProduct.assoc k C A B).symm.toLinearMap),
    FormalHom.const_comp_const,
    ← FormalHom.comp_assoc (FormalHom.ofSeries (eval Φ (casimir (snd₃ a C B) _) _))
      (FormalHom.const σ), ← e₂, FormalHom.comp_assoc,
    ← FormalHom.comp_assoc (FormalHom.ofSeries (eval Φ t₁₂ t₁₃)), ← FormalHom.ofSeries_mul,
    ← FormalHom.comp_assoc (FormalHom.ofSeries (eval Φ t₁₂ t₁₃ * _)), ← FormalHom.ofSeries_mul,
    hex, c₁,
    ← FormalHom.comp_assoc (FormalHom.const ((TensorProduct.comm k B C).toLinearMap.lTensor A)),
    FormalHom.const_comp_const,
    ← FormalHom.comp_assoc (FormalHom.const (TensorProduct.assoc k A C B).symm.toLinearMap),
    FormalHom.const_comp_const,
    ← FormalHom.comp_assoc (FormalHom.ofSeries (eval Φ (casimir (snd₃ c A B) _) _))
      (FormalHom.const τ), ← e₄, FormalHom.comp_assoc,
    ← FormalHom.comp_assoc (FormalHom.rTensor B (FormalHom.ofSeries _)), ← e₅,
    FormalHom.comp_assoc,
    ← FormalHom.comp_assoc (FormalHom.const ((TensorProduct.comm k A C).toLinearMap.rTensor B)),
    FormalHom.const_comp_const,
    ← FormalHom.comp_assoc (FormalHom.ofSeries (PowerSeries.halfExp k t₁₃)),
    ← FormalHom.ofSeries_mul,
    ← FormalHom.comp_assoc (FormalHom.ofSeries (PowerSeries.halfExp k t₁₃ * _)),
    ← FormalHom.ofSeries_mul]
  congr 2
  apply TensorProduct.ext_threefold
  intro x y z
  simp [σ, τ]

/-- The triangle identity. -/
theorem triangle (hΦ : IsDrinfeldAssociator (1 : k) Φ) :
    assocSeries Φ a (trivial L B) c = FormalHom.const (TensorProduct.assoc k A B C).toLinearMap := by
  have h : snd₃ (trivial L B) A C = trivial L ((A ⊗[k] B) ⊗[k] C) := by
    rw [snd₃, trivial_lTensor, trivial_rTensor]
  rw [assocSeries, assocEval, h, casimir_trivial_left, casimir_comm, casimir_trivial_left,
    eval_zero_zero hΦ.groupLike.component_zero, FormalHom.ofSeries_one, FormalHom.comp_const_id]

end LieBialgebra.Dimodule
