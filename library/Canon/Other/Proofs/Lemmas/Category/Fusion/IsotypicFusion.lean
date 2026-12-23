import Canon.Other.Proofs.Category.ModifiedTrace
import Canon.Other.Proofs.Category.ScalarEnd
import Canon.Other.Proofs.Lemmas.Category.Pivotal

/-!
# Fusion through the isotypic parts and its rotation

For families `p i : A ⟶ W`, `q i : W ⟶ A` the sum `∑ p i ≫ q i` is the projection onto the
`W`-isotypic part of `A` as soon as it is neutral for composition with all morphisms to and from
`W`; it then does not depend on the families. Rotating a strand `U` in the projection onto the
`W`-part of `U ⊗ V` gives, up to the quotient of the modified dimensions of `W` and `V`, the
projection onto the `V`-part of `Uᘁ ⊗ W`. This is the algebraic step of a handle slide.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits

namespace Canon

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-! ### Isotypic parts -/

section Isotypic

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {A W : C}
  {p : ι → (A ⟶ W)} {q : ι → (W ⟶ A)} {p' : ι' → (A ⟶ W)} {q' : ι' → (W ⟶ A)}

variable {k : Type w} [Field k] [Linear k C]

/-- A bilinear expression takes the same value on any two families giving the isotypic part. -/
theorem sum_bilinear_eq [HasScalarEnd_o k W] {M : Type*} [AddCommGroup M] [Module k M]
    (B : (A ⟶ W) →ₗ[k] (W ⟶ A) →ₗ[k] M) (h₁ : ∀ f : A ⟶ W, (∑ i, p i ≫ q i) ≫ f = f)
    (h₂ : ∀ g : W ⟶ A, g ≫ ∑ j, p' j ≫ q' j = g) :
    ∑ j, B (p' j) (q' j) = ∑ i, B (p i) (q i) := by
  choose c hc using fun i j => (HasScalarEnd_o.bijective_smul_id (k := k)).2 (q i ≫ p' j : W ⟶ W)
  have hp : ∀ j, p' j = ∑ i, (c i j : k) • p i := fun j => by
    conv_lhs => rw [← h₁ (p' j), Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Category.assoc, ← hc i j]; simp
  have hq : ∀ i, q i = ∑ j, (c i j : k) • q' j := fun i => by
    conv_lhs => rw [← h₂ (q i), Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← Category.assoc, ← hc i j]; simp
  calc ∑ j, B (p' j) (q' j) = ∑ j, ∑ i, c i j • B (p i) (q' j) :=
        Finset.sum_congr rfl fun j _ => by
          rw [hp j]; simp [map_sum, LinearMap.sum_apply]
    _ = ∑ i, ∑ j, c i j • B (p i) (q' j) := Finset.sum_comm
    _ = ∑ i, B (p i) (q i) := Finset.sum_congr rfl fun i _ => by
          conv_rhs => rw [hq i]
          simp [map_sum]

/-- Over a set of pairwise orthogonal objects through which the identity of `A` factors, the
isotypic parts add up to the identity. -/
theorem sum_isotypic_eq_id {κ : Type*} {s : κ → C}
    (S : Finset κ) (horth : ∀ b ∈ S, ∀ b' ∈ S, b ≠ b' → ∀ f : s b ⟶ s b', f = 0) {n : ℕ}
    (a : Fin n → κ) (π : ∀ i, A ⟶ s (a i)) (ι₀ : ∀ i, s (a i) ⟶ A)
    (htot : ∑ i, π i ≫ ι₀ i = 𝟙 A) (ha : ∀ i, a i ∈ S) {m : κ → ℕ}
    (p : ∀ b, Fin (m b) → (A ⟶ s b))
    (q : ∀ b, Fin (m b) → (s b ⟶ A))
    (hp : ∀ b ∈ S, ∀ f : A ⟶ s b, (∑ i, p b i ≫ q b i) ≫ f = f) :
    ∑ b ∈ S, ∑ i, p b i ≫ q b i = 𝟙 A := by
  classical
  have key : ∀ b ∈ S, ∀ i, (∑ j, p b j ≫ q b j) ≫ π i ≫ ι₀ i =
      if a i = b then π i ≫ ι₀ i else 0 := by
    intro b hb i
    by_cases h : a i = b
    · subst h
      rw [if_pos rfl, ← Category.assoc, hp _ hb]
    · rw [if_neg h, Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun j _ => by
        rw [Category.assoc, ← Category.assoc (q b j),
          horth b hb (a i) (ha i) (Ne.symm h) (q b j ≫ π i),
          zero_comp, comp_zero]
  calc ∑ b ∈ S, ∑ i, p b i ≫ q b i
      = ∑ b ∈ S, (∑ j, p b j ≫ q b j) ≫ ∑ i, π i ≫ ι₀ i := by simp [htot]
    _ = ∑ b ∈ S, ∑ i, if a i = b then π i ≫ ι₀ i else 0 :=
        Finset.sum_congr rfl fun b hb => by
          rw [Preadditive.comp_sum]; exact Finset.sum_congr rfl fun i _ => key b hb i
    _ = ∑ i, π i ≫ ι₀ i := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by simp [ha i]
    _ = 𝟙 A := htot

end Isotypic

/-! ### Rotating the isotypic part -/

variable [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C]

/-- A morphism out of `U ⊗ V` with the strand `U` bent back to the top. -/
def bendOut {U V W : C} (f : U ⊗ V ⟶ W) : V ⟶ Uᘁ ⊗ W :=
  @tensorLeftHomEquiv C _ _ V Uᘁ U W (exactPairingDualSelf U) f

/-- A morphism into `U ⊗ V` with the strand `U` bent back to the bottom. -/
def bendIn {U V W : C} (g : W ⟶ U ⊗ V) : Uᘁ ⊗ W ⟶ V :=
  (tensorLeftHomEquiv W U Uᘁ V).symm g

omit [Preadditive C] in
/-- Bending both halves of a composite gives its left partial trace. -/
lemma bendOut_comp_bendIn {U V V' W : C} (f : U ⊗ V ⟶ W) (g : W ⟶ U ⊗ V') :
    bendOut f ≫ bendIn g = leftPartialTrace U (f ≫ g) := by
  simp only [bendOut, bendIn, tensorLeftHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    leftPartialTrace, whiskerLeft_comp, Category.assoc]
  rfl

variable {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {I : ObjectProperty C} {t : ∀ P : C, I P → ((P ⟶ P) →ₗ[k] k)}

/-- Rotating the strand `U` carries the projection onto the `W`-part of `U ⊗ V`, weighted by
`t (𝟙 V)`, to the projection onto the `V`-part of `Uᘁ ⊗ W`, weighted by `t (𝟙 W)`. -/
theorem rotated_isotypic (ht : IsModifiedTrace k I t) {U V W : C} [HasScalarEnd_o k V]
    [HasScalarEnd_o k W] (hV : I V) (hW : I W) (hUV : I (U ⊗ V))
    (hdW : t W hW (𝟙 W) ≠ 0) {ι : Type*} [Fintype ι]
    {p : ι → (U ⊗ V ⟶ W)} {q : ι → (W ⟶ U ⊗ V)}
    (h₁ : ∀ f : U ⊗ V ⟶ W, (∑ i, p i ≫ q i) ≫ f = f)
    (h₂ : ∀ g : W ⟶ U ⊗ V, g ≫ ∑ i, p i ≫ q i = g) :
    (∀ f : Uᘁ ⊗ W ⟶ V,
        (∑ i, ((t V hV (𝟙 V) / t W hW (𝟙 W)) • bendIn (q i)) ≫ bendOut (p i)) ≫ f = f) ∧
      ∀ g : V ⟶ Uᘁ ⊗ W,
        g ≫ ∑ i, ((t V hV (𝟙 V) / t W hW (𝟙 W)) • bendIn (q i)) ≫ bendOut (p i) = g := by
  set dV := t V hV (𝟙 V) with hdV'
  set dW := t W hW (𝟙 W) with hdW'
  have scal : ∀ (x : U ⊗ V ⟶ W) (y : W ⟶ U ⊗ V) (a b : k), bendOut x ≫ bendIn y = a • 𝟙 V →
      y ≫ x = b • 𝟙 W → (dV / dW) * a = b := by
    intro x y a b ha hb
    have e : t V hV (bendOut x ≫ bendIn y) = t W hW (y ≫ x) := by
      rw [bendOut_comp_bendIn, ← ht.left_partial hV hUV, ht.cyclic hUV hW]
    rw [ha, hb, map_smul, map_smul, ← hdV', ← hdW', smul_eq_mul, smul_eq_mul] at e
    field_simp
    linear_combination e
  constructor
  · intro f
    obtain ⟨y, rfl⟩ : ∃ y, bendIn y = f := ⟨_, Equiv.symm_apply_apply _ f⟩
    choose a ha using fun i => (HasScalarEnd_o.bijective_smul_id (k := k)).2
      (bendOut (p i) ≫ bendIn y : V ⟶ V)
    choose b hb using fun i => (HasScalarEnd_o.bijective_smul_id (k := k)).2 (y ≫ p i : W ⟶ W)
    rw [Preadditive.sum_comp]
    have hy : y = ∑ i, (b i : k) • q i := by
      conv_lhs => rw [← h₂ y, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← Category.assoc, ← hb i]; simp
    have hl : bendIn y = ∑ i, (b i : k) • bendIn (q i) := by
      rw [hy]
      simp [bendIn, tensorLeftHomEquiv, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
        Preadditive.sum_comp]
    conv_rhs => rw [hl]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Category.assoc, ← ha i, Linear.comp_smul, Category.comp_id, smul_smul, mul_comm,
        scal _ _ _ _ (ha i).symm (hb i).symm]
  · intro g
    obtain ⟨x, rfl⟩ : ∃ x, bendOut x = g :=
      ⟨_, Equiv.apply_symm_apply (@tensorLeftHomEquiv C _ _ V Uᘁ U W (exactPairingDualSelf U)) g⟩
    choose a ha using fun i => (HasScalarEnd_o.bijective_smul_id (k := k)).2
      (bendOut x ≫ bendIn (q i) : V ⟶ V)
    choose b hb using fun i => (HasScalarEnd_o.bijective_smul_id (k := k)).2 (q i ≫ x : W ⟶ W)
    rw [Preadditive.comp_sum]
    have hx : x = ∑ i, (b i : k) • p i := by
      conv_lhs => rw [← h₁ x, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, ← hb i]; simp
    have hl : bendOut x = ∑ i, (b i : k) • bendOut (p i) := by
      rw [hx]
      simp [bendOut, tensorLeftHomEquiv, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
        Preadditive.comp_sum]
    conv_rhs => rw [hl]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Linear.smul_comp, Linear.comp_smul, ← Category.assoc, ← ha i, Linear.smul_comp,
        Category.id_comp, smul_smul, scal _ _ _ _ (ha i).symm (hb i).symm]

end Canon
