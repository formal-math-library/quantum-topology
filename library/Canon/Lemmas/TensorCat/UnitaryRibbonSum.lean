/-
Unitary ribbon structures checked on an orthogonal decomposition into simple objects.
-/
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.Unitary.Positive
import Canon.TensorCat.UnitaryRibbon

/-!
# Unitary ribbon structures from orthogonal decompositions

The last two laws of `TensorCat.IsUnitaryRibbon` pass from objects `A a` to an object `X` with
maps `i a : A a ⟶ X` such that `i a ≫ (i a)† = 1`, `i a ≫ (i b)† = 0` for `a ≠ b` and
`∑ (i a)† ≫ i a = 1`.

* `TensorCat.exists_dual_dagger_of_decomposition`: a dual of `X` whose evaluation and
  coevaluation have the required daggers.
* `TensorCat.exists_balanced_pairing`: a self-duality with coefficient `c` on one side gives one
  with the required daggers for a real square root `r` of `c`.
* `TensorCat.exists_pos_ribbonTrace_of_decomposition`: the trace of `f† ∘ f` is positive for a
  non-zero `f` out of `X`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

open DaggerCategory
open scoped ComplexOrder

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [DaggerCategory C]
  {ι : Type*} [Fintype ι] {X : C}

/-- Self-dualities of the summands with the daggers of a unitary ribbon category give one of
their orthogonal direct sum. -/
theorem exists_dual_dagger_of_decomposition
    (hT : ∀ {U V W Z : C} (f : U ⟶ V) (g : W ⟶ Z), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g)
    (θ : 𝟭 C ≅ 𝟭 C) (A : ι → C) (P : ∀ a, ExactPairing (A a) (A a))
    (h1 : ∀ a, dagger ((P a).coevaluation') =
      θ.hom.app (A a) ▷ A a ≫ (β_ (A a) (A a)).hom ≫ (P a).evaluation')
    (h2 : ∀ a, dagger ((P a).evaluation') =
      (P a).coevaluation' ≫ (β_ (A a) (A a)).inv ≫ A a ◁ θ.inv.app (A a))
    (i : ∀ a, A a ⟶ X) (hi : ∀ a, i a ≫ dagger (i a) = 𝟙 (A a))
    (hij : ∀ a b, a ≠ b → i a ≫ dagger (i b) = 0) (hs : ∑ a, dagger (i a) ≫ i a = 𝟙 X) :
    ∃ (X' : C) (_ : ExactPairing X X'),
      dagger (η_ X X') = θ.hom.app X ▷ X' ≫ (β_ X X').hom ≫ ε_ X X' ∧
        dagger (ε_ X X') = η_ X X' ≫ (β_ X' X).inv ≫ X' ◁ θ.inv.app X := by
  classical
  let η' : 𝟙_ C ⟶ X ⊗ X := ∑ a, (P a).coevaluation' ≫ (i a ⊗ₘ i a)
  let ε' : X ⊗ X ⟶ 𝟙_ C := ∑ a, (dagger (i a) ⊗ₘ dagger (i a)) ≫ (P a).evaluation'
  have hij' : ∀ a b, a ≠ b → i b ≫ dagger (i a) = 0 := fun a b h => hij b a (Ne.symm h)
  let P' : ExactPairing X X :=
    { coevaluation' := η'
      evaluation' := ε'
      coevaluation_evaluation' := by
        have key : ∀ a, X ◁ ((P a).coevaluation' ≫ (i a ⊗ₘ i a)) ≫ (α_ X X X).inv ≫ ε' ▷ X =
            (ρ_ X).hom ≫ (dagger (i a) ≫ i a) ≫ (λ_ X).inv := by
          intro a
          have hterm : ∀ b, X ◁ ((P a).coevaluation' ≫ (i a ⊗ₘ i a)) ≫ (α_ X X X).inv ≫
              ((dagger (i b) ⊗ₘ dagger (i b)) ≫ (P b).evaluation') ▷ X =
              X ◁ (P a).coevaluation' ≫ (α_ X (A a) (A a)).inv ≫
                ((dagger (i b) ⊗ₘ (i a ≫ dagger (i b))) ⊗ₘ i a) ≫
                  (P b).evaluation' ▷ X := by
            intro b
            have hn : X ◁ (i a ⊗ₘ i a) ≫ (α_ X X X).inv =
                (α_ X (A a) (A a)).inv ≫ ((𝟙 X ⊗ₘ i a) ⊗ₘ i a) := by
              rw [← id_tensorHom, associator_inv_naturality]
            simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
            rw [reassoc_of% hn, ← tensorHom_id (dagger (i b) ⊗ₘ dagger (i b)),
              tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]
            simp
          simp only [ε', sum_whiskerRight, Preadditive.comp_sum]
          rw [Finset.sum_eq_single a]
          · rw [hterm a, hi a]
            have hz := (P a).coevaluation_evaluation'
            have h3 : (α_ X (A a) (A a)).inv ≫ ((dagger (i a) ⊗ₘ 𝟙 (A a)) ⊗ₘ i a) =
                dagger (i a) ▷ (A a ⊗ A a) ≫ (α_ (A a) (A a) (A a)).inv ≫
                  (A a ⊗ A a) ◁ i a := by
              simp [tensorHom_def]
            rw [reassoc_of% h3, whisker_exchange_assoc, whisker_exchange, reassoc_of% hz]
            simp
          · intro b _ hb
            rw [hterm b, hij' b a hb]
            simp
          · simp
        simp only [η', whiskerLeft_sum, Preadditive.sum_comp, key]
        rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, hs, Category.id_comp]
      evaluation_coevaluation' := by
        have key : ∀ a, ((P a).coevaluation' ≫ (i a ⊗ₘ i a)) ▷ X ≫ (α_ X X X).hom ≫ X ◁ ε' =
            (λ_ X).hom ≫ (dagger (i a) ≫ i a) ≫ (ρ_ X).inv := by
          intro a
          have hterm : ∀ b, ((P a).coevaluation' ≫ (i a ⊗ₘ i a)) ▷ X ≫ (α_ X X X).hom ≫
              X ◁ ((dagger (i b) ⊗ₘ dagger (i b)) ≫ (P b).evaluation') =
              (P a).coevaluation' ▷ X ≫ (α_ (A a) (A a) X).hom ≫
                (i a ⊗ₘ ((i a ≫ dagger (i b)) ⊗ₘ dagger (i b))) ≫
                  X ◁ (P b).evaluation' := by
            intro b
            have hn : (i a ⊗ₘ i a) ▷ X ≫ (α_ X X X).hom =
                (α_ (A a) (A a) X).hom ≫ (i a ⊗ₘ (i a ⊗ₘ 𝟙 X)) := by
              rw [← tensorHom_id, associator_naturality]
            simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
            rw [reassoc_of% hn, ← id_tensorHom X (dagger (i b) ⊗ₘ dagger (i b)),
              tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]
            simp
          simp only [ε', whiskerLeft_sum, Preadditive.comp_sum]
          rw [Finset.sum_eq_single a]
          · rw [hterm a, hi a]
            have hz := (P a).evaluation_coevaluation'
            have h3 : (α_ (A a) (A a) X).hom ≫ (i a ⊗ₘ (𝟙 (A a) ⊗ₘ dagger (i a))) =
                (A a ⊗ A a) ◁ dagger (i a) ≫ (α_ (A a) (A a) (A a)).hom ≫
                  i a ▷ (A a ⊗ A a) := by
              simp [tensorHom_def']
            rw [reassoc_of% h3, ← whisker_exchange_assoc, ← whisker_exchange, reassoc_of% hz]
            simp
          · intro b _ hb
            rw [hterm b, hij' b a hb]
            simp
          · simp
        simp only [η', sum_whiskerRight, Preadditive.sum_comp, key]
        rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, hs, Category.id_comp] }
  refine ⟨X, P', ?_, ?_⟩
  · change dagger η' = θ.hom.app X ▷ X ≫ (β_ X X).hom ≫ ε'
    simp only [η', ε', map_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dagger_comp, hT, h1, ← BraidedCategory.braiding_naturality_assoc, ← tensorHom_id,
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
    congr 2
    · exact θ.hom.naturality (dagger (i a))
    · simp
  · change dagger ε' = η' ≫ (β_ X X).inv ≫ X ◁ θ.inv.app X
    simp only [η', ε', map_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dagger_comp, hT, dagger_dagger, h2, Category.assoc, Category.assoc, Category.assoc,
      BraidedCategory.braiding_inv_naturality_assoc, ← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    congr 3
    · simp
    · exact (θ.inv.naturality (i a)).symm

variable [MonoidalLinear ℂ C]

omit [Fintype ι] in
/-- A self-duality of `A` with coevaluation `c • η₀` and evaluation `ε₀ = η₀†`, where the
braiding and the twist act on `ε₀` and on `η₀` by scalars of product one, gives for a real `r`
with `r² = c` a self-duality with the daggers of a unitary ribbon category. -/
theorem exists_balanced_pairing (θ : 𝟭 C ≅ 𝟭 C) {A : C} (P : ExactPairing A A)
    (η₀ : 𝟙_ C ⟶ A ⊗ A) (ε₀ : A ⊗ A ⟶ 𝟙_ C) (c : ℂ) (r : ℝ) (hr : (r : ℂ) * r = c)
    (hη : P.coevaluation' = c • η₀) (hε : P.evaluation' = ε₀) (hd : dagger η₀ = ε₀)
    {t t' R R' : ℂ} (hθ : θ.hom.app A = t • 𝟙 A) (hθ' : θ.inv.app A = t' • 𝟙 A)
    (hβ : (β_ A A).hom ≫ ε₀ = R • ε₀) (hβ' : η₀ ≫ (β_ A A).inv = R' • η₀)
    (ht : t * R = 1) (ht' : R' * t' = 1) :
    ∃ Q : ExactPairing A A,
      dagger Q.coevaluation' = θ.hom.app A ▷ A ≫ (β_ A A).hom ≫ Q.evaluation' ∧
        dagger Q.evaluation' = Q.coevaluation' ≫ (β_ A A).inv ≫ A ◁ θ.inv.app A := by
  let Q : ExactPairing A A :=
    { coevaluation' := (r : ℂ) • η₀
      evaluation' := (r : ℂ) • ε₀
      coevaluation_evaluation' := by
        have h := P.coevaluation_evaluation'
        rw [hη, hε] at h
        simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp] at h
        simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
          Linear.smul_comp, Linear.comp_smul, smul_smul, hr]
        exact h
      evaluation_coevaluation' := by
        have h := P.evaluation_coevaluation'
        rw [hη, hε] at h
        simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp] at h
        simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
          Linear.smul_comp, Linear.comp_smul, smul_smul, hr]
        exact h }
  refine ⟨Q, ?_, ?_⟩
  · change dagger ((r : ℂ) • η₀) = _ ≫ _ ≫ ((r : ℂ) • ε₀)
    rw [map_smulₛₗ, Complex.conj_ofReal, hd, hθ]
    dsimp only [Functor.id_obj]
    simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, hβ, smul_smul]
    rw [mul_assoc, mul_comm R t, ht, mul_one]
  · change dagger ((r : ℂ) • ε₀) = ((r : ℂ) • η₀) ≫ _ ≫ _
    rw [map_smulₛₗ, Complex.conj_ofReal, ← hd, dagger_dagger, hθ']
    dsimp only [Functor.id_obj]
    simp only [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
      Linear.comp_smul, Category.comp_id, hβ', smul_smul]
    rw [← mul_assoc, mul_comm t' (r : ℂ), mul_assoc, mul_comm t' R', ht', mul_one]

variable [RightRigidCategory C]

/-- The trace of `f† ∘ f` is positive when it is on the summands of an orthogonal decomposition
of the source of `f` into objects with scalar endomorphisms and positive dimensions. -/
theorem exists_pos_ribbonTrace_of_decomposition (hpos : IsPositiveDagger C) (θ : 𝟭 C ≅ 𝟭 C)
    (A : ι → C) (hA : ∀ a (g : A a ⟶ A a), ∃ c : ℂ, g = c • 𝟙 (A a))
    (hd : ∀ a, ∃ d : ℂ, 0 < d ∧ ribbonTrace θ (𝟙 (A a)) = d • 𝟙 (𝟙_ C))
    (i : ∀ a, A a ⟶ X) (hs : ∑ a, dagger (i a) ≫ i a = 𝟙 X)
    {Y : C} (f : X ⟶ Y) (hf : f ≠ 0) :
    ∃ c : ℂ, 0 < c ∧ ribbonTrace θ (f ≫ dagger f) = c • 𝟙 (𝟙_ C) := by
  classical
  choose d hd0 hd1 using hd
  choose c hc using fun a => hA a ((i a ≫ f) ≫ dagger (i a ≫ f))
  have htr : ∀ a, ∃ r : ℂ, 0 ≤ r ∧ (i a ≫ f ≠ 0 → 0 < r) ∧
      ribbonTrace θ (i a ≫ (f ≫ dagger f) ≫ dagger (i a)) = r • 𝟙 (𝟙_ C) := by
    intro a
    have he : i a ≫ (f ≫ dagger f) ≫ dagger (i a) = (i a ≫ f) ≫ dagger (i a ≫ f) := by
      simp [dagger_comp]
    by_cases h : i a ≫ f = 0
    · exact ⟨0, le_rfl, fun h' => absurd h h', by rw [he, h]; simp [ribbonTrace_zero]⟩
    · obtain ⟨r, hr, hrc⟩ := hpos _ _ h (hc a)
      have h0 : (0 : ℂ) < c a * d a := mul_pos (by rw [hrc]; exact_mod_cast hr) (hd0 a)
      refine ⟨c a * d a, h0.le, fun _ => h0, ?_⟩
      rw [he, hc a, ribbonTrace_smul, hd1, smul_smul]
  choose r hr0 hr1 hr2 using htr
  refine ⟨∑ a, r a, ?_, ?_⟩
  · obtain ⟨a, ha⟩ : ∃ a, i a ≫ f ≠ 0 := by
      by_contra h
      push Not at h
      refine hf ?_
      rw [← Category.id_comp f, ← hs, Preadditive.sum_comp]
      simp [h]
    exact Finset.sum_pos' (fun b _ => hr0 b) ⟨a, Finset.mem_univ a, hr1 a ha⟩
  · rw [ribbonTrace_eq_sum_of_decomposition θ Finset.univ A (fun a => dagger (i a)) i hs,
      Finset.sum_smul]
    exact Finset.sum_congr rfl fun a _ => hr2 a

end TensorCat
