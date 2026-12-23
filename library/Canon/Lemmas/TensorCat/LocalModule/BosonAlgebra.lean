import Canon.Lemmas.TensorCat.CyclicAlgebraComm
import Canon.Lemmas.TensorCat.CyclicAlgebraSeparable
import Canon.TensorCat.Condensable

/-!
# The condensable algebra of a boson of order two

Let `X` be an object of a braided linear monoidal category with `X ⊗ X ≅ 𝟙` whose braiding with
itself is the identity: a boson of order two.  If the unit object has only scalar endomorphisms
and no non-zero morphism to `X`, the direct sum `𝟙 ⊕ X` carries a condensable algebra
structure: the cyclic algebra of `X` (`TensorCat.CyclicAlgebra.monObj`, with two summands),
whose unit is the inclusion of the summand `𝟙` and whose multiplication on `X ⊗ X` is the
given isomorphism `X ⊗ X ≅ 𝟙`.  It is commutative because `X` has trivial self-braiding,
separable because `2` is invertible, and connected because the unit object does not map to
`X`.

## Main results

* `TensorCat.exists_isCondensable_of_boson`: the algebra, with its direct sum decomposition.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidRep FrobeniusSchur

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [HasFiniteBiproducts C]

open CyclicAlgebra MonObj in
/-- **The condensable algebra `𝟙 ⊕ X` of a boson of order two.**  Let `X` be an object of a
braided `k`-linear monoidal category with finite direct sums, where `2` is invertible in `k`,
with an isomorphism `ε : X ⊗ X ≅ 𝟙` and whose braiding with itself is the identity.  Suppose
that every endomorphism of the unit object is a scalar, that the unit object is not zero, and
that there is no non-zero morphism from the unit object to `X`.  Then there is a condensable
algebra `A` whose underlying object is a direct sum of the unit object and `X`, whose unit is
the inclusion of the summand `𝟙`, and whose multiplication on `X ⊗ X` is `ε` followed by the
unit. -/
theorem exists_isCondensable_of_boson (h2 : (2 : k) ≠ 0) (X : C) (ε : X ⊗ X ≅ 𝟙_ C)
    (hβ : (β_ X X).hom = 𝟙 (X ⊗ X)) (hU : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 (𝟙_ C))
    (h1 : 𝟙 (𝟙_ C) ≠ 0) (hX : ∀ f : 𝟙_ C ⟶ X, f = 0) :
    ∃ (A : C) (_ : MonObj A) (_ : IsCommMonObj A), IsCondensable k A ∧
      ∃ (b : BinaryBicone (𝟙_ C) X) (e : A ≅ b.pt), Nonempty b.IsBilimit ∧
        η[A] ≫ e.hom = b.inl ∧
          ((b.inr ≫ e.inv) ⊗ₘ (b.inr ≫ e.inv)) ≫ μ[A] = ε.hom ≫ η[A] := by
  -- the trivialisation of the tensor square, as a morphism out of `X ⊗ (X ⊗ 𝟙)`
  let φ : tensorPow X 2 ≅ 𝟙_ C := whiskerLeftIso X (ρ_ X) ≪≫ ε
  have hφ : φ.hom ▷ X ≫ (λ_ X).hom = (tensorPowShift X 2).hom ≫ X ◁ φ.hom ≫ (ρ_ X).hom :=
    whiskerRight_comp_leftUnitor_hom_of_braiding_eq_id X hβ 2 φ.hom
  let _ : MonObj (obj X 1) := monObj X 1 φ.hom hφ
  have hcomm : IsCommMonObj (obj X 1) := isCommMonObj X 1 φ.hom hβ hφ
  have hsep : IsSeparableAlgebra (obj X 1) :=
    isSeparableAlgebra X 1 φ.hom k hφ (by
      have : ((1 + 1 : ℕ) : k) = 2 := by norm_num
      rw [this]
      exact h2)
  -- the inclusions and projections of the two summands
  let i₀ : 𝟙_ C ⟶ obj X 1 := incl X 1 0
  let p₀ : obj X 1 ⟶ 𝟙_ C := proj X 1 0
  let i₁ : X ⊗ 𝟙_ C ⟶ obj X 1 := incl X 1 1
  let p₁ : obj X 1 ⟶ X ⊗ 𝟙_ C := proj X 1 1
  have h00 : i₀ ≫ p₀ = 𝟙 _ := incl_proj_self X 1 0
  have h11 : i₁ ≫ p₁ = 𝟙 _ := incl_proj_self X 1 1
  have h01 : i₀ ≫ p₁ = 0 := incl_proj_ne X 1 (by decide)
  have h10 : i₁ ≫ p₀ = 0 := incl_proj_ne X 1 (by decide)
  have htot : p₀ ≫ i₀ + p₁ ≫ i₁ = 𝟙 (obj X 1) :=
    (Fin.sum_univ_two fun i => proj X 1 i ≫ incl X 1 i).symm.trans (sum_proj_incl X 1)
  -- the algebra is connected
  have hη : i₀ ≠ 0 := fun h => h1 (by rw [← h00, h, zero_comp])
  have hconn : Module.finrank k (𝟙_ C ⟶ obj X 1) = 1 := by
    rw [finrank_eq_one_iff_of_nonzero' i₀ hη]
    intro f
    obtain ⟨c, hc⟩ := hU (f ≫ p₀)
    have h0 : f ≫ p₁ = 0 := by
      rw [← cancel_mono (ρ_ X).hom, hX ((f ≫ p₁) ≫ (ρ_ X).hom), zero_comp]
    refine ⟨c, ?_⟩
    have hf : f = (f ≫ p₀) ≫ i₀ + (f ≫ p₁) ≫ i₁ := by
      rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, htot, Category.comp_id]
    rw [hf, h0, zero_comp, add_zero, hc, Linear.smul_comp, Category.id_comp]
  -- the direct sum decomposition
  let b : BinaryBicone (𝟙_ C) X :=
    { pt := obj X 1
      fst := p₀
      snd := p₁ ≫ (ρ_ X).hom
      inl := i₀
      inr := (ρ_ X).inv ≫ i₁
      inl_fst := h00
      inl_snd := by rw [← Category.assoc, h01, zero_comp]
      inr_fst := by rw [Category.assoc, h10, comp_zero]
      inr_snd := by
        rw [Category.assoc, ← Category.assoc i₁, h11, Category.id_comp, Iso.inv_hom_id] }
  have hb : b.IsBilimit := isBinaryBilimitOfTotal b (by
    change p₀ ≫ i₀ + (p₁ ≫ (ρ_ X).hom) ≫ (ρ_ X).inv ≫ i₁ = 𝟙 _
    rw [Category.assoc, Iso.hom_inv_id_assoc, htot])
  -- the multiplication on `X ⊗ X`
  have hpow : pow X 1 φ.hom 1 = i₁ := pow_val X 1 φ.hom 1
  have hgen : (ρ_ X).inv ≫ i₁ = gen X 1 φ.hom := by
    rw [← hpow, ← rightUnitor_hom_gen X 1 φ.hom, Iso.inv_hom_id_assoc]
  have hmul : (((ρ_ X).inv ≫ i₁) ⊗ₘ ((ρ_ X).inv ≫ i₁)) ≫ mul X 1 φ.hom = ε.hom ≫ i₀ := by
    have h3 : (gen X 1 φ.hom ⊗ₘ i₁) ≫ mul X 1 φ.hom = φ.hom ≫ i₀ := by
      have h4 := (pow_succ_eq_tensorHom_mul X 1 φ.hom hφ 1).symm.trans (pow_last X 1 φ.hom)
      rwa [hpow] at h4
    have h6 : (gen X 1 φ.hom ⊗ₘ ((ρ_ X).inv ≫ i₁)) =
        X ◁ (ρ_ X).inv ≫ (gen X 1 φ.hom ⊗ₘ i₁) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    have h7 : (((ρ_ X).inv ≫ i₁) ⊗ₘ ((ρ_ X).inv ≫ i₁)) =
        (gen X 1 φ.hom ⊗ₘ ((ρ_ X).inv ≫ i₁)) := by
      rw [hgen]
    rw [h7, h6, Category.assoc, h3]
    change X ◁ (ρ_ X).inv ≫ (X ◁ (ρ_ X).hom ≫ ε.hom) ≫ i₀ = ε.hom ≫ i₀
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact ⟨obj X 1, inferInstance, hcomm, ⟨hcomm, hsep, hconn⟩, b, Iso.refl _, ⟨hb⟩,
    Category.comp_id _, by
      change ((((ρ_ X).inv ≫ i₁) ≫ 𝟙 _) ⊗ₘ (((ρ_ X).inv ≫ i₁) ≫ 𝟙 _)) ≫ mul X 1 φ.hom =
        ε.hom ≫ i₀
      rw [Category.comp_id]
      exact hmul⟩

end TensorCat
