import Canon.Lemmas.Grothendieck.BasedRing
import Canon.Lemmas.Grothendieck.Fusion
import Canon.Lemmas.PerronFrobenius.HaagerupRing
import Canon.Lemmas.TensorCat.AlphaInductionRing
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.HaagerupRules
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.MoritaFPdimCat
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.TensorCat.GroupTheoretical

/-!
# The Morita class of a fusion category with the Haagerup fusion rules

Let `C` be a fusion category over an algebraically closed field with the Haagerup fusion rules
(`TensorCat.HasHaagerupFusionRules`).

* `TensorCat.HasHaagerupFusionRules.exists_basis`: the Grothendieck ring of `C`, with the basis
  of the classes of the simple objects, is a fusion ring with basis `1, a, a², r, a r, a² r`.
* `TensorCat.HasHaagerupFusionRules.FPdimCat_eq`: the Frobenius–Perron dimension of `C` is
  `6 + 9 (3 + √13) / 2`.
* `TensorCat.HasHaagerupFusionRules.not_isMoritaEquivalent_of_isPointed`: `C` is not
  categorically Morita equivalent to a pointed fusion category, whose dimension is an integer;
  hence `TensorCat.HasHaagerupFusionRules.not_isGroupTheoretical` and
  `TensorCat.HasHaagerupFusionRules.not_isMoritaEquivalent_vecG`.
* `TensorCat.HasHaagerupFusionRules.isEmpty_braidedCategory_of_isMoritaEquivalent`: no fusion
  category that `C` is categorically Morita equivalent to has a braiding.
-/

universe w v u v₂ u₂

open CategoryTheory MonoidalCategory Module ZPlusRingB

namespace TensorCat

open GrothendieckRing

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- The Frobenius–Perron dimension of a fusion category is that of its Grothendieck ring with a
basis formed by the classes of chosen representatives of the simple objects. -/
theorem FPdimCat_eq_FPdimRing (b : Basis (SimpleClass C) ℤ (GrothendieckRing C))
    (hb : ∀ c, b c = mk c.out) (hr : Set.range b = simpleClasses C) :
    FPdimCat k C = FPdimRing b := by
  refine finsum_congr fun c => ?_
  change perronEigenvalue (mk c.out : GrothendieckRing C) ^ 2 = _
  rw [perronEigenvalue_mk_eq_FPdim k b hr, hb]

namespace HasHaagerupFusionRules

include k in
/-- In a fusion category with the Haagerup fusion rules, the basis of the Grothendieck ring
formed by the classes of the simple objects makes it a fusion ring, and it consists of the six
distinct elements `1, a, a², r, a r, a² r`, for the classes `a` and `r` of two objects subject to
`a³ = 1`, `r a = a² r` and `r² = 1 + (1 + a + a²) r`. -/
theorem exists_basis (h : HasHaagerupFusionRules C) :
    ∃ (b : Basis (SimpleClass C) ℤ (GrothendieckRing C)) (α ρ : C) (e : Fin 6 ≃ SimpleClass C),
      (∀ c, b c = mk c.out) ∧ Set.range b = simpleClasses C ∧ IsFusionRing b ∧
      (mk α : GrothendieckRing C) ^ 3 = 1 ∧
      (mk ρ : GrothendieckRing C) * mk α = mk α ^ 2 * mk ρ ∧
      (mk ρ : GrothendieckRing C) ^ 2 = 1 + (1 + mk α + mk α ^ 2) * mk ρ ∧
      ∀ j, b (e j) = ![1, mk α, mk α ^ 2, mk ρ, mk α * mk ρ, mk α ^ 2 * mk ρ] j := by
  obtain ⟨α, ρ, hα, hρ, ha3, ha1, hra, hrr, har, hall⟩ := h
  obtain ⟨b, hb, hr, -, -⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  have hF : IsFusionRing b := isFusionRing_of_range_eq k b hr
  have hαmem : (mk α : GrothendieckRing C) ∈ Set.range b := by
    rw [hr]
    exact ⟨α, hα, rfl⟩
  have hFα : FPdim α = 1 := by
    change perronEigenvalue (mk α : GrothendieckRing C) = 1
    rw [perronEigenvalue_mk_eq_FPdim k b hr]
    exact Haagerup.FPdim_a hF ha3 hαmem
  have hinv : IsInvertible α := (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k α).2 hFα
  have h2 : Simple (α ⊗ α) := hinv.simple_tensor_left k α
  have h4 : Simple (α ⊗ ρ) := hinv.simple_tensor_left k ρ
  have h5 : Simple (α ⊗ (α ⊗ ρ)) := hinv.simple_tensor_left k (α ⊗ ρ)
  have hrange : Set.range b = {1, mk α, mk α ^ 2, mk ρ, mk α * mk ρ, mk α ^ 2 * mk ρ} := by
    rw [hr]
    apply Set.Subset.antisymm
    · rintro _ ⟨X, hX, rfl⟩
      exact hall X hX
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨𝟙_ C, IsFusion.simple_unit k C, mk_unit.symm⟩
      · exact ⟨α, hα, rfl⟩
      · exact ⟨α ⊗ α, h2, by rw [mk_tensor, pow_two]⟩
      · exact ⟨ρ, hρ, rfl⟩
      · exact ⟨α ⊗ ρ, h4, (mk_tensor _ _).symm⟩
      · exact ⟨α ⊗ (α ⊗ ρ), h5, by rw [mk_tensor, mk_tensor, pow_two, mul_assoc]⟩
  obtain ⟨e, he⟩ := Haagerup.exists_equiv hF ha3 hrr ha1 har hrange
  exact ⟨b, α, ρ, e, hb, hr, hF, ha3, hra, hrr, he⟩

/-- **The Frobenius–Perron dimension of a fusion category with the Haagerup fusion rules** is
`6 + 9 (3 + √13) / 2`. -/
theorem FPdimCat_eq (h : HasHaagerupFusionRules C) :
    FPdimCat k C = 6 + 9 * ((3 + √13) / 2) := by
  obtain ⟨b, α, ρ, e, hb, hr, hF, ha3, -, hrr, he⟩ := h.exists_basis k
  rw [← Haagerup.FPdimRing_eq hF ha3 hrr e he, FPdimCat_eq_FPdimRing k b hb hr]

/-- The Frobenius–Perron dimension of a fusion category with the Haagerup fusion rules is not
an integer. -/
theorem FPdimCat_ne_natCast (h : HasHaagerupFusionRules C) (n : ℕ) : FPdimCat k C ≠ n := by
  intro hn
  rw [h.FPdimCat_eq k] at hn
  have hirr : Irrational (√13) := by
    simpa using Nat.Prime.irrational_sqrt (show Nat.Prime 13 by decide)
  refine hirr ⟨(2 * (n : ℚ) - 39) / 9, ?_⟩
  push_cast
  linarith

/-- **A fusion category with the Haagerup fusion rules is not categorically Morita equivalent
to a pointed fusion category**, in any universes: the two would have the same Frobenius–Perron
dimension, which is the rank for a pointed category and `6 + 9 (3 + √13) / 2` here. -/
theorem not_isMoritaEquivalent_of_isPointed (h : HasHaagerupFusionRules C) (D : Type u₂)
    [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D]
    (hD : IsPointed D) : ¬ IsMoritaEquivalent k C D := fun hCD =>
  h.FPdimCat_ne_natCast k (rank D) ((FPdimCat_eq_of_isMoritaEquivalent k hCD).trans
    ((FrobeniusPerron.isPointed_iff_FPdimCat_eq_rank k).1 hD))

/-- **A fusion category with the Haagerup fusion rules is not group-theoretical.** -/
theorem not_isGroupTheoretical (h : HasHaagerupFusionRules C) : ¬ IsGroupTheoretical k C := by
  rintro ⟨-, D, _, _, _, _, hD, hp, hCD⟩
  exact h.not_isMoritaEquivalent_of_isPointed k D hp hCD

/-- **A fusion category with the Haagerup fusion rules is not categorically Morita equivalent
to a category `Vec_G^ω`** of finite-dimensional graded vector spaces with twisted associator. -/
theorem not_isMoritaEquivalent_vecG (h : HasHaagerupFusionRules C) {G : Type u₂} [Group G]
    [Finite G] (ω : groupCohomology.mulCocycles₃ G kˣ) :
    ¬ IsMoritaEquivalent k C (VecG k ω) :=
  h.not_isMoritaEquivalent_of_isPointed k (VecG k ω) (VecG.isPointed k ω)

/-- **No braided fusion category is categorically Morita equivalent to a fusion category with
the Haagerup fusion rules.** Let `C` have the Haagerup fusion rules and let `D` be a fusion
category, in any universes, with `C` categorically Morita equivalent to `D`. Then `D` has no
braiding.

A braiding of `D` passes to a model `D₀` of `D` in the universes of `C`. By the symmetry of
Morita equivalence `D₀` acts on a category whose dual category, with the reversed tensor
product, is `C`, and alpha-induction gives a ring homomorphism from the Grothendieck ring of
`D₀` to that of `C` with non-negative matrix and central image. The two rings have the same
Frobenius–Perron dimension, which the Haagerup fusion rules do not allow. -/
theorem isEmpty_braidedCategory_of_isMoritaEquivalent (h : HasHaagerupFusionRules C)
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (hD : IsFusion k D) (hCD : IsMoritaEquivalent k C D) : IsEmpty (BraidedCategory D) := by
  refine ⟨fun hbr => ?_⟩
  have := small_of_isFusion k C
  obtain ⟨D₀, _, _, _, _, hD₀, e⟩ :=
    exists_isFusion_isTensorEquivalent_of_small.{w, v, v₂, u, u₂} k D
  obtain ⟨hC, -, M, _, _, _, _, hM, hDM⟩ := hCD
  have hCD₀ : IsMoritaEquivalent k C D₀ :=
    ⟨hC, inferInstance, M, inferInstance, inferInstance, inferInstance, inferInstance, hM,
      e.trans hDM⟩
  have hdim := FPdimCat_eq_of_isMoritaEquivalent_of_hom k hCD₀
  obtain ⟨-, -, M₀, _, _, _, _, hM₀, hCE⟩ := hCD₀.symm_of_isFusion k
  obtain ⟨F, _, -, _⟩ := e
  let _ : BraidedCategory D₀ := BraidedCategory.ofFullyFaithful F
  obtain ⟨f, hf, hcomm⟩ := exists_ringHom_central_of_dual M₀ hCE
  obtain ⟨b, α, ρ, ε, hb, hr, hF, ha3, hra, hrr, he⟩ := h.exists_basis k
  obtain ⟨b', hb', hr', -, -⟩ := exists_basis_isTransitiveZPlusRing k (C := D₀)
  have hF' : IsFusionRing b' := isFusionRing_of_range_eq k b' hr'
  refine Haagerup.false_of_ringHom_commute hF hF' ha3 hra hrr ε he f (fun i j => ?_)
    (fun x => hcomm x _) (fun x => hcomm x _) ?_
  · obtain ⟨Z, hZ⟩ := hf i.out
    rw [hb', hZ]
    exact repr_mk_nonneg_of_isFusion k b hr Z j
  · rw [← FPdimCat_eq_FPdimRing k b' hb' hr', ← FPdimCat_eq_FPdimRing k b hb hr, hdim]

end HasHaagerupFusionRules

end TensorCat
