import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeBimodules.RankMultiplicative
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeBimodules.SmallRank

/-!
# The even bimodules with the right rank as dimension

For a subalgebra `N` of a complex algebra `M` with the data of a subfactor of finite index, the
even bimodules with the right rank form a class with a dimension. An object with an exact pairing
with itself is self-adjoint in it, and such a pairing passes to a retract whose idempotent
moves across the evaluation.

## Main results

* `FarTopology.Subfactor.isDimensionClass_isEvenBimodule`
* `FarTopology.Subfactor.isSelfAdjoint_of_exactPairing`
* `FarTopology.Subfactor.nonempty_exactPairing_of_retract`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct MulOpposite Module
open Subfactor

universe v u

namespace FarTopology.Subfactor

section Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An exact pairing of `X` with itself passes to a retract of `X` when the idempotent of the
retract can be moved across the evaluation. -/
theorem nonempty_exactPairing_of_retract {X Y : C} [ExactPairing X X] (s : Retract Y X)
    (h : (s.r ≫ s.i) ▷ X ≫ ε_ X X = X ◁ (s.r ≫ s.i) ≫ ε_ X X) :
    Nonempty (ExactPairing Y Y) := by
  have hi : s.i ≫ (s.r ≫ s.i) = s.i := by rw [← Category.assoc, s.retract, Category.id_comp]
  have h1 : (s.r ▷ Y) ≫ (s.i ⊗ₘ s.i) ≫ ε_ X X = X ◁ s.i ≫ ε_ X X :=
    calc (s.r ▷ Y) ≫ (s.i ⊗ₘ s.i) ≫ ε_ X X
        = X ◁ s.i ≫ ((s.r ≫ s.i) ▷ X ≫ ε_ X X) := by
          rw [tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, ← whisker_exchange_assoc]
      _ = X ◁ s.i ≫ ε_ X X := by rw [h, ← whiskerLeft_comp_assoc, hi]
  have h2 : (Y ◁ s.r) ≫ (s.i ⊗ₘ s.i) ≫ ε_ X X = s.i ▷ X ≫ ε_ X X :=
    calc (Y ◁ s.r) ≫ (s.i ⊗ₘ s.i) ≫ ε_ X X
        = s.i ▷ X ≫ (X ◁ (s.r ≫ s.i) ≫ ε_ X X) := by
          rw [tensorHom_def', Category.assoc, ← whiskerLeft_comp_assoc, whisker_exchange_assoc]
      _ = s.i ▷ X ≫ ε_ X X := by rw [← h, ← comp_whiskerRight_assoc, hi]
  refine ⟨{ coevaluation' := η_ X X ≫ (s.r ⊗ₘ s.r), evaluation' := (s.i ⊗ₘ s.i) ≫ ε_ X X,
            coevaluation_evaluation' := ?_, evaluation_coevaluation' := ?_ }⟩
  · calc Y ◁ (η_ X X ≫ (s.r ⊗ₘ s.r)) ≫ (α_ Y Y Y).inv ≫ ((s.i ⊗ₘ s.i) ≫ ε_ X X) ▷ Y
        = Y ◁ η_ X X ≫ (α_ Y X X).inv ≫
          ((Y ◁ s.r ≫ (s.i ⊗ₘ s.i) ≫ ε_ X X) ▷ X) ≫ (𝟙_ C) ◁ s.r := by
            rw [tensorHom_def s.r s.r, whiskerLeft_comp, whiskerLeft_comp, Category.assoc,
              Category.assoc, associator_inv_naturality_right_assoc, whisker_exchange,
              associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc]
      _ = Y ◁ η_ X X ≫ (α_ Y X X).inv ≫ ((s.i ▷ X ≫ ε_ X X) ▷ X) ≫ (𝟙_ C) ◁ s.r := by rw [h2]
      _ = s.i ▷ 𝟙_ C ≫ (X ◁ η_ X X ≫ (α_ X X X).inv ≫ ε_ X X ▷ X) ≫ (𝟙_ C) ◁ s.r := by
            rw [comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc,
              whisker_exchange_assoc]
            simp only [Category.assoc]
      _ = (ρ_ Y).hom ≫ (λ_ Y).inv := by
            rw [ExactPairing.coevaluation_evaluation]
            simp
  · calc (η_ X X ≫ (s.r ⊗ₘ s.r)) ▷ Y ≫ (α_ Y Y Y).hom ≫ Y ◁ ((s.i ⊗ₘ s.i) ≫ ε_ X X)
        = η_ X X ▷ Y ≫ (α_ X X Y).hom ≫
          X ◁ (s.r ▷ Y ≫ (s.i ⊗ₘ s.i) ≫ ε_ X X) ≫ s.r ▷ 𝟙_ C := by
            rw [tensorHom_def' s.r s.r, comp_whiskerRight, comp_whiskerRight, Category.assoc,
              Category.assoc, associator_naturality_left_assoc, ← whisker_exchange,
              associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc]
      _ = η_ X X ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ (X ◁ s.i ≫ ε_ X X) ≫ s.r ▷ 𝟙_ C := by rw [h1]
      _ = 𝟙_ C ◁ s.i ≫ (η_ X X ▷ X ≫ (α_ X X X).hom ≫ X ◁ ε_ X X) ≫ s.r ▷ 𝟙_ C := by
            rw [whiskerLeft_comp, Category.assoc, ← associator_naturality_right_assoc,
              ← whisker_exchange_assoc]
            simp only [Category.assoc]
      _ = (λ_ Y).hom ≫ (ρ_ Y).inv := by
            rw [ExactPairing.evaluation_coevaluation]
            simp

/-- An object with an exact pairing with itself is self-adjoint. -/
theorem isSelfAdjoint_of_exactPairing {k : Type*} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {K : ObjectProperty C} {X : C} (hX : K X)
    (h : Nonempty (ExactPairing X X)) : IsSelfAdjoint k K X := by
  obtain ⟨_⟩ := h
  exact ⟨hX, fun {A B} _ _ => (Semisimple.tensorRightHomLinearEquiv (k := k) A X X B).finrank_eq,
    fun {A B} _ _ => (Semisimple.tensorLeftHomLinearEquiv (k := k) A X X B).finrank_eq⟩

end Pairing

section Even

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M} [Nontrivial M]
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N) (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x)
  (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  (tr : M →ₗ[ℂ] ℂ) (htr : ∀ x y, tr (x * y) = tr (y * x)) (htrE : ∀ x, tr (E x) = tr x)
  (htr1 : tr 1 = 1)
  (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N))
  (hX : ∀ k : ℕ, IsRankedSemisimple N le_rfl (TensorPowerSucc.traceRestrict N tr)
    (TensorPowerSucc N k))

include hEN hEl hEr hb hbs htr htrE htr1 hc hX in
/-- **The even bimodules form a class with the right rank as dimension.** -/
theorem isDimensionClass_isEvenBimodule (hNN : TensorPowerSucc.IsSchurSemisimple N N N) :
    IsDimensionClass ℂ (IsEvenBimodule N)
      (rightRank (TensorPowerSucc.traceRestrict N tr)) := by
  have hF := isFrobeniusClass_isEvenBimodule hEN hEl hEr b bs hb hbs hNN hc
  have hτ : ∀ a b : ↥N, TensorPowerSucc.traceRestrict N tr (a * b) =
      TensorPowerSucc.traceRestrict N tr (b * a) := fun a b => htr _ _
  refine
    { hF.toIsSchurClass with
      prop_unit := hF.prop_unit
      prop_tensor := hF.prop_tensor
      finrank_end_unit := hF.finrank_end_unit
      exists_summand := fun {Z} hZ hnz => ?_
      dim_iso := fun {A B} hA e => ?_
      dim_biprod := fun {A B} hA hB => ?_
      dim_tensor := fun {A B} hA hB =>
        rightRank_tensor hEN hEl hEr b bs hb hbs tr htr htrE hc htr1 hX hA hB
      dim_unit := ?_
      dim_nonneg := fun {A} hA => ?_
      isZero_of_dim_eq_zero := fun {A} hA h0 => ?_ }
  · obtain ⟨n, S, c, hS, ⟨hc'⟩, ⟨e⟩⟩ := exists_bicone_simple_of_isEvenBimodule N
      (fun j => (hNN j).1) (fun j => (hNN j).2.1) hZ
    have hn : 0 < n := Nat.pos_of_ne_zero fun hn => hnz <| by
      subst hn
      refine IsZero.of_iso ?_ e
      rw [IsZero.iff_id_eq_zero, ← IsBilimit.total hc']
      exact Finset.sum_empty
    obtain ⟨hsi, hSi⟩ := hS ⟨0, hn⟩
    refine ⟨S ⟨0, hn⟩, hSi, ?_, ?_⟩
    · obtain ⟨j, T, hT, ⟨g⟩⟩ := exists_linearEquiv_submodule_of_simple N hSi hsi
      let W : BimodCatB ℂ ↥N := SubBimodule.obj ⟨j.succPNat, T⟩
      let g' : W ≅ S ⟨0, hn⟩ := g.toModuleIso
      exact (Linear.homCongr ℂ g' g').finrank_eq.symm.trans
        (finrank_end_subBimodule_obj hNN ⟨j.succPNat, T⟩ hT)
    · intro h
      have := hF.finite hSi hZ
      have hz : c.ι ⟨0, hn⟩ ≫ e.inv = 0 :=
        (finrank_zero_iff.1 h).elim (c.ι ⟨0, hn⟩ ≫ e.inv) 0
      exact Simple.not_isZero (S ⟨0, hn⟩) ((IsZero.iff_id_eq_zero _).2 (by
        rw [← bicone_ι_π_self c ⟨0, hn⟩, ← e.inv_hom_id_assoc (c.π ⟨0, hn⟩), ← Category.assoc,
          hz, zero_comp]))
  · obtain ⟨p, hp, -, -⟩ := hA.exists_hasRightRank hX
    have h := HasRightRank.of_split (fun _ : Unit => e.hom) (fun _ : Unit => e.inv)
      (fun _ => e.hom_inv_id) (by rw [Fintype.sum_unique, e.inv_hom_id]) (fun _ => hp)
    rw [Fintype.sum_unique] at h
    rw [rightRank_eq hτ hp, rightRank_eq hτ h]
  · obtain ⟨p, hp, -, -⟩ := hA.exists_hasRightRank hX
    obtain ⟨q, hq, -, -⟩ := hB.exists_hasRightRank hX
    have h := HasRightRank.of_split (τ := TensorPowerSucc.traceRestrict N tr)
      (S := fun j : Bool => cond j A B) (X := A ⊞ B)
      (fun j => Bool.rec (motive := fun j => (cond j A B ⟶ A ⊞ B)) biprod.inr biprod.inl j)
      (fun j => Bool.rec (motive := fun j => (A ⊞ B ⟶ cond j A B)) biprod.snd biprod.fst j)
      (fun j => by cases j <;> simp)
      (by rw [Fintype.sum_bool]; exact biprod.total)
      (ρ := fun j => cond j (p : ℂ) (q : ℂ)) (fun j => by cases j <;> assumption)
    rw [Fintype.sum_bool] at h
    rw [rightRank_eq hτ hp, rightRank_eq hτ hq, rightRank_eq hτ h]
    simp
  · rw [rightRank_eq hτ (hasRightRank_unit _)]
    show (tr ((1 : ↥N) : M)).re = 1
    rw [OneMemClass.coe_one, htr1, Complex.one_re]
  · obtain ⟨p, hp, hp0, -⟩ := hA.exists_hasRightRank hX
    rwa [rightRank_eq hτ hp, Complex.ofReal_re]
  · obtain ⟨p, hp, -, hz⟩ := hA.exists_hasRightRank hX
    rw [rightRank_eq hτ hp, Complex.ofReal_re] at h0
    exact hz h0

end Even

end FarTopology.Subfactor
