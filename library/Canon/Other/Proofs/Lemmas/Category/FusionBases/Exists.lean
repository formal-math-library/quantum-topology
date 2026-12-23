import Canon.Other.Proofs.Lemmas.Category.FusionBases.Basic
import Canon.Other.Proofs.Category.Semisimple
import Canon.Other.Proofs.Lemmas.Category.Semisimple
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Existence of bases of fusion spaces

A labelling of the simple classes of a semisimple category over an algebraically closed field
gives a splitting family, and a splitting family whose products are multiplicity-free has bases of
its fusion spaces.
-/

open CategoryTheory Limits MonoidalCategory Module

namespace Canon

universe v u w

variable (k : Type*) [Field k]

/-- Representatives of the simple classes of a semisimple category with finite-dimensional
morphism spaces over an algebraically closed field form a splitting family. -/
theorem isSplittingFamily_rep_equiv [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
    [Linear k C] [IsSemisimpleCategory C] [∀ X Y : C, Module.Finite k (X ⟶ Y)] {L : Type w}
    (σ : L ≃ SimpleClass C) : IsSplittingFamily k fun x => (σ x).rep where
  eq_zero i j hij f := by
    by_contra hf
    have := isIso_of_hom_simple hf
    exact hij (σ.injective (SimpleClass.eq_of_iso (asIso f)))
  exists_smul i f := by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 (σ i).rep) (id_nonzero _)).1
      (finrank_endomorphism_simple_eq_one k (σ i).rep) f
    exact ⟨c, hc.symm⟩
  id_ne_zero i := id_nonzero _
  id_mem_span X := by
    obtain ⟨n, f, p, q, hf, -, htot⟩ :=
      (IsSemisimpleCategory.isSemisimpleObject X).exists_total
    rw [← htot]
    refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_
    have := hf i
    obtain ⟨e⟩ := SimpleClass.rep_mk (f i)
    refine ⟨σ.symm (SimpleClass.mk (f i)), ?_⟩
    rw [σ.apply_symm_apply]
    exact ⟨p i ≫ e.inv, e.hom ≫ q i, by simp⟩

variable {k} {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {L : Type w}

namespace FusionBases

/-- A splitting family whose products are multiplicity-free with the given fusion rules, the
member at the unit label being the unit object, has bases of its fusion spaces. -/
theorem exists_of_finrank {s : L → C} (h : IsSplittingFamily k s) {fusion : L → L → Finset L}
    {unit : L} (e : s unit ≅ 𝟙_ C) (hl : ∀ x, fusion unit x = {x})
    (hr : ∀ x, fusion x unit = {x})
    (h₁ : ∀ x y, ∀ z ∈ fusion x y, finrank k (s z ⟶ s x ⊗ s y) = 1)
    (h₀ : ∀ x y z, z ∉ fusion x y → finrank k (s z ⟶ s x ⊗ s y) = 0) :
    ∃ B : FusionBases k C fusion unit, B.obj = s := by
  classical
  have key : ∀ x y, ∃ (i : ∀ z, s z ⟶ s x ⊗ s y) (p : ∀ z, s x ⊗ s y ⟶ s z),
      (∀ z ∈ fusion x y, i z ≫ p z = 𝟙 _) ∧ (∑ z ∈ fusion x y, p z ≫ i z = 𝟙 _) ∧
        (∀ hx : x = unit, i y ≫ (eqToHom (congrArg s hx) ≫ e.hom) ▷ s y ≫ (λ_ _).hom = 𝟙 _) ∧
          ∀ hy : y = unit, i x ≫ s x ◁ (eqToHom (congrArg s hy) ≫ e.hom) ≫ (ρ_ _).hom = 𝟙 _ := by
    intro x y
    by_cases hx : x = unit
    · subst hx
      refine ⟨Function.update (fun _ => 0) y ((λ_ _).inv ≫ e.inv ▷ s y),
        Function.update (fun _ => 0) y (e.hom ▷ s y ≫ (λ_ _).hom), ?_, ?_, ?_, ?_⟩
      · intro z hz
        rw [hl, Finset.mem_singleton] at hz
        subst hz
        simp
      · simp [hl]
      · simp
      · intro hy
        subst hy
        simp only [Function.update_self, eqToHom_refl, Category.id_comp, Category.assoc]
        rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
          rightUnitor_naturality, ← unitors_equal]
        simp
    · by_cases hy : y = unit
      · subst hy
        refine ⟨Function.update (fun _ => 0) x ((ρ_ _).inv ≫ s x ◁ e.inv),
          Function.update (fun _ => 0) x (s x ◁ e.hom ≫ (ρ_ _).hom), ?_, ?_,
          fun h => absurd h hx, ?_⟩
        · intro z hz
          rw [hr, Finset.mem_singleton] at hz
          subst hz
          simp
        · simp [hr]
        · simp
      · obtain ⟨π, ι', htot, hdual⟩ := h.exists_total (s x ⊗ s y) (fusion x y) fun z hz f => by
          have := h.finite_hom z (s x ⊗ s y)
          exact (Module.finrank_zero_iff.1 (h₀ x y z hz)).elim f 0
        let j : ∀ z : fusion x y, Fin (finrank k (s z ⟶ s x ⊗ s y)) :=
          fun z => ⟨0, by rw [h₁ x y z z.2]; exact Nat.one_pos⟩
        have hj : ∀ (z : fusion x y) b, b = j z := fun z b => by
          ext
          have := b.2
          have := h₁ x y z z.2
          simp only [j]
          omega
        refine ⟨fun z => if hz : z ∈ fusion x y then ι' ⟨⟨z, hz⟩, j _⟩ else 0,
          fun z => if hz : z ∈ fusion x y then π ⟨⟨z, hz⟩, j _⟩ else 0, ?_, ?_,
          fun h => absurd h hx, fun h => absurd h hy⟩
        · intro z hz
          dsimp only
          rw [dif_pos hz, dif_pos hz, hdual ⟨z, hz⟩, if_pos rfl, one_smul]
        · refine Eq.trans ?_ htot
          rw [Fintype.sum_sigma, ← Finset.sum_attach, Finset.univ_eq_attach]
          refine Finset.sum_congr rfl fun z _ => ?_
          dsimp only
          rw [Finset.sum_eq_single (j z) (fun b _ hb => absurd (hj z b) hb)
            (fun hb => absurd (Finset.mem_univ _) hb), dif_pos z.2, dif_pos z.2]
  choose i p hip htot hleft hright using key
  exact ⟨{ obj := s, incl := i, proj := p, isSplittingFamily := h, incl_proj := hip, total := htot,
           unitIso := e,
           incl_unit_left := fun x => by simpa using hleft unit x rfl,
           incl_unit_right := fun x => by simpa using hright x unit rfl }, rfl⟩

end FusionBases

end Canon
