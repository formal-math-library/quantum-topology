import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic

/-!
# Kernels over disjoint sets of independent vectors

If a linear map is injective on a kernel and takes independent vectors into a space of small
dimension, some of disjoint sets of these vectors span spaces with small kernels, so their images
have large rank.

## Main results

* `Canon.exists_card_sub_le_finrank_span_image`
-/

noncomputable section

open Finset

namespace Canon

variable {F W V : Type*} [Field F] [AddCommGroup W] [Module F W] [AddCommGroup V] [Module F V]

/-- The rank of a map on the span of independent vectors and its kernel there add up to their
number. -/
theorem finrank_span_image_add_finrank_ker {β : Type*} [Fintype β] {e : β → W}
    (he : LinearIndependent F e) (f : W →ₗ[F] W) :
    Module.finrank F (Submodule.span F (Set.range (f ∘ e))) +
      Module.finrank F (Submodule.span F (Set.range e) ⊓ LinearMap.ker f : Submodule F W) =
        Fintype.card β := by
  set P := Submodule.span F (Set.range e) with hP
  have : FiniteDimensional F P := FiniteDimensional.span_of_finite F (Set.finite_range _)
  have h := (f.domRestrict P).finrank_range_add_finrank_ker
  have hr : LinearMap.range (f.domRestrict P) = Submodule.span F (Set.range (f ∘ e)) := by
    rw [LinearMap.range_domRestrict, hP, Submodule.map_span, ← Set.range_comp]
  have hk : Module.finrank F (LinearMap.ker (f.domRestrict P)) =
      Module.finrank F (P ⊓ LinearMap.ker f : Submodule F W) := by
    refine LinearEquiv.finrank_eq ((Submodule.equivMapOfInjective _
      (Submodule.injective_subtype P) _).trans (LinearEquiv.ofEq _ _ ?_))
    rw [LinearMap.ker_domRestrict, Submodule.map_comap_subtype]
  rw [hr, hk, finrank_span_eq_card he] at h
  exact h

/-- Let `Λ` take the independent vectors `e` of disjoint sets into the subspace `D` and be injective
on the kernel of `f` in their span. If `dim D` is below `t` times the number of the sets, then one
of the sets has images under `f` of rank above its size less `t`. -/
theorem exists_card_sub_le_finrank_span_image {β γ : Type*} (cells : Finset γ)
    (cell : γ → Finset β) (hdis : (cells : Set γ).PairwiseDisjoint cell) (e : β → W)
    (he : LinearIndepOn F e (⋃ c ∈ cells, ↑(cell c)))
    (f : W →ₗ[F] W) (Λ : W →ₗ[F] V) (D : Submodule F V) [FiniteDimensional F D]
    (hΛ : ∀ c ∈ cells, ∀ x ∈ cell c, Λ (e x) ∈ D)
    (hinj : ∀ y ∈ Submodule.span F (e '' ⋃ c ∈ cells, ↑(cell c)), f y = 0 → Λ y = 0 → y = 0)
    {t : ℝ} (hcount : (Module.finrank F D : ℝ) < t * cells.card) :
    ∃ c ∈ cells, ((cell c).card : ℝ) - t ≤
      Module.finrank F (Submodule.span F (Set.range fun x : cell c => f (e x))) := by
  classical
  by_contra! hc
  let P : γ → Submodule F W := fun c => Submodule.span F (Set.range fun x : cell c => e x)
  let Kc : γ → Submodule F W := fun c => P c ⊓ LinearMap.ker f
  have hsub : ∀ c ∈ cells, (↑(cell c) : Set β) ⊆ ⋃ d ∈ cells, ↑(cell d) :=
    fun c hc' => Set.subset_biUnion_of_mem (u := fun d => (↑(cell d) : Set β)) hc'
  have hP : ∀ c, P c = Submodule.span F (e '' ↑(cell c)) := fun c => by
    rw [Set.image_eq_range]
    rfl
  have hfinK : ∀ c, FiniteDimensional F (Kc c) := fun c =>
    have : FiniteDimensional F (P c) := FiniteDimensional.span_of_finite F (Set.finite_range _)
    Submodule.finiteDimensional_of_le (inf_le_left : Kc c ≤ P c)
  -- each kernel is large
  have hker : ∀ c ∈ cells, t ≤ Module.finrank F (Kc c) := fun c hc' => by
    have h := finrank_span_image_add_finrank_ker (β := cell c)
      ((he.mono (hsub c hc')).linearIndependent) f
    have := hc c hc'
    rw [Fintype.card_coe] at h
    simp only [Function.comp_def] at h
    rw [← h] at this
    push_cast at this
    linarith
  -- the kernels are independent in `D`
  let B := fun c : cells => Module.finBasis F (Kc c)
  let v : (Σ c : cells, Fin (Module.finrank F (Kc c))) → V := fun z => Λ (B z.1 z.2 : W)
  have hv : ∀ z, v z ∈ D := fun z => by
    have hle : P z.1 ≤ D.comap Λ := Submodule.span_le.2 (by
      rintro _ ⟨x, rfl⟩
      exact hΛ _ z.1.2 x x.2)
    exact hle (B z.1 z.2).2.1
  have hvli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    let y : cells → W := fun c => ∑ i, a ⟨c, i⟩ • (B c i : W)
    have hy : ∀ c : cells, y c ∈ Kc c := fun c =>
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (B c i).2
    have hymem : ∀ c : cells, y c ∈ Submodule.span F (e '' ↑(cell c)) := fun c =>
      hP c ▸ (hy c).1
    have hsum : ∑ c, y c = 0 := by
      refine hinj _ (Submodule.sum_mem _ fun c _ =>
        Submodule.span_mono (Set.image_mono (hsub c c.2)) (hymem c)) ?_ ?_
      · rw [map_sum]
        exact sum_eq_zero fun c _ => LinearMap.mem_ker.1 (hy c).2
      · rw [map_sum, ← ha, Fintype.sum_sigma]
        simp [y, v, map_sum]
    have hy0 : ∀ c, y c = 0 := fun c => by
      let rest : Set β := ⋃ d ∈ cells.erase c.1, ↑(cell d)
      have h2 : y c ∈ Submodule.span F (e '' rest) := by
        have e' : y c = -∑ d ∈ univ.erase c, y d := by
          rw [eq_neg_iff_add_eq_zero, add_sum_erase _ _ (mem_univ c), hsum]
        rw [e']
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun d hd =>
          Submodule.span_mono (Set.image_mono ?_) (hymem d))
        exact Set.subset_biUnion_of_mem (u := fun d => (↑(cell d) : Set β))
          (mem_erase.2 ⟨fun h => (mem_erase.1 hd).1 (Subtype.ext h), d.2⟩)
      let s₁ : Set (⋃ d ∈ cells, (↑(cell d) : Set β)) := {x | (x : β) ∈ cell c}
      let s₂ : Set (⋃ d ∈ cells, (↑(cell d) : Set β)) := {x | (x : β) ∈ rest}
      have hd : Disjoint s₁ s₂ := Set.disjoint_left.2 fun x h₁ h₂ => by
        obtain ⟨d, hd, hx⟩ := Set.mem_iUnion₂.1 (show (x : β) ∈ rest from h₂)
        exact disjoint_left.1 (hdis c.2 (mem_of_mem_erase hd) (mem_erase.1 hd).1.symm) h₁ hx
      have h := Submodule.disjoint_def.1 (he.linearIndependent.disjoint_span_image hd) (y c)
      refine h (Submodule.span_mono ?_ (hymem c)) (Submodule.span_mono ?_ h2)
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨⟨x, hsub c c.2 hx⟩, hx, rfl⟩
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨d, hd, hx'⟩ := Set.mem_iUnion₂.1 hx
        exact ⟨⟨x, hsub d (mem_of_mem_erase hd) hx'⟩, hx, rfl⟩
    rintro ⟨c, i⟩
    refine Fintype.linearIndependent_iff.1 (B c).linearIndependent (fun i => a ⟨c, i⟩) ?_ i
    refine Subtype.ext ?_
    simpa [y] using hy0 c
  have hle : (∑ c : cells, Module.finrank F (Kc c) : ℕ) ≤ Module.finrank F D := by
    refine le_trans (le_of_eq ?_) (LinearIndependent.of_comp D.subtype
      (v := fun z => (⟨v z, hv z⟩ : D)) hvli).fintype_card_le_finrank
    simp
  have hge : t * cells.card ≤ ((∑ c : cells, Module.finrank F (Kc c) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun c (_ : c ∈ univ) => hker c c.2)
    simp [mul_comm]
  have : ((∑ c : cells, Module.finrank F (Kc c) : ℕ) : ℝ) ≤ Module.finrank F D := by
    exact_mod_cast hle
  linarith

end Canon

end
