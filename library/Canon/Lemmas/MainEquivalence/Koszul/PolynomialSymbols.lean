import Canon.Lemmas.MainEquivalence.Koszul.PolynomialModule
import Canon.Lemmas.MainEquivalence.Koszul.SymbolCalculus
import Mathlib.Data.Finsupp.Weight

/-!
# Symbols of operators on polynomials

A filtration of a module `M` gives one of the polynomials `M[t_i]` with variables of given degrees.
-/

noncomputable section

open Koszul

namespace MvPolynomialModule

variable {ι A M G : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup G] [Module A G]

/-- The polynomials of level `m` for variables of degrees `w i`. -/
def polyLevel (F : ℤ → Submodule A M) (w : ι → ℕ) (m : ℤ) : Submodule A (MvPolynomialModule ι M) :=
  ⨅ β, (F (m - Finsupp.weight w β)).comap (Finsupp.lapply β)

/-- The part of degree `m` of the polynomials over a graded module. -/
def polyProj (p : ℤ → Module.End A G) (w : ι → ℕ) (m : ℤ) : Module.End A (MvPolynomialModule ι G) :=
  Finsupp.lsum A fun β => Finsupp.lsingle β ∘ₗ p (m - Finsupp.weight w β)

variable {F : ℤ → Submodule A M} {w : ι → ℕ} {p : ℤ → Module.End A G}

theorem mem_polyLevel {m : ℤ} {x : MvPolynomialModule ι M} :
    x ∈ polyLevel F w m ↔ ∀ β, x β ∈ F (m - Finsupp.weight w β) := by
  simp [polyLevel]

theorem polyProj_apply (m : ℤ) (y : MvPolynomialModule ι G) (β : ι →₀ ℕ) :
    polyProj p w m y β = p (m - Finsupp.weight w β) (y β) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | single a g =>
    classical
    rw [polyProj, Finsupp.lsum_single, LinearMap.comp_apply, Finsupp.lsingle_apply,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · rw [map_zero]

/-- The symbols of polynomials. -/
def polySymbol (σ : ∀ m, F m →ₗ[A] G) (w : ι → ℕ) (m : ℤ) :
    polyLevel F w m →ₗ[A] MvPolynomialModule ι G where
  toFun x := Finsupp.onFinset x.1.support (fun β => σ _ ⟨x.1 β, mem_polyLevel.1 x.2 β⟩)
    fun β hβ => Finsupp.mem_support_iff.2 fun h => hβ (by
      rw [show (⟨x.1 β, mem_polyLevel.1 x.2 β⟩ : F (m - Finsupp.weight w β)) = 0 from
        Subtype.ext h, map_zero])
  map_add' x y := Finsupp.ext fun β => map_add (σ _) ⟨x.1 β, mem_polyLevel.1 x.2 β⟩
    ⟨y.1 β, mem_polyLevel.1 y.2 β⟩
  map_smul' a x := Finsupp.ext fun β => map_smul (σ _) a ⟨x.1 β, mem_polyLevel.1 x.2 β⟩

theorem polySymbol_apply (σ : ∀ m, F m →ₗ[A] G) (m : ℤ) (x : polyLevel F w m) (β : ι →₀ ℕ) :
    polySymbol σ w m x β = σ _ ⟨x.1 β, mem_polyLevel.1 x.2 β⟩ := rfl

theorem single_mem_polyLevel {m : ℤ} {β : ι →₀ ℕ} {v : M} (hv : v ∈ F (m - Finsupp.weight w β)) :
    Finsupp.single β v ∈ polyLevel F w m := by
  classical
  refine mem_polyLevel.2 fun γ => ?_
  rw [Finsupp.single_apply]
  split_ifs with h
  · exact h ▸ hv
  · exact zero_mem _

theorem der_apply (i : ι) (x : MvPolynomialModule ι M) (β : ι →₀ ℕ) :
    der A M i x β = (β i + 1) • x (β + Finsupp.single i 1) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy, smul_add]
  | single a v =>
    classical
    rw [der_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : a = β + Finsupp.single i 1
    · simp [h]
    · rw [if_neg h, smul_zero]
      split_ifs with h'
      · have h0 : a i = 0 := by
          by_contra h0
          exact h (h' ▸ (tsub_add_cancel_of_le (Finsupp.single_le_iff.2
            (Nat.one_le_iff_ne_zero.2 h0))).symm)
        rw [h0, zero_smul]
      · rfl

variable {σ : ∀ m, F m →ₗ[A] G}

theorem isSymbolOf_coeffs {e : ℤ} {u : Module.End A M} {φ : Module.End A G}
    (h : IsSymbolOf F p σ e u φ) :
    IsSymbolOf (polyLevel F w) (polyProj p w) (polySymbol σ w) e (coeffs u) (coeffs φ) where
  apply_mem m x hx := mem_polyLevel.2 fun β => by
    rw [coeffs_apply]
    exact h.apply_mem _ _ (by convert mem_polyLevel.1 hx β using 2; ring)
  proj_apply m y := Finsupp.ext fun β => by
    rw [polyProj_apply, coeffs_apply, coeffs_apply, polyProj_apply, h.proj_apply]
    congr 3
    ring
  symbol_apply m x := Finsupp.ext fun β => by
    have hx : x.1 β ∈ F (m - Finsupp.weight w β + e) := by
      convert mem_polyLevel.1 x.2 β using 2
      ring
    rw [coeffs_apply, polySymbol_apply, polySymbol_apply]
    refine (symbol_congr σ rfl (coeffs_apply u x.1 β)).trans ((h.symbol_apply _ ⟨_, hx⟩).trans ?_)
    exact congrArg φ (symbol_congr σ (by ring) rfl)

theorem isSymbolOf_der (i : ι) :
    IsSymbolOf (polyLevel F w) (polyProj p w) (polySymbol σ w) (w i) (der A M i) (der A G i) where
  apply_mem m x hx := mem_polyLevel.2 fun β => by
    rw [der_apply]
    refine nsmul_mem ?_ _
    convert mem_polyLevel.1 hx (β + Finsupp.single i 1) using 2
    simp [Finsupp.weight_single]
  proj_apply m y := Finsupp.ext fun β => by
    rw [polyProj_apply, der_apply, der_apply, polyProj_apply, map_nsmul]
    congr 3
    simp [Finsupp.weight_single]
  symbol_apply m x := Finsupp.ext fun β => by
    have hx : x.1 (β + Finsupp.single i 1) ∈ F (m - Finsupp.weight w β) := by
      convert mem_polyLevel.1 x.2 (β + Finsupp.single i 1) using 2
      simp [Finsupp.weight_single]
    refine (symbol_congr σ (x' := (β i + 1) • ⟨_, hx⟩) rfl (der_apply i x.1 β)).trans ?_
    rw [map_nsmul, der_apply, polySymbol_apply]
    refine congrArg _ (symbol_congr σ ?_ rfl)
    simp [Finsupp.weight_single]

theorem var_mem_polyLevel (i : ι) {m : ℤ} {x : MvPolynomialModule ι M}
    (hx : x ∈ polyLevel F w m) : var A M i x ∈ polyLevel F w (m + w i) := by
  refine mem_polyLevel.2 fun β => ?_
  by_cases h : β i = 0
  · rw [var, Finsupp.lmapDomain_apply, Finsupp.mapDomain_of_notMem_range]
    · exact zero_mem _
    · rintro ⟨γ, rfl⟩
      simp at h
  · have h1 : β - Finsupp.single i 1 + Finsupp.single i 1 = β :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h))
    rw [← h1, var_apply_add_single]
    convert mem_polyLevel.1 hx (β - Finsupp.single i 1) using 2
    simp [Finsupp.weight_single]

end MvPolynomialModule

namespace Koszul.IsGraded

open MvPolynomialModule

variable {ι A M G : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup G] [Module A G]
  {F : ℤ → Submodule A M} {w : ι → ℕ} {p : ℤ → Module.End A G} {σ : ∀ m, F m →ₗ[A] G}
  (h : IsGraded F p σ)
include h

theorem exists_forall_sum_proj (g : G) : ∃ s : Finset ℤ, ∀ s', s ⊆ s' → ∑ m ∈ s', p m g = g := by
  obtain ⟨s, hs⟩ := h.exists_sum_proj g
  refine ⟨s, fun s' hss => ?_⟩
  rw [← Finset.sum_subset hss fun m _ hm => ?_, hs]
  rw [← hs, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [h.proj_proj, if_neg]
  rintro rfl
  exact hm hj

/-- **The polynomials over a graded module.** -/
theorem polynomial : IsGraded (polyLevel F w) (polyProj p w) (polySymbol σ w) where
  monotone m m' hm x hx := mem_polyLevel.2 fun β => h.monotone (by omega) (mem_polyLevel.1 hx β)
  exists_mem x := by
    have hF (m m' : ℤ) (hm : m ≤ m') : polyLevel F w m ≤ polyLevel F w m' := fun x hx =>
      mem_polyLevel.2 fun β => h.monotone (by omega) (mem_polyLevel.1 hx β)
    induction x using Finsupp.induction_linear with
    | zero => exact ⟨0, zero_mem _⟩
    | add x y hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨m', hm'⟩ := hy
      exact ⟨max m m', add_mem (hF _ _ (le_max_left _ _) hm) (hF _ _ (le_max_right _ _) hm')⟩
    | single β v =>
      obtain ⟨m, hm⟩ := h.exists_mem v
      exact ⟨m + Finsupp.weight w β, single_mem_polyLevel (by rwa [add_sub_cancel_right])⟩
  proj_proj i j y := Finsupp.ext fun β => by
    rw [polyProj_apply, polyProj_apply, h.proj_proj]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos (by rw [hij]), polyProj_apply]
    · rw [if_neg hij, if_neg (by omega), Finsupp.zero_apply]
  exists_sum_proj y := by
    suffices H : ∃ s : Finset ℤ, ∀ s', s ⊆ s' → ∑ m ∈ s', polyProj p w m y = y from
      H.imp fun s hs => hs s subset_rfl
    classical
    induction y using Finsupp.induction_linear with
    | zero => exact ⟨∅, fun s' _ => Finset.sum_eq_zero fun m _ => map_zero _⟩
    | add x y hx hy =>
      obtain ⟨s, hs⟩ := hx
      obtain ⟨t, ht⟩ := hy
      refine ⟨s ∪ t, fun s' hst => ?_⟩
      simp only [map_add, Finset.sum_add_distrib]
      rw [hs s' (Finset.union_subset_left hst), ht s' (Finset.union_subset_right hst)]
    | single β g =>
      obtain ⟨s, hs⟩ := h.exists_forall_sum_proj g
      refine ⟨s.image (· + (Finsupp.weight w β : ℤ)), fun s' hst => ?_⟩
      have h1 := hs (s'.image (· - (Finsupp.weight w β : ℤ))) fun m hm =>
        Finset.mem_image.2 ⟨_, hst (Finset.mem_image_of_mem _ hm), add_sub_cancel_right _ _⟩
      rw [Finset.sum_image fun _ _ _ _ h => sub_left_injective h] at h1
      simp only [polyProj, Finsupp.lsum_single, LinearMap.comp_apply, Finsupp.lsingle_apply]
      rw [← Finsupp.single_finsetSum, h1]
  range_symbol m := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨polySymbol σ w m x, Finsupp.ext fun β => ?_⟩
      rw [polyProj_apply, polySymbol_apply]
      obtain ⟨g, hg⟩ := (h.range_symbol _).le
        (LinearMap.mem_range_self (σ _) ⟨x.1 β, mem_polyLevel.1 x.2 β⟩)
      rw [← hg, h.proj_proj, if_pos rfl]
    · rintro _ ⟨y, rfl⟩
      induction y using Finsupp.induction_linear with
      | zero => rw [map_zero]; exact zero_mem _
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
      | single β g =>
        obtain ⟨v, hv⟩ := (h.range_symbol (m - Finsupp.weight w β)).ge
          (LinearMap.mem_range_self (p _) g)
        refine ⟨⟨_, single_mem_polyLevel v.2⟩, Finsupp.ext fun γ => ?_⟩
        rw [polyProj_apply, polySymbol_apply]
        by_cases hγ : β = γ
        · subst hγ
          exact (symbol_congr σ rfl Finsupp.single_eq_same).trans
            (hv.trans (congrArg _ Finsupp.single_eq_same.symm))
        · refine (symbol_congr σ (x' := 0) rfl (Finsupp.single_eq_of_ne' hγ)).trans ?_
          rw [Finsupp.single_eq_of_ne' hγ, map_zero, map_zero]
  symbol_eq_zero_iff m x := by
    rw [mem_polyLevel, Finsupp.ext_iff]
    refine forall_congr' fun β => ?_
    rw [polySymbol_apply, Finsupp.zero_apply, h.symbol_eq_zero_iff, sub_right_comm]

end Koszul.IsGraded

end
