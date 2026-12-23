import Canon.Lemmas.SatakeTheory.VacuumChart.SimpleFunctional

/-!
# Sections of weights of an associated bundle

Let a torsor on a curve with two charts be induced from a torsor of a split torus. The global
sections of an associated bundle are sums of sections of weights.

## Main definitions

* `SatakeTheory.CoarseFunctor.weightSections`: the sections of a weight.
* `SatakeTheory.CoarseFunctor.negativeSections`: the sections in weights of negative degree.

## Main results

* `SatakeTheory.CoarseFunctor.iSup_weightSections`: **sections are sums of sections of weights.**
* `SatakeTheory.CoarseFunctor.iSupIndep_weightSections`: the sections of weights are independent.
-/

noncomputable section

open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  {π : H →ₐc[k] AddMonoidAlgebra k Λ} {C : TwoChartCurve k} {T : TwoChartTorsor H C k}
  {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C k} (r : FamilyAlong π T U) {n : ℕ}
  (c : Fin n → Fin n → H)

/-- Global sections of the weight `ψ`, on two charts. -/
def weightSections (ψ : Λ) : Submodule k (T.P₀.rows c × T.P₁.rows c) :=
  T.sections c 0 ⊓ ((weightRows r.hom c ψ).restrictScalars k).comap
    (T.ι₀.mapRows ∘ₗ LinearMap.fst k _ _)

/-- Global sections in weights of negative degree, on two charts. -/
def negativeSections (deg : Λ →+ ℤ) : Submodule k (T.P₀.rows c × T.P₁.rows c) :=
  T.sections c 0 ⊓ ((⨆ (ψ : Λ) (_ : deg ψ < 0), weightRows r.hom c ψ).restrictScalars k).comap
    (T.ι₀.mapRows ∘ₗ LinearMap.fst k _ _)

variable {c}

/-- Sections are determined by their restrictions to the overlap of the charts. -/
theorem eq_zero_of_mapRows_eq_zero {g : T.P₀.rows c × T.P₁.rows c} (hg : g ∈ T.sections c 0)
    (h : T.ι₀.mapRows g.1 = 0) : g = 0 := by
  have h' : T.ι₁.mapRows g.2 = 0 :=
    (sub_eq_zero.1 ((cech_zero_apply g.1 g.2).symm.trans (LinearMap.mem_ker.1 hg))).symm.trans h
  refine Prod.ext (Subtype.ext (funext fun j ↦ T.ι₀.injective (C.res₀_injective k) ?_))
    (Subtype.ext (funext fun j ↦ T.ι₁.injective (C.res₁_injective k) ?_))
  · exact (congrFun (congrArg Subtype.val h) j).trans (map_zero T.ι₀.toAlgHom).symm
  · exact (congrFun (congrArg Subtype.val h') j).trans (map_zero T.ι₁.toAlgHom).symm

variable (hc : FDComod.IsComatrix (k := k) c)
include hc

/-- The projections of the sections to the weights. -/
private theorem exists_sectionPart : ∃ q : Λ → Module.End k (T.P₀.rows c × T.P₁.rows c),
    (∀ ψ, ∀ g ∈ T.sections c 0, q ψ g ∈ weightSections r c ψ) ∧
    (∀ ψ, ∀ g ∈ weightSections r c ψ, q ψ g = g) ∧
    (∀ ψ, ∀ g ∈ T.sections c 0,
      T.ι₀.mapRows g.1 ∈ ⨆ (φ : Λ) (_ : φ ≠ ψ), weightRows r.hom c φ → q ψ g = 0) ∧
    ∃ s : Finset Λ, ∀ g ∈ T.sections c 0, ∑ ψ ∈ s, q ψ g = g := by
  classical
  choose p hp using exists_rowPart r.hom hc
  choose p₀ hp₀ using exists_rowPart r.hom₀ hc
  choose p₁ hp₁ using exists_rowPart r.hom₁ hc
  have hι₀ (ψ v) : T.ι₀.mapRows (p₀ ψ v) = p ψ (T.ι₀.mapRows v) :=
    (rowPart_mapRows r.hom hc r.comm₀ (hp ψ) (hp₀ ψ) v).symm
  have hι₁ (ψ v) : T.ι₁.mapRows (p₁ ψ v) = p ψ (T.ι₁.mapRows v) :=
    (rowPart_mapRows r.hom hc r.comm₁ (hp ψ) (hp₁ ψ) v).symm
  have hinj : Function.Injective (r.hom.mapRows (c := c)) := (r.hom.bijective_mapRows hc).1
  have hpW (ψ v) : p ψ v ∈ weightRows r.hom c ψ := fun j ↦ by
    rw [hp]
    exact coact_weightPart _ _ _
  have hp' {ψ v} (hv : v ∈ weightRows r.hom c ψ) : p ψ v = v :=
    hinj (Subtype.ext (funext fun j ↦ (hp ψ v j).trans (weightPart_eq_self (hv j))))
  have hp'' {φ ψ v} (h : φ ≠ ψ) (hv : v ∈ weightRows r.hom c φ) : p ψ v = 0 :=
    hinj (Subtype.ext (funext fun j ↦ (hp ψ v j).trans
      ((weightPart_eq_zero h (hv j)).trans (map_zero r.hom.toAlgHom).symm)))
  have hq (ψ) {g} (hg : g ∈ T.sections c 0) : (p₀ ψ).prodMap (p₁ ψ) g ∈ T.sections c 0 := by
    rw [LinearMap.mem_ker, LinearMap.prodMap_apply, cech_zero_apply, hι₀, hι₁, ← map_sub,
      ← cech_zero_apply, LinearMap.mem_ker.1 hg, map_zero]
  refine ⟨fun ψ ↦ (p₀ ψ).prodMap (p₁ ψ), fun ψ g hg ↦ ⟨hq ψ hg, ?_⟩, fun ψ g hg ↦ ?_,
    fun ψ g hg h ↦ eq_zero_of_mapRows_eq_zero (hq ψ hg) ?_, ?_⟩
  · change T.ι₀.mapRows (p₀ ψ g.1) ∈ weightRows r.hom c ψ
    rw [hι₀]
    exact hpW _ _
  · refine sub_eq_zero.1 (eq_zero_of_mapRows_eq_zero (sub_mem (hq ψ hg.1) hg.1) ?_)
    exact (map_sub _ _ _).trans (sub_eq_zero.2 ((hι₀ ψ g.1).trans (hp' hg.2)))
  · refine (hι₀ ψ g.1).trans ?_
    generalize T.ι₀.mapRows g.1 = v at h
    rw [iSup_subtype'] at h
    induction h using Submodule.iSup_induction' with
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mem φ x hx => exact hp'' φ.2 hx
  · obtain ⟨s, hs⟩ := exists_weightRows_eq_bot r.hom hc
    refine ⟨s, fun g hg ↦ sub_eq_zero.1
      (eq_zero_of_mapRows_eq_zero (sub_mem (sum_mem fun ψ _ ↦ hq ψ hg) hg) ?_)⟩
    have h : ∑ ψ ∈ s, p ψ (T.ι₀.mapRows g.1) = T.ι₀.mapRows g.1 := by
      refine hinj (Subtype.ext (funext fun j ↦ ?_))
      obtain ⟨t, ht⟩ := exists_sum_weightPart U.P.coaction
        (r.hom.toAlgHom ((T.ι₀.mapRows g.1 : Fin n → T.P) j))
      refine Eq.trans ?_ (ht (s ∪ t) Finset.subset_union_right)
      rw [← Finset.sum_subset Finset.subset_union_left fun ψ _ hψ ↦ ?_, map_sum,
        AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      · exact Finset.sum_congr rfl fun ψ _ ↦ hp ψ _ j
      · have h := hpW ψ (T.ι₀.mapRows g.1)
        rw [hs ψ hψ, Submodule.mem_bot] at h
        rw [← hp, h]
        exact map_zero r.hom.toAlgHom
    rw [Prod.fst_sub, Prod.fst_sum, map_sub, map_sum, sub_eq_zero]
    exact (Finset.sum_congr rfl fun ψ _ ↦ hι₀ ψ g.1).trans h

/-- **Sections are sums of sections of weights.** -/
theorem iSup_weightSections (p : Λ → Prop) : ⨆ (ψ : Λ) (_ : p ψ), weightSections r c ψ =
    T.sections c 0 ⊓ ((⨆ (ψ : Λ) (_ : p ψ), weightRows r.hom c ψ).restrictScalars k).comap
      (T.ι₀.mapRows ∘ₗ LinearMap.fst k _ _) := by
  obtain ⟨q, hq, -, hq₀, s, hs⟩ := exists_sectionPart r hc
  refine le_antisymm (iSup₂_le fun ψ hψ ↦ inf_le_inf_left _ (Submodule.comap_mono fun v hv ↦
    Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem hψ hv))) fun g hg ↦ ?_
  rw [← hs g hg.1]
  refine sum_mem fun ψ _ ↦ ?_
  by_cases hψ : p ψ
  · exact Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem hψ (hq ψ g hg.1))
  · have h : (⨆ (φ : Λ) (_ : p φ), weightRows r.hom c φ) ≤
        ⨆ (φ : Λ) (_ : φ ≠ ψ), weightRows r.hom c φ :=
      biSup_mono fun φ hφ h ↦ hψ (h ▸ hφ)
    exact (hq₀ ψ g hg.1 (h hg.2)).symm ▸ zero_mem _

/-- Sections of different weights are independent. -/
theorem iSupIndep_weightSections : iSupIndep (weightSections r c) := by
  obtain ⟨q, -, hq, hq₀, -⟩ := exists_sectionPart r hc
  refine fun ψ ↦ Submodule.disjoint_def.2 fun g hg hg' ↦ ?_
  have h : (⨆ (φ : Λ) (_ : φ ≠ ψ), weightSections r c φ) ≤ LinearMap.ker (q ψ) :=
    iSup₂_le fun φ hφ g hg ↦ hq₀ ψ g hg.1
      (Submodule.mem_iSup_of_mem φ (Submodule.mem_iSup_of_mem hφ hg.2))
  rw [← hq ψ g hg]
  exact h hg'

end SatakeTheory.CoarseFunctor

end
