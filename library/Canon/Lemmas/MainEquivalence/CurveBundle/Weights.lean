/-
Families of endomorphisms with simultaneous generalised eigenspaces and constant eigenvalues.
-/
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.RingTheory.Finiteness.Nilpotent

/-!
# Weights with values in a subfield

A linear family of endomorphisms of a vector space whose generalised eigenspaces are stable under
the family, and whose eigenvalues lie in a subfield, decomposes the space into weight spaces.  If
all traces vanish, then modulo nilpotent members the family has smaller dimension than the space
on which a general member is invertible.

## Main results

* `Module.End.exists_generic_of_forall_mapsTo`
-/

open Module Set

namespace Module.End

variable {k K N V : Type*} [Field k] [Field K] [Algebra k K] [CharZero K]
  [AddCommGroup N] [Module k N] [FiniteDimensional k N]
  [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] [FiniteDimensional K V]

/-- **A general member of a family of endomorphisms with weights in a subfield.** -/
theorem exists_generic_of_forall_mapsTo (f : N →ₗ[k] End K V)
    (h : ∀ i j φ, MapsTo (f i) ((f j).maxGenEigenspace φ) ((f j).maxGenEigenspace φ))
    (htop : ∀ i, ⨆ μ, (f i).maxGenEigenspace μ = ⊤)
    (hconst : ∀ i μ, (f i).HasEigenvalue μ → μ ∈ range (algebraMap k K))
    (htr : ∀ i, LinearMap.trace K V (f i) = 0) :
    ∃ (a : N) (u : Submodule k N),
      (∀ i, (f a).maxGenEigenspace 0 ≤ (f i).maxGenEigenspace 0) ∧ (∀ i ∈ u, IsNilpotent (f i)) ∧
      (u = ⊤ ∨
        finrank k N + finrank K ((f a).maxGenEigenspace 0) < finrank k u + finrank K V) := by
  classical
  let W (χ : N → K) : Submodule K V := ⨅ i, (f i).maxGenEigenspace (χ i)
  have hW (i : N) (χ : N → K) (v : V) (hv : v ∈ W χ) : f i v ∈ W χ := by
    simp only [W, Submodule.mem_iInf] at hv ⊢
    exact fun j => h i j _ (hv j)
  have hind : iSupIndep W := independent_iInf_maxGenEigenspace_of_forall_mapsTo _ h
  have hsup : ⨆ χ, W χ = ⊤ := iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo _ h htop
  have hint : DirectSum.IsInternal W :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).2 ⟨hind, hsup⟩
  have hfin : {χ | W χ ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  let τ (χ : N → K) : N →ₗ[k] K :=
    { toFun := fun i => LinearMap.trace K (W χ) ((f i).restrict (hW i χ))
      map_add' := fun i j => by
        rw [← map_add]
        exact congrArg _ (LinearMap.ext fun v =>
          Subtype.ext (LinearMap.congr_fun (map_add f i j) _))
      map_smul' := fun c i => by
        rw [RingHom.id_apply, ← LinearMap.map_smul_of_tower]
        exact congrArg _ (LinearMap.ext fun v =>
          Subtype.ext (LinearMap.congr_fun (map_smul f c i) _)) }
  have hτ (χ : N → K) (i : N) : τ χ i = finrank K (W χ) * χ i := by
    have h0 (v : V) (hv : v ∈ W χ) : (f i - χ i • (1 : End K V)) v ∈ W χ :=
      (W χ).sub_mem (hW i χ v hv) ((W χ).smul_mem _ hv)
    have h1 : IsNilpotent ((f i - χ i • (1 : End K V)).restrict h0) :=
      isNilpotent_iff_of_finite.2 fun v => by
        obtain ⟨n, hn⟩ := (mem_maxGenEigenspace _ _ _).1 ((Submodule.mem_iInf _).1 v.2 i)
        exact ⟨n, Subtype.ext (by rw [Module.End.pow_restrict]; exact hn)⟩
    have h2 := (LinearMap.isNilpotent_trace_of_isNilpotent h1).eq_zero
    rw [show (f i - χ i • (1 : End K V)).restrict h0 = (f i).restrict (hW i χ) - χ i • 1 from rfl,
      map_sub, map_smul, LinearMap.trace_one, sub_eq_zero, smul_eq_mul, mul_comm] at h2
    exact h2
  have hmem {χ : N → K} (hχ : W χ ≠ ⊥) (i : N) : ∃ c : k, algebraMap k K c = τ χ i := by
    obtain ⟨c, hc⟩ := hconst i (χ i) (HasUnifEigenvalue.lt (k := ⊤) zero_lt_one
      fun h1 => hχ (eq_bot_mono (iInf_le _ i) h1))
    exact ⟨finrank K (W χ) * c, by rw [map_mul, hc, map_natCast, hτ]⟩
  have hτ0 {χ : N → K} (hχ : W χ ≠ ⊥) {i : N} (hi : τ χ i = 0) : χ i = 0 :=
    (mul_eq_zero.1 ((hτ χ i).symm.trans hi)).resolve_left
      (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (Submodule.one_le_finrank_iff.2 hχ)))
  let s := hfin.toFinset.erase 0
  have hs (χ : s) : χ.1 ≠ 0 ∧ W χ ≠ ⊥ :=
    (Finset.mem_erase.1 χ.2).imp_right hfin.mem_toFinset.1
  have hdim : s.card + finrank K (W 0) ≤ finrank K V := by
    have h1 := LinearMap.trace_eq_sum_trace_restrict' hint hfin (f := 1) fun χ v hv => hv
    have h2 : finrank K V = ∑ χ ∈ hfin.toFinset, finrank K (W χ) := by
      refine Nat.cast_injective (R := K) ?_
      rw [← LinearMap.trace_one, h1, Nat.cast_sum]
      exact Finset.sum_congr rfl fun χ _ => LinearMap.trace_one _ _
    have h3 : 0 ∉ hfin.toFinset → finrank K (W 0) = 0 := fun h3 => by
      rw [hfin.mem_toFinset, Set.mem_ofPred_eq, not_not] at h3
      rw [h3, finrank_bot]
    rw [h2, ← Finset.sum_insert_of_eq_zero_if_notMem h3,
      ← Finset.add_sum_erase _ _ (Finset.mem_insert_self 0 _), Finset.erase_insert_eq_erase,
      add_comm, add_le_add_iff_left, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun χ hχ => Submodule.one_le_finrank_iff.2 (hs ⟨χ, hχ⟩).2
  choose c hc using fun (i : N) (χ : s) => hmem (hs χ).2 i
  let Λ : N →ₗ[k] s → k :=
    { toFun := c
      map_add' := fun i j => funext fun χ => (algebraMap k K).injective (by simp [hc])
      map_smul' := fun b i => funext fun χ => (algebraMap k K).injective (by
        simp [hc, Algebra.smul_def]) }
  have hΛ (i : N) (χ : s) (h1 : Λ i χ = 0) : χ.1 i = 0 :=
    hτ0 (hs χ).2 (by rw [← hc, show c i χ = 0 from h1, map_zero])
  have : Infinite k := by
    have := (algebraMap k K).charZero
    infer_instance
  obtain ⟨a, ha⟩ : ∃ a, ∀ χ : s, χ.1 a ≠ 0 := by
    by_contra! h1
    obtain ⟨χ, hχ⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ
      (p := fun χ : s => LinearMap.ker (τ χ))
      (eq_univ_of_forall fun i => mem_iUnion.2 ((h1 i).imp fun χ hχ => by simp [hτ, hχ]))
    exact (hs χ).1 (funext fun i => hτ0 (hs χ).2 (LinearMap.mem_ker.1 (hχ ▸ Submodule.mem_top)))
  have hle (p : Submodule K V) (h0 : W 0 ≤ p) (h1 : ∀ χ : s, W χ ≤ p) : p = ⊤ := by
    refine top_le_iff.1 (hsup ▸ iSup_le fun χ => ?_)
    by_cases h2 : W χ = ⊥
    · exact h2 ▸ bot_le
    by_cases h3 : χ = 0
    · exact h3 ▸ h0
    · exact h1 ⟨χ, Finset.mem_erase.2 ⟨h3, hfin.mem_toFinset.2 h2⟩⟩
  have hker : W 0 = (f a).maxGenEigenspace 0 := by
    refine eq_of_le_of_inf_le_of_sup_le (z := ⨆ χ : s, W χ) (iInf_le _ a) ?_ ?_
    · refine le_trans ((Disjoint.mono_right (iSup_le fun χ => ?_)
        ((f a).independent_maxGenEigenspace 0)).le_bot) bot_le
      exact (iInf_le _ a).trans (le_iSup₂_of_le (χ.1 a) (ha χ) le_rfl)
    · rw [hle (W 0 ⊔ ⨆ χ : s, W χ) le_sup_left fun χ =>
        (le_iSup (fun χ : s => W χ) χ).trans le_sup_right]
      exact le_top
  refine ⟨a, LinearMap.ker Λ, fun i => hker ▸ iInf_le _ i, fun i hi => ?_, ?_⟩
  · have h1 := hle ((f i).maxGenEigenspace 0) (iInf_le _ i) fun χ => by
      rw [← hΛ i χ (congrFun hi χ)]
      exact iInf_le _ i
    refine isNilpotent_iff_of_finite.2 fun v => ?_
    obtain ⟨n, hn⟩ := (mem_maxGenEigenspace _ _ v).1 (h1 ▸ Submodule.mem_top)
    exact ⟨n, by rwa [zero_smul, sub_zero] at hn⟩
  · refine or_iff_not_imp_left.2 fun h1 => ?_
    have h2 : LinearMap.range Λ ≠ ⊤ := fun h3 => h1 ?_
    · have h3 := Submodule.finrank_lt h2
      rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at h3
      have := Λ.finrank_range_add_finrank_ker
      rw [← hker]
      omega
    · refine LinearMap.ker_eq_top.2 (LinearMap.ext fun i => funext fun χ => ?_)
      obtain ⟨j, hj⟩ : Pi.single χ 1 ∈ LinearMap.range Λ := h3 ▸ Submodule.mem_top
      have h4 : ∑ χ ∈ hfin.toFinset, τ χ j = 0 := (htr j ▸
        LinearMap.trace_eq_sum_trace_restrict' hint hfin fun χ v hv => hW j χ v hv).symm
      rw [← Finset.sum_erase (f := fun χ => τ χ j) _ ((hτ 0 j).trans (mul_zero _)),
        ← Finset.sum_coe_sort,
        Finset.sum_congr rfl fun χ _ => (hc j χ).symm] at h4
      simp [show c j = Pi.single χ 1 from hj, Pi.single_apply] at h4

end Module.End
