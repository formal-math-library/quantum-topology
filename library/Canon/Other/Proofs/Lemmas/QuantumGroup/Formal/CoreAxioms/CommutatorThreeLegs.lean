import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Beads
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Project

/-!
# The commutator of two elements sharing one leg

If conjugation by `P` of a first leg expands as `∑ act (u j) x ⊗ v j`, and likewise for `Q`, then
`P₁₂ Q₁₃ P₁₂⁻¹ Q₁₃⁻¹` is the sum of the `Υ (u j, c m) ⊗ v j ⊗ g m`. It lies in the cube of the core
subalgebra when both expansions decay there and `Υ` takes the core and anything into the core in
either order, as then the coefficients decay in both indices at once.

## Main statements

* `Canon.FormalQuantumGroup.exists_linearMap_hasAdicSum`: sums of linear maps with decay.
* `Canon.FormalQuantumGroup.hasAdicSum_mul_sandwich`: the expansion of `P (act c ⊗ id) P⁻¹`.
* `Canon.FormalQuantumGroup.hasAdicSum_commutator`: the commutator as a sum over pairs of pieces.
* `Canon.FormalQuantumGroup.IsStandardData.commutator_mem_coreTensorPower`: its place in the core.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {A : I → I → ℤ} {d : I → kˣ}
  {m n : ℕ} {ι κ : Type*}

/-- Multiples of linear maps by growing powers of the parameter sum to a linear map. -/
theorem exists_linearMap_hasAdicSum (e : ι → ℕ) (he : ∀ N, {i | e i < N}.Finite)
    (L : ι → RootPower A d m →ₗ[PowerSeries k] RootPower A d n) :
    ∃ F : RootPower A d m →ₗ[PowerSeries k] RootPower A d n, ∀ x,
      HasAdicSum (X : PowerSeries k) (fun i ↦ (X : PowerSeries k) ^ e i • L i x) (F x) := by
  choose F hF using fun x ↦ exists_hasAdicSum (a := A) (d := d) e he fun i ↦ L i x
  refine ⟨{ toFun := F, map_add' := fun x y ↦ ?_, map_smul' := fun r x ↦ ?_ }, hF⟩
  · refine hasAdicSum_rootPower_unique (hF (x + y)) ?_
    simpa [Pi.add_def, map_add, smul_add] using (hF x).add (hF y)
  · refine hasAdicSum_rootPower_unique (hF (r • x)) ?_
    simpa [Pi.smul_def, map_smul, smul_comm r] using (hF x).smul r

/-- If the first leg is conjugated by `P` to `∑ act (u j) x ⊗ v j`, then multiplying `P` with the
sandwich of `P⁻¹` by any element of the square gives `∑ K (u j) ⊗ v j` at that element, where
`K u (x ⊗ y) = act u x * S y`. -/
theorem hasAdicSum_mul_sandwich (P : (RootPower A d 2)ˣ)
    (act : RootPower A d 1 →ₗ[PowerSeries k] RootPower A d 1 →ₗ[PowerSeries k] RootPower A d 1)
    (K : RootPower A d 1 → RootPower A d 2 →ₗ[PowerSeries k] RootPower A d 1)
    (S : RootPower A d 1 → RootPower A d 1)
    (W : RootPower A d 2 →ₗ[PowerSeries k] RootPower A d 2)
    (hK : ∀ u x y, K u (rootPlace A d (singleLeg 0) x * rootPlace A d (singleLeg 1) y) =
      act u x * S y)
    (hW : ∀ x y, W (rootPlace A d (singleLeg 0) x * rootPlace A d (singleLeg 1) y) =
      rootPlace A d (singleLeg 0) x * (↑P⁻¹ : RootPower A d 2) *
        rootPlace A d (singleLeg 0) (S y))
    (e : ι → ℕ) (he : ∀ N, {i | e i < N}.Finite) (u v : ι → RootPower A d 1)
    (hP : ∀ x, HasAdicSum (X : PowerSeries k)
      (fun i ↦ (X : PowerSeries k) ^ (2 * e i) •
        (rootPlace A d (singleLeg 0) (act (u i) x) * rootPlace A d (singleLeg 1) (v i)))
      ((P : RootPower A d 2) * rootPlace A d (singleLeg 0) x * (↑P⁻¹ : RootPower A d 2)))
    (w : RootPower A d 2) :
    HasAdicSum (X : PowerSeries k)
      (fun i ↦ (X : PowerSeries k) ^ (2 * e i) •
        (rootPlace A d (singleLeg 0) (K (u i) w) * rootPlace A d (singleLeg 1) (v i)))
      ((P : RootPower A d 2) * W w) := by
  obtain ⟨F, hF⟩ := exists_linearMap_hasAdicSum (fun i ↦ 2 * e i)
    (fun N ↦ (he N).subset fun i (hi : 2 * e i < N) ↦ (show e i < N by omega))
    fun i ↦ LinearMap.mulRight (PowerSeries k) (rootPlace A d (singleLeg (1 : Fin 2)) (v i)) ∘ₗ
      (rootPlace A d (singleLeg (0 : Fin 2))).toLinearMap ∘ₗ K (u i)
  suffices hFG : LinearMap.mulLeft (PowerSeries k) (P : RootPower A d 2) ∘ₗ W = F by
    have := hF w
    rw [← hFG] at this
    simpa using this
  refine linearMap_ext_pair fun x y ↦ ?_
  refine hasAdicSum_rootPower_unique ?_ (hF _)
  have h := (hP x).map (LinearMap.mulRight (PowerSeries k) (rootPlace A d (singleLeg 0) (S y)))
  simp only [LinearMap.mulRight_apply, smul_mul_assoc] at h
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply, hK, hW, map_mul]
  rw [← mul_assoc, ← mul_assoc]
  convert h using 3 with i
  rw [mul_assoc (rootPlace A d (singleLeg 0) (act (u i) x)),
    (commute_rootPlace (show singleLeg (0 : Fin 2) 0 ≠ singleLeg 1 0 by decide) _ _).eq,
    ← mul_assoc]

variable (P Q : (RootPower A d 2)ˣ)
  (act : RootPower A d 1 →ₗ[PowerSeries k] RootPower A d 1 →ₗ[PowerSeries k] RootPower A d 1)
  (T : RootPower A d 1 → RootPower A d 2 →ₗ[PowerSeries k] RootPower A d 2)
  (Υ : RootPower A d 1 →ₗ[PowerSeries k] RootPower A d 1 →ₗ[PowerSeries k] RootPower A d 1)
  (e : ι → ℕ) (u v : ι → RootPower A d 1) (f : κ → ℕ) (c g : κ → RootPower A d 1)

/-- The commutator of `P` on the first two legs and `Q` on the outer two, as a sum over pairs of
pieces of their expansions. -/
theorem hasAdicSum_commutator (he : ∀ N, {i | e i < N}.Finite) (hf : ∀ N, {i | f i < N}.Finite)
    (hT : ∀ z x y, T z (rootPlace A d (singleLeg 0) x * rootPlace A d (singleLeg 1) y) =
      rootPlace A d (singleLeg 0) (act z x) * rootPlace A d (singleLeg 1) y)
    (hQ : ∀ x, HasAdicSum (X : PowerSeries k)
      (fun i ↦ (X : PowerSeries k) ^ (2 * f i) •
        (rootPlace A d (singleLeg 0) (act (c i) x) * rootPlace A d (singleLeg 1) (g i)))
      ((Q : RootPower A d 2) * rootPlace A d (singleLeg 0) x * (↑Q⁻¹ : RootPower A d 2)))
    (hP : ∀ z, HasAdicSum (X : PowerSeries k)
      (fun i ↦ (X : PowerSeries k) ^ (2 * e i) •
        (rootPlace A d (singleLeg 0) (Υ (u i) z) * rootPlace A d (singleLeg 1) (v i)))
      ((P : RootPower A d 2) * T z ↑P⁻¹)) :
    HasAdicSum (X : PowerSeries k)
      (fun p : ι × κ ↦ (X : PowerSeries k) ^ (2 * e p.1 + 2 * f p.2) •
        (rootPlace A d (singleLeg (0 : Fin 3)) (Υ (u p.1) (c p.2)) *
          rootPlace A d (singleLeg 1) (v p.1) * rootPlace A d (singleLeg 2) (g p.2)))
      (rootPlace A d (pairLeg (show (0 : Fin 3) ≠ 1 by decide)) (P : RootPower A d 2) *
        rootPlace A d (pairLeg (show (0 : Fin 3) ≠ 2 by decide)) (Q : RootPower A d 2) *
        rootPlace A d (pairLeg (show (0 : Fin 3) ≠ 1 by decide)) (↑P⁻¹ : RootPower A d 2) *
        rootPlace A d (pairLeg (show (0 : Fin 3) ≠ 2 by decide)) (↑Q⁻¹ : RootPower A d 2)) := by
  classical
  set σ := pairLeg (show (0 : Fin 3) ≠ 1 by decide) with hσ
  set τ := pairLeg (show (0 : Fin 3) ≠ 2 by decide) with hτ
  have hσ0 : ∀ x, rootPlace A d σ (rootPlace A d (singleLeg 0) x) =
      rootPlace A d (singleLeg 0) x := fun x ↦ by
    rw [rootPlace_rootPlace]
    rfl
  have hσ1 : ∀ x, rootPlace A d σ (rootPlace A d (singleLeg 1) x) =
      rootPlace A d (singleLeg 1) x := fun x ↦ by
    rw [rootPlace_rootPlace]
    rfl
  have hτ0 : ∀ x, rootPlace A d τ (rootPlace A d (singleLeg 0) x) =
      rootPlace A d (singleLeg 0) x := fun x ↦ by
    rw [rootPlace_rootPlace]
    rfl
  have hτ1 : ∀ x, rootPlace A d τ (rootPlace A d (singleLeg 1) x) =
      rootPlace A d (singleLeg 2) x := fun x ↦ by
    rw [rootPlace_rootPlace]
    rfl
  -- conjugation by `Q` of the first two legs
  obtain ⟨F, hF⟩ := exists_linearMap_hasAdicSum (fun i ↦ 2 * f i)
    (fun N ↦ (hf N).subset fun i (hi : 2 * f i < N) ↦ (show f i < N by omega))
    fun i ↦ LinearMap.mulRight (PowerSeries k) (rootPlace A d (singleLeg (2 : Fin 3)) (g i)) ∘ₗ
      (rootPlace A d σ).toLinearMap ∘ₗ T (c i)
  have hFeq : F = LinearMap.mulRight (PowerSeries k) (rootPlace A d τ (↑Q⁻¹ : RootPower A d 2)) ∘ₗ
      LinearMap.mulLeft (PowerSeries k) (rootPlace A d τ (Q : RootPower A d 2)) ∘ₗ
      (rootPlace A d σ).toLinearMap := by
    refine linearMap_ext_pair fun x y ↦ hasAdicSum_rootPower_unique (hF _) ?_
    have h := ((hQ x).map (rootPlace A d τ).toLinearMap).map
      (LinearMap.mulRight (PowerSeries k) (rootPlace A d (singleLeg (1 : Fin 3)) y))
    simp only [AlgHom.toLinearMap_apply, LinearMap.mulRight_apply, map_smul, map_mul, hτ0,
      hτ1] at h
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      AlgHom.toLinearMap_apply, hT, map_mul, hσ0, hσ1]
    have hcomm : Commute (rootPlace A d (singleLeg (1 : Fin 3)) y)
        (rootPlace A d τ (↑Q⁻¹ : RootPower A d 2)) :=
      commute_of_mem_legSupp (by decide) (rootPlace_mem_legSupp _ _) (rootPlace_mem_legSupp _ _)
    convert h using 1
    · funext i
      congr 1
      rw [mul_assoc, mul_assoc,
        (commute_rootPlace (show singleLeg (1 : Fin 3) 0 ≠ singleLeg 2 0 by decide) _ _).eq]
    · simp only [mul_assoc, hcomm.eq]
  have hexp : ∀ N, {p : ι × κ | 2 * e p.1 + 2 * f p.2 < N}.Finite := fun N ↦
    ((he N).prod (hf N)).subset fun p (hp : 2 * e p.1 + 2 * f p.2 < N) ↦
      ⟨show e p.1 < N by omega, show f p.2 < N by omega⟩
  have houter := (hF (↑P⁻¹ : RootPower A d 2)).map
    (LinearMap.mulLeft (PowerSeries k) (rootPlace A d σ (P : RootPower A d 2)))
  simp only [hFeq, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply, mul_smul_comm, ← mul_assoc, ← map_mul] at houter
  have hinner : ∀ i, HasAdicSum (X : PowerSeries k)
      (fun j ↦ (X : PowerSeries k) ^ (2 * e j) • (rootPlace A d (singleLeg (0 : Fin 3))
        (Υ (u j) (c i)) * rootPlace A d (singleLeg 1) (v j) * rootPlace A d (singleLeg 2) (g i)))
      (rootPlace A d σ ((P : RootPower A d 2) * T (c i) ↑P⁻¹) *
        rootPlace A d (singleLeg 2) (g i)) := fun i ↦ by
    have h := ((hP (c i)).map (rootPlace A d σ).toLinearMap).map
      (LinearMap.mulRight (PowerSeries k) (rootPlace A d (singleLeg (2 : Fin 3)) (g i)))
    simpa only [AlgHom.toLinearMap_apply, LinearMap.mulRight_apply, map_smul, smul_mul_assoc,
      map_mul, hσ0, hσ1] using h
  -- the double sum
  intro N
  obtain ⟨s₀, hs₀⟩ := houter N
  set s := s₀ ∪ (hf N).toFinset
  choose t₀ ht₀ using fun i ↦ hinner i N
  set t := s.biUnion t₀ ∪ (he N).toFinset
  refine ⟨t ×ˢ s, fun S hS ↦ ?_⟩
  obtain ⟨y, hy⟩ := hs₀ s Finset.subset_union_left
  have hz : ∀ i, ∃ z, i ∈ s → rootPlace A d σ ((P : RootPower A d 2) * T (c i) ↑P⁻¹) *
      rootPlace A d (singleLeg 2) (g i) - ∑ j ∈ t, (X : PowerSeries k) ^ (2 * e j) •
        (rootPlace A d (singleLeg (0 : Fin 3)) (Υ (u j) (c i)) *
          rootPlace A d (singleLeg 1) (v j) * rootPlace A d (singleLeg 2) (g i)) =
      (X : PowerSeries k) ^ N • z := fun i ↦ by
    by_cases hi : i ∈ s
    · obtain ⟨z, hz⟩ := ht₀ i t
        ((Finset.subset_biUnion_of_mem t₀ hi).trans Finset.subset_union_left)
      exact ⟨z, fun _ ↦ hz⟩
    · exact ⟨0, fun h' ↦ absurd h' hi⟩
  choose z hz using hz
  have hrest : ∀ p ∈ S \ t ×ˢ s, ∃ w, (X : PowerSeries k) ^ (2 * e p.1 + 2 * f p.2) •
      (rootPlace A d (singleLeg (0 : Fin 3)) (Υ (u p.1) (c p.2)) *
        rootPlace A d (singleLeg 1) (v p.1) * rootPlace A d (singleLeg 2) (g p.2)) =
      (X : PowerSeries k) ^ N • w := fun p hp ↦ by
    have hge : N ≤ 2 * e p.1 + 2 * f p.2 := by
      by_contra hlt
      refine (Finset.mem_sdiff.1 hp).2 (Finset.mem_product.2 ⟨?_, ?_⟩)
      · exact Finset.mem_union_right _ ((he N).mem_toFinset.2 (show e p.1 < N by omega))
      · exact Finset.mem_union_right _ ((hf N).mem_toFinset.2 (show f p.2 < N by omega))
    exact ⟨_, by rw [← Nat.add_sub_cancel' hge, pow_add, mul_smul]⟩
  choose! w hw using hrest
  refine ⟨y + ∑ i ∈ s, (X : PowerSeries k) ^ (2 * f i) • z i - ∑ p ∈ S \ t ×ˢ s, w p, ?_⟩
  rw [← Finset.sum_sdiff hS, Finset.sum_congr rfl hw, ← Finset.smul_sum, smul_sub, smul_add,
    Finset.smul_sum, Finset.smul_sum, ← hy, Finset.sum_product_right]
  rw [Finset.sum_congr rfl fun i hi ↦ show ∑ j ∈ t, (X : PowerSeries k) ^ (2 * e j + 2 * f i) •
      (rootPlace A d (singleLeg (0 : Fin 3)) (Υ (u j) (c i)) *
        rootPlace A d (singleLeg 1) (v j) * rootPlace A d (singleLeg 2) (g i)) =
      (X : PowerSeries k) ^ (2 * f i) • (rootPlace A d σ ((P : RootPower A d 2) * T (c i) ↑P⁻¹) *
        rootPlace A d (singleLeg 2) (g i) - (X : PowerSeries k) ^ N • z i) by
    rw [← hz i hi, sub_sub_cancel, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, ← pow_add, add_comm (2 * e j)]]
  simp only [smul_sub, Finset.sum_sub_distrib, smul_comm _ ((X : PowerSeries k) ^ N)]
  abel

namespace IsStandardData

variable [Fintype I] [DecidableEq I] {D : CartanDatum I} {w : List I} (h : IsStandardData D d w)
  {ι κ : Type*}

/-- A sum over pairs of pieces decaying into the core in either index lies in the cube of the core
subalgebra. -/
theorem commutator_mem_coreTensorPower
    (Υ : RootPower D.a d 1 →ₗ[PowerSeries k] RootPower D.a d 1 →ₗ[PowerSeries k]
      RootPower D.a d 1)
    (e : ι → ℕ) (u v : ι → RootPower D.a d 1) (f : κ → ℕ) (c g : κ → RootPower D.a d 1)
    (he : ∀ N, {i | e i < N}.Finite) (hf : ∀ N, {i | f i < N}.Finite)
    (hu : ∀ i, (X : PowerSeries k) ^ e i • u i ∈ coreTensorPower D d w h 1)
    (hv : ∀ i, (X : PowerSeries k) ^ e i • v i ∈ coreTensorPower D d w h 1)
    (hc : ∀ i, (X : PowerSeries k) ^ f i • c i ∈ coreTensorPower D d w h 1)
    (hg : ∀ i, (X : PowerSeries k) ^ f i • g i ∈ coreTensorPower D d w h 1)
    (hΥl : ∀ x, ∀ y ∈ coreTensorPower D d w h 1, Υ x y ∈ coreTensorPower D d w h 1)
    (hΥr : ∀ x ∈ coreTensorPower D d w h 1, ∀ y, Υ x y ∈ coreTensorPower D d w h 1)
    {z : RootPower D.a d 3}
    (hz : HasAdicSum (X : PowerSeries k)
      (fun p : ι × κ ↦ (X : PowerSeries k) ^ (2 * e p.1 + 2 * f p.2) •
        (rootPlace D.a d (singleLeg (0 : Fin 3)) (Υ (u p.1) (c p.2)) *
          rootPlace D.a d (singleLeg 1) (v p.1) * rootPlace D.a d (singleLeg 2) (g p.2))) z) :
    z ∈ coreTensorPower D d w h 3 := by
  have hprod : ∀ {x₀ x₁ x₂ : RootPower D.a d 1}, x₀ ∈ coreTensorPower D d w h 1 →
      x₁ ∈ coreTensorPower D d w h 1 → x₂ ∈ coreTensorPower D d w h 1 →
      rootPlace D.a d (singleLeg (0 : Fin 3)) x₀ * rootPlace D.a d (singleLeg 1) x₁ *
        rootPlace D.a d (singleLeg 2) x₂ ∈ coreTensorPower D d w h 3 := fun {x₀ x₁ x₂} h₀ h₁ h₂ ↦ by
    have := h.prod_rootPlace_mem (n := 3) (g := ![x₀, x₁, x₂]) fun i ↦ by
      fin_cases i <;> assumption
    simpa [List.ofFn_succ, mul_assoc] using this
  refine h.mem_coreTensorPower_of_hasAdicSum
    (c := fun p : ι × κ ↦ (X : PowerSeries k) ^ max (e p.1) (f p.2))
    (g := fun p ↦ (X : PowerSeries k) ^ (2 * e p.1 + 2 * f p.2 - max (e p.1) (f p.2)) •
        (rootPlace D.a d (singleLeg (0 : Fin 3)) (Υ (u p.1) (c p.2)) *
          rootPlace D.a d (singleLeg 1) (v p.1) * rootPlace D.a d (singleLeg 2) (g p.2)))
    (fun N ↦ ((he N).prod (hf N)).subset fun p hp ↦ ?_) (fun p ↦ ?_) ?_
  · by_contra hlt
    simp only [Set.mem_prod, Set.mem_ofPred_eq, not_and_or, not_lt] at hlt
    refine hp ⟨(X : PowerSeries k) ^ (max (e p.1) (f p.2) - N), ?_⟩
    rw [smul_eq_mul, ← pow_add, Nat.add_sub_cancel']
    exact hlt.elim le_max_of_le_left le_max_of_le_right
  · rcases le_total (e p.1) (f p.2) with hle | hle
    · rw [max_eq_right hle,
        show 2 * e p.1 + 2 * f p.2 - f p.2 = e p.1 + e p.1 + f p.2 by omega]
      convert hprod (hΥr _ (hu p.1) (c p.2)) (hv p.1) (hg p.2) using 1
      simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, smul_smul]
      ring_nf
    · rw [max_eq_left hle,
        show 2 * e p.1 + 2 * f p.2 - e p.1 = f p.2 + e p.1 + f p.2 by omega]
      convert hprod (hΥl (u p.1) _ (hc p.2)) (hv p.1) (hg p.2) using 1
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
      ring_nf
  · convert hz using 2 with p
    rw [smul_smul, ← pow_add]
    congr 2
    omega

end IsStandardData

end Canon.FormalQuantumGroup

end
