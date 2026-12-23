import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.SectorProjection

/-!
# The sector without tokens

Without tokens a sector is a span of products of weight vectors of summands, of given colours up
to order and given total weight. The braiding at two neighbouring factors and the iterated fusion
preserve it.

## Main results

* `Canon.WeightRepresentation.Summands.powerPair_mem_sector`
* `Canon.WeightRepresentation.Summands.pathMap_mem_sector`
-/

noncomputable section

open Finsupp CategoryTheory
open scoped TensorProduct

namespace Canon

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

namespace WeightRepresentation

open QuantumGroup

variable {Z : WeightRepresentation D.weightLattice q}

/-- A morphism at two factors acts on these vectors of the list. -/
theorem powerPair_powerVec (c : Z.tensor Z ⟶ Z.tensor Z) (A : List Z.space) (y z : Z.space) :
    ∀ (B : List Z.space) {n} (_ : n = B.length + (A.length + 2)) (hi : A.length + 1 < n),
      (powerPair c n A.length hi).toLinearMap (powerVec Z n (B ++ z :: y :: A)) =
        pairInsert Z n B A (c.toLinearMap (y ⊗ₜ[k] z))
  | [], n, hn, hi => by
    obtain rfl : n = A.length + 2 := by simpa using hn
    rw [show powerPair c (A.length + 2) A.length hi = _ from dif_pos rfl]
    rfl
  | b :: B, n, hn, hi => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp only [List.length_cons] at hn
    rw [show powerPair c (m + 2) A.length hi =
      tensorHom (powerPair c (m + 1) A.length (by omega)) (𝟙 Z) from dif_neg (by omega),
      pairInsert_cons]
    exact congrArg (· ⊗ₜ[k] b) (powerPair_powerVec c A y z B (by omega) _)

namespace Summands

variable {R : Type} (S : Summands Z R)

/-- The braiding of two summands is one of the same summands exchanged. -/
theorem braiding_incl_mem {κ : (I → ℤ) → (I → ℤ) → kˣ} {c : Z.tensor Z ⟶ Z.tensor Z}
    (hc : IsRMatrixBraiding κ c) {r s : R} {μ ν : I → ℤ} {u : (S.rep r).space}
    (hu : u ∈ (S.rep r).weightSpace μ) {w : (S.rep s).space} (hw : w ∈ (S.rep s).weightSpace ν) :
    c.toLinearMap ((S.incl r).toLinearMap u ⊗ₜ (S.incl s).toLinearMap w) ∈
      Submodule.span k {t | ∃ y z ρ ρ', ρ + ρ' = μ + ν ∧ S.Fits y (s, ρ) ∧ S.Fits z (r, ρ') ∧
        t = y ⊗ₜ[k] z} := by
  set t := c.toLinearMap ((S.incl r).toLinearMap u ⊗ₜ (S.incl s).toLinearMap w)
  have hfac : TensorProduct.map (S.incl s).toLinearMap (S.incl r).toLinearMap
      (TensorProduct.map (S.proj s).toLinearMap (S.proj r).toLinearMap t) = t := by
    obtain ⟨θ, -, hser⟩ := hc.exists_series
    obtain ⟨σ, -, e⟩ := hser μ ν _ ((S.incl r).map_mem μ u hu) _ ((S.incl s).map_mem ν w hw)
    simp only [t, e, map_sum, map_finsuppSum, map_smul]
    refine Finset.sum_congr rfl fun a _ => Finsupp.sum_congr fun b _ => ?_
    rw [← (map_monomial (S.incl s) b w).2, ← (map_monomial (S.incl r) a u).1,
      TensorProduct.map_tmul, S.proj_incl, S.proj_incl, TensorProduct.map_tmul]
  have hmem : TensorProduct.map (S.proj s).toLinearMap (S.proj r).toLinearMap t ∈
      (S.rep s).tensorWeightSpace (S.rep r) (μ + ν) :=
    (tensorHom (S.proj s) (S.proj r)).map_mem (μ + ν) _ (c.map_mem _ _
      (Z.tmul_mem_tensorWeightSpace Z ((S.incl r).map_mem μ u hu) ((S.incl s).map_mem ν w hw)))
  rw [← hfac]
  exact (S.rep s).tensorWeightSpace_le (S.rep r)
    (N := (Submodule.span k {t | ∃ y z ρ ρ', ρ + ρ' = μ + ν ∧ S.Fits y (s, ρ) ∧ S.Fits z (r, ρ') ∧
        t = y ⊗ₜ[k] z}).comap
      (TensorProduct.map (S.incl s).toLinearMap (S.incl r).toLinearMap))
    (fun ρ ρ' e a ha b hb => Submodule.subset_span
      ⟨_, _, ρ, ρ', e, S.fits_incl ha, S.fits_incl hb, TensorProduct.map_tmul ..⟩) hmem

variable (tok : I → R) {V : Set R} {m : ℕ} {col : Fin m → I → ℤ} {μ : I → ℤ}

/-- A product of weight vectors of summands with the colours and the weight is in the sector. -/
theorem powerVec_mem_sector {xs : List Z.space} {σ : List (R × (I → ℤ))}
    (hfit : List.Forall₂ S.Fits xs σ) (hlen : σ.length = m) (hV : ∀ p ∈ σ, p.1 ∈ V)
    (hcol : (σ.map fun p => S.wt p.1).Perm (List.ofFn col)) (hwt : (σ.map Prod.snd).sum = μ) :
    powerVec Z m xs ∈ S.sector tok m [] V col μ := by
  subst hlen
  obtain ⟨hl, hfit⟩ := List.forall₂_iff_get.1 hfit
  have key : ∀ j : Fin σ.length, ∃ u : (S.rep σ[j].1).weightSpace σ[j].2,
      (S.incl σ[j].1).toLinearMap u = xs[(j : ℕ)]'(by omega) := fun j => by
    obtain ⟨u, hu, e⟩ := hfit j (by omega) j.2
    exact ⟨⟨u, hu⟩, e⟩
  choose u hu using key
  refine Submodule.subset_span ⟨fun j => σ[j].1, fun j => σ[j].2, u,
    fun j => hV _ (List.getElem_mem _), ?_, ?_, congrArg _ ?_⟩
  · refine List.Perm.trans (List.Perm.of_eq ?_) hcol
    exact List.ext_getElem (by simp) fun j h₁ h₂ => by simp
  · rw [← hwt, ← List.sum_ofFn]
    exact congrArg List.sum (List.ext_getElem (by simp) fun j h₁ h₂ => by simp)
  · refine List.ext_getElem (by simp [between, hl]) fun j h₁ h₂ => ?_
    have hj : j < σ.length := by omega
    simpa [between, hj] using (hu ⟨j, hj⟩).symm

/-- The braiding at two neighbouring factors preserves the sector without tokens. -/
theorem powerPair_mem_sector {κ : (I → ℤ) → (I → ℤ) → kˣ} {c : Z.tensor Z ⟶ Z.tensor Z}
    (hc : IsRMatrixBraiding κ c) {i : ℕ} (hi : i + 1 < m) {x : (Z.tensorPower m).space}
    (hx : x ∈ S.sector tok m [] V col μ) :
    (powerPair c m i hi).toLinearMap x ∈ S.sector tok m [] V col μ := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul t a _ ha => rw [map_smul]; exact Submodule.smul_mem _ t ha
  | mem x hx =>
    obtain ⟨r, ν, u, hV, hperm, hν, rfl⟩ := hx
    have hfit := S.forall₂_between tok [] r ν u
    simp only [between, slots, List.map_nil, List.nil_append, List.append_nil] at hfit ⊢
    set xs := List.ofFn fun j => (S.incl (r j)).toLinearMap (u j : (S.rep (r j)).space)
    set σ := List.ofFn fun j => (r j, ν j)
    have hσV : ∀ p ∈ σ, p.1 ∈ V := fun p hp => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
      exact hV j
    have hσc : (σ.map fun p => S.wt p.1).Perm (List.ofFn col) := by
      simpa [σ, List.map_ofFn, Function.comp_def] using hperm
    have hσw : (σ.map Prod.snd).sum = μ := by
      simpa [σ, List.map_ofFn, Function.comp_def, List.sum_ofFn] using hν
    clear_value xs σ
    clear hperm hν u
    have hlσ : σ.length = m := by
      simpa using hσc.length_eq
    have hlen : xs.length = m := hfit.length_eq.trans hlσ
    have hfB := List.forall₂_take (m - i - 2) hfit
    have hfR := List.forall₂_drop (m - i - 2) hfit
    obtain ⟨Bx, hBx⟩ : ∃ Bx, xs.take (m - i - 2) = Bx := ⟨_, rfl⟩
    obtain ⟨Bσ, hBσ⟩ : ∃ Bσ, σ.take (m - i - 2) = Bσ := ⟨_, rfl⟩
    obtain ⟨Rx, hRx⟩ : ∃ Rx, xs.drop (m - i - 2) = Rx := ⟨_, rfl⟩
    obtain ⟨Rσ, hRσ⟩ : ∃ Rσ, σ.drop (m - i - 2) = Rσ := ⟨_, rfl⟩
    have hxs : xs = Bx ++ Rx := by rw [← hBx, ← hRx, List.take_append_drop]
    have hσ : σ = Bσ ++ Rσ := by rw [← hBσ, ← hRσ, List.take_append_drop]
    have hlB : Bx.length = m - i - 2 := by rw [← hBx]; simp; omega
    have hlR : Rx.length = i + 2 := by rw [← hRx]; simp; omega
    rw [hBx, hBσ] at hfB
    rw [hRx, hRσ] at hfR
    subst hxs hσ
    clear hBx hBσ hRx hRσ hfit
    cases hfR with
    | nil => simp at hlR
    | @cons z p₂ Rx' Rσ' hz hrest =>
    cases hrest with
    | nil => simp at hlR
    | @cons y p₁ A Aσ hy hA =>
    obtain rfl : A.length = i := by simpa using hlR
    obtain ⟨w₁, hw₁, rfl⟩ := hy
    obtain ⟨w₂, hw₂, rfl⟩ := hz
    rw [powerPair_powerVec c A _ _ Bx (by omega) hi]
    have hc' := S.braiding_incl_mem hc hw₁ hw₂
    generalize c.toLinearMap _ = t at hc' ⊢
    induction hc' using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul t a _ ha => rw [map_smul]; exact Submodule.smul_mem _ t ha
    | mem t ht =>
      obtain ⟨y', z', ρ, ρ', hρ, hy', hz', rfl⟩ := ht
      rw [pairInsert_tmul Z Bx A y' z' (by omega)]
      refine S.powerVec_mem_sector tok
        (List.rel_append hfB (List.Forall₂.cons hz' (List.Forall₂.cons hy' hA))) ?_ ?_ ?_ ?_
      · simpa using hlσ
      · intro p hp
        simp only [List.mem_append, List.mem_cons] at hp
        rcases hp with hp | rfl | rfl | hp
        · exact hσV p (by simp [hp])
        · exact hσV p₁ (by simp)
        · exact hσV p₂ (by simp)
        · exact hσV p (by simp [hp])
      · refine List.Perm.trans ?_ hσc
        simp only [List.map_append, List.map_cons]
        exact (List.Perm.swap _ _ _).append_left _
      · rw [← hσw]
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        rw [← add_assoc ρ', add_comm ρ' ρ, hρ, add_comm p₁.2 p₂.2, add_assoc]

section Fusion

variable [Fintype R] (hD : D.IsFiniteType) (hq : ∀ j : ℕ, 0 < j → q ^ j ≠ 1)
  (horth : ∀ r s, r ≠ s → ∀ x, (S.proj r).toLinearMap ((S.incl s).toLinearMap x) = 0)
  (hsum : ∀ z, ∑ r, (S.incl r).toLinearMap ((S.proj r).toLinearMap z) = z)
  {L : WeightRepresentation D.weightLattice q} {l : I → ℤ} {v : L.space} {φ : L.space →ₗ[k] k}
  (h : IsHighest L l v φ) {n : ℕ} (hd : Z.IsDeep n l)
  {J : ∀ j, Module.End k ((Z.tensorPower j).space ⊗[k] Z.space)}
  (hJ : ∀ j < n, IsFusion L (Z.tensorPower j) Z l φ (J j))

include hD hq horth hsum h hd hJ

/-- The iterated fusion preserves the sector without tokens. -/
theorem pathMap_mem_sector (hm : m ≤ n) {x : (Z.tensorPower m).space}
    (hx : x ∈ S.sector tok m [] V col μ) : pathMap J m x ∈ S.sector tok m [] V col μ := by
  classical
  have hn : m = ([] : List I).length + (m + ([] : List I).length) := by simp
  have hr := S.range_sectorProjection tok (V := V) (col := col) (μ := μ) hn hD horth hsum
  have hslot : ∀ (rs : List R) y, S.slotProjection m (rs.map fun r => (r, none)) (pathMap J m y) =
      pathMap J m (S.slotProjection m (rs.map fun r => (r, none)) y) := by
    intro rs
    induction rs with
    | nil => intro y; simp [slotProjection]
    | cons r rs ih =>
      intro y
      simp only [List.map_cons, slotProjection, Option.elim_none, one_mul, Module.End.mul_apply,
        ih]
      split_ifs with hlt
      · exact IsDeep.pathMap_powerSingle J hD hq h hd hJ _ hm _ hlt _
      · rfl
  have hP : ∀ y, S.sectorProjection tok m [] V col μ (pathMap J m y) =
      pathMap J m (S.sectorProjection tok m [] V col μ y) := fun y => by
    simp only [sectorProjection, sectorSlots, List.map_nil, cumulate, List.nil_append,
      List.append_nil, List.length_nil, zero_add, List.sum_nil, prefixProj_self,
      Module.End.mul_apply, LinearMap.sum_apply, hslot, ← map_sum]
    exact (map_weightProj (pathMap J m)
      (fun ν z hz => IsDeep.pathMap_mem J hD hq h hd hJ hm z hz) μ _).symm
  rw [← hr]
  refine ⟨pathMap J m x, (hP x).trans ?_⟩
  rw [S.sectorProjection_apply_of_mem tok hn horth hx]

end Fusion

end Summands

end WeightRepresentation

end Canon
