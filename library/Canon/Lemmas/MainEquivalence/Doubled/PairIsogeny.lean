import Canon.Lemmas.MainEquivalence.Doubled.PairWeights
import Canon.Lemmas.MainEquivalence.Groups.BlockMatrix
import Canon.Lemmas.MainEquivalence.Groups.Cover
import Canon.Lemmas.MainEquivalence.Groups.DoubledLevi
import Canon.Lemmas.MainEquivalence.Groups.IsogenyCoweights
import Canon.Lemmas.MainEquivalence.Groups.IsogenyKernel
import Canon.Lemmas.MainEquivalence.Groups.TypeALattice
import Canon.Lemmas.MainEquivalence.Parabolic.ReductiveLevi

/-!
# Pairs of matrices and Levi subgroups with two equal blocks

An adjoint group of type `A` and odd rank has a Levi subgroup with two equal blocks.  It is the
image of the group of pairs of an invertible matrix and a matrix with determinant one.

## Main results

* `MainEquivalence.exists_isIsogeny_pairs`: the isogeny from the group of pairs.
* `MainEquivalence.IsIsogeny.exists_coefficients`: matrix coefficients along an isogeny.
-/

noncomputable section

open HopfAlgebra SatakeTheory.Parabolic Module
open scoped TensorProduct

universe u

namespace MainEquivalence

/-- The coefficients of a representation with a basis of weight vectors come from functions along an
isogeny if the weights come from characters. -/
theorem IsIsogeny.exists_coefficients {k H₁ H₂ X₁ X₂ : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H₁] [HopfAlgebra k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
    [HopfAlgebra k H₂] [ConnectedSpace (PrimeSpectrum H₂)] [AddCommGroup X₁] [Module.Free ℤ X₁]
    [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂]
    {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂} {φ : H₂ →ₐc[k] H₁} {f : X₂ →+ X₁}
    (h : IsIsogeny P₁ P₂ φ f) (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) {ι : Type*}
    [Fintype ι] [DecidableEq ι] {J : FDComod k H₁} (b : Basis ι k J) {c : ι → ι → H₁}
    (hb : ∀ p, J.coact (b p) = ∑ q, b q ⊗ₜ c q p) {ν : ι → X₂}
    (hν : ∀ q p, P₁.torus (c q p) =
      if q = p then AddMonoidAlgebra.single (f (ν p)) 1 else 0) :
    ∃ w : ι → ι → H₂, (∀ q p, φ (w q p) = c q p) ∧
      ∀ q p, P₂.torus (w q p) = if q = p then AddMonoidAlgebra.single (ν p) 1 else 0 := by
  have hw (p) : b p ∈ FDComod.weightSpace P₁.torus J (f (ν p)) := by
    rw [FDComod.mem_weightSpace, hb, map_sum]
    have hq (q) : P₁.torus.toCoalgHom.toLinearMap.lTensor J (b q ⊗ₜ c q p) =
        if q = p then b p ⊗ₜ AddMonoidAlgebra.single (f (ν p)) 1 else 0 := by
      refine (congrArg (b q ⊗ₜ ·) (hν q p)).trans ?_
      split_ifs with h
      · rw [h]
      · exact TensorProduct.tmul_zero _ _
    exact (Finset.sum_congr rfl fun q _ => hq q).trans (by simp)
  have hJ : ⨆ α, FDComod.weightSpace P₁.torus J (f α) = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact Submodule.mem_iSup_of_mem (ν p) (hw p)
  choose w hw using fun q p => h.coeffMap_mem_range h₁ h₂ J hJ (b.coord q) (b p)
  have hw' (q p) : φ (w q p) = c q p := by
    rw [hw, FDComod.coeffMap_apply, hb]
    simp [Finsupp.single_apply]
  refine ⟨w, hw', fun q p => AddMonoidAlgebra.mapDomain_injective h.injective ?_⟩
  refine (h.torus_apply _).symm.trans ?_
  rw [hw', hν]
  split_ifs <;> simp

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {V : Type u} [AddCommGroup V] [Module.Free ℤ V]
  [Module.Finite ℤ V] {P : Pinning k H V} {n : ℕ} {β' : Fin (2 * n + 1) → V} {m : V →+ ℤ}
  {C S : Type u} [CommRing C] [HopfAlgebra k C] [ConnectedSpace (PrimeSpectrum C)]
  [CommRing S] [HopfAlgebra k S] [ConnectedSpace (PrimeSpectrum S)] {X Y : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup Y] [Module.Free ℤ Y]
  [Module.Finite ℤ Y] {PC : Pinning k C X} {PS : Pinning k S Y}

/-- **Pairs of matrices** map onto the Levi subgroup with two equal blocks. -/
theorem exists_isIsogeny_pairs (hH : IsReductive k H) (hβ : IsTypeA P β')
    (had : AddSubgroup.closure (Set.range β') = ⊤) (hm : P.IsDominant m)
    (hmβ : ∀ i, m (β' i) = 0 ↔ (i : ℕ) ≠ n) (hC : IsReductive k C) (hS : IsReductive k S)
    (e : Basis (Fin (n + 1)) ℤ X) {c : Fin (n + 1) → Y}
    (he : IsTypeA PC fun i : Fin n => e i.castSucc - e i.succ)
    (he' : ∀ i : Fin n, PC.IsCoroot (e i.castSucc - e i.succ)
      (e.coord i.castSucc - e.coord i.succ).toAddMonoidHom)
    (hc : IsTypeA PS fun i : Fin n => c i.castSucc - c i.succ)
    (hsc : AddSubgroup.closure PS.positiveCoroots = ⊤)
    (hc' : ∀ (i : Fin n) d, PS.IsCoroot (c i.castSucc - c i.succ) d →
      ∀ j, d (c j) = (Pi.single i.castSucc 1 - Pi.single i.succ 1 : Fin (n + 1) → ℤ) j) :
    ∃ (Q : Pinning k (C ⊗[k] S) (X × Y))
      (Ψ : H ⧸ fixedIdeal (innerAction P.torus) m →ₐc[k] C ⊗[k] S) (f : V →+ X × Y),
      IsProduct PC PS Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _) ∧
      IsIsogeny Q (leviPinning hH P hm) Ψ f ∧
      (∀ i : Fin n, f (β' ⟨i, by omega⟩) = (e i.castSucc - e i.succ, 0)) ∧
      (∀ i : Fin n, f (β' ⟨n + 1 + i, by omega⟩) = (0, c i.castSucc - c i.succ)) ∧
      ∀ p, f (pairWeight β' p) = (e p.1, -c p.2) := by
  obtain ⟨x, hx, hxβ, hxr, hxc⟩ := hβ.exists_coordinates hH had
  let p := blockEquiv n
  have hp (i : Fin (n + 1)) : ⟨n + 1 + i, by omega⟩ = p (1, i) :=
    Fin.ext (show n + 1 + (i : ℕ) = i + (n + 1) * 1 by omega)
  let g : (Fin (2 * n + 1 + 1) → ℤ) →ₗ[ℤ] X × Y :=
    (Fintype.linearCombination ℤ e ∘ₗ LinearMap.funLeft ℤ ℤ fun i => p (0, i)).prod
      (Fintype.linearCombination ℤ c ∘ₗ LinearMap.funLeft ℤ ℤ fun i => p (1, i))
  have hg (y) : g y = (∑ j, y (p (0, j)) • e j, ∑ j, y (p (1, j)) • c j) := by
    simp [g, Fintype.linearCombination_apply, LinearMap.funLeft_apply]
  have hg₀ (i) : g (Pi.single (p (0, i)) 1) = (e i, 0) := by simp [hg, Pi.single_apply]
  have hg₁ (i) : g (Pi.single (p (1, i)) 1) = (0, c i) := by simp [hg, Pi.single_apply]
  let f := (g ∘ₗ x).toAddMonoidHom
  have hf {i a b} (ha : i.castSucc = p a) (hb : i.succ = p b) :
      f (β' i) = g (Pi.single (p a) 1) - g (Pi.single (p b) 1) := by
    rw [← ha, ← hb, ← map_sub]
    exact congrArg g (hxβ i)
  have hβ₀ (i : Fin n) : f (β' ⟨i, by omega⟩) = (e i.castSucc - e i.succ, 0) := by
    rw [hf (a := (0, i.castSucc)) (b := (0, i.succ)) rfl rfl, hg₀, hg₀, Prod.mk_sub_mk, sub_zero]
  have hβ₁ (i : Fin n) : f (β' ⟨n + 1 + i, by omega⟩) = (0, c i.castSucc - c i.succ) := by
    rw [hf (i := ⟨n + 1 + i, by omega⟩) (a := (1, i.castSucc)) (b := (1, i.succ))
      (hp i.castSucc) (hp i.succ), hg₁, hg₁, Prod.mk_sub_mk, sub_zero]
  have hd₀ (i : Fin n) (y) : (e.coord i.castSucc - e.coord i.succ) (g y).1 =
      y (p (0, i.castSucc)) - y (p (0, i.succ)) := by
    simp [hg, Finsupp.single_apply, mul_sub]
  have hd₁ {i : Fin n} {d} (hd : PS.IsCoroot (c i.castSucc - c i.succ) d) (y) : d (g y).2 =
      y (p (1, i.castSucc)) - y (p (1, i.succ)) := by
    simp [hg, hc' i d hd, mul_sub, Pi.single_apply]
  obtain ⟨ω, hω⟩ := exists_basis_isCoroot hS hsc hc.injective hc.range_eq
  have hfi : Function.Injective f := (injective_iff_map_eq_zero f).2 fun y hy => by
    have hy' : g (x y) = 0 := hy
    have h₀ (j) : x y (p (0, j)) = 0 := by
      have := (hg (x y)).symm.trans hy'
      exact Fintype.linearIndependent_iff.1 e.linearIndependent _ (congrArg Prod.fst this) j
    have h₁ (j) : x y (p (1, j)) = x y (p (1, 0)) := by
      induction j using Fin.induction with
      | zero => rfl
      | succ i ih =>
        have := hd₁ (hω i) (x y)
        rw [hy', Prod.snd_zero, map_zero] at this
        rw [← ih]
        exact (sub_eq_zero.1 this.symm).symm
    have h := (hxr _).1 ⟨y, rfl⟩
    rw [← Equiv.sum_comp p, Fintype.sum_prod_type, Fin.sum_univ_two] at h
    simp only [h₀, h₁, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_zero] at h
    refine hx ((funext fun i => ?_).trans (map_zero x).symm)
    obtain ⟨⟨a, j⟩, rfl⟩ := p.surjective i
    fin_cases a
    · exact h₀ j
    · exact (h₁ j).trans (h.resolve_left (by omega))
  have hfin : Finite ((X × Y) ⧸ f.range) := (finite_quotient_range_iff hfi).2 (by
    obtain ⟨b, -⟩ := hβ.exists_basis hH had
    rw [finrank_prod, hc.finrank_eq hS hsc, finrank_eq_card_basis b, finrank_eq_card_basis e]
    simp
    omega)
  have : Algebra.Smooth k H := hH.1
  have hM := isReductive_levi hH P.toBorelTorus m
  have hs : (leviPinning hH P hm).simpleRoots = {α ∈ P.simpleRoots | m α = 0} :=
    simpleRoots_leviBorelTorus hH _ hm
  have hroot {i : Fin (2 * n + 1)} (hi : (i : ℕ) ≠ n) : β' i ∈ (leviPinning hH P hm).simpleRoots :=
    hs ▸ ⟨hβ.range_eq ▸ ⟨i, rfl⟩, (hmβ i).2 hi⟩
  have hdiff : (leviPinning hH P hm).simpleRoots \ Set.range (fun i : Fin n => β' ⟨i, by omega⟩) =
      Set.range fun i : Fin n => β' ⟨n + 1 + i, by omega⟩ := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro α ⟨hα, hα'⟩
      rw [hs, ← hβ.range_eq] at hα
      obtain ⟨⟨i, rfl⟩, hi⟩ := hα
      obtain ⟨j, rfl | rfl⟩ := exists_index ((hmβ i).1 hi)
      · exact (hα' ⟨j, rfl⟩).elim
      · exact ⟨j, rfl⟩
    · rintro _ ⟨i, rfl⟩
      refine ⟨hroot (show n + 1 + (i : ℕ) ≠ n by omega), ?_⟩
      rintro ⟨j, hj⟩
      have := Fin.mk.inj (hβ.injective hj)
      omega
  have hcoroot {i : Fin (2 * n + 1)} (hi : (i : ℕ) ≠ n) {d' : V →+ ℤ}
      (h : ∀ d, P.IsCoroot (β' i) d → ∀ y, d' y = d y) :
      (leviPinning hH P hm).IsCoroot (β' i) d' := by
    obtain ⟨d, hd⟩ := exists_isCoroot hH (α := β' i)
      (P.positiveRoots_subset (P.simpleRoots_subset (hβ.range_eq ▸ ⟨i, rfl⟩)))
    rw [AddMonoidHom.ext (h d hd)]
    exact isCoroot_leviPinning hH hm ((hmβ i).2 hi) hd
  obtain ⟨Q, Ψ, hQ, hΨ⟩ := exists_isIsogeny_product hM hC hS (leviPinning hH P hm) PC PS hfi hfin
    (S := Set.range fun i : Fin n => β' ⟨i, by omega⟩)
    (by
      rintro _ ⟨i, rfl⟩
      exact hroot i.2.ne)
    (by
      rw [← he.range_eq, ← Set.range_comp]
      exact congrArg Set.range (funext fun i => (congrArg Prod.fst (hβ₀ i)).symm))
    (by
      rw [← hc.range_eq, hdiff, ← Set.range_comp]
      exact congrArg Set.range (funext fun i => (congrArg Prod.snd (hβ₁ i)).symm))
    (by
      rintro _ ⟨i, rfl⟩
      rw [hβ₀])
    (by
      rw [hdiff]
      rintro _ ⟨i, rfl⟩
      rw [hβ₁])
    (by
      rintro _ ⟨i, rfl⟩
      refine ⟨_, by rw [hβ₀]; exact he' i, hcoroot i.2.ne fun d hd y => ?_⟩
      exact (hd₀ i (x y)).trans (hxc _ _ hd y).symm)
    (by
      rw [hdiff]
      rintro _ ⟨i, rfl⟩
      refine ⟨_, by rw [hβ₁]; exact hω i, hcoroot (show n + 1 + (i : ℕ) ≠ n by omega)
        fun d hd y => ?_⟩
      refine (hd₁ (hω i) (x y)).trans ?_
      rw [hxc _ _ hd y, ← hp, ← hp]
      rfl)
  refine ⟨Q, Ψ, f, hQ, hΨ, hβ₀, hβ₁, fun a => ?_⟩
  rw [map_pairWeight (e := fun i => g (Pi.single i 1)) fun i =>
    (congrArg g (hxβ i)).trans (map_sub g _ _), hp]
  exact (congrArg (· - g _) (hg₀ a.1)).trans (by rw [hg₁]; simp)

end MainEquivalence

end
