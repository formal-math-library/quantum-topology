/-
A good filtration that is stable under a Borel subgroup.
-/
import Canon.Lemmas.MainEquivalence.Irregular.CoefficientOrder
import Canon.Lemmas.MainEquivalence.Irregular.TranslationModule

/-!
# Filtrations that are stable under a Borel subgroup

A finitely generated module over the functions on a group and the operators on a base, on which the
Lie algebra acts along the right translations of functions, has a good filtration that is stable
under the torus and the raising operators.

## Main result

* `HopfAlgebra.TriangularFrame.IsTranslationModule.exists_stable_filtration`
-/

open TensorProduct RootPairing

universe u

/-- An operator that acts by derivations of the coefficients and respects the generators of a module
respects the filtration by the order. -/
theorem DifferentialFrame.apply_mem_spanFiltration {k A R D M : Type*} [Field k] [CommRing A]
    [Algebra k A] [CommRing R] [Algebra k R] [Ring D] [Algebra k D] {n : ℕ}
    {Φ : DifferentialFrame R D n} {hΦ : ∀ a, Φ.coeff (algebraMap k R a) = algebraMap k D a}
    [AddCommGroup M] [Module k M] [Module (A ⊗[k] D) M] [IsScalarTower k (A ⊗[k] D) M]
    {s : Set M} (hs : Submodule.span (A ⊗[k] D) s = ⊤) {t : M →ₗ[k] M} {f : A →ₗ[k] A}
    (ht : ∀ (a : A) (d : D) m, t ((a ⊗ₜ[k] d) • m) = (f a ⊗ₜ[k] d) • m + (a ⊗ₜ[k] d) • t m)
    (hts : ∀ g ∈ s, ∃ c : k, ∃ g' ∈ s, t g = c • g') {j : ℕ} {m : M}
    (hm : m ∈ ((Φ.withCoefficients hΦ A).spanFiltration s hs).level j) :
    t m ∈ ((Φ.withCoefficients hΦ A).spanFiltration s hs).level j := by
  have ht' (x : A ⊗[k] D) (m : M) : t (x • m) = f.rTensor D x • m + x • t m := by
    induction x with
    | zero => simp
    | add x y hx hy =>
      simp only [add_smul, map_add, hx, hy]
      abel
    | tmul a d => exact ht a d m
  induction hm using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨Q, hQ, g, hg, rfl⟩ := hx
    obtain ⟨c, g', hg', h⟩ := hts g hg
    rw [ht', h, ← algebraMap_smul (A ⊗[k] D) c g', smul_smul, ← Algebra.commutes,
      ← Algebra.smul_def]
    refine add_mem (AddSubgroup.subset_closure ⟨_, rTensor_mem_orderLT f hQ, g, hg, rfl⟩)
      (AddSubgroup.subset_closure ⟨_, ?_, g', hg', rfl⟩)
    have h1 := rTensor_mem_orderLT (c • LinearMap.id) hQ
    rwa [LinearMap.rTensor_smul, LinearMap.rTensor_id] at h1
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | neg x _ hx =>
    rw [map_neg]
    exact neg_mem hx

/-- Words in the raising operators map weight vectors to weight vectors. -/
theorem RootPairing.Base.WeightRep.exists_prod_map_e_mem {k ι X Y V : Type*} [Field k]
    [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base} [AddCommGroup V]
    [Module k V] (ρ : WeightRep k b V) (w : List b.support) {μ : X} {v : V} (hv : v ∈ ρ.wt μ) :
    ∃ ν, (w.map ρ.e).prod v ∈ ρ.wt ν := by
  induction w with
  | nil => exact ⟨μ, hv⟩
  | cons i w ih =>
    obtain ⟨ν, hν⟩ := ih
    exact ⟨_, ρ.e_mem i ν _ hν⟩

namespace HopfAlgebra.TriangularFrame.IsTranslationModule

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X ι Y : Type*} [AddCommGroup X] [Module.Free ℤ X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {b : P.Base} {F : TriangularFrame φ b}
  {R D M : Type*} [CommRing R] [Algebra k R] [Ring D] [Algebra k D] {n : ℕ}
  (Φ : DifferentialFrame R D n) (hΦ : ∀ a, Φ.coeff (algebraMap k R a) = algebraMap k D a)
  [AddCommGroup M] [Module k M] [Module (H ⊗[k] D) M] [IsScalarTower k (H ⊗[k] D) M]
  {ρ : Base.WeightRep k b M} (h : F.IsTranslationModule D ρ)

include h

/-- The torus acts on a module of translations by derivations. -/
theorem torus_smul {l : X →+ k} {t : M →ₗ[k] M} (ht : ∀ μ, ∀ x ∈ ρ.wt μ, t x = l μ • x) (a : H)
    (d : D) (m : M) : t ((a ⊗ₜ[k] d) • m) =
      (PointDerivation.leftInvariant (torusLie φ l) a ⊗ₜ[k] d) • m + (a ⊗ₜ[k] d) • t m := by
  have ha : a ∈ ⨆ χ, F.functionRep.wt χ := F.functionRep.iSup_wt ▸ Submodule.mem_top
  have hm : m ∈ ⨆ ψ, ρ.wt ψ := ρ.iSup_wt ▸ Submodule.mem_top
  induction ha using Submodule.iSup_induction' with
  | mem χ a ha =>
    induction hm using Submodule.iSup_induction' with
    | mem ψ m hm =>
      rw [ht _ _ (h.smul_mem d ha hm), ht _ _ hm, mem_functionWeight.1 ha l, map_add, add_smul,
        ← smul_tmul', smul_assoc, ← algebraMap_smul (H ⊗[k] D) (l ψ) m, smul_smul,
        ← Algebra.commutes, ← Algebra.smul_def, smul_assoc]
    | zero => simp only [smul_zero, map_zero, add_zero]
    | add m m' _ _ hm hm' => simp only [smul_add, map_add, hm, hm', add_add_add_comm]
  | zero => simp only [zero_tmul, zero_smul, map_zero, add_zero]
  | add a a' _ _ ha ha' =>
    simp only [add_tmul, add_smul, map_add, ha, ha', add_add_add_comm]

/-- **A good filtration that is stable under the Borel subgroup.** -/
theorem exists_stable_filtration [Module.Finite (H ⊗[k] D) M] :
    ∃ G : (Φ.withCoefficients hΦ H).Filtration M, G.IsGood ∧
      (∀ i j, ∀ m ∈ G.level j, ρ.e i m ∈ G.level j) ∧
      ∀ (l : X →+ k) (t : M →ₗ[k] M), (∀ μ, ∀ x ∈ ρ.wt μ, t x = l μ • x) →
        ∀ j, ∀ m ∈ G.level j, t m ∈ G.level j := by
  classical
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset M, (T : Set M) ⊆ ⋃ μ, (ρ.wt μ : Set M) ∧
      Submodule.span (H ⊗[k] D) (T : Set M) = ⊤ := by
    have h1 : Submodule.span (H ⊗[k] D) (⋃ μ, (ρ.wt μ : Set M)) = ⊤ := by
      refine eq_top_iff.2 fun m _ => ?_
      have h2 : ⨆ μ, ρ.wt μ ≤
          (Submodule.span (H ⊗[k] D) (⋃ μ, (ρ.wt μ : Set M))).restrictScalars k :=
        iSup_le fun μ x hx => Submodule.subset_span (Set.mem_iUnion.2 ⟨μ, hx⟩)
      exact h2 (ρ.iSup_wt ▸ Submodule.mem_top)
    obtain ⟨T, hT, hT'⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1
      (h1 ▸ Module.Finite.fg_top)
    exact ⟨T, hT, hT' ▸ h1⟩
  choose N hN using h.nilpotent
  let S : Set M := Set.image2 (fun (w : List b.support) m => (w.map ρ.e).prod m)
    {w | w.length ≤ T.sup N} T
  have hS : S.Finite := (List.finite_length_le _ _).image2 _ T.finite_toSet
  have hspan : Submodule.span (H ⊗[k] D) (hS.toFinset : Set M) = ⊤ := by
    rw [hS.coe_toFinset, eq_top_iff, ← hT']
    exact Submodule.span_mono fun m hm => ⟨[], Nat.zero_le _, m, hm, rfl⟩
  refine ⟨_, DifferentialFrame.spanFiltration_isGood hS.toFinset hspan, fun i j m hm => ?_,
    fun l t ht j m hm => ?_⟩
  · refine DifferentialFrame.apply_mem_spanFiltration hspan (h.e_smul i) (fun g hg => ?_) hm
    rw [hS.coe_toFinset] at hg ⊢
    obtain ⟨w, hw, x, hx, rfl⟩ := hg
    by_cases hwN : w.length < T.sup N
    · exact ⟨1, _, ⟨i :: w, hwN, x, hx, rfl⟩, (one_smul _ _).symm⟩
    · refine ⟨0, _, ⟨w, hw, x, hx, rfl⟩, ?_⟩
      rw [zero_smul]
      exact hN x (i :: w) ((Finset.le_sup (f := N) hx).trans (by rw [List.length_cons]; omega))
  · refine DifferentialFrame.apply_mem_spanFiltration hspan (f := (PointDerivation.leftInvariant
      (torusLie φ l)).toLinearMap) (h.torus_smul ht) (fun g hg => ?_) hm
    rw [hS.coe_toFinset] at hg ⊢
    obtain ⟨w, hw, x, hx, rfl⟩ := hg
    obtain ⟨μ, hμ⟩ := Set.mem_iUnion.1 (hT hx)
    obtain ⟨ν, hν⟩ := ρ.exists_prod_map_e_mem w hμ
    exact ⟨l ν, _, ⟨w, hw, x, hx, rfl⟩, ht ν _ hν⟩

end HopfAlgebra.TriangularFrame.IsTranslationModule
