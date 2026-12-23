/-
Vertical derivations of torsors under a semisimple group are sums of locally nilpotent ones.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Generation
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.ExpTriple
import Canon.Lemmas.MainEquivalence.Chart.Grading
import Canon.Lemmas.MainEquivalence.Connected.AdjointKilling
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.Weights.RootSystem

/-!
# Nilpotent vertical derivations

A semisimple Lie algebra is spanned by elements that are nilpotent in every representation. So the
vertical derivations of a torsor under a semisimple group that comes from an algebraically closed
field, such as a trivial one, are sums of locally nilpotent ones.

## Main results

* `LieAlgebra.IsKilling.span_setOf_lie_eq_smul`
* `SatakeTheory.CoarseFunctor.verticalDerivations_le_span`
-/

noncomputable section

open HopfAlgebra Module

universe u

section Lie

open LieAlgebra LieAlgebra.IsKilling LieModule

/-- **A semisimple Lie algebra is spanned by eigenvectors** of adjoint endomorphisms for eigenvalues
other than zero. -/
theorem LieAlgebra.IsKilling.span_setOf_lie_eq_smul (K L : Type*) [Field K] [CharZero K]
    [IsAlgClosed K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L] :
    Submodule.span K {x : L | ∃ (y : L) (c : K), c ≠ 0 ∧ ⁅y, x⁆ = c • x} = ⊤ := by
  set S := Submodule.span K {x : L | ∃ (y : L) (c : K), c ≠ 0 ∧ ⁅y, x⁆ = c • x}
  have hS {x y : L} {c : K} (hc : c ≠ 0) (h : ⁅y, x⁆ = c • x) : x ∈ S :=
    Submodule.subset_span ⟨y, c, hc, h⟩
  obtain ⟨a, ha⟩ := LieAlgebra.exists_isCartanSubalgebra_engel K L
  let H := LieSubalgebra.engel K a
  have hα (α : Weight K H L) (h : α.IsNonZero) : (coroot α : L) ∈ S := by
    obtain ⟨h', e, f, ht, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero h
    rw [← ht.h_eq_coroot h he hf]
    have h1 : f + h' - e ∈ S := hS (y := h' - (2 : K) • e) (c := -2) (by simp) (by
      simp only [sub_lie, lie_sub, lie_add, smul_lie, lie_self, ht.lie_h_e_nsmul, ht.lie_h_f_nsmul,
        ht.lie_e_f, ← lie_skew e h']
      module)
    have h2 := add_mem (sub_mem h1 (hS (y := h') (c := -2) (by simp) (by
      rw [ht.lie_h_f_nsmul]; module))) (hS (x := e) (y := h') (c := 2) (by simp) (by
      rw [ht.lie_h_e_nsmul]; module))
    convert h2 using 1
    abel
  rw [eq_top_iff, ← LieSubmodule.top_toSubmodule (R := K) (L := H) (M := L),
    ← iSup_genWeightSpace_eq_top' K H L, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun α x hx ↦ ?_
  by_cases h : α.IsZero
  · replace hx : x ∈ H := by
      rw [← LieSubalgebra.mem_toLieSubmodule, ← rootSpace_zero_eq K L H]
      rwa [h] at hx
    have h1 : (⟨x, hx⟩ : H) ∈ Submodule.span K (Set.range (rootSystem H).coroot) := by
      rw [RootPairing.IsRootSystem.span_coroot_eq_top]
      trivial
    have h2 := Submodule.mem_map_of_mem (f := H.toSubmodule.subtype) h1
    rw [Submodule.map_span] at h2
    refine Submodule.span_le.2 ?_ h2
    rintro _ ⟨_, ⟨β, rfl⟩, rfl⟩
    exact hα β.1 (LieSubalgebra.isNonZero_coe_root β)
  · obtain ⟨y, hy⟩ : ∃ y, α y ≠ 0 := by
      by_contra! h'
      exact h (funext h')
    exact hS hy (lie_eq_smul_of_mem_rootSpace hx y)

end Lie

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CharZero k]

/-- An eigenvector of the commutator with a vertical derivation, for an eigenvalue other than zero,
is locally nilpotent on a torsor over a field. -/
theorem mem_nilpotentDerivations_of_commutator {F : Type u} [Field F] [Algebra k F]
    {Q : AffineTorsor k H F} {δ ε : Module.End k Q} (hδ : δ ∈ verticalDerivations Q)
    (hε : ε ∈ verticalDerivations Q) {c : F} (hc : c ≠ 0)
    (h : ∀ a, ε (δ a) - δ (ε a) = algebraMap F Q c * δ a) : δ ∈ nilpotentDerivations Q := by
  obtain ⟨n, e, he, htop⟩ := HopfAlgebra.exists_comatrix_adjoin_eq_top k H
  have : Module.Finite F (Q.rows e) := Q.isTorsor.finite_equivariantRows he
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have h₁ : IsTorsorDerivation (AffineTorsor.Hom.id Q) 0 δ := hδ
  have h₂ : IsTorsorDerivation (AffineTorsor.Hom.id Q) 0 ε := hε
  let f {δ : Module.End k Q} (h : IsTorsorDerivation (AffineTorsor.Hom.id Q) 0 δ) :
      Module.End F (Q.rows e) :=
    { h.mapRows with map_smul' := fun b v ↦ by simp [h.mapRows_smul] }
  obtain ⟨N, hN⟩ := isNilpotent_of_lie_eq_smul (H := f h₂) (E := f h₁) hc
    (LinearMap.ext fun v ↦ Subtype.ext (funext fun j ↦ (h _).trans (Algebra.smul_def _ _).symm))
  refine ⟨hδ, fun a ↦ ?_⟩
  have ha : a ∈ Algebra.adjoin F {a : Q | ∃ v ∈ Q.rows e, ∃ j, v j = a} :=
    Q.isTorsor.adjoin_entries_eq_top he htop ▸ trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨v, hv, j, rfl⟩ := ha
    have h (N : ℕ) : (δ ^ N) (v j) = (((f h₁ ^ N) ⟨v, hv⟩ : Q.rows e) : Fin n → Q) j := by
      induction N with
      | zero => rfl
      | succ N ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; rfl
    exact ⟨N, by rw [h, hN]; rfl⟩
  | algebraMap b => exact ⟨1, by rw [pow_one]; exact (h₁.apply_algebraMap b).trans (map_zero _)⟩
  | add a b _ _ ha hb =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hb
    exact ⟨max n m, by rw [map_add, Module.End.pow_map_zero_of_le (le_max_left _ _) hn,
      Module.End.pow_map_zero_of_le (le_max_right _ _) hm, add_zero]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hb
    exact ⟨_, pow_apply_mul_eq_zero h₁.leibniz hn hm (Nat.le_succ _)⟩

/-- **Vertical derivations are sums of locally nilpotent ones** on a torsor under a semisimple group
that comes from an algebraically closed field. -/
theorem verticalDerivations_le_span [LieAlgebra.IsKilling k (PointDerivation k H)]
    {F B : Type u} [Field F] [Algebra k F] [IsAlgClosed F] [CommRing B] [Algebra k B]
    {ψ : F →ₐ[k] B} {Q : AffineTorsor k H F} {P : AffineTorsor k H B} (f : AffineTorsor.Hom ψ Q P) :
    verticalDerivations P ≤ Submodule.span k (nilpotentDerivations P) := by
  have := Q.isKilling_vertical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let e := Module.finBasis k (adjointComodule k H)
  have hd := FDComod.coact_basis (adjointComodule k H) e
  have hc : FDComod.IsComatrix (k := k) (adjointCoeff e) :=
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  have : Module.Finite F (Q.rows (adjointCoeff e)) := Q.isTorsor.finite_equivariantRows hc
  let r := AffineTorsor.rowsEquivVertical e Q
  have : Module.Finite F Q.vertical := .equiv r
  obtain ⟨g, hg, hspan, -⟩ := Submodule.exists_fun_fin_finrank_span_eq F
    {x : Q.vertical | ∃ (y : Q.vertical) (c : F), c ≠ 0 ∧ ⁅y, x⁆ = c • x}
  replace hspan := congrArg (Submodule.map r.symm.toLinearMap)
    (hspan.trans (LieAlgebra.IsKilling.span_setOf_lie_eq_smul F Q.vertical))
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at hspan
  have hv (x : Q.vertical) : (x.1 : Q.A →ₗ[F] Q.A).restrictScalars k ∈ verticalDerivations Q :=
    ⟨x.1.leibniz, x.2, fun b ↦ (x.1.map_algebraMap b).trans (map_zero _).symm⟩
  have hn (i) : (adjointDerivation P hd (f.mapRows (r.symm (g i)))).1 ∈ nilpotentDerivations P := by
    obtain ⟨y, c, hc, h⟩ := hg i
    obtain ⟨η, hη⟩ := exists_nilpotentDerivation f ⟨_, mem_nilpotentDerivations_of_commutator
      (hv (g i)) (hv y) hc fun a ↦
        (DFunLike.congr_fun (congrArg Subtype.val h) a).trans (Algebra.smul_def _ _)⟩
    refine (IsTorsorDerivation.ext_of_apply f (Subtype.property _) η.2.1 fun a ↦ ?_) ▸ η.2
    exact ((f.rowsEquivVertical_mapRows e _ a).trans (congrArg
      (fun x : Q.vertical ↦ f.toAlgHom (x.1 a)) (r.apply_symm_apply (g i)))).trans (hη a).symm
  intro δ hδ
  obtain ⟨w, hw⟩ := (adjointDerivation P hd).surjective ⟨δ, hδ⟩
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).1
    (f.span_mapRows_eq_top hc hspan ▸ Submodule.mem_top : w ∈ Submodule.span B _)
  rw [← show (adjointDerivation P hd _).1 = δ from congrArg Subtype.val hw, map_sum,
    Submodule.coe_sum]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ?_
  have h : (scale (b i) ⟨_, hn i⟩).1 = (adjointDerivation P hd (b i • _)).1 :=
    (LinearMap.ext (AffineTorsor.rowDerivation_smul hd (b i) _)).symm
  exact h ▸ (scale (b i) ⟨_, hn i⟩).2

end SatakeTheory.CoarseFunctor
