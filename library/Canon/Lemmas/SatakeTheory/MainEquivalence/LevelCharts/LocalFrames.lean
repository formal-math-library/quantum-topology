import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Point
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.UnitFrame
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.Basic
import Mathlib.LinearAlgebra.FreeModule.Norm

/-!
# Level frames exist locally

Near every prime of the parameters, a family of torsors has a level frame.  Its length is the rank
of the bundle times the number of zeros of the coordinate.

## Main results

* `SatakeTheory.MainEquivalence.isLevelFrame_of_forall_exists`: sections that span on the zeros of the
  coordinate are a level frame, if there are as many as the rank.
* `SatakeTheory.MainEquivalence.exists_isLevelFrame`: local level frames.
-/

universe u

open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve finite_quotient_span_of_finite_aeval)
open Polynomial
open SatakeTheory.CoarseFunctor
open scoped TensorProduct

namespace Module

/-- Near every prime, a projective module is spanned by as many elements as its rank there. -/
theorem exists_forall_smul_mem_span {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Projective R M] (q : PrimeSpectrum R) :
    ∃ g ∉ q.asIdeal, ∃ v : Fin (rankAtStalk M q) → M,
      ∀ x, g • x ∈ Submodule.span R (Set.range v) := by
  let κ := q.asIdeal.ResidueField
  let w : M → κ ⊗[R] M := fun x ↦ (1 : κ) ⊗ₜ[R] x
  have hw : Submodule.span κ (Set.range w) = ⊤ := by
    have h := Submodule.baseChange_span (R := R) κ (Set.univ : Set M)
    rw [Submodule.span_univ, Submodule.baseChange_top, Set.image_univ] at h
    exact h.symm
  obtain ⟨ι, a, -, hsp, hli⟩ := exists_linearIndependent' κ w
  rw [hw] at hsp
  let b : Basis ι κ (κ ⊗[R] M) := .mk hli hsp.ge
  have : Finite ι := Module.Finite.finite_basis b
  have := Fintype.ofFinite ι
  have hcard : Nat.card ι = rankAtStalk M q := by
    rw [← finrank_eq_nat_card_basis b, rankAtStalk_eq]
  let e : Fin (rankAtStalk M q) ≃ ι := (Finite.equivFinOfCardEq hcard).symm
  let W := Submodule.span R (Set.range (a ∘ e))
  have hW : q ∉ Module.support R (M ⧸ W) := by
    rw [mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨y, rfl⟩ := (LinearMap.baseChange_surjective κ W.mkQ_surjective :
      Function.Surjective (W.mkQ.baseChange κ)) x
    rw [← b.sum_repr y, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 : W.mkQ (a i) = 0 :=
      (Submodule.Quotient.mk_eq_zero W).2 (Submodule.subset_span ⟨e.symm i, by simp⟩)
    rw [map_smul, Basis.mk_apply, Function.comp_apply, LinearMap.baseChange_tmul, h0,
      TensorProduct.tmul_zero, smul_zero]
  rw [mem_support_iff_of_finite] at hW
  obtain ⟨g, hg, hgq⟩ := SetLike.not_le_iff_exists.1 hW
  refine ⟨g, hgq, a ∘ e, fun x ↦ ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
  exact mem_annihilator.1 hg _

end Module

namespace SatakeTheory.MainEquivalence

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {n N : ℕ} {c : Fin n → Fin n → H}

private theorem t_ne_zero (C : TwoChartCurve k) : C.t ≠ 0 := fun h ↦
  C.transcendental₀ (h ▸ isAlgebraic_zero)

/-- The number of zeros of a power of the coordinate. -/
theorem finrank_quotient_span_t_pow (C : TwoChartCurve k) (N : ℕ) :
    Module.finrank k (C.A₀ ⧸ Ideal.span {C.t ^ N}) =
      N * Module.finrank k (C.A₀ ⧸ Ideal.span {C.t}) := by
  let := (aeval C.t : k[X] →ₐ[k] C.A₀).toRingHom.toAlgebra
  have : IsScalarTower k k[X] C.A₀ := IsScalarTower.of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have : Module.Finite k[X] C.A₀ := C.finite₀
  have : Module.IsTorsionFree k[X] C.A₀ := Module.isTorsionFree_iff_algebraMap_injective.2
    (transcendental_iff_injective.1 C.transcendental₀)
  let b := Module.finBasis k[X] C.A₀
  rw [finrank_quotient_span_eq_natDegree_norm b (pow_ne_zero N (t_ne_zero C)),
    finrank_quotient_span_eq_natDegree_norm b (t_ne_zero C), map_pow, natDegree_pow]

/-- **Sections that span on the zeros of the coordinate are a level frame**, if there are as many as
the rank of the bundle there. -/
theorem isLevelFrame_of_forall_exists {T : TwoChartTorsor H C R}
    (hc : FDComod.IsComatrix (k := k) c)
    {φ : Fin (n * Module.finrank k (C.A₀ ⧸ Ideal.span {C.t})) →
      EvalModule T.P₀ c (Ideal.span {C.t ^ N})}
    (hφ : ∀ x, ∃ (a : Fin (n * Module.finrank k (C.A₀ ⧸ Ideal.span {C.t})) → R) (y : _),
      x = ∑ j, a j • φ j + ((1 : R) ⊗ₜ[k] C.t) • y) : IsLevelFrame T φ := by
  let b (i : Fin N × Fin (n * Module.finrank k (C.A₀ ⧸ Ideal.span {C.t}))) :
      EvalModule T.P₀ c (Ideal.span {C.t ^ N}) := ((1 : R) ⊗ₜ[k] C.t ^ (i.1 : ℕ)) • φ i.2
  have hb (m : ℕ) (x : EvalModule T.P₀ c (Ideal.span {C.t ^ N})) :
      ((1 : R) ⊗ₜ[k] C.t ^ (N - m)) • x ∈ Submodule.span R (Set.range b) := by
    induction m generalizing x with
    | zero =>
      obtain ⟨y, rfl⟩ := EvalModule.mk_surjective _ _ _ x
      rw [← map_smul, EvalModule.mk_span_singleton_eq_zero.2 ⟨y, by simp⟩]
      exact zero_mem _
    | succ m ih =>
      rcases le_or_gt N m with hm | hm
      · rw [show N - (m + 1) = N - m by lia]
        exact ih x
      obtain ⟨a, y, rfl⟩ := hφ x
      rw [smul_add, Finset.smul_sum]
      refine add_mem (sum_mem fun j _ ↦ ?_) ?_
      · rw [smul_comm]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨N - (m + 1), by lia⟩, j), rfl⟩)
      · rw [smul_smul, ← pow_succ, show N - (m + 1) + 1 = N - m by lia]
        exact ih y
  have hb' : Submodule.span R (Set.range b) = ⊤ := eq_top_iff.2 fun x _ ↦ by
    have := hb N x
    rwa [Nat.sub_self, pow_zero, one_smul] at this
  have := finite_quotient_span_of_finite_aeval C.finite₀ (pow_ne_zero N (t_ne_zero C))
  obtain ⟨_, _⟩ := EvalModule.finite_projective T.P₀ hc (Ideal.span {C.t ^ N})
  have hli : LinearIndependent R b := by
    refine linearIndependent_iff_injective_fintypeLinearCombination.2 <|
      Module.injective_of_surjective_of_rankAtStalk_eq (Fintype.linearCombination R b)
        (LinearMap.range_eq_top.1 <| by rw [Fintype.range_linearCombination, hb']) fun p ↦ ?_
    have := p.nontrivial
    rw [EvalModule.rankAtStalk_eq T.P₀ hc, finrank_quotient_span_t_pow]
    simp [mul_left_comm]
  exact ⟨.mk hli hb'.ge, fun i ↦ Module.Basis.mk_apply hli _ i⟩

/-- **Level frames exist locally**, and their length does not depend on the family. -/
theorem exists_isLevelFrame (T : TwoChartTorsor H C R) (hc : FDComod.IsComatrix (k := k) c) (N : ℕ)
    (q : PrimeSpectrum R) :
    ∃ g ∉ q.asIdeal, ∃ φ : Fin (n * Module.finrank k (C.A₀ ⧸ Ideal.span {C.t})) →
        EvalModule T.P₀ c (Ideal.span {C.t ^ N}),
      ∀ {S : Type u} [CommRing S] [Algebra k S] {f : R →ₐ[k] S} {T' : TwoChartTorsor H C S}
        (h : TwoChartTorsor.Hom f T T'), IsUnit (f g) →
          IsLevelFrame T' fun j ↦ EvalModule.map h.hom₀ (φ j) := by
  have := finite_quotient_span_of_finite_aeval C.finite₀ (t_ne_zero C)
  obtain ⟨_, _⟩ := EvalModule.finite_projective T.P₀ hc (Ideal.span {C.t})
  obtain ⟨g, hg, ψ, hψ⟩ :=
    Module.exists_forall_smul_mem_span (M := EvalModule T.P₀ c (Ideal.span {C.t})) q
  obtain ⟨v, hv⟩ : ∃ v : Fin (n * Module.finrank k (C.A₀ ⧸ Ideal.span {C.t})) → T.P₀.rows c,
      ∀ x, ∃ a : Fin (n * Module.finrank k (C.A₀ ⧸ Ideal.span {C.t})) → R, ∃ y,
        (g ⊗ₜ[k] (1 : C.A₀)) • x =
          ∑ j, (a j ⊗ₜ[k] (1 : C.A₀)) • v j + ((1 : R) ⊗ₜ[k] C.t) • y := by
    rw [← EvalModule.rankAtStalk_eq T.P₀ hc (Ideal.span {C.t}) q]
    choose v hv using fun j ↦ EvalModule.mk_surjective T.P₀ c (Ideal.span {C.t}) (ψ j)
    refine ⟨v, fun x ↦ ?_⟩
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hψ (EvalModule.mk _ _ _ x))
    obtain ⟨y, hy⟩ := EvalModule.mk_span_singleton_eq_zero.1 <|
      show EvalModule.mk T.P₀ c (Ideal.span {C.t})
          ((g ⊗ₜ[k] (1 : C.A₀)) • x - ∑ j, (a j ⊗ₜ[k] (1 : C.A₀)) • v j) = 0 by
        rw [map_sub, map_sum, sub_eq_zero]
        simp only [map_smul, hv]
        exact ha.symm
    exact ⟨a, y, by rw [hy, add_sub_cancel]⟩
  refine ⟨g, hg, fun j ↦ EvalModule.mk T.P₀ c _ (v j), fun {S _ _ f T'} h hfg ↦
    isLevelFrame_of_forall_exists hc fun x ↦ ?_⟩
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R S := .of_algebraMap_eq fun a ↦ (f.commutes a).symm
  obtain ⟨e, he⟩ := EvalModule.exists_baseChangeEquiv (R' := S) (P' := T'.P₀) h.hom₀ hc
    (Ideal.span {C.t ^ N})
  obtain ⟨u, hu⟩ := hfg.exists_left_inv
  obtain ⟨w, rfl⟩ := e.surjective x
  induction w with
  | zero => exact ⟨0, 0, by simp⟩
  | add w w' hw hw' =>
    obtain ⟨a, y, h⟩ := hw
    obtain ⟨a', y', h'⟩ := hw'
    refine ⟨a + a', y + y', ?_⟩
    rw [map_add, h, h', smul_add]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  | tmul s x =>
    obtain ⟨x, rfl⟩ := EvalModule.mk_surjective _ _ _ x
    obtain ⟨a, y, hxy⟩ := hv x
    refine ⟨fun j ↦ s * u * f (a j), (s * u) • EvalModule.mk T'.P₀ c _ (h.hom₀.mapRows y), ?_⟩
    have h1 := congrArg (fun z ↦ (s * u) • EvalModule.mk T'.P₀ c (Ideal.span {C.t ^ N})
      (h.hom₀.mapRows z)) hxy
    have hs (r r' : S) (z : EvalModule T'.P₀ c (Ideal.span {C.t ^ N})) :
        r • (r' ⊗ₜ[k] (1 : C.A₀)) • z = (r * r') • z := (mul_smul r r' z).symm
    simp only [map_add, map_sum, h.hom₀.mapRows_smul, map_smul, Algebra.TensorProduct.map_tmul,
      map_one, AlgHom.coe_id, id_eq, smul_add, Finset.smul_sum, hs, mul_assoc s, hu, mul_one] at h1
    rw [he, smul_comm ((1 : S) ⊗ₜ[k] C.t)]
    simp only [mul_assoc]
    exact h1

end SatakeTheory.MainEquivalence
