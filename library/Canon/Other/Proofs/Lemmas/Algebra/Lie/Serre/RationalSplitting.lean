import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.InvariantForm
import Canon.Other.Proofs.Lemmas.Algebra.Lie.SerreBaseChange
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Serre's Lie algebra of finite type over a `ℚ`-algebra

Serre's Lie algebra over a `ℚ`-algebra `k` is spanned by the image of the one over `ℚ`. So it is
spanned by the `h i` and by eigenvectors of the `ad (h i)` one of whose eigenvalues is a unit, and
its adjoint representation has a linear left inverse, given by the Casimir element of the Killing
form. In particular `g → U(g)` splits linearly.

## Main statements

* `Canon.SerreAlgebra.mem_span_genH_sup`, `Canon.SerreAlgebra.mem_span_genH_of_lie_eq_zero`
* `Canon.SerreAlgebra.exists_ι_retraction`
-/

noncomputable section

namespace Canon.SerreAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

/-- A vector with eigenvalues `a` in the sum of such vectors and of the span of simultaneous
eigenvectors, each having some eigenvalue whose difference with that of `a` is a unit, lies among
the former. -/
theorem mem_of_mem_sup_span_eigen {k M ι : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    (T : ι → Module.End k M) (a : ι → k) (V : Submodule k M) (hV : ∀ v ∈ V, ∀ l, T l v = a l • v)
    {S : Set M}
    (hS : ∀ s ∈ S, ∃ c : ι → k, (∀ l, T l s = c l • s) ∧ ∃ i, IsUnit (a i - c i))
    {w : M} (hw : ∀ l, T l w = a l • w) (h : w ∈ V ⊔ Submodule.span k S) : w ∈ V := by
  classical
  obtain ⟨v, hv, u, hu, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨F, hF, hu⟩ := Submodule.mem_span_finite_of_mem_span hu
  suffices H : (F : Set M) ⊆ S → ∀ u ∈ Submodule.span k (F : Set M),
      (∀ l, T l u = a l • u) → u ∈ V from
    add_mem hv (H hF u hu fun l ↦ by
      simpa [map_add, hV v hv l, smul_add] using hw l)
  clear hu hw h hv hF
  induction F using Finset.induction with
  | empty => intro _ u hu _; simp_all
  | insert s F hs ih =>
    intro hF u hu hw
    rw [Finset.coe_insert] at hu hF
    obtain ⟨r, u', hu', rfl⟩ := Submodule.mem_span_insert.1 hu
    obtain ⟨c, hc, i, hi⟩ := hS s (hF (Set.mem_insert _ _))
    obtain ⟨δ, hδ⟩ := hi
    have hFS : (F : Set M) ⊆ S := (Set.subset_insert _ _).trans hF
    have hstable : T i u' ∈ Submodule.span k (F : Set M) := by
      clear hu hw
      induction hu' using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c, hc, -⟩ := hS x (hFS hx)
        rw [hc i]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul t x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    have key : (δ : k) • (r • s + u') = T i u' - c i • u' := by
      have e := hw i
      rw [map_add, map_smul, hc i] at e
      rw [hδ, sub_smul, ← e, smul_add, smul_comm r (c i)]
      abel
    refine ih hFS _ ?_ hw
    rw [← Submodule.smul_mem_iff_of_isUnit _ δ.isUnit, key]
    exact sub_mem hstable (Submodule.smul_mem _ _ hu')

variable {I : Type*} [DecidableEq I] {D : CartanDatum I} {k : Type v} [CommRing k] [Algebra ℚ k]

variable (D k) in
/-- The eigenvectors of the `ad (h i)` one of whose eigenvalues is a unit. -/
def unitWeightVectors : Set (D.lieAlgebra k) :=
  {x | ∃ c : I → k, (∀ l, ⁅genH k (Matrix.of D.a) l, x⁆ = c l • x) ∧ ∃ i, IsUnit (c i)}

/-- Serre's algebra is spanned by the `h i` and the eigenvectors with a unit eigenvalue. -/
theorem mem_span_genH_sup (hD : D.IsFiniteType) (x : D.lieAlgebra k) :
    x ∈ Submodule.span k (Set.range (genH k (Matrix.of D.a))) ⊔
      Submodule.span k (unitWeightVectors D k) := by
  obtain ⟨j, hadd, hsmul, hlie, hspan, hgen⟩ :=
    SerreBaseChange.exists_baseChange (Matrix.of D.a) ℚ k
  have hH : ∀ i, j (genH ℚ (Matrix.of D.a) i) = genH k (Matrix.of D.a) i := fun i ↦ hgen (.H i)
  have hx : x ∈ Submodule.span k (Set.range j) := hspan ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨y, rfl⟩ := hy
    have hy : y ∈ ⨆ γ, piece D ℚ γ := (iSup_piece (D := D) (k := ℚ)).symm ▸ Submodule.mem_top
    have hj0 : j 0 = 0 := by simpa using hsmul 0 0
    induction hy using Submodule.iSup_induction' with
    | mem γ y hy =>
      by_cases hγ : γ = 0
      · subst hγ
        refine Submodule.mem_sup_left ?_
        have hy' := piece_zero_le hy
        clear hy
        induction hy' using Submodule.span_induction with
        | mem _ h => obtain ⟨i, rfl⟩ := h; exact Submodule.subset_span ⟨i, (hH i).symm⟩
        | zero => rw [hj0]; exact zero_mem _
        | add a b _ _ ha hb => rw [hadd]; exact add_mem ha hb
        | smul r a _ ha => rw [hsmul]; exact Submodule.smul_mem _ _ ha
      · obtain ⟨i, hi⟩ : ∃ i, D.rootLattice.coroot i γ ≠ 0 := by
          by_contra hc
          exact hγ (eq_of_coroot_eq hD fun i ↦ by simpa using not_not.1 fun h ↦ hc ⟨i, h⟩)
        refine Submodule.mem_sup_right (Submodule.subset_span
          ⟨fun l ↦ (D.rootLattice.coroot l γ : k), fun l ↦ ?_, i, ?_⟩)
        · rw [← hH, ← hlie, lie_genH_of_mem hy l, ← Int.cast_smul_eq_zsmul ℚ, hsmul, map_intCast]
        · dsimp only
          rw [← map_intCast (algebraMap ℚ k)]
          exact (IsUnit.mk0 _ (Int.cast_ne_zero.2 hi)).map _
    | zero => rw [hj0]; exact zero_mem _
    | add a b _ _ ha hb => rw [hadd]; exact add_mem ha hb
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha => exact Submodule.smul_mem _ _ ha

/-- The centraliser of the `h i` is their span. -/
theorem mem_span_genH_of_lie_eq_zero (hD : D.IsFiniteType) {x : D.lieAlgebra k}
    (h : ∀ i, ⁅genH k (Matrix.of D.a) i, x⁆ = 0) :
    x ∈ Submodule.span k (Set.range (genH k (Matrix.of D.a))) := by
  refine mem_of_mem_sup_span_eigen
    (fun l ↦ LieAlgebra.ad k (D.lieAlgebra k) (genH k (Matrix.of D.a) l)) 0 _ (fun v hv l ↦ ?_)
    (fun s hs ↦ ?_) (fun l ↦ by simpa using h l) (mem_span_genH_sup hD x)
  · induction hv using Submodule.span_induction with
    | mem _ hv =>
      obtain ⟨i, rfl⟩ := hv
      simpa using (isSerreFamily_gen (k := k) (A := Matrix.of D.a)).lie_H_H l i
    | zero => simp
    | add a b _ _ ha hb => simp_all
    | smul r a _ ha => simp_all
  · obtain ⟨c, hc, i, hi⟩ := hs
    exact ⟨c, hc, i, by simpa using hi.neg⟩

/-- The adjoint representation has a linear left inverse. -/
theorem exists_ad_leftInverse (hD : D.IsFiniteType) :
    ∃ κ : Module.End k (D.lieAlgebra k) →ₗ[k] D.lieAlgebra k,
      ∀ x, κ (LieAlgebra.ad k (D.lieAlgebra k) x) = x := by
  classical
  have := finiteDimensional (k := ℚ) hD
  have := isKilling (k := ℚ) hD
  have hK : (killingForm ℚ (D.lieAlgebra ℚ)).Nondegenerate :=
    LieAlgebra.IsKilling.killingForm_nondegenerate ℚ _
  let b := Module.finBasis ℚ (D.lieAlgebra ℚ)
  let c := (killingForm ℚ (D.lieAlgebra ℚ)).dualBasis hK b
  have hQ : ∀ x : D.lieAlgebra ℚ, ∑ l, ⁅b l, ⁅c l, x⁆⁆ = x := fun x ↦ by
    refine sub_eq_zero.1 (hK.1 _ fun y ↦ ?_)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, map_sum, LinearMap.sum_apply,
      LieModule.traceForm_comm ℚ (D.lieAlgebra ℚ) (D.lieAlgebra ℚ) x y,
      LieModule.traceForm_apply_apply, LinearMap.trace_eq_matrix_trace ℚ c, Matrix.trace]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.BilinForm.dualBasis_repr_apply,
      LieModule.traceForm_apply_lie_apply, LieModule.traceForm_comm]
    simp only [LinearMap.comp_apply, LieModule.toEnd_apply_apply]
    rw [← lie_skew ⁅c l, x⁆ y, ← lie_skew (c l) x, lie_neg, neg_neg]
  obtain ⟨j, hadd, hsmul, hlie, hspan, -⟩ :=
    SerreBaseChange.exists_baseChange (Matrix.of D.a) ℚ k
  refine ⟨-∑ l, LieAlgebra.ad k (D.lieAlgebra k) (j (b l)) ∘ₗ LinearMap.applyₗ (j (c l)),
    fun x ↦ ?_⟩
  have hj : ∀ x : D.lieAlgebra k, ∑ l, ⁅j (b l), ⁅j (c l), x⁆⁆ = x := fun x ↦ by
    have hx : x ∈ Submodule.span k (Set.range j) := hspan ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨y, rfl⟩ := hy
      let j' : D.lieAlgebra ℚ →+ D.lieAlgebra k := AddMonoidHom.mk' j hadd
      calc ∑ l, ⁅j (b l), ⁅j (c l), j y⁆⁆ = j' (∑ l, ⁅b l, ⁅c l, y⁆⁆) := by
            rw [map_sum]; simp only [j', AddMonoidHom.mk'_apply, hlie]
        _ = j y := by rw [hQ]; rfl
    | zero => simp
    | add a b _ _ ha hb => simp only [lie_add, Finset.sum_add_distrib, ha, hb]
    | smul r a _ ha => simp only [lie_smul, ← Finset.smul_sum, ha]
  simp only [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.applyₗ_apply_apply, LieAlgebra.ad_apply]
  conv_rhs => rw [← hj x]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [← lie_neg, lie_skew]

/-- The inclusion of Serre's algebra into its enveloping algebra splits linearly. -/
theorem exists_ι_retraction (hD : D.IsFiniteType) :
    ∃ r : UniversalEnvelopingAlgebra k (D.lieAlgebra k) →ₗ[k] D.lieAlgebra k,
      ∀ x, r (UniversalEnvelopingAlgebra.ι k x) = x := by
  obtain ⟨κ, hκ⟩ := exists_ad_leftInverse (k := k) hD
  exact ⟨κ ∘ₗ (UniversalEnvelopingAlgebra.lift k (LieAlgebra.ad k (D.lieAlgebra k))).toLinearMap,
    fun x ↦ by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, UniversalEnvelopingAlgebra.lift_ι_apply,
        hκ]⟩

end Canon.SerreAlgebra

end
