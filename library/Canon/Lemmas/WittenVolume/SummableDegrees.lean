/-
Summability of the inverse powers of the degrees of the irreducible representations.
-/
import Canon.Lemmas.WittenVolume.Differential
import Canon.Lemmas.WittenVolume.IrreducibleSummable
import Canon.Lemmas.WittenVolume.IrrepFamily

/-!
# The degrees of the irreducible representations of a semisimple compact group

The differentials of pairwise inequivalent irreducible representations of a connected compact
group of matrices are pairwise inequivalent irreducible representations of its complexified Lie
algebra.  If this is semisimple, as it is for a simply connected group, the inverse squares of the
degrees are summable.

## Main results

* `WittenVolume.IsIrrepSystem.summable_inv_pow_degree_of_isKilling`: semisimple Lie algebra.
* `WittenVolume.IsIrrepSystem.summable_inv_pow_degree`: simply connected group.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace WittenVolume

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {n : Type*} [Fintype n] [DecidableEq n]
  {ι : G →* Matrix n n ℂ}

/-- **Summability.** In a complete system of irreducible representations of a connected compact
group of unitary matrices with semisimple complexified Lie algebra the inverse `s`-th powers of
the degrees are summable for `2 ≤ s`. -/
theorem IsIrrepSystem.summable_inv_pow_degree_of_isKilling [PreconnectedSpace G] (hι : Continuous ι)
    (hinj : Function.Injective ι) (hu : ∀ g, ι g ∈ unitaryGroup n ℂ)
    {L : LieSubalgebra ℂ (Matrix n n ℂ)}
    (hL : L.toSubmodule = Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ι)))
    (hK : LieAlgebra.IsKilling ℂ L)
    {J : Type*} {d : J → ℕ} {π : ∀ j, G →* Matrix (Fin (d j)) (Fin (d j)) ℂ}
    (h : IsIrrepSystem π) {s : ℕ} (hs : 2 ≤ s) : Summable fun j => ((d j : ℝ) ^ s)⁻¹ := by
  choose Φ hΦ hΦbr using fun j => exists_differential hι hinj hu (h.irrep j).continuous
  have hmem : ∀ x : L, (x : Matrix n n ℂ) ∈ Submodule.span ℂ
      (Gauge.lieAlgebra (MonoidHom.mrange ι)) := fun x => hL ▸ x.2
  have hgen : ∀ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι), ∃ x : L, (x : Matrix n n ℂ) = X :=
    fun X hX => ⟨⟨X, show X ∈ L.toSubmodule from hL ▸ Submodule.subset_span hX⟩, rfl⟩
  refine LieAlgebra.IsKilling.summable_inv_pow_dim d (fun j => (h.irrep j).pos)
    (fun j => (Φ j).comp L.subtype) (fun j x y => hΦbr j _ (hmem x) _ (hmem y))
    (fun j W hW => (h.irrep j).irreducible W fun g => ?_) (fun i j E hE => ?_) hs
  · refine forall_of_forall_exp hι (P := fun g => ∀ w ∈ W, π j g *ᵥ w ∈ W) (fun w hw => by simpa)
      (fun a b ha hb w hw => ?_) (fun a X hX ha w hw => ?_) g
    · rw [map_mul, ← mulVec_mulVec]
      exact ha _ (hb w hw)
    · obtain ⟨x, rfl⟩ := hgen X hX
      rw [hΦ j _ hX a ha]
      exact exp_mulVec_mem (fun v hv => hW x v hv) hw
  · refine h.eq_of_areEquivalent i j ⟨LinearMap.toMatrix' E.symm.toLinearMap, fun g => ?_, ?_⟩
    · have hx : ∀ x : L, Φ i (x : Matrix n n ℂ) * LinearMap.toMatrix' E.symm.toLinearMap =
          LinearMap.toMatrix' E.symm.toLinearMap * Φ j (x : Matrix n n ℂ) := fun x => by
        refine Matrix.toLin'.injective (LinearMap.ext fun w => E.injective ?_)
        simp only [toLin'_mul, toLin'_toMatrix', LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply, toLin'_apply]
        rw [show E (Φ i (x : Matrix n n ℂ) *ᵥ E.symm w) = Φ j (x : Matrix n n ℂ) *ᵥ E (E.symm w)
          from hE x _, LinearEquiv.apply_symm_apply]
      refine forall_of_forall_exp hι (P := fun g => π i g * LinearMap.toMatrix' E.symm.toLinearMap =
        LinearMap.toMatrix' E.symm.toLinearMap * π j g) (by simp)
        (fun a b ha hb => ?_) (fun a X hX ha => ?_) g
      · rw [map_mul, map_mul, Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
      · obtain ⟨x, rfl⟩ := hgen X hX
        rw [hΦ i _ hX a ha, hΦ j _ hX a ha]
        exact exp_mul_eq_mul_exp (hx x)
    · convert E.symm.bijective using 1
      ext w : 1
      rw [← toLin'_apply, toLin'_toMatrix']
      rfl

/-- In a complete system of irreducible representations of a simply connected compact group of
matrices the inverse `s`-th powers of the degrees are summable for `2 ≤ s`. -/
theorem IsIrrepSystem.summable_inv_pow_degree [SimplyConnectedSpace G] (hι : Continuous ι)
    (hinj : Function.Injective ι) {J : Type*} {d : J → ℕ}
    {π : ∀ j, G →* Matrix (Fin (d j)) (Fin (d j)) ℂ} (h : IsIrrepSystem π) {s : ℕ} (hs : 2 ≤ s) :
    Summable fun j => ((d j : ℝ) ^ s)⁻¹ := by
  obtain ⟨P, Q, ι', hPQ, hQP, hι', hu, hconj⟩ := exists_conj_unitary hι
  have hinj' : Function.Injective ι' := injective_of_conj hinj hQP hconj
  obtain ⟨L, hL, hK⟩ := exists_isKilling_span_lieAlgebra hι' hinj' hu
  exact h.summable_inv_pow_degree_of_isKilling hι' hinj' hu hL hK hs

end WittenVolume

end
