/-
The algebraic set of the representations of a group in the special linear group.
-/
import Canon.Skein.SLnWeb.CharacterRing
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.RingTheory.Nullstellensatz

/-!
# The representations as an affine algebraic set

Generators of a group `G` put the set `Hom(G, SL_n(K))` in an affine space: a representation goes to
the entries of the matrices of the generators.  The image is the zero locus of an ideal, and its
coordinate ring, the polynomials modulo those that vanish on it, is the ring of regular functions.

Route: over the coordinate ring the matrices of coordinates have determinant one and satisfy the
relations of `G`, since this holds at every representation.  So each point of the zero locus gives
a representation.

## Main results

* `Skein.SLnWeb.exists_algEquiv_regularFunctions`: the coordinate ring.
-/

open Function MvPolynomial Set
open scoped MatrixGroups

namespace Skein.SLnWeb

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ} {G : Type*} [Group G]
  [Group.FG G] {ι : Type*}

/-- **`regularFunctions` is the coordinate ring of the algebraic set `Hom(G, SL_n(K))`.**  Let `c`
send a representation to the entries of the matrices of some generators of `G`.  This is injective
and its image is an algebraic set, and the regular functions are the polynomials modulo those that
vanish there. -/
theorem exists_algEquiv_regularFunctions (a : ι → G) (ha : Subgroup.closure (range a) = ⊤)
    {c : (G →* SL(n, K)) → ι × Fin n × Fin n → K}
    (hc : ∀ ρ i j k, c ρ (i, j, k) = ρ (a i) j k) :
    Injective c ∧ zeroLocus K (vanishingIdeal K (range c)) = range c ∧
      ∃ e : (MvPolynomial (ι × Fin n × Fin n) K ⧸ vanishingIdeal K (range c)) ≃ₐ[K]
        regularFunctions K n G, ∀ p ρ, (e (Ideal.Quotient.mk _ p)).1 ρ = aeval (c ρ) p := by
  let I := vanishingIdeal K (range c)
  let ev (y : ι × Fin n × Fin n → K) (hy : y ∈ zeroLocus K I) :
      (MvPolynomial (ι × Fin n × Fin n) K ⧸ I) →ₐ[K] K := Ideal.Quotient.liftₐ I (aeval y) hy
  have hcI : ∀ ρ, c ρ ∈ zeroLocus K I := fun ρ p hp => hp _ ⟨ρ, rfl⟩
  have hzero : ∀ r s, (∀ ρ, ev (c ρ) (hcI ρ) r = ev (c ρ) (hcI ρ) s) → r = s := fun r s h => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective s
    refine Ideal.Quotient.eq.2 ?_
    rintro _ ⟨ρ, rfl⟩
    rw [map_sub, sub_eq_zero]
    exact h ρ
  have hdet : ∀ i, (Matrix.of fun j k => Ideal.Quotient.mk I (X (i, j, k))).det = 1 := fun i => by
    refine hzero _ _ fun ρ => ?_
    rw [map_one, AlgHom.map_det]
    refine (congrArg Matrix.det (Matrix.ext fun j k => ?_)).trans (ρ (a i)).2
    exact (aeval_X (c ρ) _).trans (hc ρ i j k)
  -- words in the generators as matrices over the coordinate ring
  let Φ : FreeGroup ι →* SL(n, MvPolynomial (ι × Fin n × Fin n) K ⧸ I) :=
    FreeGroup.lift fun i => ⟨_, hdet i⟩
  have hX : ∀ y hy i j k, ev y hy (Φ (.of i) j k) = y (i, j, k) := fun y hy i j k =>
    (congrArg (fun M : SL(n, _) => ev y hy (M j k)) FreeGroup.lift_apply_of).trans (aeval_X y _)
  have hΦ : ∀ ρ w i j, ev (c ρ) (hcI ρ) (Φ w i j) = ρ (FreeGroup.lift a w) i j := fun ρ w i j => by
    have h : (Matrix.SpecialLinearGroup.map (ev (c ρ) (hcI ρ)).toRingHom).comp Φ =
        ρ.comp (FreeGroup.lift a) := FreeGroup.ext_hom _ _ fun i => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact Matrix.SpecialLinearGroup.ext _ _ fun j k => (hX _ (hcI ρ) i j k).trans (hc ρ i j k)
    exact congrArg (fun M : SL(n, K) => M i j) (DFunLike.congr_fun h w)
  have hsurj := FreeGroup.lift_surjective_iff_closure_range_eq_top.2 ha
  refine ⟨fun ρ σ h => ?_, subset_antisymm (fun x hx => ?_) ?_, ?_⟩
  · refine MonoidHom.eq_of_eqOn_dense ha ?_
    rintro _ ⟨i, rfl⟩
    ext j k
    rw [← hc, ← hc, h]
  · let g : FreeGroup ι →* SL(n, K) := (Matrix.SpecialLinearGroup.map (ev x hx).toRingHom).comp Φ
    have hg : (FreeGroup.lift a).ker ≤ g.ker := fun w hw => by
      have h1 : Φ w = 1 := by
        ext i j
        refine hzero _ _ fun ρ => ?_
        rw [hΦ, (hw : FreeGroup.lift a w = 1), map_one, Matrix.SpecialLinearGroup.coe_one,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, Matrix.one_apply, apply_ite (ev _ _),
          map_one, map_zero]
      exact (congrArg (Matrix.SpecialLinearGroup.map (ev x hx).toRingHom) h1).trans (map_one _)
    refine ⟨(FreeGroup.lift a).liftOfSurjective hsurj ⟨g, hg⟩, funext fun ⟨i, j, k⟩ => ?_⟩
    have h := (FreeGroup.lift a).liftOfRightInverse_comp_apply _ (rightInverse_surjInv hsurj)
      ⟨g, hg⟩ (.of i)
    rw [FreeGroup.lift_apply_of] at h
    rw [hc, h]
    exact hX x hx i j k
  · rintro _ ⟨ρ, rfl⟩
    exact hcI ρ
  · let ψ := AlgHom.pi fun ρ => ev (c ρ) (hcI ρ)
    have hψ : Injective ψ := fun r s h => hzero r s fun ρ => congrFun h ρ
    have hr : ψ.range = regularFunctions K n G := by
      refine le_antisymm ?_ (Algebra.adjoin_le ?_)
      · rintro _ ⟨r, rfl⟩
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
        change ψ _ ∈ _
        induction p using MvPolynomial.induction_on with
        | C t =>
          rw [show ψ (Ideal.Quotient.mk I (C t)) = algebraMap K _ t from ψ.commutes t]
          exact Subalgebra.algebraMap_mem _ t
        | add p q hp hq =>
          rw [map_add, map_add]
          exact add_mem hp hq
        | mul_X p t hp =>
          rw [map_mul, map_mul]
          refine mul_mem hp (Algebra.subset_adjoin ⟨(a t.1, t.2), funext fun ρ => ?_⟩)
          exact ((aeval_X (c ρ) t).trans (hc ρ t.1 t.2.1 t.2.2)).symm
      · rintro _ ⟨⟨g, i, j⟩, rfl⟩
        obtain ⟨w, rfl⟩ := hsurj g
        exact ⟨Φ w i j, funext fun ρ => hΦ ρ w i j⟩
    exact ⟨(AlgEquiv.ofInjective ψ hψ).trans (Subalgebra.equivOfEq _ _ hr), fun _ _ => rfl⟩

end Skein.SLnWeb
