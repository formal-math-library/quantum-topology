import Canon.Lemmas.Links3.Proofs.RingTheory.BasedRing
import Canon.RingTheory.ZPlusRing

/-!
# Two definitions of based rings and of fusion rings

Based rings and fusion rings are given as properties of a `ℤ`-basis of a ring in two places, and
as structures that hold the basis and the involution of its index set in a third.  The functional
`τ`, the involution and the properties are the same.

## Main results

* `Published3.Links.BasedRing.unitTrace_eq_zPlusRing_tau`: the functionals `τ` agree for every
  basis.
* `Published3.Links.BasedRing.isBasedInvolution_iff_exists`, `isBasedRing_dual_eq`: the involutions
  agree.
* `Published3.Links.BasedRing.isBasedRing_iff`, `isFusionRing_iff`: the based rings and the fusion
  rings agree.
-/

open Module

namespace Published3.Links.BasedRing

variable {ι A : Type*} [Ring A]

/-- The functional `τ` of a basis, which sends a basis element to one if it occurs in `1` and to
zero otherwise, is the same in both definitions. -/
theorem unitTrace_eq_zPlusRing_tau (b : Basis ι ℤ A) (x : A) :
    Canon.unitTrace b x = ZPlusRingB.tau b x := by
  classical
  refine LinearMap.congr_fun (g := b.constr ℤ ((ZPlusRingB.unitIndices b).indicator fun _ => 1))
    (b.ext fun i => ?_) x
  rw [Canon.unitTrace_apply, Basis.constr_basis, Set.indicator_apply]
  exact if_congr Iff.rfl rfl rfl

/-- An involution `σ` of the index set of a `ℤ₊`-ring is a based structure in the sense of
`Canon.IsBasedInvolution` exactly when it is the involution of a based ring in the sense of
`BasedRing` with the same basis; the latter is then unique. -/
theorem isBasedInvolution_iff_exists (R : ZPlusRing ι A) (σ : ι → ι) :
    Canon.IsBasedInvolution R.basis σ ↔
      ∃! S : _root_.BasedRing ι A, S.toZPlusRing = R ∧ S.dual = σ := by
  rw [isBasedInvolution_iff]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨⟨R, σ, h₁, h₂, h₃, h₄⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨R', σ', _, _, _, _⟩ ⟨rfl, rfl⟩
    rfl
  · rintro ⟨S, ⟨rfl, rfl⟩, -⟩
    exact ⟨S.dual_involutive, S.dualMap_mul, S.tau_mul_dual, S.tau_mul_of_ne⟩

/-- The involution chosen for a based ring in the sense of `Canon.IsBasedRing` is the involution of
the based ring in the sense of `BasedRing` with the same basis. -/
theorem isBasedRing_dual_eq (S : _root_.BasedRing ι A) (h : Canon.IsBasedRing S.basis) :
    h.dual = S.dual :=
  h.dual_eq ((isBasedInvolution_iff S.toZPlusRing S.dual).2
    ⟨S.dual_involutive, S.dualMap_mul, S.tau_mul_dual, S.tau_mul_of_ne⟩)

/-- The based rings are the same in both definitions. -/
theorem isBasedRing_iff (b : Basis ι ℤ A) : Canon.IsBasedRing b ↔ _root_.IsBasedRing b := by
  have key : ∀ (hb : Canon.IsZPlusRing b) (σ : ι → ι), Canon.IsBasedInvolution b σ ↔
      Function.Involutive σ ∧ (∀ x y : A, b.constr ℤ (fun i => b (σ i)) (x * y) =
        b.constr ℤ (fun i => b (σ i)) y * b.constr ℤ (fun i => b (σ i)) x) ∧
      (∀ j, ZPlusRingB.tau b (b (σ j) * b j) = 1) ∧
      ∀ i j, i ≠ σ j → ZPlusRingB.tau b (b i * b j) = 0 := fun hb σ => by
    refine (isBasedInvolution_iff ⟨b, hb.isZPlusBasis, hb.repr_one_nonneg⟩ σ).trans
      (and_congr_right fun hσ => and_congr Iff.rfl (and_congr ?_ ?_))
    · refine hσ.toPerm.forall_congr fun {i} => ?_
      rw [← unitTrace_eq_zPlusRing_tau, ← unitTrace_eq_tau, Function.Involutive.coe_toPerm, hσ i]
    · simp only [← unitTrace_eq_zPlusRing_tau, ← unitTrace_eq_tau]
  exact ⟨fun h => ⟨⟨h.isZPlusBasis, h.repr_one_nonneg⟩,
      h.exists_involution.imp fun σ => (key h.toIsZPlusRing σ).1⟩,
    fun h => ⟨⟨h.1.1, h.1.2⟩, h.2.imp fun σ => (key ⟨h.1.1, h.1.2⟩ σ).2⟩⟩

/-- **The fusion rings are the same in both definitions.** -/
theorem isFusionRing_iff (b : Basis ι ℤ A) : Canon.IsFusionRing b ↔ _root_.IsFusionRing b :=
  ⟨fun h => ⟨(isBasedRing_iff b).1 h.toIsBasedRing, h.one_mem_basis, h.finite⟩,
    fun h => ⟨⟨(isBasedRing_iff b).2 h.1, h.2.2⟩, h.2.1⟩⟩

end Published3.Links.BasedRing
