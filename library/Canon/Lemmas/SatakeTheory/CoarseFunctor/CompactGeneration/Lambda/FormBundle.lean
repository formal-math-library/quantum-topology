/-
Multilinear forms on a vector bundle on a curve and a bundle of endomorphisms that kill them.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Forms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Lines

/-!
# Multilinear forms on a vector bundle

The multilinear forms on a vector bundle on a curve are again a bundle, and degrees add up under a
regular form.  Finitely many regular forms with a map of bundles back from forms to endomorphisms
that corrects each endomorphism to one that kills the forms give the bundle of the endomorphisms
that kill the forms; for the invariant forms of a reductive group this is the adjoint bundle of a
torsor.

## Main definitions

* `SatakeTheory.CoarseFunctor.Lambda.formLattice`: the bundle of multilinear forms.
* `SatakeTheory.CoarseFunctor.Lambda.StabiliserForms`: regular forms with a correction.
* `SatakeTheory.CoarseFunctor.Lambda.StabiliserForms.stabiliser`,
  `SatakeTheory.CoarseFunctor.Lambda.StabiliserForms.correct`.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.DegreeGE.map_multilinear`
* `SatakeTheory.CoarseFunctor.Lambda.StabiliserForms.lie_mem_stabiliser`
-/

open AlgebraicSet Module CurveField

namespace SatakeTheory.CoarseFunctor.Lambda

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {V κ : Type*} [AddCommGroup V] [Module k V] [Module K V]

/-- The bundle of multilinear forms on the bundle `L`. -/
def formLattice (L : Place k K → Submodule k V) (κ : Type*) (x : Place k K) :
    Submodule k (MultilinearMap K (fun _ : κ => V) K) where
  carrier := {γ | ∀ v : κ → V, (∀ j, v j ∈ L x) → γ v ∈ regular x}
  add_mem' h h' v hv := add_mem (h v hv) (h' v hv)
  zero_mem' _ _ := zero_mem _
  smul_mem' c _ h v hv := Submodule.smul_mem _ c (h v hv)

variable {L : Place k K → Submodule k V}

variable [Fintype κ]

/-- A product of functions with bounded poles. -/
theorem prod_mem_ordGE {x : Place k K} {f : κ → K} {n : κ → ℤ} (h : ∀ j, f j ∈ ordGE x (n j)) :
    ∏ j, f j ∈ ordGE x (∑ j, n j) := by
  classical
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ordGE_zero]
    exact one_mem x.ring
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_ordGE (h j) ih

/-- **Degrees add up** under a regular multilinear form. -/
theorem DegreeGE.map_multilinear {γ : MultilinearMap K (fun _ : κ => V) K}
    (hγ : ∀ x, γ ∈ formLattice L κ x) {m : κ → ℤ} {v : κ → V} (h : ∀ j, DegreeGE L (m j) (v j)) :
    DegreeGE (k := k) regular (∑ j, m j) (γ v) := by
  choose D hD hv using h
  refine ⟨∑ j, D j, (Finset.sum_le_sum fun j _ => hD j).trans_eq (degree_sum D).symm,
    fun x f hf => ?_⟩
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  have h1 : ∀ n : ℤ, π ^ n ∈ ordGE x n := fun n => Or.inr (by rw [ord_zpow, hπ, mul_one])
  have h2 := hγ x _ fun j => hv j x (π ^ (-D j x)) (h1 _)
  rw [γ.map_smul_univ] at h2
  have h3 := mul_mem_ordGE hf (prod_mem_ordGE fun j => h1 (D j x))
  rw [Finset.sum_apply', neg_add_cancel, ordGE_zero] at h3
  have h4 : _ ∈ x.ring := mul_mem h3 h2
  have h5 : (∏ j, π ^ D j x) * ∏ j, π ^ (-D j x) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => by
      rw [← zpow_add₀ hπ0, add_neg_cancel, zpow_zero]
  rwa [smul_eq_mul, ← mul_assoc, mul_assoc f, h5, mul_one, ← smul_eq_mul] at h4

variable [IsScalarTower k K V]

/-- The derivative of a regular form along a regular endomorphism is regular. -/
theorem derive_mem_formLattice [DecidableEq κ] {x : Place k K}
    {β : MultilinearMap K (fun _ : κ => V) K} (hβ : β ∈ formLattice L κ x) {X : V →ₗ[K] V}
    (hX : X ∈ homLattice L L x) : derive β X ∈ formLattice L κ x := fun v hv => by
  rw [derive_apply]
  refine Submodule.sum_mem _ fun j _ => hβ _ fun i => ?_
  by_cases h : i = j
  · subst h
    simpa using hX _ (hv i)
  · simpa [h] using hv i

omit [Algebra k K] [Module k V] [IsScalarTower k K V] in
/-- **Two endomorphisms that kill a form have a commutator that kills it.** -/
theorem derive_lie_eq_zero [DecidableEq κ] {β : MultilinearMap K (fun _ : κ => V) K}
    {X Y : V →ₗ[K] V} (hX : derive β X = 0) (hY : derive β Y = 0) : derive β ⁅X, Y⁆ = 0 := by
  have key : ∀ X Y : V →ₗ[K] V, derive β X = 0 → ∀ v : κ → V, derive β (X * Y) v =
      -∑ j, ∑ i ∈ Finset.univ.erase j,
        β (Function.update (Function.update v j (Y (v j))) i (X (v i))) := fun X Y hX v => by
    rw [derive_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := DFunLike.congr_fun hX (Function.update v j (Y (v j)))
    rw [derive_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self,
      Function.update_idem] at h
    rw [eq_neg_iff_add_eq_zero, Module.End.mul_apply]
    refine Eq.trans ?_ h
    congr 1
    exact Finset.sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  ext v
  rw [Ring.lie_def, map_sub, sub_apply, key X Y hX, key Y X hY, zero_apply, sub_eq_zero, neg_inj,
    Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.univ.erase j) (by simp [eq_comm])]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
  rw [Function.update_comm (Finset.ne_of_mem_erase hi)]

/-- Regular multilinear forms `form l` of `a l` arguments on the bundle `L`, with a map of bundles
from forms to endomorphisms that corrects every endomorphism to one that kills the forms. -/
structure StabiliserForms (L : Place k K → Submodule k V) {α : Type*} (a : α → ℕ) where
  /-- The forms. -/
  form : ∀ l, MultilinearMap K (fun _ : Fin (a l) => V) K
  /-- The map from forms to endomorphisms. -/
  lift : (∀ l, MultilinearMap K (fun _ : Fin (a l) => V) K) →ₗ[K] V →ₗ[K] V
  form_mem : ∀ l x, form l ∈ formLattice L (Fin (a l)) x
  lift_mem : ∀ x γ, (∀ l, γ l ∈ formLattice L (Fin (a l)) x) → lift γ ∈ homLattice L L x
  derive_sub_lift : ∀ X l, derive (form l) (X - lift fun m => derive (form m) X) = 0

namespace StabiliserForms

variable {α : Type*} {a : α → ℕ} (S : StabiliserForms L a) {X Y : V →ₗ[K] V}

/-- The endomorphisms that kill the forms. -/
def stabiliser : Submodule K (V →ₗ[K] V) :=
  ⨅ l, LinearMap.ker (derive (S.form l))

/-- The projection of endomorphisms to those that kill the forms. -/
def correct : (V →ₗ[K] V) →ₗ[K] V →ₗ[K] V :=
  LinearMap.id - S.lift ∘ₗ LinearMap.pi fun l => derive (S.form l)

theorem mem_stabiliser : X ∈ S.stabiliser ↔ ∀ l, derive (S.form l) X = 0 := by
  simp [stabiliser]

theorem correct_apply : S.correct X = X - S.lift fun l => derive (S.form l) X :=
  rfl

theorem correct_mem_stabiliser (X : V →ₗ[K] V) : S.correct X ∈ S.stabiliser :=
  S.mem_stabiliser.2 (S.derive_sub_lift X)

theorem correct_eq_self (hX : X ∈ S.stabiliser) : S.correct X = X := by
  rw [correct_apply, show (fun l => derive (S.form l) X) = 0 from funext (S.mem_stabiliser.1 hX),
    map_zero, sub_zero]

theorem correct_mem_homLattice {x : Place k K} (hX : X ∈ homLattice L L x) :
    S.correct X ∈ homLattice L L x :=
  sub_mem hX (S.lift_mem x _ fun l => derive_mem_formLattice (S.form_mem l x) hX)

theorem lie_mem_stabiliser (hX : X ∈ S.stabiliser) (hY : Y ∈ S.stabiliser) :
    ⁅X, Y⁆ ∈ S.stabiliser :=
  S.mem_stabiliser.2 fun l =>
    derive_lie_eq_zero (S.mem_stabiliser.1 hX l) (S.mem_stabiliser.1 hY l)

end StabiliserForms

end SatakeTheory.CoarseFunctor.Lambda
