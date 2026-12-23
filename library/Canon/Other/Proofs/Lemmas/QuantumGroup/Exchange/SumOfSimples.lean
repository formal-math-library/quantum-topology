import Canon.Other.Proofs.Lemmas.QuantumGroup.DirectSum
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Summands
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Deformation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.SingularTrace

/-!
# Sums of given simples

A finite direct sum of simples with highest weight vectors, or of a family that specialises to
such simples, comes with its summands, orthogonal and of sum one. A simple is determined by its
highest weight, so the weight spaces of the simples of a weight have one rank in a family.

## Main definitions

* `Canon.WeightRepresentation.piSummands`: the summands of a direct sum.
* `Canon.WeightRepresentation.baseChangeSummands`: the summands of an extended direct sum.
* `Canon.WeightRepresentation.Summands.ofIso`: summands carried along an isomorphism.

## Main results

* `Canon.WeightRepresentation.IsHighest.nonempty_iso_of_eq`
* `Canon.WeightRepresentation.IsHighest.finrank_weightSpace_eq`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Canon.WeightRepresentation

universe u

variable {I : Type} {D : CartanDatum I}

section Field

variable {k : Type u} [Field k] {q : kˣ}

/-- Simples of one highest weight are isomorphic. -/
theorem IsHighest.nonempty_iso_of_eq {L L' : WeightRepresentation D.weightLattice q} {l : I → ℤ}
    {v : L.space} {φ : L.space →ₗ[k] k} {v' : L'.space} {φ' : L'.space →ₗ[k] k}
    (h : IsHighest L l v φ) (h' : IsHighest L' l v' φ') : Nonempty (L ≅ L') := by
  obtain ⟨f, hf⟩ := h.desc L' v' h'.mem h'.E_eq_zero
  obtain ⟨g, hg⟩ := h'.desc L v h.mem h.E_eq_zero
  exact ⟨⟨f, g, h.hom_ext L _ _ (by simp [hf, hg]), h'.hom_ext L' _ _ (by simp [hf, hg])⟩⟩

/-- A simple has the weight multiplicities of a family that specialises to one at its
parameter. -/
theorem IsHighest.finrank_weightSpace_eq {A : Type u} [CommRing A] [IsDomain A]
    [IsPrincipalIdealRing A] [Algebra A k] {qA : Aˣ}
    {P : WeightRepresentation D.weightLattice qA} (hq : baseParameter k qA = q) {l : I → ℤ}
    (hP : ∃ v φ, IsHighest (P.baseChange k) l v φ) {L : WeightRepresentation D.weightLattice q}
    {v : L.space} {φ : L.space →ₗ[k] k} (h : IsHighest L l v φ) (μ : I → ℤ) :
    Module.finrank k (L.weightSpace μ) = Module.finrank A (P.weightSpace μ) := by
  subst hq
  obtain ⟨v', φ', h'⟩ := hP
  obtain ⟨e⟩ := h.nonempty_iso_of_eq h'
  rw [finrank_weightSpace_of_bijective e.hom (Function.bijective_iff_has_inverse.2
    ⟨e.inv.toLinearMap, fun x => LinearMap.congr_fun (congrArg Hom.toLinearMap e.hom_inv_id) x,
      fun x => LinearMap.congr_fun (congrArg Hom.toLinearMap e.inv_hom_id) x⟩) μ,
    P.finrank_baseChangeWeightSpace k μ]

variable {R : Type} [Finite R] [DecidableEq R] (P : R → WeightRepresentation D.weightLattice q)
  (wt : R → I → ℤ) (h : ∀ r, ∃ v φ, IsHighest (P r) (wt r) v φ)

/-- The summands of a direct sum of simples. -/
def piSummands : Summands (piRep P) R where
  rep := P
  wt := wt
  top r := (h r).choose
  coeff r := (h r).choose_spec.choose
  isHighest r := (h r).choose_spec.choose_spec
  incl := piIncl P
  proj := piProj P
  proj_incl r x := Pi.single_eq_same (M := fun r => (P r).space) r x

/-- The summands of a direct sum are orthogonal. -/
theorem piSummands_proj_incl_of_ne {r s : R} (hrs : r ≠ s) (x : (P s).space) :
    ((piSummands P wt h).proj r).toLinearMap (((piSummands P wt h).incl s).toLinearMap x) = 0 :=
  Pi.single_eq_of_ne (M := fun r => (P r).space) hrs x

/-- The summands of a direct sum split the identity. -/
theorem piSummands_sum [Fintype R] (x : (piRep P).space) :
    ∑ r, ((piSummands P wt h).incl r).toLinearMap (((piSummands P wt h).proj r).toLinearMap x) =
      x :=
  Finset.univ_sum_single x

/-- Summands carried along an isomorphism. -/
def Summands.ofIso {Z Z' : WeightRepresentation D.weightLattice q} {ρ : Type} (S : Summands Z ρ)
    (e : Z ≅ Z') : Summands Z' ρ where
  rep := S.rep
  wt := S.wt
  top := S.top
  coeff := S.coeff
  isHighest := S.isHighest
  incl r := S.incl r ≫ e.hom
  proj r := e.inv ≫ S.proj r
  proj_incl r x := by
    change (S.proj r).toLinearMap ((e.hom ≫ e.inv).toLinearMap ((S.incl r).toLinearMap x)) = x
    rw [e.hom_inv_id]
    exact S.proj_incl r x

/-- Summands carried along an isomorphism stay orthogonal and of sum one. -/
theorem Summands.ofIso_split {Z Z' : WeightRepresentation D.weightLattice q} {ρ : Type}
    [Fintype ρ] (S : Summands Z ρ) (e : Z ≅ Z')
    (horth : ∀ r s, r ≠ s → ∀ x, (S.proj r).toLinearMap ((S.incl s).toLinearMap x) = 0)
    (hsum : ∀ z, ∑ r, (S.incl r).toLinearMap ((S.proj r).toLinearMap z) = z) :
    (∀ r s, r ≠ s → ∀ x,
      ((S.ofIso e).proj r).toLinearMap (((S.ofIso e).incl s).toLinearMap x) = 0) ∧
      ∀ z, ∑ r, ((S.ofIso e).incl r).toLinearMap (((S.ofIso e).proj r).toLinearMap z) = z := by
  refine ⟨fun r s hrs x => ?_, fun z => ?_⟩
  · change (S.proj r).toLinearMap ((e.hom ≫ e.inv).toLinearMap ((S.incl s).toLinearMap x)) = 0
    rw [e.hom_inv_id]
    exact horth r s hrs x
  · change ∑ r, e.hom.toLinearMap
      ((S.incl r).toLinearMap ((S.proj r).toLinearMap (e.inv.toLinearMap z))) = z
    rw [← map_sum, hsum]
    exact LinearMap.congr_fun (congrArg Hom.toLinearMap e.inv_hom_id) z

end Field

section Family

variable {A : Type u} [CommRing A] {qA : Aˣ} {R : Type} [Finite R] [DecidableEq R]
  (P : R → WeightRepresentation D.weightLattice qA) (T : Type u) [Field T] [Algebra A T]
  (wt : R → I → ℤ) (h : ∀ r, ∃ v φ, IsHighest ((P r).baseChange T) (wt r) v φ)

/-- The summands of the extension of a direct sum that specialises to simples. -/
def baseChangeSummands : Summands ((piRep P).baseChange T) R where
  rep r := (P r).baseChange T
  wt := wt
  top r := (h r).choose
  coeff r := (h r).choose_spec.choose
  isHighest r := (h r).choose_spec.choose_spec
  incl r := mapBaseChange T (piIncl P r)
  proj r := mapBaseChange T (piProj P r)
  proj_incl r x := by
    rw [← LinearMap.comp_apply, ← comp_toLinearMap, ← mapBaseChange_comp, piIncl_piProj_self,
      mapBaseChange_id]
    rfl

/-- These summands are orthogonal. -/
theorem baseChangeSummands_proj_incl_of_ne {r s : R} (hrs : r ≠ s)
    (x : ((P s).baseChange T).space) :
    ((baseChangeSummands P T wt h).proj r).toLinearMap
      (((baseChangeSummands P T wt h).incl s).toLinearMap x) = 0 := by
  change (mapBaseChange T (piProj P r)).toLinearMap ((mapBaseChange T (piIncl P s)).toLinearMap x) =
    0
  rw [← LinearMap.comp_apply, ← comp_toLinearMap, ← mapBaseChange_comp,
    piIncl_piProj_of_ne P hrs.symm, mapBaseChange_toLinearMap, zero_toLinearMap,
    LinearMap.baseChange_zero]
  rfl

/-- These summands split the identity. -/
theorem baseChangeSummands_sum [Fintype R] (x : ((piRep P).baseChange T).space) :
    ∑ r, ((baseChangeSummands P T wt h).incl r).toLinearMap
      (((baseChangeSummands P T wt h).proj r).toLinearMap x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finset.sum_add_distrib, ha, hb]
  | tmul t v =>
    change ∑ r, t ⊗ₜ[A] (Pi.single r (v r) : (piRep P).space) = t ⊗ₜ v
    rw [← TensorProduct.tmul_sum, Finset.univ_sum_single]

end Family

end Canon.WeightRepresentation

end
