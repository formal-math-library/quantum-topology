import Canon.Other.Proofs.FiniteType.ThreeManifold.YEquivalence
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Split
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SplitModel.Gluing
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TameTree
import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.GraphSchemeFiltration

/-!
# A surgery of degree `n` as surgery on `n` claspers of degree one

Cutting a graph clasper with `n` nodes at its edges leaves `n` claspers of degree one with the
same surgery, of which every proper subfamily changes nothing.

## Main results

* `Canon.IsYSurgery.exists_split`
* `Canon.IsYEquivalent.isYEquivalent_one`
* `Canon.IsYSurgery.single_sub_single_mem`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open Clasper

/-- Surgery on a graph clasper of degree `n` is surgery on `n` claspers of degree one, and
surgery on a proper subfamily of these gives the manifold back. -/
theorem IsYSurgery.exists_split {n : ℕ} {N N' : ClosedOrientedManifold 3}
    (h : IsYSurgery n N N') :
    ∃ (P : Fin n → GraphClasper N.orientation)
      (ρ : ∀ i, Fin (P i).numEdges × Bool → Circle × ℂ → N.carrier),
      (∀ i, (P i).IsConnected ∧ (P i).IsAllowable ∧ (P i).numNodes = 1 ∧
        (P i).IsSurgeryLink (ρ i)) ∧
      (Pairwise fun i j => Disjoint (P i).region (P j).region) ∧
      IsFramedSurgery N.orientation N'.orientation
        (fun c : Σ i, Fin (P i).numEdges × Bool => ρ c.1 c.2) ∧
      ∀ T : Finset (Fin n), T ≠ Finset.univ → IsFramedSurgery N.orientation N.orientation
        fun c : Σ i : T, Fin (P i).numEdges × Bool => ρ c.1 c.2 := by
  obtain ⟨G, hc, ha, rfl, hN⟩ := h
  obtain ⟨K, τ, σ, φ, B, hK, hφ, hB, hBE, hBJ, hout, hτB, hτ, hlong⟩ := exists_edgeSplit
  obtain ⟨P, ρ, hP, hd, hρ, hQ⟩ := GraphClasper.exists_split_of_model hK hφ hB hBE hBJ hout hτB
    (fun b => (hτ b).1) (fun b => (hτ b).2) (fun b => (hlong b).1) (fun b => (hlong b).2) hc ha hN
  refine ⟨P, ρ, hP, hd, hρ, isFramedSurgery_self_of_split (fun i => (hP i).2.2.2)
    hρ.choose_spec.choose_spec.link fun T hT hne => ?_⟩
  obtain ⟨i, hi, Q, e, htree, -, hadm, hQρ, hQd⟩ := hQ T hT hne
  exact ⟨i, hi, Q, e, GraphClasper.exists_isTamingMap_of_isAdmissible htree hadm, hQρ, hQd⟩

/-- For positive `n`, `Y_n`-equivalent manifolds are `Y_1`-equivalent. -/
theorem IsYEquivalent.isYEquivalent_one {n : ℕ} (hn : 1 ≤ n) {N N' : ClosedOrientedManifold 3}
    (h : IsYEquivalent n N N') : IsYEquivalent 1 N N' := by
  induction h with
  | rel N N' hr =>
    refine .rel _ _ (hr.imp_left fun hs => ?_)
    obtain ⟨P, ρ, hP, hd, hρ, hself⟩ := hs.exists_split
    exact isYSurgery_one_of_split hn hP hd hρ hself
  | refl N => exact .refl N
  | symm N N' _ ih => exact ih.symm
  | trans N N' N'' _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- The difference that a surgery of degree `n` makes lies in every step of the filtration up to
`n`. -/
theorem IsYSurgery.single_sub_single_mem {n : ℕ} (hn : 1 ≤ n) {M N N' : ClosedOrientedManifold 3}
    (hs : IsYSurgery n N N') (h : IsYEquivalent 1 M N) (h' : IsYEquivalent 1 M N') {m : ℕ}
    (hm : m ≤ n) :
    Finsupp.single (Quot.mk _ ⟨N', h'⟩ : YClass M) (1 : ℤ) -
      Finsupp.single (Quot.mk _ ⟨N, h⟩ : YClass M) 1 ∈ graphSchemeFiltration M m := by
  obtain ⟨P, ρ, hP, hd, hρ, hself⟩ := hs.exists_split
  exact single_sub_single_mem_graphSchemeFiltration_of_split hn hP hd hρ hself h h' hm

end Canon
