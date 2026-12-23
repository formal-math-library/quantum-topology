import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedPlain
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.MixedCompletion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.MixedForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.BlockMerge

/-!
# Closing strands by caps and block products

Caps take the braided core to the plain one and block products keep the plain one. Both keep the
powers of the mixed form, so they act on the completions that keep track of it.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Sections 7.1 and 8.7.

## Main results

* `Canon.FormalQuantumGroup.blockMerge_mem_plainCore`: the plain core is stable under block
  products.
* `Canon.FormalQuantumGroup.blockMerge_mem_mixedPower`, `capPairs_mem_mixedPower`: the powers of
  the mixed form are stable.
* `Canon.FormalQuantumGroup.capPairs_mem_mixedCompletion`,
  `blockMerge_mem_mixedCompletion`: the completions keeping track of the mixed form.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] {D : CartanDatum I} {d : I → ℂˣ} {m n : ℕ}
  {ι : Type*} {e : ι → FormalQuantumGroup D.a d} {s : ι → PowerSeries ℂ}

section Plain

variable [DecidableEq I]
  (hone1 : (1 : RootPower D.a d 1) ∈ weightSpan e (0 : ι → I →₀ ℤ) 0)
  (hmul1 : ∀ x ∈ weightSpan e (0 : ι → I →₀ ℤ) 0, ∀ y ∈ weightSpan e (0 : ι → I →₀ ℤ) 0,
    x * y ∈ weightSpan e (0 : ι → I →₀ ℤ) 0)
  (hone2 : (1 : RootPower D.a d 1) ∈ weightLattice e (0 : ι → I →₀ ℤ) s 0)
  (hmul2 : ∀ x ∈ weightLattice e (0 : ι → I →₀ ℤ) s 0,
    ∀ y ∈ weightLattice e (0 : ι → I →₀ ℤ) s 0, x * y ∈ weightLattice e (0 : ι → I →₀ ℤ) s 0)

omit [Fintype I] [DecidableEq I] in
/-- An ordered product of members of a set that contains `1` and is closed under products is in
it. -/
theorem list_prod_mem_of_closed {S : Set (RootPower D.a d 1)} (h1 : (1 : RootPower D.a d 1) ∈ S)
    (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) {L : List (RootPower D.a d 1)} (hL : ∀ x ∈ L, x ∈ S) :
    L.prod ∈ S := by
  induction L with
  | nil => simpa using h1
  | cons x L ih =>
    rw [List.prod_cons]
    exact hmul _ (hL x List.mem_cons_self) _ (ih fun y hy ↦ hL y (List.mem_cons_of_mem _ hy))

include hone1 hmul1 hone2 hmul2 in
/-- Block products keep the plain core. -/
theorem blockMerge_mem_plainCore (f : Fin m → Fin n) {x : RootPower D.a d m}
    (hx : x ∈ braidedCore e (0 : ι → I →₀ ℤ) s m) :
    blockMerge D.a d f x ∈ braidedCore e (0 : ι → I →₀ ℤ) s n := by
  have hbasis : ∀ J : Fin m → ι, braidedBasis e (0 : ι → I →₀ ℤ) J =
      legTensor D.a d m fun i ↦ rootLeg D.a d 0 (e (J i)) := fun J ↦ by
    rw [braidedBasis, Pi.zero_comp, transmutedTensor_zero]
  refine map_mem_integralPart (blockMerge D.a d f) (fun J ↦ ?_) (fun J ↦ ?_) hx
  · rw [hbasis, blockMerge_legTensor, ← transmutedTensor_zero]
    refine transmutedTensor_mem_parameterSpan fun a ↦
      list_prod_mem_of_closed hone1 hmul1 fun y hy ↦ ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact Submodule.subset_span ⟨⟨J i, rfl⟩, rfl⟩
  · rw [hbasis, ← map_smul, ← MultilinearMap.map_smul_univ, blockMerge_legTensor,
      ← transmutedTensor_zero]
    refine transmutedTensor_mem_dilatation fun a ↦
      list_prod_mem_of_closed hone2 hmul2 fun y hy ↦ ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact Submodule.subset_span ⟨⟨J i, rfl⟩, rfl⟩

end Plain

variable [DecidableEq I] {w : List I}
  (hmulU : ∀ x ∈ mixedLattice D d w, ∀ y ∈ mixedLattice D d w, x * y ∈ mixedLattice D d w)

include hmulU in
/-- Block products keep the powers of the mixed form, as it is closed under products. -/
theorem blockMerge_mem_mixedPower (f : Fin m → Fin n) {x : RootPower D.a d m}
    (hx : x ∈ mixedPower D d w m) : blockMerge D.a d f x ∈ mixedPower D d w n := by
  refine map_mem_parameterSpan (blockMerge D.a d f) (fun J ↦ ?_) hx
  rw [blockMerge_legTensor]
  have e : ∀ a, (((List.finRange m).filter (f · = a)).map
      fun i ↦ rootLeg D.a d (0 : Fin 1) (mixedMonomial D d w (J i))).prod =
      rootLeg D.a d 0
        (((List.finRange m).filter (f · = a)).map fun i ↦ mixedMonomial D d w (J i)).prod :=
    fun a ↦ by rw [map_list_prod, List.map_map]; rfl
  simp only [e]
  refine legTensor_mem_mixedPower fun a ↦ ?_
  induction (List.finRange m).filter (f · = a) with
  | nil => simpa using one_mem_mixedLattice
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons]
    exact hmulU _ (mixedMonomial_mem _) _ ih

include hmulU in
/-- Caps keep the powers of the mixed form, as it is closed under products and the antipode. -/
theorem capPairs_mem_mixedPower (h : IsStandardData D d w)
    (hS : ∀ x ∈ mixedLattice D d w,
      (antipodeHom h.symmetric (fun _ _ hij ↦ D.a_nonpos hij) x).unop ∈ mixedLattice D d w)
    {x : RootPower D.a d (m * 2)} (hx : x ∈ mixedPower D d w (m * 2)) :
    capPairs h x ∈ mixedPower D d w m := by
  refine map_mem_parameterSpan (capPairs h) (fun J ↦ ?_) hx
  have e := capPairs_braidedBasis h (mixedMonomial D d w) (0 : MixedIndex w → I →₀ ℤ) J
  rw [braidedBasis, Pi.zero_comp, transmutedTensor_zero] at e
  rw [e]
  refine legTensor_mem_mixedPower fun a ↦ ?_
  rw [capValue, Pi.zero_apply, K_zero_eq_one, mul_one]
  exact hmulU _ (mixedMonomial_mem _) _ (hS _ (mixedMonomial_mem _))

section Mixed

include hmulU in
/-- Block products keep the completion of the plain core that keeps track of the mixed form. -/
theorem blockMerge_mem_mixedCompletion
    (hone1 : (1 : RootPower D.a d 1) ∈ weightSpan e (0 : ι → I →₀ ℤ) 0)
    (hmul1 : ∀ x ∈ weightSpan e (0 : ι → I →₀ ℤ) 0, ∀ y ∈ weightSpan e (0 : ι → I →₀ ℤ) 0,
      x * y ∈ weightSpan e (0 : ι → I →₀ ℤ) 0)
    (hone2 : (1 : RootPower D.a d 1) ∈ weightLattice e (0 : ι → I →₀ ℤ) s 0)
    (hmul2 : ∀ x ∈ weightLattice e (0 : ι → I →₀ ℤ) s 0,
      ∀ y ∈ weightLattice e (0 : ι → I →₀ ℤ) s 0, x * y ∈ weightLattice e (0 : ι → I →₀ ℤ) s 0)
    (f : Fin m → Fin n) {x : RootPower D.a d m}
    (hx : x ∈ mixedCompletion (braidedCore e (0 : ι → I →₀ ℤ) s m)
      (mixedPower D d w m).toAddSubgroup) :
    blockMerge D.a d f x ∈ mixedCompletion (braidedCore e (0 : ι → I →₀ ℤ) s n)
      (mixedPower D d w n).toAddSubgroup :=
  map_mem_mixedCompletion (blockMerge D.a d f)
    (fun _ hy ↦ blockMerge_mem_plainCore hone1 hmul1 hone2 hmul2 f hy)
    (fun _ hy ↦ blockMerge_mem_mixedPower hmulU f hy) hx

include hmulU in
/-- Caps take the completion of the braided core that keeps track of the mixed form into that of
the plain core. -/
theorem capPairs_mem_mixedCompletion (h : IsStandardData D d w) {wt : ι → I →₀ ℤ}
    (hS : ∀ x ∈ mixedLattice D d w,
      (antipodeHom h.symmetric (fun _ _ hij ↦ D.a_nonpos hij) x).unop ∈ mixedLattice D d w)
    (h1 : ∀ J L, rootLeg D.a d 0 (capValue h e wt J L) ∈ weightSpan e (0 : ι → I →₀ ℤ) 0)
    (h2 : ∀ J L, (s J * s L) • rootLeg D.a d 0 (capValue h e wt J L) ∈
      weightLattice e (0 : ι → I →₀ ℤ) s 0)
    {x : RootPower D.a d (m * 2)}
    (hx : x ∈ mixedCompletion (braidedCore e wt s (m * 2))
      (mixedPower D d w (m * 2)).toAddSubgroup) :
    capPairs h x ∈ mixedCompletion (braidedCore e (0 : ι → I →₀ ℤ) s m)
      (mixedPower D d w m).toAddSubgroup :=
  map_mem_mixedCompletion (capPairs h) (fun _ hy ↦ capPairs_mem_braidedCore h h1 h2 hy)
    (fun _ hy ↦ capPairs_mem_mixedPower hmulU h hS hy) hx

end Mixed

end Canon.FormalQuantumGroup

end
