/-
The central elements of the dual bases of a quantum group in the root vectors.
-/
import Canon.Lemmas.QuantumGroup.DCK.DecreasingMonomials
import Canon.Lemmas.QuantumGroup.DCK.LatticeCharacters
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalMap
import Canon.Lemmas.StatementNotions.GenusOne.WeightAction

/-!
# The central elements of the dual bases

The R-matrix has one leg in the De Concini–Kac form at a root of unity of order `l`.  The central
elements of its dual bases are combinations of products of the `l`-th powers of the root vectors.

## Main results

* `HalfRMatrix.f_mem_span_lowerPower`
* `HalfRMatrix.e_mul_K_mem_span_raisePower`
-/

open ChainFactorization QuantumGroup
open Uq (specE specF)
open Uq.latticeSpecialization (ofRootLattice)

noncomputable section

namespace StatementNotions.GenusOne

/-- Members of the spans of two parts of an independent family. -/
theorem mem_span_image_inter {k M ι : Type*} [Field k] [AddCommGroup M] [Module k M] {v : ι → M}
    (hv : LinearIndependent k v) {s t : Set ι} {x : M} (hs : x ∈ Submodule.span k (v '' s))
    (ht : x ∈ Submodule.span k (v '' t)) : x ∈ Submodule.span k (v '' (s ∩ t)) := by
  obtain ⟨a, ha, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination k).1 hs
  obtain ⟨b, hb, h⟩ := (Finsupp.mem_span_image_iff_linearCombination k).1 ht
  obtain rfl := hv h
  refine (Finsupp.mem_span_image_iff_linearCombination k).2 ⟨_, ?_, rfl⟩
  rw [Finsupp.supported_inter]
  exact ⟨ha, hb⟩

variable {I : Type} {w : List I}

/-- Combinations of a degree of elements with exponents that `l` divides. -/
private theorem mem_span_nsmul {C : CartanDatum I} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {v : (Fin w.length → ℕ) → M} (hv : LinearIndependent ℂ v) {l : ℕ} (hl : l ≠ 0) {x : M}
    (h : x ∈ Submodule.span ℂ (v '' {n | ∀ r, l ∣ n r})) {ν : I →₀ ℕ}
    (h' : x ∈ Submodule.span ℂ
      (v '' {n | C.wordWeight w n = (l • ν).mapRange (↑) Nat.cast_zero})) :
    x ∈ Submodule.span ℂ
      ((fun n => v (l • n)) '' {n | C.wordWeight w n = ν.mapRange (↑) Nat.cast_zero}) := by
  refine Submodule.span_mono ?_ (mem_span_image_inter hv h h')
  rintro _ ⟨n, ⟨hn, hn'⟩, rfl⟩
  choose m hm using hn
  obtain rfl : n = l • m := funext hm
  refine ⟨m, nsmul_right_injective hl ?_, rfl⟩
  exact (map_nsmul _ l m).symm.trans (hn'.trans (Finsupp.ext fun i => by simp))

/-- The monomial without factors. -/
private theorem specE_zero [DecidableEq I] {C : CartanDatum I} {q : ℂˣ} :
    specE (k := ℂ) C q w 0 = 1 := by
  simp [specE]

variable [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {P : HalfRMatrix G q}

/-- Combinations of words in the images of generators. -/
private theorem mem_span_words {g : I → Uq.deConciniKacSpecialization ℂ G.cartan q}
    {g' : I → Uq.latticeSpecialization ℂ G.weightDatum q} (hg : ∀ i, ofRootLattice _ (g i) = g' i)
    {κ : Type*} {v : κ → Uq.deConciniKacSpecialization ℂ G.cartan q} {s : Set κ} {ν : I →₀ ℕ}
    (h : Submodule.span ℂ (v '' s) = Submodule.span ℂ {u | ∃ l : List I,
      (l.map fun i => Finsupp.single i 1).sum = ν ∧ (l.map g).prod = u})
    {x : Uq.latticeSpecialization ℂ G.weightDatum q} (hx : x ∈ Submodule.span ℂ {u | ∃ l : List I,
      (l.map fun i => Finsupp.single i 1).sum = ν ∧ (l.map g').prod = u}) :
    x ∈ Submodule.span ℂ ((fun n => ofRootLattice G.weightDatum (v n)) '' s) := by
  have h1 := congrArg (Submodule.map (ofRootLattice G.weightDatum).toLinearMap) h
  rw [Submodule.map_span, Submodule.map_span, Set.image_image] at h1
  refine h1.ge (Submodule.span_mono ?_ hx)
  rintro _ ⟨l, hl, rfl⟩
  refine ⟨_, ⟨l, hl, rfl⟩, ?_⟩
  rw [AlgHom.toLinearMap_apply, map_list_prod, List.map_map]
  exact congrArg _ (List.map_congr_left fun i _ => hg i)

/-- Central combinations of words in generators. -/
private theorem mem_adjoin_inf_center {g : I → Uq.latticeSpecialization ℂ G.weightDatum q}
    {ν : I →₀ ℕ} {x : Uq.latticeSpecialization ℂ G.weightDatum q}
    (hx' : x ∈ Subalgebra.center ℂ (Uq.latticeSpecialization ℂ G.weightDatum q))
    (hx : x ∈ Submodule.span ℂ {u | ∃ l : List I,
      (l.map fun i => Finsupp.single i 1).sum = ν ∧ (l.map g).prod = u}) :
    x ∈ Subalgebra.toSubmodule (Algebra.adjoin ℂ (Set.range g) ⊓
      Subalgebra.center ℂ (Uq.latticeSpecialization ℂ G.weightDatum q)) := by
  rw [Subalgebra.mem_toSubmodule, Algebra.mem_inf]
  refine ⟨?_, hx'⟩
  rw [← Subalgebra.mem_toSubmodule]
  refine Submodule.span_le.2 ?_ hx
  rintro _ ⟨l, -, rfl⟩
  change (l.map g).prod ∈ Algebra.adjoin ℂ (Set.range g)
  refine list_prod_mem fun y hy => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
  exact Algebra.subset_adjoin ⟨i, rfl⟩

variable [DecidableEq I]

/-- The central elements of the dual basis in the `F_i`, in the root vectors. -/
theorem HalfRMatrix.f_mem_span_lowerPower (hq : G.IsFrobeniusOrder q)
    (hw : G.cartan.IsLongestWord w) {m : P.ι} (hm : m ∈ P.powers) {ν : I →₀ ℕ}
    (h : P.deg m = orderOf q • ν) :
    P.f m ∈ Submodule.span ℂ (lowerPower G q w ''
      {n | G.cartan.wordWeight w n = ν.mapRange (↑) Nat.cast_zero}) := by
  have hζ : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)
  have hg := Uq.isGoodValue_of_isPrimitiveRoot G.isFiniteType hq.one_lt hq.odd hq.coprime hζ
  have hR := injective_rootSum_weightDatum G
  have h1 := (Uq.linearIndependent_specF_mul_K_mul_specE G.isFiniteType hw hg _ hR).comp
    (fun n => (n, 0, 0)) fun _ _ h => congrArg (·.1) h
  simp only [Function.comp_def, Uq.latticeSpecialization.K_zero, mul_one, specE_zero, map_one] at h1
  refine mem_span_nsmul h1 (zero_lt_one.trans hq.one_lt).ne' ?_ ?_
  · exact (Uq.span_specF_powers G.isFiniteType hw hq.one_lt hq.odd hq.coprime hζ _ hR).ge
      (mem_adjoin_inf_center (P.f_mem_center m hm)
        ((P.span_f (orderOf q • ν)).le (Submodule.subset_span ⟨m, h, rfl⟩)))
  · exact mem_span_words Uq.latticeSpecialization.ofRootLattice_F
      (Uq.span_specF G.isFiniteType hw hg _) ((P.span_f _).le (Submodule.subset_span ⟨m, h, rfl⟩))

/-- The central elements of the dual basis in the `E_i`, in the root vectors. -/
theorem HalfRMatrix.e_mul_K_mem_span_raisePower (hq : G.IsFrobeniusOrder q)
    (hw : G.cartan.IsLongestWord w) {m : P.ι} (hm : m ∈ P.powers) {ν : I →₀ ℕ}
    (h : P.deg m = orderOf q • ν) :
    P.e m * Uq.latticeSpecialization.K ℂ _ q
        (-(orderOf q • Finsupp.linearCombination ℕ G.root ν)) ∈
      Submodule.span ℂ (raisePower G q w ''
        {n | G.cartan.wordWeight w n = ν.mapRange (↑) Nat.cast_zero}) := by
  have hζ : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)
  have hg := Uq.isGoodValue_of_isPrimitiveRoot G.isFiniteType hq.one_lt hq.odd hq.coprime hζ
  have hR := injective_rootSum_weightDatum G
  have h1 := (Uq.linearIndependent_specF_mul_K_mul_specE G.isFiniteType hw hg _ hR).comp
    (fun n => (0, 0, n)) fun _ _ h => congrArg (·.2.2) h
  simp only [Function.comp_def, Uq.latticeSpecialization.K_zero, mul_one, specF, specE_zero,
    map_one, one_mul] at h1
  have h2 := mem_span_nsmul h1 (zero_lt_one.trans hq.one_lt).ne'
    ((Uq.span_specE_powers G.isFiniteType hw hq.one_lt hq.odd hq.coprime hζ _ hR).ge
      (mem_adjoin_inf_center (P.e_mem_center m hm)
        ((P.span_e (orderOf q • ν)).le (Submodule.subset_span ⟨m, h, rfl⟩))))
    (mem_span_words Uq.latticeSpecialization.ofRootLattice_E
      (Uq.span_specE G.isFiniteType hw hg _) ((P.span_e _).le (Submodule.subset_span ⟨m, h, rfl⟩)))
  have h3 := Submodule.mem_map_of_mem (f := LinearMap.mulRight ℂ (Uq.latticeSpecialization.K ℂ _ q
    (-(orderOf q • Finsupp.linearCombination ℕ G.root ν)))) h2
  rw [Submodule.map_span, Set.image_image] at h3
  refine Submodule.span_mono ?_ h3
  rintro _ ⟨n, hn, rfl⟩
  have h4 : Uq.rootSum G.weightDatum (G.cartan.wordWeight w n) =
      Finsupp.linearCombination ℕ G.root ν := by
    rw [show G.cartan.wordWeight w n = _ from hn, rootSum_weightDatum,
      Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (by simp)]
    simp
  refine ⟨n, hn, ?_⟩
  rw [raisePower, map_nsmul, map_nsmul, h4]
  rfl

end StatementNotions.GenusOne

end
