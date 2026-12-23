import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Coefficient
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Stable
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Transition
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The Bott–Samelson modules over the integers

When the two charts of every Bott–Samelson module cover modulo every prime, they cover over the
integers; then the modules over the integers are free, commute with every base change, and the
restrictions to a word without its first letter are surjective over every commutative ring.

## Main definitions

* `Canon.BottSamelson.latticeMap`: the map from the module over `ℤ` to the module over `R`.

## Main statements

* `Canon.BottSamelson.isBaseChange_latticeMap`: the modules commute with base change.
* `Canon.BottSamelson.exists_dropFirst_eq`: the restriction is surjective.
* `Canon.BottSamelson.finrank_weightPart_eq`: the rank in one weight does not depend on the ring.
-/

noncomputable section

open Finset MvPolynomial
open LaurentPolynomial (T)

namespace Canon.BottSamelson

variable {I : Type*} [DecidableEq I] (C : GeneralizedCartanMatrix I) (R : Type*) [CommRing R]
  (l : I → ℤ)

/-- The parts of an element with one value at a coroot lie in the module. -/
lemma torusShift_mem_laurentCoeffs {n : ℕ} (w : Fin n → I) (i : I) {f : MvPolynomial (Fin n) R}
    (hf : f ∈ bottSamelson C l w) :
    torusShift C w l i f ∈ laurentCoeffs (bottSamelson (R := R) C l w) := by
  classical
  refine mem_laurentCoeffs_iff.2 fun e => ?_
  let W := (f.support.filter fun m => e = -pairing C w l i m).image
    (Finsupp.weight (letterWeight w))
  have h : (torusShift C w l i f).coeff e =
      ∑ ν ∈ W, weightedHomogeneousComponent (letterWeight w) ν f := by
    ext m
    rw [coeff_torusShift, coeff_sum]
    simp only [coeff_weightedHomogeneousComponent, sum_ite_eq, W]
    by_cases hm : coeff m f = 0
    · simp [hm]
    refine if_congr ⟨fun he => mem_image.2 ⟨m, mem_filter.2 ⟨mem_support_iff.2 hm, he⟩, rfl⟩,
      fun he => ?_⟩ rfl rfl
    obtain ⟨m', hm', hw⟩ := mem_image.1 he
    rw [(mem_filter.1 hm').2, DividedPresentation.pairing_eq_stringWeight,
      DividedPresentation.pairing_eq_stringWeight, hw]
  rw [h]
  exact sum_mem fun ν _ => weightedHomogeneousComponent_mem_bottSamelson C l w hf ν

/-- The map of coordinate rings induced by `ℤ → R`. -/
def intMap (n : ℕ) : MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) R :=
  (MvPolynomial.map (Int.castRingHom R)).toIntAlgHom

lemma intMap_mem {n : ℕ} (w : Fin n → I) :
    ∀ f ∈ bottSamelson (R := ℤ) C l w, intMap R n f ∈ bottSamelson (R := R) C l w :=
  fun _ => map_mem_bottSamelson C l _ w

/-- The map from the module over `ℤ` to the module over `R`. -/
def latticeMap {n : ℕ} (w : Fin n → I) :
    bottSamelson (R := ℤ) C l w →ₗ[ℤ] bottSamelson (R := R) C l w :=
  chartCoeffMap (intMap R n) (intMap_mem C R l w)

instance finite_bottSamelson_int {n : ℕ} (w : Fin n → I) :
    Module.Finite ℤ (bottSamelson (R := ℤ) C l w) :=
  Module.Finite.iff_fg.2 (fg_bottSamelson C l w)

instance free_bottSamelson_int {n : ℕ} (w : Fin n → I) :
    Module.Free ℤ (bottSamelson (R := ℤ) C l w) :=
  Module.free_of_finite_type_torsion_free'

variable {C l}

/-- The two charts of the module of `w` and the colour `i` cover at `0` over `S`. -/
def Vanishes (S : Type*) [CommRing S] {n : ℕ} (C : GeneralizedCartanMatrix I) (l : I → ℤ)
    (w : Fin n → I) (i : I) : Prop :=
  ∀ B : ℕ, (∀ f ∈ bottSamelson (R := S) C l w, ∀ p, B ≤ p → dividedE C w l i p f = 0) →
    Covers (transition (R := S) C w l i B) (bottSamelson (R := S) C l w) 0

section step

variable {n : ℕ} {w : Fin n → I} (i : I)
  (hN : IsBaseChange R (latticeMap C R l w))

variable (C l w) in
/-- A bound above which the divided powers vanish on the module over `ℤ`. -/
def cutoff : ℕ :=
  (exists_totalDegree_le (R := ℤ) C l w).choose + 1

lemma dividedE_eq_zero_of_cutoff_le :
    ∀ f ∈ bottSamelson (R := ℤ) C l w, ∀ p, cutoff C l w ≤ p →
      dividedE C w l i p f = 0 :=
  fun _ hf _ hp => dividedE_eq_zero_of_lt C l (exists_totalDegree_le (R := ℤ) C l w).choose_spec
    (fun _ hg p => dividedE_mem_bottSamelson C l w hg i p) hp hf

include hN in
lemma dividedE_eq_zero_baseChange :
    ∀ f ∈ bottSamelson (R := R) C l w, ∀ p, cutoff C l w ≤ p →
      dividedE C w l i p f = 0 := by
  intro f hf p hp
  suffices ∀ g : bottSamelson (R := R) C l w, dividedE C w l i p g.1 = 0 from this ⟨f, hf⟩
  intro g
  induction g using hN.inductionOn with
  | zero => simp
  | tmul a =>
    change dividedE C w l i p (MvPolynomial.map _ a.1) = 0
    rw [← map_dividedE, dividedE_eq_zero_of_cutoff_le i _ a.2 p hp, map_zero]
  | smul r a ha => simp [ha]
  | add a b ha hb => simp [ha, hb]

/-- The transition preserves the Laurent polynomials over the module. -/
lemma transition_mem (B : ℕ) :
    ∀ P ∈ laurentCoeffs (bottSamelson (R := R) C l w),
      transition C w l i B P ∈ laurentCoeffs (bottSamelson (R := R) C l w) :=
  transition_mem_laurentCoeffs C l (fun _ hf p => dividedE_mem_bottSamelson C l w hf i p)
    fun _ hf => torusShift_mem_laurentCoeffs C R l w i hf

lemma mapRingHom_transition (B : ℕ) :
    ∀ P ∈ laurentCoeffs (bottSamelson (R := ℤ) C l w),
      AddMonoidAlgebra.mapRingHom ℤ (intMap R n).toRingHom (transition C w l i B P) =
        transition C w l i B (AddMonoidAlgebra.mapRingHom ℤ (intMap R n).toRingHom P) :=
  fun P _ => map_transition C w l (Int.castRingHom R) i B P

/-- The charts cover over `ℤ` if they cover modulo every prime. -/
lemma covers_int
    (hp : ∀ (p : ℕ) [Fact p.Prime], IsBaseChange (ZMod p) (latticeMap C (ZMod p) l w) ∧
      Vanishes (ZMod p) C l w i) :
    Covers (transition (R := ℤ) C w l i (cutoff C l w)) (bottSamelson (R := ℤ) C l w) 0 := by
  obtain ⟨D, hD⟩ := exists_covers_transition C l (B := cutoff C l w)
    (exists_totalDegree_le (R := ℤ) C l w).choose_spec (Nat.le_add_left 1 _)
    (fun _ hf p => dividedE_mem_bottSamelson C l w hf i p)
    fun _ hf => torusShift_mem_laurentCoeffs C ℤ l w i hf
  refine covers_zero_of_forall_prime (transition_mem ℤ i _) hD fun p _ => ?_
  exact surjective_baseChange_cech (intMap_mem C (ZMod p) l w) (hp p).1
    (mapRingHom_transition (ZMod p) i _) (transition_mem ℤ i _) (transition_mem (ZMod p) i _)
    ((hp p).2 _ (dividedE_eq_zero_baseChange (ZMod p) i (hp p).1))

end step

variable
  (hp : ∀ (p : ℕ) [Fact p.Prime] {n : ℕ} (w : Fin n → I) (i : I), Vanishes (ZMod p) C l w i)

/-- The module of the empty word is the ring. -/
def emptyWordEquiv (A : Type*) [CommRing A] (w : Fin 0 → I) :
    A ≃ₗ[A] bottSamelson (R := A) C l w :=
  (isEmptyAlgEquiv A (Fin 0)).symm.toLinearEquiv.trans
    (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ (bottSamelson_zero C l w).symm))

lemma isBaseChange_latticeMap_empty (S : Type*) [CommRing S] (w : Fin 0 → I) :
    IsBaseChange S (latticeMap C S l w) :=
  (IsBaseChange.iff_of_equiv_comm (emptyWordEquiv (C := C) (l := l) ℤ w)
    (emptyWordEquiv (C := C) (l := l) S w) (LinearMap.ext fun z => Subtype.ext
    (by simp [emptyWordEquiv, latticeMap, intMap, isEmptyAlgEquiv, Submodule.topEquiv]
        exact map_intCast _ z))).1
    (IsBaseChange.linearMap ℤ S)

include hp in
/-- The base change for a word follows from those for the word without its first letter. -/
lemma isBaseChange_latticeMap_step (S : Type*) [CommRing S] {n : ℕ} (w : Fin (n + 1) → I)
    (hN : IsBaseChange S (latticeMap C S l (Fin.tail w)))
    (hNp : ∀ (p : ℕ) [Fact p.Prime],
      IsBaseChange (ZMod p) (latticeMap C (ZMod p) l (Fin.tail w))) :
    IsBaseChange S (latticeMap C S l w) := by
  let u := Fin.tail w
  have hB := dividedE_eq_zero_of_cutoff_le (C := C) (l := l) (w := u) (w 0)
  have hB' := dividedE_eq_zero_baseChange S (w 0) hN
  have hφ := transition_mem (C := C) (l := l) (w := u) ℤ (w 0) (cutoff C l u)
  have hφ' := transition_mem (C := C) (l := l) (w := u) S (w 0) (cutoff C l u)
  have hcov := covers_int (w 0) fun p _ => ⟨hNp p, hp p u (w 0)⟩
  refine (IsBaseChange.iff_of_equiv_comm (chartSectionsEquiv C l hB hφ)
    (chartSectionsEquiv C l hB' hφ') (LinearMap.ext fun P => ?_)).2
    (hcov.isBaseChange_chartSectionsMap (hφ := hφ) (intMap_mem C S l u) hN
      (mapRingHom_transition S (w 0) _) hφ')
  refine Subtype.ext (LaurentPolynomial.ext fun a => ?_)
  change (AddMonoidAlgebra.mapRingHom ℤ _ (firstChart P.1)).coeff a =
    (firstChart (intMap S (n + 1) P.1)).coeff a
  rw [AddMonoidAlgebra.coeff_mapRingHom]
  rcases le_or_gt 0 a with ha | ha
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    rw [coeff_firstChart, coeff_firstChart]
    exact map_coeffFirst _ k P.1
  · rw [firstChart_eq_sum (Nat.lt_succ_self _), firstChart_eq_sum (Nat.lt_succ_self _)]
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply, coeff_C_mul_T]
    rw [sum_eq_zero (fun k _ => if_neg (by omega)), map_zero,
      sum_eq_zero (fun k _ => if_neg (by omega))]

include hp in
lemma isBaseChange_latticeMap_zmod : ∀ {n : ℕ} (w : Fin n → I) (p : ℕ) [Fact p.Prime],
    IsBaseChange (ZMod p) (latticeMap C (ZMod p) l w)
  | 0, w, p, _ => isBaseChange_latticeMap_empty (ZMod p) w
  | _ + 1, w, p, _ => isBaseChange_latticeMap_step hp (ZMod p) w
      (isBaseChange_latticeMap_zmod (Fin.tail w) p)
      fun q _ => isBaseChange_latticeMap_zmod (Fin.tail w) q

include hp in
/-- The Bott–Samelson modules commute with base change from `ℤ`. -/
theorem isBaseChange_latticeMap (S : Type*) [CommRing S] : ∀ {n : ℕ} (w : Fin n → I),
    IsBaseChange S (latticeMap C S l w)
  | 0, w => isBaseChange_latticeMap_empty S w
  | _ + 1, w => isBaseChange_latticeMap_step hp S w
      (isBaseChange_latticeMap S (Fin.tail w))
      fun p _ => isBaseChange_latticeMap_zmod hp (Fin.tail w) p

include hp in
/-- The restriction to the word without its first letter is surjective over every ring. -/
theorem exists_dropFirst_eq (S : Type*) [CommRing S] {n : ℕ} (w : Fin (n + 1) → I)
    {Q : MvPolynomial (Fin n) S} (hQ : Q ∈ bottSamelson C l (Fin.tail w)) :
    ∃ P ∈ bottSamelson C l w, dropFirst P = Q := by
  let u := Fin.tail w
  have hN := isBaseChange_latticeMap hp S u
  have hB' := dividedE_eq_zero_baseChange S (w 0) hN
  have hφ' := transition_mem (C := C) (l := l) (w := u) S (w 0) (cutoff C l u)
  have hcov := (covers_int (w 0) fun p _ =>
    ⟨isBaseChange_latticeMap_zmod hp u p, hp p u (w 0)⟩).baseChange
      (hφ := transition_mem ℤ (w 0) _) (intMap_mem C S l u) hN
      (mapRingHom_transition S (w 0) _) hφ'
  obtain ⟨L, hL, hL0, hL'⟩ := hcov.exists_section hQ
    (hφ' _ (by simpa using C_mul_T_mem_laurentCoeffs hQ 0))
  obtain ⟨P, hP⟩ := exists_firstChart_eq hL
  refine ⟨P, (mem_bottSamelson_iff_mem_chartSections C l hB' hφ').2
    (hP ▸ mem_chartSections.2 ⟨hL, hL'⟩), ?_⟩
  rw [dropFirst_eq_coeffFirst, ← coeff_firstChart, hP]
  exact hL0

variable (C l) in
/-- The elements of weight `ν` of the module of a word. -/
def weightPart (S : Type*) [CommRing S] {n : ℕ} (w : Fin n → I) (ν : I →₀ ℕ) :
    Submodule S (MvPolynomial (Fin n) S) :=
  bottSamelson C l w ⊓ weightedHomogeneousSubmodule S (letterWeight w) ν

lemma intMap_mem_weightPart (S : Type*) [CommRing S] {n : ℕ} (w : Fin n → I) (ν : I →₀ ℕ) :
    ∀ f ∈ weightPart C l ℤ w ν, intMap S n f ∈ weightPart C l S w ν := fun f hf =>
  ⟨intMap_mem C S l w f hf.1, fun m hm => hf.2 fun h => hm (by
    change coeff m (MvPolynomial.map (Int.castRingHom S) f) = 0
    rw [coeff_map, h, map_zero])⟩

variable (C l) in
/-- The projection to the elements of weight `ν`. -/
def weightPartProj (S : Type*) [CommRing S] {n : ℕ} (w : Fin n → I) (ν : I →₀ ℕ) :
    bottSamelson (R := S) C l w →ₗ[S] weightPart C l S w ν :=
  ((weightedHomogeneousComponent (letterWeight w) ν).comp
    (bottSamelson (R := S) C l w).subtype).codRestrict _ fun P =>
      ⟨weightedHomogeneousComponent_mem_bottSamelson C l w P.2 ν,
        weightedHomogeneousComponent_isWeightedHomogeneous ν P.1⟩

include hp in
/-- The pieces of one weight commute with base change from `ℤ`. -/
theorem isBaseChange_weightPart (S : Type*) [CommRing S] {n : ℕ} (w : Fin n → I) (ν : I →₀ ℕ) :
    IsBaseChange S
      (chartCoeffMap (intMap S n) (intMap_mem_weightPart (C := C) (l := l) S w ν)) := by
  classical
  refine IsBaseChange.of_retract (isBaseChange_latticeMap hp S w)
    (s := Submodule.inclusion (inf_le_left : weightPart C l ℤ w ν ≤ bottSamelson C l w))
    (r := weightPartProj C l ℤ w ν)
    (s' := Submodule.inclusion (inf_le_left : weightPart C l S w ν ≤ bottSamelson C l w))
    (r' := weightPartProj C l S w ν)
    (fun a => Subtype.ext ?_) (fun a => Subtype.ext ?_)
    (fun _ => rfl) fun P => Subtype.ext (MvPolynomial.ext _ _ fun m => ?_)
  · exact IsWeightedHomogeneous.weightedHomogeneousComponent_same a.2.2
  · exact IsWeightedHomogeneous.weightedHomogeneousComponent_same a.2.2
  · change coeff m (weightedHomogeneousComponent _ ν (MvPolynomial.map _ P.1)) =
      coeff m (MvPolynomial.map _ (weightedHomogeneousComponent _ ν P.1))
    rw [coeff_map, coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent,
      coeff_map]
    split_ifs <;> simp

instance finite_weightPart_int {n : ℕ} (w : Fin n → I) (ν : I →₀ ℕ) :
    Module.Finite ℤ (weightPart C l ℤ w ν) :=
  Module.Finite.iff_fg.2 ((fg_bottSamelson C l w).of_le inf_le_left)

include hp in
/-- The rank in one weight does not depend on the ring. -/
theorem finrank_weightPart_eq (S T : Type*) [CommRing S] [Nontrivial S] [CommRing T] [Nontrivial T]
    {n : ℕ} (w : Fin n → I) (ν : I →₀ ℕ) :
    Module.finrank S (weightPart C l S w ν) = Module.finrank T (weightPart C l T w ν) := by
  have : Module.Free ℤ (weightPart C l ℤ w ν) := Module.free_of_finite_type_torsion_free'
  rw [(isBaseChange_weightPart hp S w ν).finrank_eq_of_free,
    (isBaseChange_weightPart hp T w ν).finrank_eq_of_free]

/-- The weight piece of the module, read inside the module. -/
lemma finrank_comap_weight_eq (S : Type*) [CommRing S] {n : ℕ} (w : Fin n → I) (ν : I →₀ ℕ) :
    Module.finrank S ((weightedHomogeneousSubmodule S (letterWeight w) ν).comap
        (bottSamelson (R := S) C l w).subtype) = Module.finrank S (weightPart C l S w ν) := by
  rw [weightPart, ← Submodule.map_comap_subtype]
  exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq

end Canon.BottSamelson

end
