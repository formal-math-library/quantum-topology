import Canon.Lemmas.Soergel.MellitEvaluation
import Canon.Lemmas.Soergel.MellitResolution

/-!
# `Ext` by alternating maps

Let `M` be a complex of graded bimodules over the polynomial ring.  The group `Ext` of the
polynomial ring by the balanced part of a term of `M`, over the tensor product of the polynomial
ring with itself over `k[x_1 + … + x_n]`, is the cohomology of the complex of alternating maps from
the space `V = ⊕ k e_i / ∑ e_i` to this part: on the basis `e_1, …, e_{n-1}` of `V` an alternating
map becomes a cochain of the Koszul resolution.

## Main definitions

* `Soergel.BimoduleComplex.mellitExtEquiv M a j b`: the isomorphism of the cohomology of the complex
  of alternating maps with the group `Ext`.

## Main results

* `Soergel.BimoduleComplex.mellitExtMap_mellitExtEquiv`: it is compatible with the maps that
  the differential of `M` induces.
-/

open MvPolynomial TensorProduct CategoryTheory Abelian GradedModuleCatB IsKoszulResolved

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) {a j b : ℤ}

/-- The difference of the two copies of a variable acts by `m ↦ x_i m - m x_i`. -/
theorem coe_mellitDifference_smul (i : Fin (n - 1)) (m : M.mellitTerm b) :
    (mellitDifference k i • m).1 = M.theta (SumTensor.firstVar i) m.1 := by
  have h : M.balancedAction b (mellitDifference k i) =
      M.balancedAction b (X (SumTensor.firstVar i) ⊗ₜ 1 : SumTensor k n) -
        M.balancedAction b (1 ⊗ₜ X (SumTensor.firstVar i) : SumTensor k n) :=
    map_sub (M.balancedAction b) _ _
  refine (congrArg (fun g : Module.End k (M.balancedTerm b) => (g m : M.carrier)) h).trans ?_
  change lact M (X _) (ract M 1 m.1) - lact M 1 (ract M (X _) m.1) = _
  simp [lact, ract, theta]

/-- The constants act on the terms as the elements of the ground ring. -/
theorem coe_algebraMap_smul (c : k) (m : M.mellitTerm b) :
    (algebraMap k (MellitRing k n) c • m).1 = c • m.1 := by
  change lact M (algebraMap k _ c) (ract M 1 m.1) = c • m.1
  rw [map_one, Module.End.one_apply, algebraMap_eq, lact_C]

/-- The term of `M` in homological degree `b` with the internal degree `a` moved to zero. -/
abbrev shiftedTerm (a b : ℤ) : GradedModuleCatB (mellitRingPiece k n) :=
  (M.mellitTerm b)⟦-a⟧

/-- The Koszul differential of a family of elements of a term of `M`. -/
theorem coe_koszulWedge_operator (φ : Finset (Fin (n - 1)) → M.shiftedTerm a b)
    (I : Finset (Fin (n - 1))) :
    (koszulWedge (operator (mellitDifference k) (M.shiftedTerm a b)) φ I).1 =
      ∑ i ∈ I, koszulSign I i • M.theta (SumTensor.firstVar i) (φ (I.erase i)).1 := by
  refine (congrArg Subtype.val (koszulWedge_apply _ φ I)).trans
    ((map_sum (M.balancedTerm b).subtype _ I).trans ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (koszulSign I i • ·) (M.coe_mellitDifference_smul i (φ (I.erase i)))

section Family

variable {φ : M.MellitCochains} (hφ : φ ∈ M.mellitCochain a j b)

/-- The values of a cochain on the basis of Mellit's space, as elements of the term. -/
def mellitFamily (I : Finset (Fin (n - 1))) : M.shiftedTerm a b :=
  ⟨M.mellitEval φ I, Submodule.mem_iSup_of_mem (a + 2 * j) ⟨(hφ I.card).1 _, Subtype.property _⟩⟩

/-- The Koszul differential of the values of a cochain. -/
theorem coe_koszulWedge_mellitFamily (I : Finset (Fin (n - 1))) :
    (koszulWedge (operator (mellitDifference k) (M.shiftedTerm a b)) (M.mellitFamily hφ) I).1 =
      M.mellitEval (M.mellitD φ) I :=
  (M.coe_koszulWedge_operator _ I).trans (M.mellitEval_mellitD_apply φ I).symm

/-- The values of a cochain vanish at the sets whose number of elements is not its degree. -/
theorem mellitFamily_of_ne {I : Finset (Fin (n - 1))} (hI : (I.card : ℤ) ≠ j) :
    M.mellitFamily hφ I = 0 :=
  Subtype.ext <| congrArg (fun ψ : mellitSpace k n [⋀^Fin I.card]→ₗ[k] M.balancedPart =>
    (ψ fun q => mellitBasis k n (I.orderEmbOfFin rfl q) : M.carrier)) ((hφ I.card).2 hI)

/-- The values of a cochain are homogeneous. -/
theorem mellitFamily_mem (I : Finset (Fin (n - 1))) :
    M.mellitFamily hφ I ∈ (M.shiftedTerm a b).deg (I.card * 2) := by
  by_cases hI : (I.card : ℤ) = j
  · subst hI
    change M.mellitEval φ I ∈ M.piece (I.card * 2 - -a) b ∧ M.mellitEval φ I ∈ M.balancedPart
    rw [sub_neg_eq_add, add_comm, mul_comm]
    exact ⟨(hφ I.card).1 _, Subtype.property _⟩
  · rw [mellitFamily_of_ne M hφ hI]
    exact zero_mem _

/-- The values of a cocycle are a Koszul cocycle. -/
theorem koszulWedge_mellitFamily (h : M.mellitD φ = 0) :
    koszulWedge (operator (mellitDifference k) (M.shiftedTerm a b)) (M.mellitFamily hφ) = 0 :=
  funext fun I => Subtype.ext ((M.coe_koszulWedge_mellitFamily hφ I).trans (by
    rw [h, map_zero]
    rfl))

end Family

/-- A family of homogeneous elements indexed by the sets of `j` basis vectors consists of the values
of a cochain. -/
theorem exists_mellitFamily_eq {ψ : Finset (Fin (n - 1)) → M.shiftedTerm a b}
    (hψ : ∀ I, (I.card : ℤ) = j → ψ I ∈ (M.shiftedTerm a b).deg (I.card * 2))
    (hs : ∀ I, (I.card : ℤ) ≠ j → ψ I = 0) :
    ∃ (φ : M.MellitCochains) (hφ : φ ∈ M.mellitCochain a j b), M.mellitFamily hφ = ψ := by
  obtain ⟨φ, hφ⟩ := M.exists_mellitEval_eq (ψ := fun I => (ψ I).1)
    fun I => M.balancedTerm_le b (ψ I).2
  refine ⟨φ, (M.mellitEval_mem_hochschildCochain_iff φ a j b).1 fun I => ?_,
    funext fun I => Subtype.ext (congrFun hφ I)⟩
  rw [hφ]
  by_cases hI : (I.card : ℤ) = j
  · have h : (ψ I).1 ∈ M.piece (I.card * 2 - -a) b := (hψ I hI).1
    rw [sub_neg_eq_add, add_comm, mul_comm, hI] at h
    exact ⟨h, fun h' => absurd hI h'⟩
  · have h : (ψ I).1 = 0 := congrArg Subtype.val (hs I hI)
    refine ⟨?_, fun _ => h⟩
    change (ψ I).1 ∈ M.piece (a + 2 * j) b
    exact h ▸ zero_mem _

attribute [local instance] GradedModuleCatB.hasExt

variable (a j b)

/-- The class in `Ext` of a cocycle. -/
def mellitClass : M.mellitCocycle a j b →ₗ[k]
    Ext.{0} ((regular k n).mellitTerm 0) (M.shiftedTerm a b) j.toNat where
  toFun φ := (isKoszulResolved_mellitUnit k n).extClass j.toNat (M.mellitFamily φ.2.1)
    (fun I hI => hI ▸ M.mellitFamily_mem φ.2.1 I) (M.koszulWedge_mellitFamily φ.2.1 φ.2.2)
  map_add' φ ψ := (isKoszulResolved_mellitUnit k n).extClass_add
    (fun I hI => hI ▸ M.mellitFamily_mem φ.2.1 I) (M.koszulWedge_mellitFamily φ.2.1 φ.2.2)
    (fun I hI => hI ▸ M.mellitFamily_mem ψ.2.1 I) (M.koszulWedge_mellitFamily ψ.2.1 ψ.2.2)
  map_smul' c φ := (isKoszulResolved_mellitUnit k n).extClass_smul c
    (fun I hI => hI ▸ M.mellitFamily_mem φ.2.1 I) (M.koszulWedge_mellitFamily φ.2.1 φ.2.2)
    (fun I hI => hI ▸ M.mellitFamily_mem (c • φ).2.1 I)
    (M.koszulWedge_mellitFamily (c • φ).2.1 (c • φ).2.2)
    fun I => Subtype.ext (M.coe_algebraMap_smul c (M.mellitFamily φ.2.1 I)).symm

/-- The class of a cocycle vanishes exactly when it is a coboundary. -/
theorem ker_mellitClass : LinearMap.ker (M.mellitClass a j b) =
    (M.mellitCoboundary a j b).submoduleOf (M.mellitCocycle a j b) := by
  ext φ
  refine ((isKoszulResolved_mellitUnit k n).extClass_eq_zero_iff
    (fun I hI => hI ▸ M.mellitFamily_mem φ.2.1 I) (M.koszulWedge_mellitFamily φ.2.1 φ.2.2)
    fun I hI => M.mellitFamily_of_ne φ.2.1 (by lia)).trans ⟨?_, ?_⟩
  · rintro ⟨ψ, hψ, hs, h⟩
    obtain ⟨χ, hχ, rfl⟩ := M.exists_mellitFamily_eq (j := j - 1) (ψ := ψ)
      (fun I hI => hψ I (by lia)) fun I hI => hs I (by lia)
    refine ⟨χ, hχ, M.mellitEval_injective (funext fun I => ?_)⟩
    rw [← M.coe_koszulWedge_mellitFamily hχ, h]
    rfl
  · rintro ⟨χ, hχ, h⟩
    exact ⟨M.mellitFamily hχ, fun I _ => M.mellitFamily_mem hχ I,
      fun I hI => M.mellitFamily_of_ne hχ (by lia),
      funext fun I => Subtype.ext ((M.coe_koszulWedge_mellitFamily hχ I).trans (by rw [h]; rfl))⟩

/-- In nonnegative degrees every class in `Ext` is the class of a cocycle. -/
theorem mellitClass_surjective (hj : 0 ≤ j) : Function.Surjective (M.mellitClass a j b) := by
  intro x
  obtain ⟨ψ, hψ, h0, hs, rfl⟩ := (isKoszulResolved_mellitUnit k n).extClass_surjective x
  obtain ⟨φ, hφ, rfl⟩ := M.exists_mellitFamily_eq (j := j) (ψ := ψ)
    (fun I hI => by
      have hI' : I.card = j.toNat := by lia
      exact hI' ▸ hψ I hI') fun I hI => hs I (by lia)
  refine ⟨⟨φ, hφ, M.mellitEval_injective (funext fun I => ?_)⟩, rfl⟩
  rw [← M.coe_koszulWedge_mellitFamily hφ, h0, map_zero]
  rfl

/-- In negative degrees the classes of the cocycles vanish. -/
theorem mellitClass_of_neg (hj : j < 0) : M.mellitClass a j b = 0 :=
  LinearMap.ext fun φ => ((isKoszulResolved_mellitUnit k n).extClass_eq_zero_iff
    (fun I hI => hI ▸ M.mellitFamily_mem φ.2.1 I) (M.koszulWedge_mellitFamily φ.2.1 φ.2.2)
    fun I hI => M.mellitFamily_of_ne φ.2.1 (by lia)).2
      ⟨0, fun _ _ => zero_mem _, fun _ _ => rfl, (map_zero _).trans
        (funext fun I => (M.mellitFamily_of_ne φ.2.1 (by lia)).symm)⟩

/-- The classes of the cocycles are all of `Ext` in nonnegative degrees, and zero in negative
ones. -/
theorem range_mellitClass : LinearMap.range (M.mellitClass a j b) = if 0 ≤ j then ⊤ else ⊥ := by
  split_ifs with hj
  · exact LinearMap.range_eq_top.2 (M.mellitClass_surjective a j b hj)
  · rw [M.mellitClass_of_neg a j b (not_le.1 hj), LinearMap.range_zero]

/-- The cohomology of the complex of alternating maps is the group `Ext`. -/
def mellitExtEquiv : M.mellitHochschildCohomology a j b ≃ₗ[k] M.mellitExt a j b :=
  (Submodule.quotEquivOfEq _ _ (M.ker_mellitClass a j b).symm).trans
    ((M.mellitClass a j b).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (M.range_mellitClass a j b)))

/-- The isomorphism is compatible with the maps that the differential of `M` induces. -/
theorem mellitExtMap_mellitExtEquiv (b' : ℤ) (h : b + 1 = b')
    (x : M.mellitHochschildCohomology a j b) :
    M.mellitExtMap a j b b' h (M.mellitExtEquiv a j b x) =
      M.mellitExtEquiv a j b' (M.mellitHochschildMap a j b b' h x) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h' := M.mellitCompD_mem_mellitCocycle a j b b' h φ.1 φ.2
  exact Subtype.ext ((isKoszulResolved_mellitUnit k n).extClass_comp_mk₀
    ((CategoryTheory.shiftFunctor _ (-a)).map (M.mellitTermD b b' h))
    (fun I hI => hI ▸ M.mellitFamily_mem φ.2.1 I)
    (M.koszulWedge_mellitFamily φ.2.1 φ.2.2) (fun I hI => hI ▸ M.mellitFamily_mem h'.1 I)
    (M.koszulWedge_mellitFamily h'.1 h'.2) fun I => rfl)

end BimoduleComplex

end Soergel
