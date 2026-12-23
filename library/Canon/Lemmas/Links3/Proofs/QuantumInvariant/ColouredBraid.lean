import Canon.Bridge.Proofs.Braid.Pure
import Canon.Lemmas.SharedLemmasB.Proofs.CartanFiniteType
import Canon.Lemmas.Export.Invariant.ColouredQuantumTrace
import Canon.Lemmas.Links3.Proofs.QuantumGroup.RMatrixRoot
import Canon.Lemmas.YangBaxter.PureTensor
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ColouredTypeOne

/-!
# The invariant of a closed braid coloured by modules of a quantum group

`Canon.LusztigSpecialisation.IsColouredInvariant` gives the Reshetikhin–Turaev number of the closure
of a braid whose strands carry modules of Lusztig's specialisation, and `Export.IsBraidQuantumTrace`
is the official number, for representations of the restricted quantum group.  The braid groups and
the quantum groups are isomorphic by isomorphisms that keep the generators, and along them the two
numbers agree, for every Cartan datum of finite type whose least symmetrizer divides the others, as
in every indecomposable one, and for all finite families of finite-dimensional modules of type one.

For the datum of type `A₁ × A₁` with the symmetrizers `2` and `3` the official number takes a root
of order `4` of the parameter and the one of the proofs a root of order `2`.

## Main results

* `isColouredInvariant_iff`: the two numbers agree.
* `not_isBraidQuantumTrace_twoThree`: an example where they do not.
-/

noncomputable section

open TensorProduct

namespace Published3.Links.ColouredBraid

section Coloured

open QuantumGroup RestrictedUq RMatrixRoot
open Canon (LusztigSpecialisation)
open Canon.LusztigSpecialisation (IsColouredInvariant colouredPivot exists_braidHom_rMatrixOperator
  rMatrixOperator isRMatrixAction_rMatrixOperator bijective_rMatrixOperator isTypeOne_pi)

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type} [Field k]
  [CharZero k] [Algebra ℚ k] {ζ s : kˣ} {w : List I} {J : Type} [Finite J] {V : J → Type}
  [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
  [∀ j, Module (LusztigSpecialisation C.toOther ζ) (V j)]
  [∀ j, IsScalarTower k (LusztigSpecialisation C.toOther ζ) (V j)]
  [∀ j, FiniteDimensional k (V j)]

omit [CharZero k] [Algebra ℚ k] in
/-- The two ways to let an operator act on two neighbouring factors of a tensor power agree. -/
theorem adjacentSite_eq_pairMap {M : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    {n : ℕ} (i : Fin (n - 1)) (X : Module.End k (M ⊗[k] M)) :
    YangBaxter.adjacentSite k M n i X =
      Canon.pairMap X (Canon.EnhancedYangBaxterOperator.left_ne_right i) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
    YangBaxter.adjacentSite_tprod, Canon.pairMap_tprod]
  refine LinearMap.congr_fun (YangBaxter.eq_insertTwo _ v _ fun x y => ?_).symm _
  rw [Canon.insertPair_tmul]
  rfl

omit [Fintype I] [DecidableEq I] [∀ j, FiniteDimensional k (V j)] in
/-- The weight projections of a product of modules. -/
theorem weightProj_otherRep_pi (hV : ∀ j, Canon.LusztigSpecialisation.IsTypeOne C.toOther ζ (V j))
    (x : I → ℤ) : weightProj (otherRep C ζ (∀ j, V j)) x =
      Export.ColouredBraid.diagonal fun j => weightProj (otherRep C ζ (V j)) x := by
  have hW := (isTypeOne_otherRep C ζ (∀ j, V j)).2 (isTypeOne_pi hV)
  refine LinearMap.ext fun u => funext fun j => ?_
  exact LinearMap.congr_fun (mem_intertwiningPairs.1 (weightProj_mem_intertwiningPairs hW
    ((isTypeOne_otherRep C ζ (V j)).2 (hV j)) (f := LinearMap.proj j) (fun a => rfl) x)) u

omit [∀ j, FiniteDimensional k (V j)] in
/-- The crossing of a family of modules is the R-matrix of their product. -/
theorem crossing_otherRep (hV : ∀ j, Canon.LusztigSpecialisation.IsTypeOne C.toOther ζ (V j)) :
    Export.ColouredBraid.crossing C s (fun j => otherRep C ζ (V j)) w =
      (TensorProduct.comm k _ _).toLinearMap ∘ₗ squareRMatrix C s (otherRep C ζ (∀ j, V j)) w := by
  have hP : (fun x : I → ℤ => Export.ColouredBraid.diagonal fun j =>
      weightProj (otherRep C ζ (V j)) x) = weightProj (otherRep C ζ (∀ j, V j)) :=
    funext fun x => (weightProj_otherRep_pi hV x).symm
  have h : Export.ColouredBraid.crossing C s (fun j => otherRep C ζ (V j)) w =
      Export.crossingMap (fun x y => ((s ^ Export.pairingExponent C x y : kˣ) : k))
        (fun i => ζ ^ C.d i) (otherRep C ζ (∀ j, V j)) (otherRep C ζ (∀ j, V j)) w := by
    simp only [Export.ColouredBraid.crossing]
    rw [hP]
    rfl
  rw [h]
  exact LinearMap.ext fun t =>
    ((TensorProduct.comm k (∀ j, V j) (∀ j, V j)).symm_apply_apply _).symm

omit [DecidableEq I] [Finite J] [∀ j, FiniteDimensional k (V j)] in
/-- The pivotal maps of a colour agree. -/
theorem pivot_otherRep (hC : C.IsFiniteType) (j : J) :
    Export.ColouredBraid.pivot C (fun j => otherRep C ζ (V j)) j =
      colouredPivot C.toOther ζ V j := by
  refine LinearMap.ext fun v => ?_
  simp only [Export.ColouredBraid.pivot, colouredPivot, LinearMap.comp_apply, otherRep_apply,
    otherEquiv_K, ← C.twoRho_toOther hC]
  rfl

/-- **The invariant of a coloured braid.**  For finite-dimensional modules `V j` of type one, a
scalar is the number of the coloured braid in the sense of the proofs exactly when it is the
official quantum trace of the braid in the same modules. -/
theorem isColouredInvariant_iff (hd : ∀ i, (⨅ j, C.d j) ∣ C.d i)
    (hV : ∀ j, Canon.LusztigSpecialisation.IsTypeOne C.toOther ζ (V j)) {n : ℕ}
    (β : Braid.BraidGroup n) (colour : Fin n → J) (x : k) :
    IsColouredInvariant C.toOther ζ s V (Bridge.Braid.groupEquiv n β) colour x ↔
      Export.IsBraidQuantumTrace C s (fun j => otherRep C ζ (V j)) β colour x := by
  have hW := isTypeOne_pi hV
  -- the number of the proofs is the quantum trace
  have key : ∀ {x : k},
      IsColouredInvariant C.toOther ζ s V (Bridge.Braid.groupEquiv n β) colour x →
        Export.IsBraidQuantumTrace C s (fun j => otherRep C ζ (V j)) β colour x := by
    rintro x ⟨hC, -, -, hcol, ⟨word, R, ρ, hR, hρ⟩, hx⟩
    have hC' := (FurtherNotions.isFiniteType_toOther_iff C).1 hC
    have hs : s ^ C.formDenominator = ζ := by
      rw [← weightDenominator_toOther hd]
      exact hR.1
    refine ⟨hs, fun p => ?_, hC', fun w hw => ?_⟩
    · rw [← hcol p, Braid.toPerm_groupEquiv]
    · have hw' := C.isLongestWord_toOther hw
      have hop := (isRMatrixAction_iff hd hw hs hW _).1
        (isRMatrixAction_rMatrixOperator hC hw' hW hW hR.1)
      have hcross := crossing_otherRep (s := s) (w := w) hV
      rw [← hop] at hcross
      have hu : IsUnit (Export.ColouredBraid.crossing C s (fun j => otherRep C ζ (V j)) w) := by
        rw [hcross]
        exact (Module.End.isUnit_iff _).2 ((TensorProduct.comm k _ _).bijective.comp
          (bijective_rMatrixOperator hC hw' hW hW))
      refine ⟨hu, fun L hL => ?_⟩
      obtain ⟨φ, hφ⟩ := exists_braidHom_rMatrixOperator hC hw' hR.1 hW n
      rw [Export.wordOperator_eq (φ := φ.comp (Bridge.Braid.groupEquiv n).toMonoidHom) hu
        (fun i => ?_) L, hL]
      · rw [hx w _ φ ⟨isRMatrixAction_rMatrixOperator hC hw' hW hW hR.1, hφ⟩]
        simp only [pivot_otherRep hC']
        rfl
      · rw [MonoidHom.comp_apply, hcross, adjacentSite_eq_pairMap, ← hφ]
        exact congrArg (fun b => (φ b).val) (Bridge.Braid.groupEquiv_σ i)
  refine ⟨key, fun hx => ?_⟩
  obtain ⟨hs, hcol, hC, h⟩ := id hx
  obtain ⟨y, hy⟩ := Canon.LusztigSpecialisation.exists_isColouredInvariant_of_isTypeOne
    (C.isFiniteType_toOther hC) (by rw [weightDenominator_toOther hd, hs]) hV
    (Bridge.Braid.groupEquiv n β) colour fun p => by rw [Braid.toPerm_groupEquiv, hcol]
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  obtain ⟨g, rfl⟩ := PresentedGroup.mk_surjective (Braid.artinRelators n) β
  obtain ⟨L, rfl⟩ := Quot.exists_rep g
  rwa [(h w hw).2 L rfl, ← ((key hy).2.2.2 w hw).2 L rfl]

open Published.Links.WeightDenominator in
/-- **An example where the two numbers differ.**  For the datum of type `A₁ × A₁` with the
symmetrizers `2` and `3` and the parameter `s ^ 2 ≠ 1`, a coloured braid has a number in the sense
of the proofs for the root `s`, and no official one. -/
theorem not_isBraidQuantumTrace_twoThree {s : kˣ} (hs : s ^ 2 ≠ 1)
    {V : J → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
    [∀ j, Module (LusztigSpecialisation twoThree.toOther (s ^ 2)) (V j)]
    [∀ j, IsScalarTower k (LusztigSpecialisation twoThree.toOther (s ^ 2)) (V j)]
    [∀ j, FiniteDimensional k (V j)]
    (hV : ∀ j, Canon.LusztigSpecialisation.IsTypeOne twoThree.toOther (s ^ 2) (V j)) {n : ℕ}
    (β : Braid.BraidGroup n) (colour : Fin n → J)
    (hβ : ∀ p, colour (Braid.BraidGroup.toPerm n β p) = colour p) :
    (∃ x, IsColouredInvariant twoThree.toOther (s ^ 2) s V (Bridge.Braid.groupEquiv n β) colour x) ∧
      ∀ x, ¬ Export.IsBraidQuantumTrace twoThree s (fun j => otherRep twoThree (s ^ 2) (V j)) β
        colour x := by
  have hC : twoThree.IsFiniteType := fun β hβ => by
    have h : twoThree.rootNorm β = 4 * β 0 ^ 2 + 6 * β 1 ^ 2 := by
      simp [CartanDatum.rootNorm, CartanDatum.form, CartanDatum.toWeight, CartanDatum.simpleRoot,
        twoThree, Fin.sum_univ_two, Matrix.ofNat_apply]
      ring
    rcases Fin.exists_fin_two.1 (Function.ne_iff.1 hβ) with hi | hi <;>
      linarith [sq_pos_of_ne_zero hi, sq_nonneg (β 0), sq_nonneg (β 1)]
  refine ⟨Canon.LusztigSpecialisation.exists_isColouredInvariant_of_isTypeOne
    (twoThree.isFiniteType_toOther hC) (congrArg (s ^ ·) denominators_twoThree.2) hV _ colour
    fun p => by rw [Braid.toPerm_groupEquiv, hβ], fun x hx => hs ?_⟩
  have h := hx.1
  rw [denominators_twoThree.1] at h
  exact mul_left_cancel (a := s ^ 2) (by rw [← pow_add, mul_one]; exact h)

end Coloured

end Published3.Links.ColouredBraid
