import Canon.Other.Proofs.Algebra.CompletedTensorPower
import Canon.Other.Proofs.Lemmas.Algebra.TensorLegs.Merge
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FormalWords
import Canon.Other.Proofs.QuantumInvariant.Hennings.BeadCalculus

/-!
# Words of beads in the legs of a tensor power

The pieces of strand of the bead calculus are given legs of a larger tensor power. There the
operations on words become products with elements on spare legs followed by joins of legs.

## Main definitions

* `Canon.LegMerge.joinLeg`: one leg written in front of another or behind it.
* `Canon.LegMerge.placeWords`: the products of the words in given legs.

## Main statements

* `Canon.LegMerge.placeWords_putLegs`, `placeWords_appendPiece`, `placeWords_joinPieces`: the
  operations of the bead calculus in the legs.
-/

open scoped TensorProduct
open Function

noncomputable section

namespace Canon.LegMerge

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {m N : ℕ}

variable (k A) in
/-- The leg `q` joined to the leg `p`: in front of it if `up`, behind it otherwise. -/
def joinLeg (up : Bool) (p q : Fin N) : (⨂[k] _ : Fin N, A) →ₗ[k] ⨂[k] _ : Fin N, A :=
  if up then legMerge k A p q ∘ₗ legMerge k A q p else legMerge k A p q

/-- The product of the letters of a word. -/
abbrev letters : TensorAlgebra k A →ₐ[k] A := TensorAlgebra.lift k LinearMap.id

variable (k A) in
/-- The products of the words of the pieces, each in its leg. -/
def placeWords (π : Fin m ↪ Fin N) :
    (⨂[k] _ : Fin m, TensorAlgebra k A) →ₗ[k] ⨂[k] _ : Fin N, A :=
  (placeLegs π).toLinearMap ∘ₗ PiTensorProduct.map fun _ ↦ letters.toLinearMap

/-- The factors of a join. -/
theorem joinLeg_tprod {p q : Fin N} (h : p ≠ q) (up : Bool) (f : Fin N → A) :
    joinLeg k A up p q (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k
        (update (update f p (if up then f q * f p else f p * f q)) q 1) := by
  cases up
  · simp [joinLeg, legMerge_tprod h, mergeFactors]
  · simp only [joinLeg, if_true, LinearMap.comp_apply, legMerge_tprod h.symm, legMerge_tprod h]
    congr 1
    funext j
    by_cases hq : j = q <;> by_cases hp : j = p <;> simp_all [mergeFactors_apply, h.symm]

/-- An elementary tensor placed in legs. -/
theorem placeLegs_tprod_extend (π : Fin m ↪ Fin N) (g : Fin m → A) :
    placeLegs π (PiTensorProduct.tprod k g) = PiTensorProduct.tprod k (extend π g 1) := by
  rw [placeLegs, tensorPowerLift, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod]
  simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply,
    AlgHom.toLinearMap_apply, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply]
  have e : (List.ofFn fun i ↦ PiTensorProduct.tprod k (Pi.mulSingle (π i) (g i) : Fin N → A)) =
      (List.ofFn fun i ↦ (Pi.mulSingle (π i) (g i) : Fin N → A)).map
        (PiTensorProduct.tprodMonoidHom k) := by
    rw [List.map_ofFn]
    rfl
  rw [e, ← map_list_prod]
  refine congrArg (PiTensorProduct.tprod k) (funext fun j ↦ ?_)
  rw [Pi.list_prod_apply, List.map_ofFn]
  by_cases hj : ∃ i, π i = j
  · obtain ⟨i₀, rfl⟩ := hj
    rw [π.injective.extend_apply]
    have h : ((fun f : Fin N → A ↦ f (π i₀)) ∘ fun i ↦ Pi.mulSingle (π i) (g i)) =
        Pi.mulSingle i₀ (g i₀) := by
      funext i
      rcases eq_or_ne i i₀ with rfl | hi
      · simp
      · simp [hi, π.injective.ne hi.symm]
    rw [h, FiniteType.EnvelopingPower.prod_ofFn_mulSingle]
  · rw [extend_apply' _ _ _ hj]
    refine List.prod_eq_one fun x hx ↦ ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    simp [show j ≠ π i from fun h ↦ hj ⟨i, h.symm⟩]

theorem placeWords_tprod (π : Fin m ↪ Fin N) (f : Fin m → TensorAlgebra k A) :
    placeWords k A π (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k (extend π (fun i ↦ letters (f i)) 1) := by
  simp [placeWords, placeLegs_tprod_extend]

/-- A bead on a piece is a bead on a spare leg, joined to it. -/
theorem placeWords_putBead (π : Fin m ↪ Fin N) (i : Fin m) {c : Fin N} (hc : ∀ j, π j ≠ c)
    (up : Bool) (b : TensorAlgebra k A) (x : ⨂[k] _ : Fin m, TensorAlgebra k A) :
    placeWords k A π (BeadCalculus.putBead k i up b x) =
      joinLeg k A up (π i) c (inLeg c (letters b) * placeWords k A π x) := by
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp [hx, hy, mul_add]
  | smul_tprod r f =>
    simp only [map_smul, mul_smul_comm]
    congr 1
    rw [BeadCalculus.putBead_tprod, placeWords_tprod, placeWords_tprod,
      PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
      PiTensorProduct.tprod_mul_tprod, joinLeg_tprod (hc i)]
    congr 1
    funext j
    by_cases hj : ∃ i', π i' = j
    · obtain ⟨i', rfl⟩ := hj
      rw [π.injective.extend_apply, update_of_ne (hc i')]
      rcases eq_or_ne i' i with rfl | hi
      · have e := extend_apply' (f := π) (fun l ↦ letters (f l)) (1 : Fin N → A) c
          fun ⟨l, hl⟩ ↦ hc l hl
        cases up <;> simp [hc i', π.injective.extend_apply, e]
      · simp [hi, hc i', π.injective.ne hi, π.injective.extend_apply]
    · rw [extend_apply' _ _ _ hj]
      rcases eq_or_ne j c with rfl | hjc
      · simp
      · have hji : j ≠ π i := fun h ↦ hj ⟨i, h.symm⟩
        simp [hjc, hji, extend_apply' _ _ _ hj]

/-- Joins pass elements that miss both legs on the left. -/
theorem joinLeg_inLeg_mul {p q c : Fin N} (h : p ≠ q) (hp : c ≠ p) (hq : c ≠ q) (up : Bool) (x : A)
    (z : ⨂[k] _ : Fin N, A) :
    joinLeg k A up p q (inLeg c x * z) = inLeg c x * joinLeg k A up p q z := by
  cases up
  · simpa [joinLeg] using legMerge_inLeg_mul h hq x z
  · simp only [joinLeg, if_true, LinearMap.comp_apply, legMerge_inLeg_mul h.symm hp,
      legMerge_inLeg_mul h hq]

variable (k A) in
/-- The two legs of a pair of letters as `leg` says, in two legs. -/
def pairWord (leg : Bool → A →ₗ[k] TensorAlgebra k A) (c c' : Fin N) (upi upj : Bool) :
    A ⊗[k] A →ₗ[k] ⨂[k] _ : Fin N, A :=
  TensorProduct.lift <| (LinearMap.mul k (⨂[k] _ : Fin N, A)).compl₁₂
    ((inLeg c).toLinearMap ∘ₗ letters.toLinearMap ∘ₗ leg upi)
    ((inLeg c').toLinearMap ∘ₗ letters.toLinearMap ∘ₗ leg upj)

/-- The legs of a crossing are beads on two spare legs, joined to the pieces. -/
theorem placeWords_putLegs (π : Fin m ↪ Fin N) (i j : Fin m) {c c' : Fin N}
    (hc : ∀ l, π l ≠ c) (hc' : ∀ l, π l ≠ c') (hcc : c ≠ c')
    (leg : Bool → A →ₗ[k] TensorAlgebra k A) (upi upj : Bool) (z : A ⊗[k] A)
    (x : ⨂[k] _ : Fin m, TensorAlgebra k A) :
    placeWords k A π (BeadCalculus.putLegs k leg i j upi upj z x) =
      joinLeg k A upi (π i) c (joinLeg k A upj (π j) c'
        (pairWord k A leg c c' upi upj z * placeWords k A π x)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, add_mul, ha, hb]
  | tmul a b =>
    simp only [BeadCalculus.putLegs, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
      LinearMap.comp_apply, LinearMap.mul_apply', Module.End.mul_apply, pairWord,
      AlgHom.toLinearMap_apply, mul_assoc]
    rw [placeWords_putBead π i hc, placeWords_putBead π j hc',
      joinLeg_inLeg_mul (hc' j) (hc j).symm hcc]

/-- A new piece is a bead on a spare leg. -/
theorem placeWords_appendPiece (π : Fin m ↪ Fin N) (π' : Fin (m + 1) ↪ Fin N)
    (h : ∀ i : Fin m, π' i.castSucc = π i) (w : TensorAlgebra k A)
    (x : ⨂[k] _ : Fin m, TensorAlgebra k A) :
    placeWords k A π' (BeadCalculus.appendPiece k w x) =
      inLeg (π' (Fin.last m)) (letters w) * placeWords k A π x := by
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp [hx, hy, mul_add]
  | smul_tprod r f =>
    simp only [map_smul, mul_smul_comm]
    congr 1
    rw [BeadCalculus.appendPiece_tprod, placeWords_tprod, placeWords_tprod,
      PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
      PiTensorProduct.tprod_mul_tprod]
    congr 1
    funext j
    by_cases hj : ∃ i, π' i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [π'.injective.extend_apply]
      induction i using Fin.lastCases with
      | last =>
        rw [Pi.mul_apply, extend_apply' (f := π) _ _ _ (fun ⟨l, hl⟩ ↦
          Fin.castSucc_ne_last l (π'.injective ((h l).trans hl)))]
        simp
      | cast i =>
        simp [h, π.injective.extend_apply, (h i) ▸ π'.injective.ne (Fin.castSucc_ne_last i)]
    · rw [extend_apply' _ _ _ hj, Pi.mul_apply,
        extend_apply' (f := π) _ _ _ (fun ⟨l, hl⟩ ↦ hj ⟨_, (h l).trans hl⟩)]
      simp [show j ≠ π' (Fin.last m) from fun e ↦ hj ⟨_, e.symm⟩]

/-- Two pieces joined at a maximum are their legs joined through the bead. -/
theorem placeWords_joinPieces (π : Fin (m + 1) ↪ Fin N) (π' : Fin m ↪ Fin N)
    (i j : Fin (m + 1)) (hij : i ≠ j) (h : ∀ l, π' l = π (j.succAbove l)) (up : Bool)
    (c : TensorAlgebra k A) (x : ⨂[k] _ : Fin (m + 1), TensorAlgebra k A) :
    placeWords k A π' (BeadCalculus.joinPieces k i j hij up c x) =
      joinLeg k A up (π i) (π j) (inLeg (π (if up then i else j)) (letters c) *
        placeWords k A π x) := by
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp [hx, hy, mul_add]
  | smul_tprod r f =>
    simp only [map_smul, mul_smul_comm]
    congr 1
    obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hij
    have ht : SlicedTangle.StrandTrace.absorb (j.succAbove t) j hij (j.succAbove t) = t := by
      simp [SlicedTangle.StrandTrace.absorb]
    have hπ : π (j.succAbove t) ≠ π j := π.injective.ne hij
    rw [BeadCalculus.joinPieces_tprod, ht, placeWords_tprod, placeWords_tprod,
      PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
      PiTensorProduct.tprod_mul_tprod, joinLeg_tprod hπ]
    congr 1
    funext l
    by_cases hl : ∃ s, π' s = l
    · obtain ⟨s, rfl⟩ := hl
      rw [π'.injective.extend_apply, h s, update_of_ne (π.injective.ne (Fin.succAbove_ne j s))]
      rcases eq_or_ne s t with rfl | hs
      · cases up <;> simp [π.injective.extend_apply, hπ, hπ.symm, mul_assoc]
      · have : π (j.succAbove s) ≠ π (j.succAbove t) :=
          π.injective.ne (Fin.succAbove_right_injective.ne hs)
        cases up <;> simp [hs, this, π.injective.extend_apply,
          π.injective.ne (Fin.succAbove_ne j s)]
    · rw [extend_apply' _ _ _ hl]
      by_cases hlj : l = π j
      · simp [hlj]
      · have hπl : ¬∃ a, π a = l := by
          rintro ⟨a, rfl⟩
          obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq (fun e : a = j ↦ hlj (by rw [e]))
          exact hl ⟨s, h s⟩
        have hne : ∀ a, l ≠ π a := fun a e ↦ hπl ⟨a, e.symm⟩
        simp [hne, extend_apply' _ _ _ hπl]

end Canon.LegMerge

end
