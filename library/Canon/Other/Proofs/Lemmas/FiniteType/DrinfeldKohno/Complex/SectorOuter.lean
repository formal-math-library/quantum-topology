import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.ColourPart
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.SectorColouring
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.SectorStabilisers

/-!
# Stabilisers and colours of a sector between rows of tokens

Between the highest vectors of the fixed strand and two rows of tokens, the colours of these
places, the sum of the colours at the middle places and the sum over the colourings of a sector of
their products are stabilisers. So a vector of the classical sector has the colour of the fixed
strand at the first place and is a sum over the other colours at every other one, and the words of
the prefixes fix it.

## Main results

* `Canon.FiniteType.KZ.isSectorStabiliser_left`, `Canon.FiniteType.KZ.isSectorStabiliser_right`
* `Canon.FiniteType.KZ.isSectorStabiliser_colourPart`
* `Canon.FiniteType.KZ.colourAt_apply_of_mem_classicalSector`
* `Canon.FiniteType.KZ.isSectorStabiliser_lower`, `Canon.FiniteType.KZ.prefixWord_upper`
-/

open scoped TensorProduct
open Function

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.KZ

open SerreAlgebra WeightRepresentation

variable {I : Type} [DecidableEq I] {D : CartanDatum I} {Y V : Type} [AddCommGroup Y] [Module ℂ Y]
  [LieRingModule (D.lieAlgebra ℂ) Y] [LieModule ℂ (D.lieAlgebra ℂ) Y] [AddCommGroup V] [Module ℂ V]
  {R : Type} [Fintype R] {n : ℕ} {ι : V →ₗ[ℂ] Y}
  {Q : Module.End ℂ (⨂[ℂ] _ : Fin n, V)} {top : Option R → Y} {tok : I → R} {η : List I}

/-- The middle places. -/
def middleFamily (A : Fin n → Module.End ℂ Y) (a : Fin (η.length + 1 + n + η.length)) :
    Module.End ℂ Y :=
  if h : η.length + 1 ≤ (a : ℕ) ∧ (a : ℕ) < η.length + 1 + n then
    A ⟨a - (η.length + 1), by omega⟩
  else 1

omit [DecidableEq I] [LieRingModule (D.lieAlgebra ℂ) Y] in
/-- The family at a middle place. -/
theorem middleFamily_midPlace (A : Fin n → Module.End ℂ Y) (j : Fin n) :
    middleFamily (η := η) A (midPlace (η.length + 1) η.length j) = A j := by
  have h : η.length + 1 ≤ (midPlace (η.length + 1) η.length j : ℕ) ∧
      (midPlace (η.length + 1) η.length j : ℕ) < η.length + 1 + n := by simp [midPlace]
  rw [middleFamily, dif_pos h]
  exact congrArg A (Fin.ext (by simp [midPlace]))

omit [DecidableEq I] [LieRingModule (D.lieAlgebra ℂ) Y] in
/-- A middle exchange permutes the middle family. -/
theorem middleFamily_placeSwap (A : Fin n → Module.End ℂ Y) {i : Fin (n - 1)}
    {i' : Fin (η.length + 1 + n + η.length - 1)}
    (h : (i' : ℕ) = η.length + 1 + i) (a : Fin (η.length + 1 + n + η.length)) :
    middleFamily A (placeSwap i' a) = middleFamily (fun j => A (placeSwap i j)) a := by
  have hl : BraidGroup.left i' = midPlace (η.length + 1) η.length (BraidGroup.left i) :=
    Fin.ext (by simp [BraidGroup.left, midPlace, h])
  have hr : BraidGroup.right i' = midPlace (η.length + 1) η.length (BraidGroup.right i) :=
    Fin.ext (by simp [BraidGroup.right, midPlace, h]; omega)
  by_cases ha : η.length + 1 ≤ (a : ℕ) ∧ (a : ℕ) < η.length + 1 + n
  · obtain ⟨j, rfl⟩ : ∃ j, midPlace (η.length + 1) η.length j = a :=
      ⟨⟨a - (η.length + 1), by omega⟩, Fin.ext (by simp [midPlace]; omega)⟩
    simp only [placeSwap, hl, hr, midPlace_injective.swap_apply, middleFamily_midPlace]
  · have hne : ∀ j : Fin n, a ≠ midPlace (η.length + 1) η.length j := fun j e =>
      ha (by subst e; simp [midPlace])
    simp only [placeSwap, hl, hr, Equiv.swap_apply_of_ne_of_ne (hne _) (hne _)]
    rw [middleFamily, middleFamily, dif_neg ha, dif_neg ha]

omit [DecidableEq I] [LieRingModule (D.lieAlgebra ℂ) Y] in
/-- The middle family on an inserted tensor. -/
theorem map_middleFamily_middleInsert {A : Fin n → Module.End ℂ Y} {A' : Fin n → Module.End ℂ V}
    (h : ∀ j v, A j (ι v) = ι (A' j v)) (c : ⨂[ℂ] _ : Fin η.length, Y)
    (x : ⨂[ℂ] _ : Fin (η.length + 1), Y) (u : ⨂[ℂ] _ : Fin n, V) :
    PiTensorProduct.map (middleFamily A) (middleInsert ι c (x ⊗ₜ u)) =
      middleInsert ι c (x ⊗ₜ PiTensorProduct.map A' u) :=
  map_middleInsert (fun a => dif_neg (by simp; omega)) (fun a => dif_neg (by simp))
    (fun j => LinearMap.ext fun v => by simp [middleFamily_midPlace, h]) c x u

omit [Fintype R] in
/-- An equivariant operator that fixes the highest vector of its place in the first block is a
stabiliser. -/
theorem isSectorStabiliser_left {A : Module.End ℂ Y}
    (hA : ∀ (x : D.lieAlgebra ℂ) y, A ⁅x, y⁆ = ⁅x, A y⁆) {a : Fin (η.length + 1)}
    (h : A (top (strandColour tok η a)) = top (strandColour tok η a)) :
    IsSectorStabiliser D ι Q (topTensor top (strandColour tok η))
      (topTensor top (tokenColour tok η))
      (colourAt (η.length + 1 + n + η.length) A a) :=
  isSectorStabiliser_colourAt hA (Or.inl a.isLt) fun u => by
    rw [show (a : ℕ) = (Fin.castAdd η.length (Fin.castAdd n a) : Fin (η.length + 1 + n + η.length))
        from rfl,
      colourAt_eq_placeEnd, ← middleInsert_placeEnd_left, topTensor, topTensor, placeEnd_tprod, h,
      update_eq_self]

omit [Fintype R] in
/-- An equivariant operator that fixes the highest vector of its place in the last block is a
stabiliser. -/
theorem isSectorStabiliser_right {A : Module.End ℂ Y}
    (hA : ∀ (x : D.lieAlgebra ℂ) y, A ⁅x, y⁆ = ⁅x, A y⁆) {a : Fin η.length}
    (h : A (top (tokenColour tok η a)) = top (tokenColour tok η a)) :
    IsSectorStabiliser D ι Q (topTensor top (strandColour tok η))
      (topTensor top (tokenColour tok η))
      (colourAt (η.length + 1 + n + η.length) A (η.length + 1 + n + a)) :=
  isSectorStabiliser_colourAt hA (Or.inr (by omega)) fun u => by
    rw [show η.length + 1 + n + (a : ℕ) = (Fin.natAdd (η.length + 1 + n) a : Fin
        (η.length + 1 + n + η.length)) from rfl,
      colourAt_eq_placeEnd, ← middleInsert_placeEnd_right, topTensor, topTensor, placeEnd_tprod, h,
      update_eq_self]

variable [Fintype I] {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} {π : Option R → Module.End ℂ Y}
  {w : Option R → I → ℤ} (hY : IsColouring D t π w top) [LieRingModule (D.lieAlgebra ℂ) V]
  {piV : R → Module.End ℂ V} {S : Set R} (hV : IsColouredSummand D π ι piV S)

include hY hV

/-- The sum of the colours at all middle places is a stabiliser. -/
theorem isSectorStabiliser_middle :
    IsSectorStabiliser D ι Q (topTensor top (strandColour tok η))
      (topTensor top (tokenColour tok η))
      (PiTensorProduct.map (middleFamily (η := η) fun _ : Fin n => ∑ r, π (some r))) := by
  refine isSectorStabiliser_map _ (fun a x y => ?_) (fun j j' => ?_) fun u => ?_
  · simp only [middleFamily]
    split_ifs
    · exact hY.sum_some_equivariant x y
    · rfl
  · simp only [middleFamily_midPlace]
  · rw [map_middleFamily_middleInsert (A' := fun _ => (1 : Module.End ℂ V))
      (fun j v => hY.sum_some_summand hV v), PiTensorProduct.map_one, Module.End.one_apply]

variable {colours : Fin n → I → ℤ}

/-- The sum over the colourings of a sector of the products of their colours in the middle is a
stabiliser. -/
theorem isSectorStabiliser_colourPart
    (hQ : Q = colourPart piV (colourSet (fun r => w (some r)) S colours)) :
    IsSectorStabiliser D ι Q (topTensor top (strandColour tok η))
      (topTensor top (tokenColour tok η))
      (∑ r ∈ colourSet (fun r => w (some r)) S colours,
      PiTensorProduct.map (middleFamily (η := η) fun j => π (some (r j)))) := by
  have hF : ∀ r ∈ colourSet (fun r => w (some r)) S colours, ∀ j, r j ∈ S := fun r hr =>
    (mem_colourSet.1 hr).1
  refine isSectorStabiliser_sum_map _ _ (fun r a x y => ?_) (fun i i' h => ?_) fun u => ?_
  · simp only [middleFamily]
    split_ifs
    · exact hY.equivariant _ x y
    · rfl
  · refine (Finset.sum_congr rfl fun r _ => ?_).trans (sum_colourSet_comp_perm (placeSwap i)
      fun r => PiTensorProduct.map (middleFamily (η := η) fun j => π (some (r j))))
    congr 1
    funext a
    exact middleFamily_placeSwap (fun j => π (some (r j))) h a
  · rw [LinearMap.sum_apply, Finset.sum_congr rfl fun r hr =>
      map_middleFamily_middleInsert (A := fun j => π (some (r j))) (A' := fun j => piV (r j))
        (fun j v => hV.comp _ (hF r hr j) v) _ _ _,
      ← map_sum, ← TensorProduct.tmul_sum, ← LinearMap.sum_apply, ← colourPart, ← hQ,
      ← Module.End.mul_apply, hQ,
      colourPart_mul_self hF (hY.mul_self_summand hV) (hY.orth_summand hV)]

variable {μ : I → ℤ}

/-- A vector of the sector has the colour `none` at the first place and is a sum over the other
colours at every other place. -/
theorem colourAt_apply_of_mem_classicalSector {v : ⨂[ℂ] _ : Fin (η.length + 1 + n + η.length), Y}
    (hv : v ∈ classicalSector D ι Q (topTensor top (strandColour tok η))
      (topTensor top (tokenColour tok η)) (sectorWeight w tok η μ)) :
    colourAt (η.length + 1 + n + η.length) (π none) 0 v = v ∧
      ∀ j, j + 1 < η.length + 1 + n + η.length → ∑ r, colourAt (η.length + 1 + n + η.length)
          (π (some r)) (j + 1) v = v := by
  refine ⟨hv.1 _ (isSectorStabiliser_left (a := 0) (hY.equivariant none)
    (by simpa [strandColour] using hY.proj_top none)), fun j hj => ?_⟩
  have hsum : ∑ r, colourAt (η.length + 1 + n + η.length) (π (some r)) (j + 1) = colourAt
      (η.length + 1 + n + η.length) (∑ r, π (some r)) (j + 1) := by
    simp only [show ∀ A, colourAt (η.length + 1 + n + η.length) A (j + 1) = placeEnd Y
        (⟨j + 1, hj⟩ : Fin (η.length + 1 + n + η.length)) A from
      fun A => colourAt_eq_placeEnd A ⟨j + 1, hj⟩, map_sum]
  rw [← LinearMap.sum_apply, hsum]
  rcases lt_or_ge j η.length with h₁ | h₁
  · exact hv.1 _ (isSectorStabiliser_left (a := Fin.succ ⟨j, h₁⟩) hY.sum_some_equivariant
      (by rw [strandColour, Fin.cons_succ]; exact hY.sum_some_top _))
  rcases lt_or_ge (j + 1) (η.length + 1 + n) with h₂ | h₂
  · have e : colourAt (η.length + 1 + n + η.length) (∑ r, π (some r)) (j + 1) *
        PiTensorProduct.map (middleFamily (η := η) fun _ : Fin n => ∑ r, π (some r)) =
          PiTensorProduct.map (middleFamily (η := η) fun _ : Fin n => ∑ r, π (some r)) := by
      rw [colourAt_eq_placeEnd _ (⟨j + 1, hj⟩ : Fin (η.length + 1 + n + η.length))]
      refine (placeEnd_mul_map_of_eigen (c := 1) ?_).trans (one_smul _ _)
      simp only [middleFamily]
      rw [dif_pos (by omega), hY.sum_some_mul_self, one_smul]
    have := LinearMap.congr_fun e v
    rwa [Module.End.mul_apply, hv.1 _ (isSectorStabiliser_middle hY hV)] at this
  · rw [show j + 1 = η.length + 1 + n + (⟨j + 1 - (η.length + 1 + n), by omega⟩ :
      Fin η.length) by simp; omega]
    exact hv.1 _ (isSectorStabiliser_right hY.sum_some_equivariant
      (by simpa [tokenColour] using hY.sum_some_top _))

variable [FiniteDimensional ℂ Y] {ℏ : ℂ}
  {B : ℕ → Module.End ℂ (⨂[ℂ] _ : Fin (η.length + 1 + n + η.length), Y)} {s : ℕ → Finset (I → ℤ)}
  {θ : ∀ m, (Fin m → R) → (I → ℤ) → ℂ} (hD : D.IsFiniteType) (ht : IsStandardCasimir D t)
  (hq : IsQuasitriangularTensor t) (hℏ : ℏ ∈ braidDomain Y (η.length + 1 + n + η.length) t)
  (hℏ' : ∀ r : ℚ, ℏ ≠ Real.pi * Complex.I * r)
  (hB : ∀ (i : ℕ) (h : i < η.length + 1 + n + η.length - 1), B i = assocBraid Y t ⟨i, h⟩ ℏ)
  (hθ : ∀ m r ν, θ m r ν = Complex.exp (ℏ * (((D.casimirValue (w none + ν) -
    D.casimirValue (w none) - ∑ j, D.casimirValue (w (some (r j)))) / 2 : ℚ) : ℂ)))
  {k : ℕ} (hk : k ≤ η.length)

include hD ht hq hℏ hℏ' hB hθ hk

omit [LieRingModule (D.lieAlgebra ℂ) V] hV in
/-- The word of the weight of the first tokens is a stabiliser. -/
theorem isSectorStabiliser_lower
    (hs : Set.InjOn (fun ν => D.casimirValue (w none + ν)) (s k))
    (hmem : tokenWeight w tok η k ∈ s k) : IsSectorStabiliser D ι Q
        (topTensor top (strandColour tok η))
      (topTensor top (tokenColour tok η))
      (prefixWord s θ (B 0 * B 0) (fun i => B (i + 1))
      (fun r j => colourAt (η.length + 1 + n + η.length) (π (some r)) (j + 1)) k
          (tokenWeight w tok η k)) := by
  refine isSectorStabiliser_prefixWord hq (standardCasimir_spec hD ht).2.1 hℏ hB hY.equivariant
    (show k + 1 ≤ η.length + 1 by omega) fun u => ?_
  refine prefixWord_apply_of_highest hq hℏ hB (show k + 1 ≤ η.length + 1 + n + η.length by omega)
      hD ht hℏ' hY.equivariant
    hY.casimir (hθ _) hs hmem ?_ (fun j hj => ?_) (fun i => ?_) fun i => ?_
  · exact (isSectorStabiliser_left (D := D) (tok := tok) (a := 0) (hY.equivariant none)
      (by simpa [strandColour] using hY.proj_top none)).fix u
  · rw [← LinearMap.sum_apply, show ∑ r, colourAt (η.length + 1 + n + η.length) (π (some r))
        (j + 1) =
      colourAt (η.length + 1 + n + η.length) (∑ r, π (some r)) (j + 1) by
        simp only [show ∀ A, colourAt (η.length + 1 + n + η.length) A (j + 1) = placeEnd Y
            (⟨j + 1, by omega⟩ : Fin (η.length + 1 + n + η.length)) A from
          fun A => colourAt_eq_placeEnd A ⟨j + 1, by omega⟩, map_sum]]
    exact (isSectorStabiliser_left (D := D) (tok := tok) (a := Fin.succ ⟨j, by omega⟩)
      hY.sum_some_equivariant
      (by rw [strandColour, Fin.cons_succ]; exact hY.sum_some_top _)).fix u
  · rw [show ({a | (a : ℕ) < k + 1} : Finset (Fin (η.length + 1 + n + η.length))) = prefixPlaces
        (η.length + 1 + n + η.length) (k + 1) from rfl,
      blockLie_first_middleInsert (show k + 1 ≤ η.length + 1 by omega),
      (blockLie_topTensor hY _ _ i).1, ← TensorProduct.smul_tmul', map_smul, prefixPlaces,
      sum_strandColour hk]
  · rw [show ({a | (a : ℕ) < k + 1} : Finset (Fin (η.length + 1 + n + η.length))) = prefixPlaces
        (η.length + 1 + n + η.length) (k + 1) from rfl,
      blockLie_first_middleInsert (show k + 1 ≤ η.length + 1 by omega),
      (blockLie_topTensor hY _ _ i).2, TensorProduct.zero_tmul, map_zero]

/-- The word of the weight of the middle and the first tokens of the second row fixes the
sector. -/
theorem prefixWord_upper (hs : Set.InjOn (fun ν => D.casimirValue (w none + ν))
      (s (η.length + n + k)))
    (hmem : tokenWeight w tok η η.length + μ + tokenWeight w tok η k ∈ s (η.length + n + k))
    {v : ⨂[ℂ] _ : Fin (η.length + 1 + n + η.length), Y}
        (hv : v ∈ classicalSector D ι Q (topTensor top (strandColour tok η))
      (topTensor top (tokenColour tok η)) (sectorWeight w tok η μ)) :
    prefixWord s θ (B 0 * B 0) (fun i => B (i + 1))
      (fun r j => colourAt (η.length + 1 + n + η.length) (π (some r)) (j + 1)) (η.length + n + k)
          (tokenWeight w tok η η.length + μ + tokenWeight w tok η k) v = v := by
  obtain ⟨h0, hj'⟩ := colourAt_apply_of_mem_classicalSector hY hV hv
  have hw : w none + (tokenWeight w tok η η.length + μ + tokenWeight w tok η k) =
      sectorWeight w tok η μ k := by
    simp only [sectorWeight]; abel
  refine prefixWord_apply_of_highest hq hℏ hB (show η.length + n + k + 1 ≤ η.length + 1 + n +
      η.length by omega) hD ht hℏ'
    hY.equivariant hY.casimir (hθ _) hs hmem h0 (fun j hj => hj' j (by omega)) (fun i => ?_)
    fun i => ?_
  all_goals rw [show η.length + n + k + 1 = η.length + 1 + n + k by omega]
  · rw [hw]
    exact (hv.2 k hk i).1
  · exact (hv.2 k hk i).2

end Canon.FiniteType.KZ

end
