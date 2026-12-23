import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.SectorOuter
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.SlotWord

/-!
# The value of the word of a sector fixes the classical sector

In the value of the word of a sector each factor of a token and the sum over the colourings of the
middle fix the classical sector: they are stabilisers, or the projection on a weight of which the
vectors of the sector are highest.

## Main results

* `Canon.FiniteType.KZ.slotWord_map_none`
* `Canon.FiniteType.KZ.sectorWord_apply_of_mem_classicalSector`
-/

open scoped TensorProduct
open Function

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.KZ

open SerreAlgebra WeightRepresentation

/-- The colours alone, from the top place downwards. -/
theorem slotWord_map_none {I R Y : Type} [AddCommGroup Y] [Module ℂ Y] {N : ℕ}
    (pfx : ℕ → (I → ℤ) → Module.End ℂ (⨂[ℂ] _ : Fin N, Y))
    (E : R → Module.End ℂ Y) (c : ℕ) : ∀ {m : ℕ} (r : Fin m → R),
    slotWord pfx (fun r j => colourAt N (E r) (c + j)) ((List.ofFn r).map fun s => (s, none)) =
      PiTensorProduct.map fun a : Fin N =>
        if h : c ≤ (a : ℕ) ∧ (a : ℕ) < c + m then E (r (Fin.rev ⟨a - c, by omega⟩)) else 1
  | 0, r => by
    rw [List.ofFn_zero, List.map_nil, slotWord]
    exact PiTensorProduct.map_one.symm.trans (congrArg _ (funext fun a : Fin N => by
      rw [dif_neg (by omega)]))
  | m + 1, r => by
    rw [List.ofFn_succ, List.map_cons, slotWord,
      slotWord_map_none pfx E c (fun j => r j.succ), Option.elim_none, one_mul,
      List.length_map, List.length_ofFn, colourAt, ← PiTensorProduct.map_mul]
    congr 1
    funext a
    rcases eq_or_ne (a : ℕ) (c + m) with e | e
    · rw [if_pos e, dif_neg (by omega), dif_pos (by omega), mul_one]
      exact congrArg E (congrArg r (Fin.ext (by simp [Fin.rev, e])))
    · rw [if_neg e, one_mul]
      by_cases h : c ≤ (a : ℕ) ∧ (a : ℕ) < c + m
      · rw [dif_pos h, dif_pos (by omega)]
        exact congrArg E (congrArg r (Fin.ext (by simp [Fin.rev]; omega)))
      · rw [dif_neg h, dif_neg (by omega)]

variable {I : Type} [DecidableEq I] [Fintype I] {D : CartanDatum I} {Y V : Type} [AddCommGroup Y]
  [Module ℂ Y] [LieRingModule (D.lieAlgebra ℂ) Y] [LieModule ℂ (D.lieAlgebra ℂ) Y]
  [FiniteDimensional ℂ Y] [AddCommGroup V] [Module ℂ V] [LieRingModule (D.lieAlgebra ℂ) V]
  {R : Type} [Fintype R] {n : ℕ} {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ}
  {π : Option R → Module.End ℂ Y} {w : Option R → I → ℤ} {top : Option R → Y} {ι : V →ₗ[ℂ] Y}
  {piV : R → Module.End ℂ V} {S : Set R}

open Classical in
/-- The value of the word of a sector fixes the classical sector of its highest vectors, colours
and weights. -/
theorem sectorWord_apply_of_mem_classicalSector (hY : IsColouring D t π w top)
    (hV : IsColouredSummand D π ι piV S) (hD : D.IsFiniteType) (ht : IsStandardCasimir D t)
    (hq : IsQuasitriangularTensor t) {tok : I → R} {η : List I} {colours : Fin n → I → ℤ}
    {μ : I → ℤ} {ℏ : ℂ} (hℏ : ℏ ∈ braidDomain Y (η.length + 1 + n + η.length) t)
    (hℏ' : ∀ r : ℚ, ℏ ≠ Real.pi * Complex.I * r)
    {B : ℕ → Module.End ℂ (⨂[ℂ] _ : Fin (η.length + 1 + n + η.length), Y)}
    (hB : ∀ (i : ℕ) (h : i < η.length + 1 + n + η.length - 1),
      B i = assocBraid Y t ⟨i, h⟩ ℏ)
    {s : ℕ → Finset (I → ℤ)} {θ : ∀ m, (Fin m → R) → (I → ℤ) → ℂ}
    (hθ : ∀ m r ν, θ m r ν = Complex.exp (ℏ * (((D.casimirValue (w none + ν) -
      D.casimirValue (w none) - ∑ j, D.casimirValue (w (some (r j)))) / 2 : ℚ) : ℂ)))
    (hs : ∀ m < η.length + 1 + n + η.length,
      Set.InjOn (fun ν => D.casimirValue (w none + ν)) (s m))
    (hlow : ∀ k, 0 < k → k ≤ η.length → tokenWeight w tok η k ∈ s k)
    (hup : ∀ k ≤ η.length,
      tokenWeight w tok η η.length + μ + tokenWeight w tok η k ∈ s (η.length + n + k))
    {v : ⨂[ℂ] _ : Fin (η.length + 1 + n + η.length), Y}
    (hv : v ∈ classicalSector D ι (colourPart piV (colourSet (fun r => w (some r)) S colours))
      (topTensor top (strandColour tok η)) (topTensor top (tokenColour tok η))
      (sectorWeight w tok η μ)) :
    sectorWord (prefixWord s θ (B 0 * B 0) (fun i => B (i + 1))
        (fun r j => colourAt (η.length + 1 + n + η.length) (π (some r)) (j + 1)))
      (fun r j => colourAt (η.length + 1 + n + η.length) (π (some r)) (j + 1))
      (fun r => w (some r)) tok η S colours μ v = v := by
  let col : R → ℕ → Module.End ℂ (⨂[ℂ] _ : Fin (η.length + 1 + n + η.length), Y) := fun r j =>
    colourAt (η.length + 1 + n + η.length) (π (some r)) (j + 1)
  let pfx := prefixWord s θ (B 0 * B 0) (fun i => B (i + 1)) col
  let g : I → R × (I → ℤ) := fun i => (tok i, w (some (tok i)))
  have hupper : ∀ {k} (_ : k ≤ η.length),
      pfx (η.length + n + k) (tokenWeight w tok η η.length + μ + tokenWeight w tok η k) v = v :=
          fun {k} hk =>
    prefixWord_upper hY hV hD ht hq hℏ hℏ' hB hθ hk (hs _ (by omega)) (hup k hk) hv
  have hstep : ∀ {k} (hk : k < η.length), tokenWeight w tok η (k + 1) =
      tokenWeight w tok η k + w (tokenColour tok η ⟨k, hk⟩) := fun {k} hk => by
    rw [tokenWeight, tokenWeight, ← sum_get_rev (fun i => w (some (tok i))) η (k := k + 1) hk,
      Fin.sum_univ_castSucc]
    exact congrArg₂ (· + ·) (sum_get_rev (fun i => w (some (tok i))) η (k := k) hk.le) rfl
  have hlo : slotWord pfx col (Summands.cumulate 0 (η.map g)) v = v := by
    refine slotWord_cumulate_apply fun r ρ τ hτ => ?_
    obtain ⟨hk, e, hdrop⟩ := exists_of_cons_suffix_map hτ
    obtain ⟨hr, hρ⟩ := Prod.ext_iff.1 e
    subst hr hρ
    refine ⟨hv.1 _ ?_, ?_⟩
    · exact isSectorStabiliser_left (a := Fin.succ ⟨τ.length, hk⟩) (hY.equivariant _)
        (by rw [strandColour, Fin.cons_succ]; exact hY.proj_top _)
    · have e2 : (0 : I → ℤ) + (τ.map Prod.snd).sum + (g (η.get (Fin.rev ⟨τ.length, hk⟩))).2 =
          tokenWeight w tok η (τ.length + 1) := by
        rw [hstep hk, zero_add]
        refine congrArg₂ (· + ·) ?_ rfl
        conv_lhs => rw [hdrop, List.map_map]
        rfl
      rw [e2]
      exact hv.1 _ (isSectorStabiliser_lower hY hD ht hq hℏ hℏ' hB hθ hk (hs _ (by omega))
        (hlow _ (Nat.succ_pos _) hk))
  have hhi : slotWord (fun m => pfx (m + (n + η.length))) (fun r j => col r (j + (n + η.length)))
      (Summands.cumulate (tokenWeight w tok η η.length + μ) (η.map g)) v = v := by
    refine slotWord_cumulate_apply fun r ρ τ hτ => ?_
    obtain ⟨hk, e, hdrop⟩ := exists_of_cons_suffix_map hτ
    obtain ⟨hr, hρ⟩ := Prod.ext_iff.1 e
    subst hr hρ
    refine ⟨?_, ?_⟩
    · simp only [col]
      rw [show τ.length + (n + η.length) + 1 = η.length + 1 + n + (⟨τ.length, hk⟩ : Fin η.length)
          by simp; omega]
      exact hv.1 _ (isSectorStabiliser_right (hY.equivariant _) (hY.proj_top _))
    · have e2 : tokenWeight w tok η η.length + μ + (τ.map Prod.snd).sum +
          (g (η.get (Fin.rev ⟨τ.length, hk⟩))).2 =
            tokenWeight w tok η η.length + μ + tokenWeight w tok η (τ.length + 1) := by
        rw [hstep hk, add_assoc]
        refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ rfl)
        conv_lhs => rw [hdrop, List.map_map]
        rfl
      rw [e2, show τ.length + 1 + (n + η.length) = η.length + n + (τ.length + 1) by omega]
      exact hupper hk
  have hmid : ∀ r : Fin n → R, slotWord (fun m => pfx (m + η.length))
      (fun r j => col r (j + η.length))
      ((List.ofFn r).map fun s => (s, none)) =
        PiTensorProduct.map (middleFamily (η := η) fun j => π (some (r (Fin.revPerm j)))) :=
    fun r => by
      rw [show (fun r j => col r (j + η.length)) = fun r j => colourAt
          (η.length + 1 + n + η.length) (π (some r)) (η.length + 1 + j) from
        funext fun r => funext fun j => congrArg (colourAt (η.length + 1 + n + η.length)
            (π (some r))) (by omega),
        slotWord_map_none]
      rfl
  have hmidSum : (∑ r ∈ colourSet (fun r => w (some r)) S colours,
      PiTensorProduct.map (middleFamily (η := η) fun j => π (some (r (Fin.revPerm j))))) v = v := by
    erw [sum_colourSet_comp_perm Fin.revPerm fun r =>
      PiTensorProduct.map (middleFamily (η := η) fun j => π (some (r j)))]
    exact hv.1 _ (isSectorStabiliser_colourPart hY hV rfl)
  have hfirst : pfx (η.length + n) (tokenWeight w tok η η.length + μ) v = v := by
    simpa [tokenWeight_zero] using hupper (Nat.zero_le η.length)
  have hsplit : ∀ r : Fin n → R, slotWord pfx col
      (Summands.cumulate (tokenWeight w tok η η.length + μ) (η.map g) ++
        ((List.ofFn r).map (fun s => (s, none)) ++ Summands.cumulate 0 (η.map g))) =
      slotWord (fun m => pfx (m + (n + η.length))) (fun r j => col r (j + (n + η.length)))
          (Summands.cumulate (tokenWeight w tok η η.length + μ) (η.map g)) *
        (PiTensorProduct.map (middleFamily (η := η) fun j => π (some (r (Fin.revPerm j)))) *
          slotWord pfx col (Summands.cumulate 0 (η.map g))) := fun r => by
    rw [slotWord_append, slotWord_append, ← hmid r]
    simp only [List.length_append, List.length_map, List.length_ofFn, Summands.length_cumulate]
  have hW : (η.map fun i => w (some (tok i))).sum = tokenWeight w tok η η.length :=
    tokenWeight_length.symm
  simp only [sectorWord, hW]
  change (pfx (η.length + n) (tokenWeight w tok η η.length + μ) *
    ∑ r ∈ colourSet (fun r => w (some r)) S colours, slotWord pfx col
      (Summands.cumulate (tokenWeight w tok η η.length + μ) (η.map g) ++
        ((List.ofFn r).map (fun s => (s, none)) ++ Summands.cumulate 0 (η.map g)))) v = v
  rw [Finset.sum_congr rfl fun r _ => hsplit r, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [Module.End.mul_apply, hlo, hmidSum, hhi, hfirst]

end Canon.FiniteType.KZ

end
