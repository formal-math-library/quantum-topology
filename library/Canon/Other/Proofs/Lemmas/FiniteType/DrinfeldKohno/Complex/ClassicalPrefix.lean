import Canon.Other.Proofs.Lemmas.Algebra.LoopCrossing
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.BlockInvariance
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.ColourPlaces
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.PrefixTwist
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.SectorWord

/-!
# The classical value of a prefix word

On a tensor power of a module, split into colours of given Casimir values, let the fixed strand be
the first place, let the loop and exchanges be those of the braid operators of the associator and
let the colours act at single places. Then the word that projects on the weight `ν` of the first
`m` moving places commutes with what commutes with their chords and colours, and it fixes the
vectors that have the colour of the fixed strand at the first place, are sums over the colours at
the `m` next ones and are highest of weight `l + ν` for these `m + 1` places.

## Main results

* `Canon.FiniteType.KZ.commute_innerSum_blockLie`
* `Canon.FiniteType.KZ.commute_prefixWord`
* `Canon.FiniteType.KZ.prefixWord_apply_of_highest`
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.KZ

open SerreAlgebra

variable {I : Type} [DecidableEq I] {D : CartanDatum I} {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  [LieRingModule (D.lieAlgebra ℂ) Y] [LieModule ℂ (D.lieAlgebra ℂ) Y] {N : ℕ}
  {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ}

/-- The chords inside a block commute with the action of a block containing it. -/
theorem commute_innerSum_blockLie
    (ht : ∀ z, TensorProduct.map (LieAlgebra.ad ℂ (D.lieAlgebra ℂ) z) LinearMap.id t +
      TensorProduct.map LinearMap.id (LieAlgebra.ad ℂ (D.lieAlgebra ℂ) z) t = 0)
    {S U : Finset (Fin N)} (h : S ⊆ U) (x : D.lieAlgebra ℂ) :
    Commute (innerSum Y t S) (blockLie D Y U x) :=
  Commute.sum_left _ _ _ fun a ha => Commute.sum_left _ _ _ fun b hb => by
    rw [← blockSum_singleton]
    exact commute_blockSum_blockLie ht (by simpa using (Finset.mem_filter.1 hb).2.ne)
      (Finset.singleton_subset_iff.2 (h ha))
      (Finset.singleton_subset_iff.2 (h (Finset.mem_filter.1 hb).1)) x

/-- An operator that commutes with the actions at the places of a block commutes with its
chords. -/
theorem commute_innerSum_of_forall {S : Finset (Fin N)} {X : Module.End ℂ (⨂[ℂ] _ : Fin N, Y)}
    (h : ∀ a ∈ S, ∀ x, Commute X (placeLie (D.lieAlgebra ℂ) Y a x)) :
    Commute X (innerSum Y t S) :=
  Commute.sum_right _ _ _ fun a ha => Commute.sum_right _ _ _ fun b hb => by
    rw [chord_eq_pairProduct t (Finset.mem_filter.1 hb).2.ne]
    exact commute_pairProduct_of_forall (h a ha) (h b (Finset.mem_filter.1 hb).1) t

/-- The product of the Casimir factors at a place is the Casimir operator at that place. -/
theorem actProduct_placeLie (a : Fin N) (t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ) :
    actProduct (placeLie (D.lieAlgebra ℂ) Y a) t =
      placeEnd Y a (actProduct (LieModule.toEnd ℂ (D.lieAlgebra ℂ) Y) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rw [actProduct_tmul, actProduct_tmul, placeEnd_mul]; rfl
  | add x y hx hy => simp [hx, hy]

variable [FiniteDimensional ℂ Y] {ℏ : ℂ} {R : Type} [Fintype R]
  {π : Option R → Module.End ℂ Y} {B : ℕ → Module.End ℂ (⨂[ℂ] _ : Fin N, Y)}
  {s : ℕ → Finset (I → ℤ)} {θ : ∀ m, (Fin m → R) → (I → ℤ) → ℂ} {m : ℕ} {ν : I → ℤ}
  (hq : IsQuasitriangularTensor t) (hℏ : ℏ ∈ braidDomain Y N t)
  (hB : ∀ (i : ℕ) (h : i < N - 1), B i = assocBraid Y t ⟨i, h⟩ ℏ) (hm : m + 1 ≤ N)

include hq hℏ hB hm

/-- The word of a prefix commutes with what commutes with its chords and its colours. -/
theorem commute_prefixWord {X : Module.End ℂ (⨂[ℂ] _ : Fin N, Y)}
    (hX : Commute X (innerSum Y t ({a | (a : ℕ) < m + 1} : Finset (Fin N))))
    (hc : ∀ r j, j < m → Commute X (colourAt N (π (some r)) (j + 1))) :
    Commute X (prefixWord s θ (B 0 * B 0) (fun i => B (i + 1))
      (fun r j => colourAt N (π (some r)) (j + 1)) m ν) := by
  rw [prefixWord]
  split_ifs
  swap
  · exact Commute.zero_right _
  refine Commute.sum_right _ _ _ fun r _ => Commute.mul_right ?_ ?_
  · have hT : Commute X (fullLoop (B 0 * B 0) (fun i => B (i + 1)) m) := by
      rw [← prod_doubleCrossing_eq_fullLoop, prod_doubleCrossing_assocBraid hq hℏ hB _ hm]
      exact endExp_intertwine (hX.smul_right ℏ).eq
    have key : ∀ P : Polynomial ℂ,
        Commute X (Polynomial.aeval (fullLoop (B 0 * B 0) (fun i => B (i + 1)) m) P) := fun P => by
      induction P using Polynomial.induction_on' with
      | add P Q hP hQ => rw [map_add]; exact hP.add_right hQ
      | monomial k c =>
        rw [Polynomial.aeval_monomial]
        exact (Algebra.commute_algebraMap_right c X).mul_right (hT.pow_right k)
    exact key _
  · refine Commute.list_prod_right _ _ fun y hy => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
    exact hc (r j) j j.isLt

variable [Fintype I]

/-- The word of a prefix fixes the highest vectors of its weight. -/
theorem prefixWord_apply_of_highest (hD : D.IsFiniteType) (ht : IsStandardCasimir D t)
    (hℏ' : ∀ r : ℚ, ℏ ≠ Real.pi * Complex.I * r)
    (hπ : ∀ c (x : D.lieAlgebra ℂ) y, π c ⁅x, y⁆ = ⁅x, π c y⁆) {w : Option R → I → ℤ}
    (hcas : ∀ c, actProduct (LieModule.toEnd ℂ (D.lieAlgebra ℂ) Y) t * π c =
      (D.casimirValue (w c) : ℂ) • π c)
    (hθ : ∀ r μ, θ m r μ = Complex.exp (ℏ * (((D.casimirValue (w none + μ) -
      D.casimirValue (w none) - ∑ j, D.casimirValue (w (some (r j)))) / 2 : ℚ) : ℂ)))
    (hs : Set.InjOn (fun μ => D.casimirValue (w none + μ)) (s m)) (hν : ν ∈ s m)
    {v : ⨂[ℂ] _ : Fin N, Y} (hv₀ : colourAt N (π none) 0 v = v)
    (hv : ∀ j < m, ∑ r, colourAt N (π (some r)) (j + 1) v = v)
    (hμ : ∀ i, blockLie D Y ({a | (a : ℕ) < m + 1} : Finset (Fin N))
      (genH ℂ (Matrix.of D.a) i) v = ((w none + ν) i : ℂ) • v)
    (hE : ∀ i, blockLie D Y ({a | (a : ℕ) < m + 1} : Finset (Fin N))
      (genE ℂ (Matrix.of D.a) i) v = 0) :
    prefixWord s θ (B 0 * B 0) (fun i => B (i + 1))
      (fun r j => colourAt N (π (some r)) (j + 1)) m ν v = v := by
  classical
  set e : (Fin m → R) → Module.End ℂ (⨂[ℂ] _ : Fin N, Y) := fun r =>
    colourProduct (fun r j => colourAt N (π (some r)) (j + 1)) r
  set f : (Fin m → R) → Fin N → Module.End ℂ Y := fun r a =>
    if h : 1 ≤ (a : ℕ) ∧ (a : ℕ) < 1 + m then π (some (r ⟨a - 1, by omega⟩)) else 1
  have he : ∀ r, e r = PiTensorProduct.map (f r) := fun r => by
    rw [← prod_ofFn_colourAt (fun j => π (some (r j))) 1]
    simp only [e, colourProduct, Nat.add_comm 1]
  have hcomm : ∀ r a x, Commute (e r) (placeLie (D.lieAlgebra ℂ) Y a x) := fun r a x => by
    rw [he]
    refine map_commute_placeLie (fun x y => ?_) x
    simp only [f]
    split_ifs with h
    · exact hπ _ x y
    · rfl
  have hblock : ∀ r x c, blockLie D Y ({a | (a : ℕ) < m + 1} : Finset (Fin N)) x v = c →
      blockLie D Y ({a | (a : ℕ) < m + 1} : Finset (Fin N)) x (e r v) = e r c := fun r x c h => by
    have hb : Commute (e r) (blockLie D Y ({a | (a : ℕ) < m + 1} : Finset (Fin N)) x) :=
      Commute.sum_right _ _ _ fun a _ => hcomm r a x
    rw [← h, ← Module.End.mul_apply, ← Module.End.mul_apply, hb.eq]
  set d : (Fin m → R) → Fin N → ℚ := fun r a =>
    if h : 1 ≤ (a : ℕ) ∧ (a : ℕ) < 1 + m then D.casimirValue (w (some (r ⟨a - 1, by omega⟩)))
    else D.casimirValue (w none)
  have hd : ∀ r (a : Fin N), (a : ℕ) < m + 1 →
      actProduct (placeLie (D.lieAlgebra ℂ) Y a) t (e r v) = (d r a : ℂ) • e r v := fun r a ha => by
    have key : placeEnd Y a (actProduct (LieModule.toEnd ℂ (D.lieAlgebra ℂ) Y) t) *
        (e r * colourAt N (π none) 0) = (d r a : ℂ) • (e r * colourAt N (π none) 0) := by
      rw [he, colourAt, ← PiTensorProduct.map_mul]
      refine placeEnd_mul_map_of_eigen ?_
      simp only [f, d]
      by_cases h : 1 ≤ (a : ℕ) ∧ (a : ℕ) < 1 + m
      · simpa [h, show (a : ℕ) ≠ 0 by omega] using hcas (some (r ⟨a - 1, by omega⟩))
      · simpa [h, show (a : ℕ) = 0 by omega] using hcas none
    have := LinearMap.congr_fun key v
    rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, hv₀] at this
    rwa [actProduct_placeLie]
  have hsum : ∀ r, ∑ a ∈ ({a | (a : ℕ) < m + 1} : Finset (Fin N)), d r a =
      D.casimirValue (w none) + ∑ j, D.casimirValue (w (some (r j))) := fun r => by
    rw [sum_filter_lt hm, Fin.sum_univ_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [d, Nat.add_comm 1 m]
  have hθ' : θ m = fun r μ => Complex.exp (ℏ * (((D.casimirValue (w none + μ) -
      ∑ a ∈ ({a | (a : ℕ) < m + 1} : Finset (Fin N)), d r a) / 2 : ℚ) : ℂ)) :=
    funext fun r => funext fun μ => by rw [hθ, hsum, sub_sub]
  rw [prefixWord, if_pos hν, ← prod_doubleCrossing_eq_fullLoop, hθ']
  convert (interpolationProjection_prod_doubleCrossing_apply hD ht hq hℏ hℏ' hB hm hs hν
    (ν := ν) (e := e) ?_ (fun r i => ?_) (fun r i => ?_) hd).trans (if_pos rfl) using 3
  · exact sum_prod_ofFn_apply_eq (fun (j : Fin m) r => colourAt N (π (some r)) (j + 1))
      fun j => hv j j.isLt
  · rw [hblock r _ _ (hμ i), map_smul]
  · rw [hblock r _ _ (hE i), map_zero]

end Canon.FiniteType.KZ

end
