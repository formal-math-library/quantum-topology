import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Subdivision.ChainMap
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Subdivision.LocalBasis
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.TriangularTransfer

/-!
# Completed bases of a subdivision

The bases adapted to the single old cells fit together to integral chains that complete the image
of the chain map to the subdivision, level by level in the dimension of the carriers.
-/

noncomputable section

open Metric Set Topology Matrix

namespace Canon.CellularSubdivision

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] {x : X}
  (X' : CellularSubdivision X) {P : MaximalAbelianCover X x} (K : CellularChainComplex P)
  (K' : CellularChainComplex (X'.cover P)) {n k : ℕ} (a : Cell X n)

omit [T2Space X] in
/-- Coefficients vanish outside the cells of the old cell once extended. -/
theorem extendZero_of_ne (v : X'.Fibre a k → ℤ) {b : Cell X'.Space k}
    (hb : X'.carrier ⟨k, b⟩ ≠ ⟨n, a⟩) : X'.extendZero a v b = 0 :=
  Function.extend_apply' _ _ _ fun ⟨c, hc⟩ => hb (hc ▸ c.2)

/-- Coefficients on the new cells of one old cell, as an oriented chain of the subdivision. -/
def fibreChain (k : ℕ) : (X'.Fibre a k → ℤ) →ₗ[ℤ] (Fin ((X'.newComplex K').rank k) → ℤ) where
  toFun v m := (K'.orientation k m : ℤ) * X'.extendZero a v (K'.order k m)
  map_add' v w := funext fun m => by
    have h : X'.extendZero a (v + w) (K'.order k m) =
        X'.extendZero a v (K'.order k m) + X'.extendZero a w (K'.order k m) := by
      by_cases hb : X'.carrier ⟨k, K'.order k m⟩ = ⟨n, a⟩
      · simp only [X'.extendZero_coe a _ ⟨_, hb⟩, Pi.add_apply]
      · simp only [X'.extendZero_of_ne a _ hb, add_zero]
    rw [h, mul_add]
    rfl
  map_smul' c v := funext fun m => by
    have h : X'.extendZero a (c • v) (K'.order k m) = c * X'.extendZero a v (K'.order k m) := by
      by_cases hb : X'.carrier ⟨k, K'.order k m⟩ = ⟨n, a⟩
      · simp only [X'.extendZero_coe a _ ⟨_, hb⟩, Pi.smul_apply, smul_eq_mul]
      · simp only [X'.extendZero_of_ne a _ hb, mul_zero]
    rw [h, mul_left_comm]
    rfl

/-- The oriented chain of coefficients in one old cell lives on the cells it carries. -/
theorem carrier_eq_of_fibreChain_ne {v : X'.Fibre a k → ℤ} {m : Fin (K'.complex.rank k)}
    (h : X'.fibreChain K' a k v m ≠ 0) : X'.carrier ⟨k, K'.order k m⟩ = ⟨n, a⟩ := by
  by_contra hb
  exact h ((congrArg _ (X'.extendZero_of_ne a v hb)).trans (mul_zero _))

/-- On chains in one old cell the local incidences act as the local boundary. -/
theorem localMatrix_mulVec_fibreChain (v : X'.Fibre a (k + 1) → ℤ) :
    X'.localMatrix K' k *ᵥ X'.fibreChain K' a (k + 1) v =
      X'.fibreChain K' a k (X'.localBoundary a k v) := by
  classical
  ext l
  show ∑ j, X'.localMatrix K' k l j *
      ((K'.orientation (k + 1) j : ℤ) * X'.extendZero a v (K'.order (k + 1) j)) =
    (K'.orientation k l : ℤ) * X'.extendZero a (X'.localBoundary a k v) (K'.order k l)
  by_cases hl : X'.carrier ⟨k, K'.order k l⟩ = ⟨n, a⟩
  · rw [X'.extendZero_coe a _ ⟨_, hl⟩]
    show _ = _ * ∑ b, cellIncidence b.1 (K'.order k l) * v b
    rw [Finset.mul_sum]
    refine (Finset.sum_of_injOn (fun b : X'.Fibre a (k + 1) => (K'.order (k + 1)).symm b.1)
      (fun b _ c _ h => Subtype.ext ((K'.order (k + 1)).symm.injective h))
      (fun b _ => Finset.mem_univ _) (fun j _ hj => ?_) fun b _ => ?_).symm
    · rw [X'.extendZero_of_ne a v fun h => hj ⟨⟨_, h⟩, Finset.mem_univ _,
        Equiv.symm_apply_apply _ _⟩, mul_zero, mul_zero]
    · simp only [localMatrix, Matrix.of_apply, Equiv.apply_symm_apply]
      rw [if_pos (hl.trans b.2.symm), X'.extendZero_coe]
      have ho : (K'.orientation (k + 1) ((K'.order (k + 1)).symm b.1) : ℤ) *
          (K'.orientation (k + 1) ((K'.order (k + 1)).symm b.1) : ℤ) = 1 := by
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      linear_combination (-((K'.orientation k l : ℤ) * cellIncidence b.1 (K'.order k l) * v b)) * ho
  · rw [X'.extendZero_of_ne a _ hl, mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : X'.carrier ⟨k + 1, K'.order (k + 1) j⟩ = ⟨n, a⟩
    · simp only [localMatrix, Matrix.of_apply]
      rw [if_neg fun h => hl (h.trans hj), zero_mul]
    · rw [X'.extendZero_of_ne a v hj, mul_zero, mul_zero]

/-- The oriented chain of the coefficients of an old cell is its column of the chain map. -/
theorem fibreChain_localCoeff (j : Fin (K.complex.rank n)) :
    X'.fibreChain K' (K.order n j) n (X'.localCoeff (K.order n j)) =
      (K.orientation n j : ℤ) • (X'.transferMatrix K K' n).col j := by
  ext l
  show (K'.orientation n l : ℤ) * X'.extendZero _ _ _ =
    (K.orientation n j : ℤ) * ((K'.orientation n l : ℤ) * (K.orientation n j : ℤ) *
      X'.coeff (K.order n j) (K'.order n l))
  have ho : (K.orientation n j : ℤ) * (K.orientation n j : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hc : X'.extendZero (K.order n j) (X'.localCoeff (K.order n j)) (K'.order n l) =
      X'.coeff (K.order n j) (K'.order n l) := by
    by_cases hl : X'.carrier ⟨n, K'.order n l⟩ = ⟨n, K.order n j⟩
    · exact X'.extendZero_coe _ _ ⟨_, hl⟩
    · rw [X'.extendZero_of_ne _ _ hl, X'.coeff_eq_zero _ fun h => ?_]
      have hlt := X'.mem_below_iff.1 (X'.mem_below_of_mem_carried _ h hl)
      exact hlt.not_ge (X'.dim_le_carrier ⟨n, K'.order n l⟩)
  rw [hc]
  linear_combination (-((K'.orientation n l : ℤ) * X'.coeff (K.order n j) (K'.order n l))) * ho

variable [RelCWComplex.Finite (univ : Set X)]

open BasedChainComplex in
/-- Integral chains that complete the chain map to the subdivision level by level. -/
theorem exists_globalBasis :
    ∃ (r : ℕ → ℕ) (u : ∀ i, Fin (r i) → Fin ((X'.newComplex K').rank (i + 1)) → ℤ)
      (lev : ∀ i, Fin (r i) → ℕ),
      (∀ i, (X'.newComplex K').rank i = K.complex.expandRank r i) ∧
      (∀ i j m, u i j m ≠ 0 → X'.level K' (i + 1) m = lev i j) ∧
      (∀ i l, (Pi.single l 1 : Fin ((X'.newComplex K').rank i) → ℤ) ∈ Submodule.span ℤ
        (integralFamily (D := X'.newComplex K') (C := K.complex) (X'.localMatrix K')
            (X'.transferMatrix K K') u i ''
          {c | familyLevel lev (fun d _ => d) i c = X'.level K' i l})) ∧
      ∀ i, K.complex.length ≤ i → r i = 0 := by
  classical
  choose ra ua h1 h0 c0 cs hz using fun a : Σ m, Cell X m => X'.exists_local_basis a.2
  have := Fintype.ofFinite (Σ m, Cell X m)
  let S : ℕ → Type := fun i => Σ a : (Σ m, Cell X m), Fin (ra a i)
  let e : ∀ i, S i ≃ Fin (∑ a, ra a i) := fun i =>
    (Fintype.equivFin (S i)).trans (finCongr (by simp [S]))
  let r : ℕ → ℕ := fun i => ∑ a, ra a i
  let u : ∀ i, Fin (r i) → Fin ((X'.newComplex K').rank (i + 1)) → ℤ := fun i j =>
    X'.fibreChain K' ((e i).symm j).1.2 (i + 1) (ua _ i ((e i).symm j).2)
  let lev : ∀ i, Fin (r i) → ℕ := fun i j => ((e i).symm j).1.1
  have hu : ∀ i (a : Σ m, Cell X m) (j : Fin (ra a i)),
      u i (e i ⟨a, j⟩) = X'.fibreChain K' a.2 (i + 1) (ua a i j) ∧ lev i (e i ⟨a, j⟩) = a.1 := by
    intro i a j
    constructor
    · show X'.fibreChain K' ((e i).symm (e i ⟨a, j⟩)).1.2 (i + 1) (ua _ i _) = _
      rw [Equiv.symm_apply_apply]
    · show ((e i).symm (e i ⟨a, j⟩)).1.1 = a.1
      rw [Equiv.symm_apply_apply]
  refine ⟨r, u, lev, fun i => ?_, fun i j m hm => ?_, fun i l => ?_, fun i hi => ?_⟩
  · -- the count of the cells of each dimension
    have := finite_cell (X := X'.Space) i
    let := Fintype.ofFinite (Cell X'.Space i)
    have hD : (X'.newComplex K').rank i = ∑ a : Σ m, Cell X m, Fintype.card (X'.Fibre a.2 i) := by
      show K'.complex.rank i = _
      rw [← Fintype.card_fin (K'.complex.rank i), Fintype.card_congr (K'.order i),
        ← Fintype.card_congr (Equiv.sigmaFiberEquiv fun b => X'.carrier ⟨i, b⟩),
        Fintype.card_sigma]
    have hC : K.complex.rank i = ∑ a : Σ m, Cell X m, if i = a.1 then 1 else 0 := by
      rw [Finset.sum_boole, Nat.cast_id, ← Fintype.card_fin (K.complex.rank i)]
      have := finite_cell (X := X) i
      let := Fintype.ofFinite (Cell X i)
      rw [Fintype.card_congr (K.order i), ← Fintype.card_congr (Equiv.sigmaSubtype i),
        Fintype.card_subtype]
      exact congrArg Finset.card (Finset.filter_congr fun a _ => eq_comm)
    rw [hD, expandRank, hC]
    cases i with
    | zero => simp only [c0, r, pairTops, Finset.sum_add_distrib, add_zero]
    | succ i =>
      simp only [cs, r, pairTops, Finset.sum_add_distrib]
      omega
  · exact congrArg Sigma.fst (X'.carrier_eq_of_fibreChain_ne K' _ hm)
  · -- each basis vector is spanned in its level
    generalize hcar : X'.carrier ⟨i, K'.order i l⟩ = ca
    obtain ⟨n, a⟩ := ca
    have hlev : X'.level K' i l = n := congrArg Sigma.fst hcar
    rw [hlev]
    set IMG := integralFamily (D := X'.newComplex K') (C := K.complex) (X'.localMatrix K')
      (X'.transferMatrix K K') u i '' {c | familyLevel lev (fun d _ => d) i c = n}
    have hB : ∀ j, X'.fibreChain K' a i (X'.localBoundary a i (ua ⟨n, a⟩ i j)) ∈
        Submodule.span ℤ IMG := fun j => Submodule.subset_span
      ⟨.inl (.inl (e i ⟨⟨n, a⟩, j⟩)), (hu i ⟨n, a⟩ j).2, by
        show X'.localMatrix K' i *ᵥ u i _ = _
        rw [(hu i ⟨n, a⟩ j).1]
        exact X'.localMatrix_mulVec_fibreChain K' a _⟩
    have hco : ∀ (w : X'.Fibre a i → ℤ), i = n → HEq w (X'.localCoeff a) →
        X'.fibreChain K' a i w ∈ Submodule.span ℤ IMG := by
      rintro w rfl hw
      cases hw
      obtain ⟨j, rfl⟩ := (K.order i).surjective a
      rw [X'.fibreChain_localCoeff K K' j]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl (.inr j), rfl, rfl⟩)
    have key : ∀ v : X'.Fibre a i → ℤ, X'.fibreChain K' a i v ∈ Submodule.span ℤ IMG := by
      intro v
      show v ∈ (Submodule.span ℤ IMG).comap (X'.fibreChain K' a i)
      cases i with
      | zero =>
        refine Submodule.span_le.2 ?_ (h0 ⟨n, a⟩ v)
        rintro w (⟨j, rfl⟩ | ⟨hn, hw⟩)
        exacts [hB j, hco w hn hw]
      | succ i =>
        refine Submodule.span_le.2 ?_ (h1 ⟨n, a⟩ i v)
        rintro w ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨hn, hw⟩)
        · exact hB j
        · exact Submodule.subset_span
            ⟨.inr (e i ⟨⟨n, a⟩, j⟩), (hu i ⟨n, a⟩ j).2, (hu i ⟨n, a⟩ j).1⟩
        · exact hco w hn hw
    have h := Submodule.smul_mem _ (K'.orientation i l : ℤ) (key (Pi.single ⟨K'.order i l, hcar⟩ 1))
    convert h using 1
    funext m
    show _ = (K'.orientation i l : ℤ) * ((K'.orientation i m : ℤ) * _)
    rcases eq_or_ne m l with rfl | hm
    · rw [Pi.single_eq_same, X'.extendZero_coe a _ ⟨_, hcar⟩, Pi.single_eq_same, mul_one,
        ← Units.val_mul, Int.units_mul_self, Units.val_one]
    · rw [Pi.single_eq_of_ne hm]
      by_cases hc : X'.carrier ⟨i, K'.order i m⟩ = ⟨n, a⟩
      · rw [X'.extendZero_coe a _ ⟨_, hc⟩, Pi.single_eq_of_ne fun h =>
          hm ((K'.order i).injective (congrArg Subtype.val h)), mul_zero, mul_zero]
      · rw [X'.extendZero_of_ne a _ hc, mul_zero, mul_zero]
  · refine Finset.sum_eq_zero fun a _ => hz a i ?_
    obtain ⟨m, c⟩ := a
    refine le_trans ?_ hi
    by_contra h
    exact ((K.order m).symm c).cast (K.complex.rank_eq_zero m (not_le.1 h)) |>.elim0

end Canon.CellularSubdivision
