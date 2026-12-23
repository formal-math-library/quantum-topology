import Canon.Lemmas.MainEquivalence.Groups.BlockMatrix
import Canon.Lemmas.MainEquivalence.Groups.IsogenyLie
import Canon.Lemmas.MainEquivalence.Groups.MatrixConjugation
import Canon.Lemmas.MainEquivalence.Groups.SpecialLinear
import Canon.Lemmas.MainEquivalence.Groups.TypeALattice

/-!
# The exchange of two blocks in a group of type `A`

## Main results

* `MainEquivalence.exists_points_blockSwap`: the exchange of two blocks of the same size is
  conjugate to a point of the centre of their Levi subgroup.
-/

noncomputable section

open Coalgebra HopfAlgebra HopfAlgebra.SpecialLinearFunctions WithConv Matrix

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H X : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : Pinning k H X} {m : ℕ} {α : Fin (2 * m + 1) → X}

/-- **The exchange of two blocks** in an adjoint group of type `A` is conjugation by a point `w`,
which is conjugate by `g` to a point `z` of the centre of the Levi subgroup of the blocks. The
point `g` commutes with the diagonal of the two blocks. -/
theorem exists_points_blockSwap (hH : IsReductive k H) (hα : IsTypeA P α)
    (had : AddSubgroup.closure (Set.range α) = ⊤) {x : X →ₗ[ℤ] Fin (2 * m + 1 + 1) → ℤ}
    (hx : ∀ i, x (α i) = Pi.single i.castSucc 1 - Pi.single i.succ 1) {σ : X →+ X}
    (hσ : ∀ y i, x (σ y) i = x y (blockSwap m i)) :
    ∃ w g z : H →ₐ[k] k, toConv w = toConv g * toConv z * (toConv g)⁻¹ ∧
      (∀ l, PointDerivation.adjoint w (torusLie P.torus l) = torusLie P.torus (l.comp σ)) ∧
      (∀ l : X →+ k, l.comp σ = l →
        PointDerivation.adjoint g (torusLie P.torus l) = torusLie P.torus l) ∧
      (∀ l, PointDerivation.adjoint z (torusLie P.torus l) = torusLie P.torus l) ∧
      (∀ a i, PointDerivation.adjoint w (P.rootVector (α (blockRoot a i))) =
        P.rootVector (α (blockRoot (Equiv.swap 0 1 a) i))) ∧
      (∀ i, PointDerivation.adjoint g (P.rootVector (α (blockRoot 0 i)) +
        P.rootVector (α (blockRoot 1 i))) =
          P.rootVector (α (blockRoot 0 i)) + P.rootVector (α (blockRoot 1 i))) ∧
      ∀ a i, PointDerivation.adjoint z (P.rootVector (α (blockRoot a i))) =
        P.rootVector (α (blockRoot a i)) := by
  obtain ⟨hS, hSc, X', _, _, _, P', α', hα', hsc, htor, hvec⟩ :=
    exists_isTypeA_specialLinear k (2 * m + 1)
  obtain ⟨π, f, hπ, hf⟩ := hα'.exists_isIsogeny hS hsc hα hH had
  obtain ⟨g, z, hg, hz, hgz⟩ := exists_rotation_eq (k := k)
  have hw : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) k).det = 1 := by simp [det_fin_two]
  have hws (a : Fin 2) : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) k) * single a a 1 =
      single (Equiv.swap 0 1 a) (Equiv.swap 0 1 a) 1 * !![0, 1; -1, 0] := by
    ext b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp
  have hzs (a : Fin 2) : diagonal z * single a a 1 = single a a 1 * diagonal z := by
    ext b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp
  have : Algebra.Smooth k (SpecialLinearFunctions k (2 * m + 1 + 1)) := hS.1
  have hE (i) : tangentMatrix (P'.rootVector (α' i)) = single i.castSucc i.succ 1 := by
    ext a b
    exact hvec i a b
  have hE' (a : Fin 2) (i : Fin m) : tangentMatrix (P'.rootVector (α' (blockRoot a i))) =
      blockMatrix (single a a 1) (single i.castSucc i.succ 1) := by
    rw [hE, castSucc_blockRoot, succ_blockRoot, single_eq_blockMatrix]
  have hv (i) : PointDerivation.map π (P'.rootVector (α' i)) = P.rootVector (α i) := by
    rw [← hf, hπ.map_rootVector]
  -- tangent vectors of the torus
  have htl (l : X →+ k) : ∃ ξ d, PointDerivation.map π ξ = torusLie P.torus l ∧
      tangentMatrix ξ = diagonal d ∧ ∀ i, d i.castSucc - d i.succ = l (α i) := by
    obtain ⟨l, rfl⟩ := hπ.bijective_comp.2 l
    have hd : tangentMatrix (torusLie P'.torus l) =
        diagonal fun i ↦ tangentMatrix (torusLie P'.torus l) i i := by
      ext i j
      rcases eq_or_ne i j with rfl | h
      · rw [diagonal_apply_eq]
      · rw [diagonal_apply_ne _ h, tangentMatrix_apply, toForm_torusLie, htor i j h, map_zero]
    refine ⟨_, _, hπ.map_torusLie l, hd, fun i ↦ ?_⟩
    have h := congrArg tangentMatrix
      (P'.mem_weightSpace_iff_forall_lie.1 (P'.rootVector_mem (α' i)) l)
    rw [tangentMatrix_lie, map_smul, hE, hd] at h
    have h' := congrFun (congrFun h i.castSucc) i.succ
    simpa [hf] using h'
  have hconj {G : Matrix _ _ k} (hG : G.det = 1) {ξ η}
      (h : G * tangentMatrix ξ = tangentMatrix η * G) :
      PointDerivation.adjoint ((lift (k := k) G hG).comp (π : H →ₐ[k] _))
        (PointDerivation.map π ξ) = PointDerivation.map π η := by
    rw [adjoint_comp_map, adjoint_lift hG h]
  -- the exchange of the blocks on the torus
  have hsum (l : X →+ k) (d : Fin (2 * m + 1 + 1) → k)
      (hd : ∀ i, d i.castSucc - d i.succ = l (α i)) (y : X) : l y = ∑ i, x y i * d i := by
    have h : l = .mk' (fun y ↦ ∑ i, (x y i : k) * d i) fun y z ↦ by
        simp [add_mul, Finset.sum_add_distrib] := by
      refine AddMonoidHom.eq_of_eqOn_dense had ?_
      rintro _ ⟨i, rfl⟩
      simp [hx, ← hd, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
    exact DFunLike.congr_fun h y
  have hdσ {l : X →+ k} {d d' : Fin (2 * m + 1 + 1) → k}
      (hd : ∀ i, d i.castSucc - d i.succ = l (α i))
      (hd' : ∀ i, d' i.castSucc - d' i.succ = l (σ (α i))) (h0 : ∑ i, d i = 0)
      (h0' : ∑ i, d' i = 0) (i) : d' i = d (blockSwap m i) := by
    have h (i : Fin (2 * m + 1)) : d' i.castSucc - d' i.succ =
        d (blockSwap m i.castSucc) - d (blockSwap m i.succ) := by
      rw [hd', hsum l d hd, ← Equiv.sum_comp (blockSwap m)]
      simp [hσ, hx, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, blockSwap_blockSwap]
    refine sub_eq_zero.1 (congrFun (eq_zero_of_castSucc_eq_succ
      (δ := fun i ↦ d' i - d (blockSwap m i)) (fun i ↦ ?_) ?_) i)
    · linear_combination h i
    · rw [Finset.sum_sub_distrib, h0', Equiv.sum_comp (blockSwap m) d, h0, sub_zero]
  refine ⟨(lift (k := k) _ (det_blockMatrix (m := m) hw)).comp (π : H →ₐ[k] _),
    (lift (k := k) _ (det_blockMatrix (m := m) hg)).comp (π : H →ₐ[k] _),
    (lift (k := k) _ (det_blockMatrix (m := m) hz)).comp (π : H →ₐ[k] _), ?_, fun l ↦ ?_,
    fun l hl ↦ ?_, fun l ↦ ?_, fun a i ↦ ?_, fun i ↦ ?_, fun a i ↦ ?_⟩
  · have key (a b : SpecialLinearFunctions k (2 * m + 1 + 1) →ₐ[k] k) :
        toConv (a.comp (π : H →ₐ[k] _)) * toConv (b.comp (π : H →ₐ[k] _)) =
          toConv ((toConv a * toConv b).ofConv.comp (π : H →ₐ[k] _)) :=
      (congrArg toConv (AlgHom.convMul_comp_bialgHom_distrib _ _ π)).symm
    have hdet : (blockMatrix (m := m) (g * diagonal z) 1).det = 1 :=
      det_blockMatrix (by rw [det_mul, hg, hz, one_mul])
    rw [eq_mul_inv_iff_mul_eq, key, key,
      lift_mul_lift _ _ hdet (by rw [blockMatrix_mul, hgz, one_mul]),
      lift_mul_lift _ _ hdet (by rw [blockMatrix_mul, one_mul])]
  · obtain ⟨ξ, d, hξ, hd, hdl⟩ := htl l
    obtain ⟨η, d', hη, hd', hdl'⟩ := htl (l.comp σ)
    have := hdσ hdl hdl' (by rw [← trace_diagonal, ← hd, trace_tangentMatrix])
      (by rw [← trace_diagonal, ← hd', trace_tangentMatrix])
    rw [← hξ, ← hη]
    refine hconj _ ?_
    rw [hd, hd', diagonal_eq_blockMatrix, diagonal_eq_blockMatrix]
    simp only [mul_add, add_mul, blockMatrix_mul, this, blockSwap_apply, hws, one_mul, mul_one,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact add_comm _ _
  · obtain ⟨ξ, d, hξ, hd, hdl⟩ := htl l
    have := hdσ hdl (fun i ↦ (hdl i).trans (DFunLike.congr_fun hl (α i)).symm)
    rw [← hξ]
    refine hconj _ ?_
    have h0 : ∑ i, d i = 0 := by rw [← trace_diagonal, ← hd, trace_tangentMatrix]
    rw [hd, diagonal_eq_blockMatrix]
    simp only [fun i ↦ (this h0 h0 (blockEquiv m (1, i))).trans (by rw [blockSwap_apply,
      Equiv.swap_apply_right]), blockMatrix_add_blockMatrix, blockMatrix_mul, one_mul, mul_one]
  · obtain ⟨ξ, d, hξ, hd, hdl⟩ := htl l
    rw [← hξ]
    refine hconj _ ?_
    rw [hd, diagonal_eq_blockMatrix]
    simp only [mul_add, add_mul, blockMatrix_mul, hzs, one_mul, mul_one]
  · rw [← hv, ← hv]
    refine hconj _ ?_
    rw [hE', hE', blockMatrix_mul, blockMatrix_mul, one_mul, mul_one, hws]
  · rw [← hv, ← hv, ← map_add]
    refine hconj _ ?_
    rw [map_add, hE', hE', blockMatrix_add_blockMatrix, blockMatrix_mul, blockMatrix_mul]
    simp only [one_mul, mul_one]
  · rw [← hv]
    refine hconj _ ?_
    rw [hE', blockMatrix_mul, blockMatrix_mul, one_mul, mul_one, hzs]

end MainEquivalence

end
