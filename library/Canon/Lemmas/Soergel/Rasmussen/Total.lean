import Canon.Lemmas.Soergel.Rasmussen.Complex

/-!
# The total Koszul cohomology of a balanced complex of bimodules

On the Koszul chains of a complex `M` of graded bimodules the sum `dKR N` of the Koszul
differential of Hochschild homology and of the exterior multiplication by the operators `π_i`
squares to zero when `M` is balanced: it is the differential of the Koszul factorization of the
potential `∑ i, (x_i^(N+1) ⊗ 1 - 1 ⊗ x_i^(N+1))` with coefficients in `M`. It anticommutes with
the signed differential of `M`. This file contains the cohomology of `dKR N` on the chains of
each homological degree (`totalCohomology`), the map induced on it by the differential of `M`
(`totalMap`) and the homology of these maps (`totalHomology`).
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (N : ℕ)

/-- The sum of the Koszul differential of Hochschild homology and of the exterior
multiplication by the operators `π_i`. -/
def dKR : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n) → M.carrier) :=
  M.hochschildDiff + M.dMinus N

/-- The Koszul differential of Hochschild homology squares to zero. -/
theorem hochschildDiff_hochschildDiff (f : Finset (Fin n) → M.carrier) :
    M.hochschildDiff (M.hochschildDiff f) = 0 := by
  rw [hochschildDiff_eq]
  exact koszulDiff_koszulDiff _ (fun i j => LinearMap.ext fun m => M.theta_comm_apply i j m) f

/-- The operator `dKR N` squares to zero on a balanced complex. -/
theorem dKR_dKR (h : M.IsBalanced N) (f : Finset (Fin n) → M.carrier) :
    M.dKR N (M.dKR N f) = 0 := by
  simp only [dKR, LinearMap.add_apply, map_add]
  rw [M.hochschildDiff_hochschildDiff, M.dMinus_dMinus, zero_add, add_zero, add_comm]
  exact M.hochschildDiff_dMinus N h f

/-- The signed differential of `M` anticommutes with `dKR N`. -/
theorem vertSigned_dKR (f : Finset (Fin n) → M.carrier) :
    M.vertSigned (M.dKR N f) + M.dKR N (M.vertSigned f) = 0 := by
  simp only [dKR, LinearMap.add_apply, map_add]
  have h1 := M.hochschildDiff_vertSigned f
  have h2 := M.dMinus_vertSigned N f
  calc _ = (M.hochschildDiff (M.vertSigned f) + M.vertSigned (M.hochschildDiff f)) +
        (M.dMinus N (M.vertSigned f) + M.vertSigned (M.dMinus N f)) := by abel
    _ = 0 := by rw [h1, h2, add_zero]

/-- The Koszul chains of degree `s`, for the grading in which `dKR N` has degree `N + 1`, and
of homological degree `b`: the value at a set of `c` variables has internal degree
`s + (N - 1) c` and homological degree `b`. -/
def totalPiece (s b : ℤ) : Submodule k (Finset (Fin n) → M.carrier) where
  carrier := {f | ∀ I : Finset (Fin n), f I ∈ M.piece (s + ((N : ℤ) - 1) * (I.card : ℤ)) b}
  add_mem' := fun hf hg I => add_mem (hf I) (hg I)
  zero_mem' := fun _ => zero_mem _
  smul_mem' := fun c _ hf I => Submodule.smul_mem _ c (hf I)

theorem mem_totalPiece {s b : ℤ} {f : Finset (Fin n) → M.carrier} :
    f ∈ M.totalPiece N s b ↔
      ∀ I : Finset (Fin n), f I ∈ M.piece (s + ((N : ℤ) - 1) * (I.card : ℤ)) b :=
  Iff.rfl

/-- The Koszul differential of Hochschild homology raises the degree by `N + 1`. -/
theorem hochschildDiff_mem_totalPiece {s b : ℤ} {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ M.totalPiece N s b) : M.hochschildDiff f ∈ M.totalPiece N (s + (N + 1)) b := by
  intro J
  rw [hochschildDiff_eq, koszulDiff_apply']
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ ?_
  have hc : ((insert i J).card : ℤ) = (J.card : ℤ) + 1 := by
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]
    push_cast
    ring
  have h1 := M.theta_mem i (hf (insert i J))
  rw [hc] at h1
  rwa [show s + ((N : ℤ) - 1) * ((J.card : ℤ) + 1) + 2 =
    s + ((N : ℤ) + 1) + ((N : ℤ) - 1) * (J.card : ℤ) by ring] at h1

/-- The exterior multiplication by the operators `π_i` raises the degree by `N + 1`. -/
theorem dMinus_mem_totalPiece {s b : ℤ} {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ M.totalPiece N s b) : M.dMinus N f ∈ M.totalPiece N (s + (N + 1)) b := by
  intro I
  rw [dMinus_apply]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ ?_
  have hc : ((I.erase i).card : ℤ) = (I.card : ℤ) - 1 := by
    rw [Finset.card_erase_of_mem hi]
    have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  have h1 := M.arcOp_mem N i (hf (I.erase i))
  rw [hc] at h1
  rwa [show s + ((N : ℤ) - 1) * ((I.card : ℤ) - 1) + 2 * (N : ℤ) =
    s + ((N : ℤ) + 1) + ((N : ℤ) - 1) * (I.card : ℤ) by ring] at h1

/-- The operator `dKR N` raises the degree by `N + 1` and preserves the homological degree. -/
theorem dKR_mem_totalPiece {s b : ℤ} {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ M.totalPiece N s b) : M.dKR N f ∈ M.totalPiece N (s + (N + 1)) b :=
  add_mem (M.hochschildDiff_mem_totalPiece N hf) (M.dMinus_mem_totalPiece N hf)

/-- The signed differential of `M` preserves the degree and raises the homological degree by
one. -/
theorem vertSigned_mem_totalPiece {s b : ℤ} {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ M.totalPiece N s b) : M.vertSigned f ∈ M.totalPiece N s (b + 1) := by
  intro I
  rw [vertSigned_apply]
  exact Submodule.smul_of_tower_mem _ _ (M.d_mem _ _ _ (hf I))

/-- The cycles of `dKR N` of degree `s` and homological degree `b`. -/
def totalCycles (s b : ℤ) : Submodule k (Finset (Fin n) → M.carrier) :=
  M.totalPiece N s b ⊓ LinearMap.ker (M.dKR N)

/-- The boundaries of `dKR N` of degree `s` and homological degree `b`. -/
def totalBoundaries (s b : ℤ) : Submodule k (Finset (Fin n) → M.carrier) :=
  (M.totalPiece N (s - (N + 1)) b).map (M.dKR N)

/-- The cohomology of `dKR N` on the Koszul chains of the term of homological degree `b`, in
degree `s`: the cohomology of the Koszul factorization with coefficients in that term, both
parities together. -/
abbrev totalCohomology (s b : ℤ) : Type :=
  ↥(M.totalCycles N s b) ⧸ (M.totalBoundaries N s b).submoduleOf (M.totalCycles N s b)

/-- The signed differential of `M` maps cycles of `dKR N` to cycles. -/
theorem vertSigned_mem_totalCycles {s b b' : ℤ} (hb : b + 1 = b')
    (f : Finset (Fin n) → M.carrier) (hf : f ∈ M.totalCycles N s b) :
    M.vertSigned f ∈ M.totalCycles N s b' := by
  subst hb
  refine ⟨M.vertSigned_mem_totalPiece N hf.1, ?_⟩
  have h1 := M.vertSigned_dKR N f
  have h2 : M.dKR N f = 0 := hf.2
  rw [h2, map_zero, zero_add] at h1
  exact h1

/-- The signed differential of `M` maps boundaries of `dKR N` to boundaries. -/
theorem vertSigned_mem_totalBoundaries {s b b' : ℤ} (hb : b + 1 = b')
    (f : Finset (Fin n) → M.carrier) (hf : f ∈ M.totalBoundaries N s b) :
    M.vertSigned f ∈ M.totalBoundaries N s b' := by
  subst hb
  obtain ⟨g, hg, rfl⟩ := hf
  refine ⟨-M.vertSigned g, neg_mem (M.vertSigned_mem_totalPiece N hg), ?_⟩
  rw [map_neg, neg_eq_iff_add_eq_zero, add_comm]
  exact M.vertSigned_dKR N g

/-- The map induced by the differential of `M` on the cohomology of `dKR N`, from homological
degree `b` to `b' = b + 1`. -/
def totalMap (s b b' : ℤ) (hb : b + 1 = b') :
    M.totalCohomology N s b →ₗ[k] M.totalCohomology N s b' :=
  Submodule.mapQ _ _
    (M.vertSigned.restrict (p := M.totalCycles N s b) (q := M.totalCycles N s b')
      (M.vertSigned_mem_totalCycles N hb))
    fun z hz => M.vertSigned_mem_totalBoundaries N hb z.1 hz

/-- The homology, in homological degree `b`, of the complex formed by the cohomologies of
`dKR N` on the terms of `M`, in degree `s`. For the Rouquier complex of a braid word it is the
`sl(N)` homology of the closed braid. -/
abbrev totalHomology (s b : ℤ) : Type :=
  ↥(LinearMap.ker (M.totalMap N s b (b + 1) rfl)) ⧸
    (LinearMap.range (M.totalMap N s (b - 1) b (sub_add_cancel b 1))).submoduleOf
      (LinearMap.ker (M.totalMap N s b (b + 1) rfl))

end BimoduleComplex

end Soergel
