/-
The sectors of the classical Ising interaction.
-/
import Canon.Lemmas.Quantum.Lattice.IsingModel
import Canon.Quantum.Lattice.KuboHall

/-!
# Ground states of the Ising interaction in one sector

In a ground state of a diagonal interaction a configuration has no weight if setting it to zero on a
smaller volume always lowers the energy.  So local operations on the all-zero ground state of the
Ising interaction lead to no other ground state.

* `Quantum.Lattice.IsGroundState.apply_matrixUnit_eq_zero`: configurations without weight.
* `Quantum.Lattice.PlanarModel.isOnlyInSector_ising`: the all-zero state of the Ising interaction.
-/

open Filter Topology
open scoped ComplexOrder

namespace Quantum.Lattice

section Diagonal

variable {V : Type*} [DecidableEq V] {n : ℕ} [NeZero n] {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {Φ : ∀ X : Finset V, VolumeOp (fun _ => n) X}

omit [NeZero n] in
/-- A diagonal operator is the combination of the diagonal units with its values. -/
theorem diagonalOp_eq_sum (Y : Finset V) (g : (∀ _ : Y, Fin n) → ℝ) :
    diagonalOp Y g = ∑ s, (g s : ℂ) • matrixUnit (d := fun _ => n) Y s s := by
  simp only [diagonalOp, matrixUnit, ← map_smul, ← map_sum]
  congr 1
  ext a b
  simp [Matrix.sum_apply, Matrix.single_apply, Matrix.diagonal_apply, ite_and]

/-- In a ground state of a diagonal interaction a configuration has no weight if setting it to zero
on a smaller volume lowers the energy, whatever it is around that volume. -/
theorem IsGroundState.apply_matrixUnit_eq_zero {φ : A →ₗ[ℂ] ℂ} (hφ : IsGroundState ι Φ φ)
    (E : ∀ Z : Finset V, (∀ _ : Z, Fin n) → ℝ) (hΦ : ∀ Z, Φ Z = diagonalOp Z (E Z))
    {I Y : Finset V} (hIY : I ⊆ Y) (hY : ∀ Z, Φ Z ≠ 0 → ¬ Disjoint Z I → Z ⊆ Y)
    (t : ∀ _ : Y, Fin n) (hE : ∀ s : ∀ _ : Y, Fin n,
      (∀ i (hi : i ∈ I), s ⟨i, hIY hi⟩ = t ⟨i, hIY hi⟩) →
      ∑ Z : Y.powerset, E Z.1 (fun i => if (i : V) ∈ I then 0 else
        s ⟨i, Finset.mem_powerset.1 Z.2 i.2⟩) <
      ∑ Z : Y.powerset, E Z.1 fun i => s ⟨i, Finset.mem_powerset.1 Z.2 i.2⟩) :
    φ (ι Y (matrixUnit Y t t)) = 0 := by
  have hι := hφ.isQuasiLocalAlgebra
  let F : (∀ _ : Y, Fin n) → ℝ := fun t =>
    ∑ Z : Y.powerset, E Z.1 fun i => t ⟨i, Finset.mem_powerset.1 Z.2 i.2⟩
  let r : (∀ _ : Y, Fin n) → ∀ _ : Y, Fin n := fun t i => if (i : V) ∈ I then 0 else t i
  let u : ∀ _ : I, Fin n := fun i => t ⟨i, hIY i.2⟩
  let g : (∀ _ : Y, Fin n) → ℝ := fun s =>
    if (fun i : I => s ⟨i, hIY i.2⟩) = u then F (r s) - F s else 0
  have hH : volumeHamiltonian Φ Y = diagonalOp Y F :=
    opMatrix_injective (by rw [opMatrix_volumeHamiltonian E hΦ, opMatrix_diagonalOp])
  set c := includeOp hIY (matrixUnit (d := fun _ => n) I (fun _ => 0) u) with hc
  have hcm : ∀ x s, opMatrix c x s =
      if x = r s ∧ (fun i : I => s ⟨i, hIY i.2⟩) = u then 1 else 0 := fun x s => by
    rw [hc, opMatrix_includeOp, opMatrix_matrixUnit, Matrix.single_apply, ← ite_and]
    refine if_congr ⟨fun h => ⟨funext fun i => ?_, h.2.2.symm⟩, fun h =>
      ⟨fun i hi => ?_, funext fun i => ?_, h.2.symm⟩⟩ rfl rfl
    · by_cases hi : (i : V) ∈ I
      · exact (congrFun h.2.1 ⟨i, hi⟩).symm.trans (if_pos hi).symm
      · exact (h.1 i hi).trans (if_neg hi).symm
    · exact (congrFun h.1 i).trans (if_neg hi)
    · exact ((congrFun h.1 _).trans (if_pos i.2)).symm
  have hs : opMatrix (star c) = star (opMatrix c) := by
    conv_lhs => rw [show c = Matrix.toEuclideanCLM (𝕜 := ℂ) (opMatrix c) from
      (StarAlgEquiv.apply_symm_apply _ c).symm, ← map_star]
    exact StarAlgEquiv.symm_apply_apply _ _
  have key : star c * (diagonalOp Y F * c - c * diagonalOp Y F) = diagonalOp Y g := by
    refine opMatrix_injective (Matrix.ext fun s s' => ?_)
    have h1 : opMatrix (star c * (diagonalOp Y F * c - c * diagonalOp Y F)) =
        star (opMatrix c) * (opMatrix (diagonalOp Y F) * opMatrix c -
          opMatrix c * opMatrix (diagonalOp Y F)) := by
      rw [← hs]
      simp only [opMatrix, map_mul, map_sub]
    rw [h1, opMatrix_diagonalOp, opMatrix_diagonalOp, Matrix.mul_apply, Matrix.diagonal_apply]
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.star_apply, hcm]
    split_ifs with h
    · subst h
      simp only [g]
      split_ifs with hu
      · rw [Finset.sum_eq_single (r s) (fun x _ hx => by simp [hx]) (by simp)]
        simp [hu]
      · simp [hu]
    · refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : x = r s ∧ (fun i : I => s ⟨i, hIY i.2⟩) = u
      · by_cases h2 : x = r s' ∧ (fun i : I => s' ⟨i, hIY i.2⟩) = u
        · refine absurd (funext fun i => ?_) h
          by_cases hi : (i : V) ∈ I
          · exact congrFun (h1.2.trans h2.2.symm) ⟨i, hi⟩
          · have := congrFun (h1.1.symm.trans h2.1) i
            simpa [r, hi] using this
        · simp [h2]
      · simp [h1]
  have hp : ∀ s, ∃ p : ℝ, 0 ≤ p ∧ φ (ι Y (matrixUnit Y s s)) = p := fun s => by
    have := hφ.isState.apply_star_mul_self_nonneg (ι Y (matrixUnit Y s s))
    rw [← map_star, ← map_mul, star_matrixUnit, matrixUnit_mul, if_pos rfl] at this
    exact ⟨_, (Complex.nonneg_iff.1 this).1,
      Complex.ext rfl (by simp [(Complex.nonneg_iff.1 this).2])⟩
  choose p hp0 hp using hp
  obtain ⟨b, hb, hb0⟩ := hφ.nonneg I (matrixUnit I (fun _ => 0) u)
  rw [tendsto_nhds_unique hb (tendsto_commutator hι hIY hY _), ← hι.apply_includeOp hIY,
    ← map_star, ← map_mul, hH, ← hc, key, diagonalOp_eq_sum, map_sum, map_sum] at hb0
  simp only [map_smul, smul_eq_mul, hp, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.zero_le_real] at hb0
  have hg : ∀ s, g s * p s ≤ 0 := fun s => by
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (hp0 s)
    simp only [g]
    split_ifs with h
    · exact sub_nonpos.2 (hE s fun i hi => congrFun h ⟨i, hi⟩).le
    · exact le_rfl
  have h0 := (Finset.sum_eq_zero_iff_of_nonpos fun s _ => hg s).1
    (le_antisymm (Finset.sum_nonpos fun s _ => hg s) hb0) t (Finset.mem_univ t)
  have hgt : g t < 0 := by
    simp only [g, u, if_true]
    exact sub_neg.2 (hE t fun _ _ => rfl)
  rw [hp, (mul_eq_zero.1 h0).resolve_left hgt.ne, Complex.ofReal_zero]

/-- The projection of a smaller volume is diagonal. -/
theorem includeOp_vacuumProj {X Y : Finset V} (h : X ⊆ Y) :
    includeOp h (vacuumProj n X) = diagonalOp Y fun t =>
      open scoped Classical in if ∀ i (hi : i ∈ X), t ⟨i, h hi⟩ = 0 then 1 else 0 := by
  classical
  refine opMatrix_injective (Matrix.ext fun s t => ?_)
  rw [opMatrix_includeOp, opMatrix_vacuumProj, opMatrix_diagonalOp, Matrix.single_apply,
    Matrix.diagonal_apply, ← ite_and]
  by_cases hs : s = t ∧ ∀ i (hi : i ∈ X), t ⟨i, h hi⟩ = 0
  · obtain ⟨rfl, hs⟩ := hs
    rw [if_pos ⟨fun _ _ => rfl, funext fun i => (hs i i.2).symm, funext fun i => (hs i i.2).symm⟩,
      if_pos rfl, if_pos hs, Complex.ofReal_one]
  · rw [if_neg fun h' => hs ⟨funext fun i => ?_, fun i hi => (congrFun h'.2.2 ⟨i, hi⟩).symm⟩]
    · split_ifs with h1 h2
      · exact absurd ⟨h1, h1 ▸ h2⟩ hs
      · rw [Complex.ofReal_zero]
      · rfl
    · by_cases hi : (i : V) ∈ X
      · exact (congrFun h'.2.1 ⟨i, hi⟩).symm.trans (congrFun h'.2.2 ⟨i, hi⟩)
      · exact h'.1 i hi

end Diagonal

namespace PlanarModel

variable {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}

/-- A bond of the Ising interaction is a site with its right neighbour. -/
theorem exists_bond {Z : Finset (Fin 2 → ℤ)} (hZ : ising Z ≠ 0) :
    ∃ p : Fin 2 → ℤ, Z = {p, ![p 0 + 1, p 1]} := by
  by_contra hn
  refine hZ (opMatrix_injective ?_)
  rw [ising, opMatrix_diagonalOp]
  ext a b
  simp [bondEnergy, hn, opMatrix]

/-- The all-zero state is the only ground state of the Ising interaction in its sector. -/
theorem isOnlyInSector_ising (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {ω : A →ₗ[ℂ] ℂ}
    (hω : IsVacuum ι ω) : IsOnlyInSector ι ising ω := fun φ hφ hs => by
  classical
  refine IsVacuum.ext hι hω ⟨hφ.isState, fun X₀ => eq_of_forall_dist_le fun ε hε => ?_⟩
  obtain ⟨X, c, hc⟩ := hs (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x ∈ X₀ ∪ X, ∀ k, |x k| < N := by
    refine ⟨(X₀ ∪ X).sup (fun x => ∑ k, (x k).natAbs) + 1, fun x hx k => ?_⟩
    have h1 : ∑ k, (x k).natAbs ≤ _ :=
      Finset.le_sup (f := fun x : Fin 2 → ℤ => ∑ k, (x k).natAbs) hx
    have h2 : (x k).natAbs ≤ ∑ k, (x k).natAbs :=
      Finset.single_le_sum (f := fun k => (x k).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ k)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Nat.lt_succ_of_le (h2.trans h1)
  set I : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N with hI
  have hmI : ∀ x, x ∈ I ↔ |x 0| ≤ N ∧ |x 1| ≤ N := fun x => by
    simp [hI, Fintype.mem_piFinset, abs_le]
  set B := I.filter fun x => |x 0| = (N : ℤ) with hB
  have hIY : I ⊆ nearby I := Finset.subset_union_left
  have hBY : B ⊆ nearby I := (Finset.filter_subset _ _).trans hIY
  have h0I : X₀ ⊆ I := fun x hx =>
    (hmI x).2 ⟨(hN x (Finset.mem_union_left _ hx) 0).le, (hN x (Finset.mem_union_left _ hx) 1).le⟩
  have hBX : Disjoint B X := Finset.disjoint_left.2 fun x hx hx' =>
    (hN x (Finset.mem_union_right _ hx') 0).ne (Finset.mem_filter.1 hx).2
  -- configurations that vanish at the ends of the rows but not on the box have no weight
  have hz : ∀ t : ∀ _ : nearby I, Fin 2, (∀ i (hi : i ∈ B), t ⟨i, hBY hi⟩ = 0) →
      (∃ i, ∃ hi : i ∈ I, t ⟨i, hIY hi⟩ ≠ 0) → φ (ι _ (matrixUnit _ t t)) = 0 := by
    rintro t ht ⟨i₀, hi₀, ht₀⟩
    refine hφ.apply_matrixUnit_eq_zero bondEnergy (fun _ => rfl) hIY (fun Z hZ hd => ?_) t
      fun s hs => ?_
    · obtain ⟨p, rfl⟩ := exists_bond hZ
      obtain ⟨x, hxZ, hxI⟩ := Finset.not_disjoint_iff.1 hd
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxZ hy
      simp only [nearby, Finset.mem_union, Finset.mem_image]
      rcases hxZ with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Or.inl hxI
      · exact Or.inr (Or.inl ⟨_, hxI, rfl⟩)
      · exact Or.inr (Or.inr ⟨_, hxI, by ext k; fin_cases k <;> simp⟩)
      · exact Or.inl hxI
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image
        (Finset.univ.filter fun i : I => t ⟨i, hIY i.2⟩ ≠ 0) (fun i => (i : Fin 2 → ℤ) 0)
        ⟨⟨i₀, hi₀⟩, by simpa using ht₀⟩
      have hti : t ⟨i, hIY i.2⟩ ≠ 0 := (Finset.mem_filter.1 hi).2
      have hiN : |(i : Fin 2 → ℤ) 0| < N :=
        lt_of_le_of_ne ((hmI _).1 i.2).1 fun h => hti (ht i (Finset.mem_filter.2 ⟨i.2, h⟩))
      have hj : ![(i : Fin 2 → ℤ) 0 + 1, (i : Fin 2 → ℤ) 1] ∈ I :=
        (hmI _).2 ⟨by simp only [Matrix.cons_val_zero]; rw [abs_lt] at hiN; rw [abs_le]; omega,
          ((hmI _).1 i.2).2⟩
      have htj : t ⟨_, hIY hj⟩ = 0 := by
        by_contra h
        have := hmax ⟨_, hj⟩ (by simpa using h)
        simp at this
      have hZ : ({(i : Fin 2 → ℤ), ![(i : Fin 2 → ℤ) 0 + 1, (i : Fin 2 → ℤ) 1]} :
          Finset (Fin 2 → ℤ)) ∈ (nearby I).powerset := by
        simp [Finset.insert_subset_iff, hIY hj, hIY i.2]
      refine Finset.sum_lt_sum (fun Z _ => ?_) ⟨⟨_, hZ⟩, Finset.mem_univ _, ?_⟩
      · simp only [bondEnergy]
        split_ifs with h1 h2
        · exact le_rfl
        · obtain ⟨⟨p, hp⟩, j, k, hjk⟩ := h1
          have he : ∀ j k : Z.1, s ⟨j, Finset.mem_powerset.1 Z.2 j.2⟩ =
              s ⟨k, Finset.mem_powerset.1 Z.2 k.2⟩ := fun j k => by
            by_contra h
            exact h2 ⟨⟨p, hp⟩, j, k, h⟩
          have hend : ∀ j k : Z.1, (j : Fin 2 → ℤ) ∈ I → (k : Fin 2 → ℤ) ∉ I →
              s ⟨j, Finset.mem_powerset.1 Z.2 j.2⟩ = 0 := fun j k hj hk => by
            refine (hs j hj).trans (ht j (Finset.mem_filter.2 ⟨hj, ?_⟩))
            have hjZ : (j : Fin 2 → ℤ) ∈ ({p, ![p 0 + 1, p 1]} : Finset _) := hp ▸ j.2
            have hkZ : (k : Fin 2 → ℤ) ∈ ({p, ![p 0 + 1, p 1]} : Finset _) := hp ▸ k.2
            rw [hmI] at hj hk
            have hd : ((k : Fin 2 → ℤ) 0 ≤ (j : Fin 2 → ℤ) 0 + 1 ∧
                (j : Fin 2 → ℤ) 0 ≤ (k : Fin 2 → ℤ) 0 + 1) ∧
                (k : Fin 2 → ℤ) 1 = (j : Fin 2 → ℤ) 1 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hjZ hkZ
              rcases hjZ with h | h <;> rcases hkZ with h' | h' <;> simp [h, h'] <;> omega
            refine le_antisymm hj.1 (not_lt.1 fun h => hk ⟨?_, hd.2 ▸ hj.2⟩)
            rw [abs_lt] at h
            rw [abs_le]
            omega
          refine absurd ?_ hjk
          by_cases hj : (j : Fin 2 → ℤ) ∈ I <;> by_cases hk : (k : Fin 2 → ℤ) ∈ I
          · rw [if_pos hj, if_pos hk]
          · rw [if_pos hj, if_neg hk, ← he j k, hend j k hj hk]
          · rw [if_neg hj, if_pos hk, he j k, hend k j hk hj]
          · rw [if_neg hj, if_neg hk, he j k]
        · exact zero_le_one
        · exact le_rfl
      · simp only [bondEnergy]
        rw [if_neg, if_pos]
        · exact zero_lt_one
        · refine ⟨⟨_, rfl⟩, ⟨_, Finset.mem_insert_self _ _⟩,
            ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, ?_⟩
          rw [hs _ i.2, hs _ hj, htj]
          exact hti
        · rintro ⟨-, ⟨j, hjZ⟩, ⟨k, hkZ⟩, h⟩
          refine h ?_
          have hmem : ∀ x ∈ ({(i : Fin 2 → ℤ), ![(i : Fin 2 → ℤ) 0 + 1, (i : Fin 2 → ℤ) 1]} :
              Finset (Fin 2 → ℤ)), x ∈ I := fun x hx => by
            rcases Finset.mem_insert.1 hx with rfl | hx
            · exact i.2
            · exact Finset.mem_singleton.1 hx ▸ hj
          rw [if_pos (hmem j hjZ), if_pos (hmem k hkZ)]
  have hB1 : ‖φ (ι B (vacuumProj 2 B)) - 1‖ ≤ ε := by
    have hP := isStarProjection_vacuumProj (n := 2) B
    have h1 := hc (ι B (vacuumProj 2 B))
    have h2 := hc 1
    have h3 : ω (star (ι X c) * ι B (vacuumProj 2 B) * ι X c) = ω (star (ι X c) * 1 * ι X c) := by
      rw [mul_assoc, (hι.commute_apply hBX _ _).eq, ← mul_assoc, mul_one,
        (hω.isState.apply_compress (hP.map (ι B)) (hω.apply_proj B) _).2]
    rw [h3] at h1
    rw [hφ.isState.apply_one] at h2
    have h4 : ‖ι B (vacuumProj 2 B)‖ ≤ 1 := IsStarProjection.norm_le _ (hP.map (ι B))
    have h5 : ‖(1 : A)‖ ≤ 1 := IsStarProjection.norm_le _ (.one A)
    have h6 := norm_sub_le_norm_sub_add_norm_sub (φ (ι B (vacuumProj 2 B)))
      (ω (star (ι X c) * 1 * ι X c)) 1
    rw [norm_sub_rev] at h2
    nlinarith
  have hp : ∀ s, ∃ p : ℝ, 0 ≤ p ∧ φ (ι (nearby I) (matrixUnit _ s s)) = p := fun s => by
    have := hφ.isState.apply_star_mul_self_nonneg (ι (nearby I) (matrixUnit _ s s))
    rw [← map_star, ← map_mul, star_matrixUnit, matrixUnit_mul, if_pos rfl] at this
    exact ⟨_, (Complex.nonneg_iff.1 this).1,
      Complex.ext rfl (by simp [(Complex.nonneg_iff.1 this).2])⟩
  choose p hp0 hp using hp
  have hval : ∀ {X : Finset (Fin 2 → ℤ)} (h : X ⊆ nearby I), φ (ι X (vacuumProj 2 X)) =
      ((∑ s, (if ∀ i (hi : i ∈ X), s ⟨i, h hi⟩ = 0 then 1 else 0) * p s : ℝ) : ℂ) := fun {X} h => by
    rw [← hι.apply_includeOp h, includeOp_vacuumProj, diagonalOp_eq_sum, map_sum, map_sum]
    push_cast
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, map_smul, hp, smul_eq_mul]
  have h1 : ∑ s, p s = 1 := by
    have := congrArg (φ ∘ ι (nearby I)) (sum_matrixUnit_self (d := fun _ => 2) (nearby I))
    simp only [Function.comp_apply, map_sum, map_one, hφ.isState.apply_one, hp] at this
    exact_mod_cast this
  rw [hval hBY, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_le] at hB1
  rw [hval (h0I.trans hIY), dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_le]
  refine ⟨hB1.1.trans (sub_le_sub_right (Finset.sum_le_sum fun s _ => ?_) _), ?_⟩
  · by_cases hs : ∀ i (hi : i ∈ B), s ⟨i, hBY hi⟩ = 0
    · by_cases hs' : ∀ i (hi : i ∈ X₀), s ⟨i, hIY (h0I hi)⟩ = 0
      · rw [if_pos hs, if_pos hs']
      · push Not at hs'
        obtain ⟨i, hi, hi'⟩ := hs'
        have := hz s hs ⟨i, h0I hi, hi'⟩
        rw [hp, Complex.ofReal_eq_zero] at this
        rw [this, mul_zero, mul_zero]
    · rw [if_neg hs, zero_mul]
      exact mul_nonneg (by split_ifs <;> norm_num) (hp0 s)
  · exact (sub_nonpos.2 ((Finset.sum_le_sum fun s _ => mul_le_of_le_one_left (hp0 s)
      (by split_ifs <;> norm_num)).trans h1.le)).trans hε.le

end PlanarModel

end Quantum.Lattice
