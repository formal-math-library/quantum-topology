import Canon.Lemmas.MainEquivalence.Regular.CellVectors
import Canon.MainEquivalence.BorelForm

/-!
# Sums of fundamental weights

A dominant one-parameter group `l` of a maximal torus of a reductive group is zero exactly on the
positive roots whose coroots vanish on the sum of the fundamental weights for the simple roots on
which `l` is positive.

## Main results

* `RootPairing.Base.apply_root_eq_zero_iff`: roots and coroots, from the simple ones.
* `HopfAlgebra.CellDatum.apply_eq_zero_iff_of_isCoroot`: for the sum of the weights.
-/

noncomputable section

universe u

open HopfAlgebra RootPairing

/-- A functional `l` that is positive or zero on the simple roots vanishes on the positive roots
whose coroots kill a weight, if this holds for the simple roots. -/
theorem RootPairing.Base.apply_root_eq_zero_iff {ι X Y : Type*} [Finite ι] [AddCommGroup X]
    [AddCommGroup Y] {R : RootPairing ι ℤ X Y} (b : R.Base) {l : X →+ ℤ} {x : X}
    (h : ∀ j ∈ b.support, l (R.root j) = 0 ∧ R.coroot' j x = 0 ∨
      0 < l (R.root j) ∧ 0 < R.coroot' j x) {i : ι} (hi : b.IsPos i) :
    l (R.root i) = 0 ↔ R.coroot' i x = 0 := by
  have := Fintype.ofFinite ι
  have hpos (i : ι) : 0 < R.RootForm (R.root i) (R.root i) := by
    rw [R.rootForm_root_self]
    refine Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩
    rw [R.pairing_same]
    norm_num
  have key (i : ι) : R.RootForm (R.root i) (R.root i) * R.coroot' i x =
      2 * R.RootForm (R.root i) x := by
    have h := congrArg (R.toLinearMap x) (R.rootForm_self_smul_coroot i)
    rw [map_smul, map_nsmul, R.toLinearMap_apply_apply_Polarization] at h
    exact h.trans (nsmul_eq_mul _ _)
  have h₁ : ∀ m ∈ AddSubmonoid.closure (R.root '' b.support),
      l m = 0 ∧ R.RootForm m x = 0 ∨ 0 < l m ∧ 0 < R.RootForm m x := fun m hm ↦ by
    induction hm using AddSubmonoid.closure_induction with
    | mem m hm =>
      obtain ⟨j, hj, rfl⟩ := hm
      have h₂ := key j
      refine (h j hj).imp (fun ⟨h₃, h₄⟩ ↦ ⟨h₃, ?_⟩) fun ⟨h₃, h₄⟩ ↦ ⟨h₃, ?_⟩
      · rw [h₄, mul_zero] at h₂
        omega
      · have := mul_pos (hpos j) h₄
        omega
    | zero => simp
    | add m n _ _ hm hn =>
      rw [map_add, map_add, LinearMap.add_apply]
      omega
  have h₂ := key i
  rcases h₁ _ (b.root_mem_closure_of_isPos hi) with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · rw [h₄, mul_zero] at h₂
    exact iff_of_true h₃ ((mul_eq_zero.1 h₂).resolve_left (hpos i).ne')
  · refine iff_of_false h₃.ne' fun h₅ ↦ ?_
    rw [h₅, mul_zero] at h₂
    omega

namespace HopfAlgebra.CellDatum

/-- **The sum of the fundamental weights** for the simple roots on which a dominant `l` is positive
vanishes exactly on the coroots of the roots that `l` kills. -/
theorem apply_eq_zero_iff_of_isCoroot {k H Λ Y : Type u} {ι : Type*} [Finite ι] [Field k]
    [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup Y]
    {D : CellDatum k H ι Λ Y} [D.P.IsReduced] {b : D.P.Base} {n : b.support → ℕ}
    (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {P : BorelTorus k H Λ}
    (hD : D.torus = P.torus) (hb : P.positiveRoots = D.P.root '' {i | b.IsPos i})
    {J : Set b.support} {l : Λ →+ ℤ} (hJ : ∀ j ∈ J, 0 < l (D.P.root j))
    (hJ' : ∀ j ∉ J, l (D.P.root j) = 0) {α : Λ} (hα : α ∈ P.positiveRoots) {c : Λ →+ ℤ}
    (hc : P.IsCoroot α c) : l α = 0 ↔ c (∑ᶠ j ∈ J, (V j).weight 0) = 0 := by
  classical
  obtain ⟨i, hi, rfl⟩ := hb ▸ hα
  obtain ⟨F⟩ := D.nonempty_rootDecomposition (hD ▸ P.torus_surjective)
  obtain ⟨_, -, h₀⟩ := (hD ▸ F : RootDecomposition P.torus D.P).exists_hasBasedRootDatum (P := P)
  rw [hc.unique P (h₀.isCoroot i)]
  refine b.apply_root_eq_zero_iff (fun j hj ↦ ?_) hi
  have h₁ : D.P.coroot' j (∑ᶠ j ∈ J, (V j).weight 0) =
      if ⟨j, hj⟩ ∈ J then D.P.coroot' j ((V ⟨j, hj⟩).weight 0) else 0 := by
    rw [finsum_mem_def, finsum_eq_sum_of_fintype, map_sum]
    refine (Finset.sum_eq_single ⟨j, hj⟩ (fun j' _ h ↦ ?_) fun h ↦
      absurd (Finset.mem_univ _) h).trans ?_
    · rw [Set.indicator_apply]
      split_ifs
      · exact (V j').coroot'_eq_zero j hj fun h' ↦ h (Subtype.ext h'.symm)
      · exact map_zero _
    · rw [Set.indicator_apply]
      split_ifs
      · rfl
      · exact map_zero _
  rw [h₁]
  split_ifs with h
  · exact .inr ⟨hJ _ h, (V ⟨j, hj⟩).coroot'_pos⟩
  · exact .inl ⟨hJ' _ h, rfl⟩

end HopfAlgebra.CellDatum
