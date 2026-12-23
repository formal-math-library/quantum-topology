import Canon.Lemmas.SatakeTheory.SchubertCells.IwahoriSlice

/-!
# Slice coordinates adapted to an orbit of root points

Let `Q` be a set of affine roots `(i, s)` with `0 ≤ s < l(α_i)`, closed under addition.  It can be
numbered so that the bracket of two of its root vectors is a multiple of an earlier one, and the
big-cell chart at `t^l` has coordinates `z`, `σ` such that the fields of the root vectors kill `σ`
and are triangular on `z`.

## Main results

* `SatakeTheory.MainEquivalence.exists_orbitOrder`: the numbering.
* `SatakeTheory.MainEquivalence.exists_orbitSlice`: the coordinates.
-/

universe u

noncomputable section

open HopfAlgebra MvPolynomial

namespace SatakeTheory.MainEquivalence

open LanglandsStatement LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {ρ : MatrixRealisation k H} {P : BorelTorus k H X}
  (l : X →+ ℤ) {ι : Type*} [Finite ι] {R : RootDatum ι X (X →+ ℤ)} (F : RootDecomposition P.torus R)

/-- A set of affine roots that move `t^l` and is closed under addition can be numbered so that the
bracket of two root vectors is a multiple of an earlier one. -/
theorem exists_orbitOrder {Q : Set (ι × ℕ)} (hQ : ∀ q ∈ Q, (q.2 : ℤ) < l (R.root q.1))
    (hadd : ∀ p ∈ Q, ∀ q ∈ Q, ∀ i, R.root i = R.root p.1 + R.root q.1 → (i, p.2 + q.2) ∈ Q) :
    ∃ (d : ℕ) (r : Fin d → ι × ℕ), Function.Injective r ∧ Set.range r = Q ∧
      ∀ a a', a' < a → ⁅F.rootVec (r a).1, F.rootVec (r a').1⁆ = 0 ∨
        ∃ m, m < a ∧ (r m).2 = (r a).2 + (r a').2 ∧
          ∃ c : k, ⁅F.rootVec (r a).1, F.rootVec (r a').1⁆ = c • F.rootVec (r m).1 := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ i, l (R.root i) < B := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun i => l (R.root i)).bddAbove
    exact ⟨B + 1, fun i => (hB ⟨i, rfl⟩).trans_lt (lt_add_one B)⟩
  have : Finite Q := by
    refine Finite.of_injective (β := ι × Fin B.toNat)
      (fun p => (p.1.1, ⟨p.1.2, by have := hQ _ p.2; have := hB p.1.1; omega⟩)) fun p q h => ?_
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  have := Fintype.ofFinite Q
  let K : Q → ℤ := fun p => -l (R.root p.1.1)
  let e₀ := (Fintype.equivFin Q).symm
  let e : Fin (Fintype.card Q) ≃ Q := (Tuple.sort (K ∘ e₀)).trans e₀
  have hmono : Monotone (K ∘ e) := Tuple.monotone_sort (K ∘ e₀)
  have hlt : ∀ a a', K (e a) < K (e a') → a < a' := fun a a' h =>
    not_le.1 fun hle => (hmono hle).not_gt h
  refine ⟨Fintype.card Q, fun a => (e a).1, Subtype.val_injective.comp e.injective,
    (e.surjective.range_comp Subtype.val).trans Subtype.range_val, fun a a' _ => ?_⟩
  refine or_iff_not_imp_left.2 fun h0 => ?_
  set p := e a with hp
  set q := e a' with hq
  have hp2 := hQ _ p.2
  have hq2 := hQ _ q.2
  have hw : ∀ t : X →+ k, ⁅torusLie P.torus t, ⁅F.rootVec p.1.1, F.rootVec q.1.1⁆⁆ =
      t (R.root p.1.1 + R.root q.1.1) • ⁅F.rootVec p.1.1, F.rootVec q.1.1⁆ := fun t => by
    rw [leibniz_lie, F.lie_torus, F.lie_torus, smul_lie, lie_smul, ← add_smul, map_add]
  rcases F.eigen_cases h0 hw with ⟨hz, -⟩ | ⟨i, hi, hmem⟩
  · have := congrArg l hz
    rw [map_add, map_zero] at this
    omega
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  let m : Q := ⟨(i, p.1.2 + q.1.2), hadd _ p.2 _ q.2 i hi⟩
  have hKm : K m < K p := by
    change -l (R.root i) < -l (R.root p.1.1)
    rw [hi, map_add]
    omega
  exact ⟨e.symm m, hlt _ _ (by simpa [← hp] using hKm), by simp [m, ← hp, ← hq],
    c, by simpa [m, ← hp, ← hq] using hc.symm⟩

omit [Finite ι] in
/-- **Orbit and slice coordinates**: the fields of the root vectors kill the slice coordinates and
the later orbit coordinates. -/
theorem exists_orbitSlice [Algebra.Smooth k H] (Fw : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j))
    {N : ℕ} (hb : ρ.IsBounded N (P.loopPoint l)) {d : ℕ} {r : Fin d → ι × ℕ}
    (hinj : Function.Injective r) (hr : ∀ a, ((r a).2 : ℤ) < l (R.root (r a).1))
    (hbr : ∀ a a', a' < a → ⁅F.rootVec (r a).1, F.rootVec (r a').1⁆ = 0 ∨
        ∃ m, m < a ∧ (r m).2 = (r a).2 + (r a').2 ∧
          ∃ c : k, ⁅F.rootVec (r a).1, F.rootVec (r a').1⁆ = c • F.rootVec (r m).1) :
    ∃ (p : ℕ) (φ : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k]
        MvPolynomial (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) k),
      (∀ i, constantCoeff (φ (MvPolynomial.X i)) = 0) ∧
      (∀ a i, GrassmannianChart.blockField (cellBlock Fw l N (F.rootVec (r a).1) (r a).2)
        (φ (MvPolynomial.X (Sum.inr i))) = 0) ∧
      (∀ a a', a < a' → GrassmannianChart.blockField (cellBlock Fw l N (F.rootVec (r a).1) (r a).2)
        (φ (MvPolynomial.X (Sum.inl a'))) = 0) ∧
      ∀ a, GrassmannianChart.blockField (cellBlock Fw l N (F.rootVec (r a).1) (r a).2)
        (φ (MvPolynomial.X (Sum.inl a))) = 1 := by
  have hξ : ∀ a, F.rootVec (r a).1 ∈ P.weightSpace (R.root (r a).1) :=
    fun a => P.mem_weightSpace_iff_forall_lie.2 fun t => F.lie_torus t _
  obtain ⟨p, φ, -, h0, hσ, hz, h1⟩ := exists_sliceCoordinates_of_lt Fw l N hb
    (α := fun a : Fin d => R.root (r a.rev).1) (s := fun a => (r a.rev).2)
    (ξ := fun a => F.rootVec (r a.rev).1) (fun a a' h => by
      simp only [Prod.mk.injEq] at h
      exact Fin.rev_injective (hinj (Prod.ext (R.root.injective h.1) h.2)))
    (fun a => hξ _) (fun a => F.rootVec_ne_zero _) (fun a => hr _) fun a a' haa' => by
      rw [lie_cellBlock Fw l (hξ _) (hξ _) (hr _).le (hr _).le]
      rcases hbr a.rev a'.rev (Fin.rev_lt_rev.2 haa') with h0 | ⟨m, hm, hsm, c, hc⟩
      · rw [h0, cellBlock_zero, map_zero]
        exact zero_mem _
      · rw [hc, cellBlock_smul, map_smul, add_comm (r a'.rev).2, ← hsm]
        exact Submodule.smul_mem _ c (Submodule.subset_span
          ⟨m.rev, Fin.lt_rev_iff.2 hm, by simp only [Fin.rev_rev]⟩)
  have hl (a : Fin d) : ((renameEquiv k (Fin.revPerm.sumCongr (Equiv.refl (Fin p)))).trans φ)
      (MvPolynomial.X (Sum.inl a)) = φ (MvPolynomial.X (Sum.inl a.rev)) := by simp
  have hr (i : Fin p) : ((renameEquiv k ((Fin.revPerm (n := d)).sumCongr (Equiv.refl _))).trans φ)
      (MvPolynomial.X (Sum.inr i)) = φ (MvPolynomial.X (Sum.inr i)) := by simp
  refine ⟨p, (renameEquiv k (Fin.revPerm.sumCongr (Equiv.refl _))).trans φ, ?_, ?_, ?_, ?_⟩
  · rintro (a | i)
    · rw [hl, h0]
    · rw [hr, h0]
  · exact fun a i => by rw [hr]; simpa only [Fin.rev_rev] using hσ a.rev i
  · exact fun a a' h => by
      rw [hl]
      simpa only [Fin.rev_rev] using hz a.rev a'.rev (Fin.rev_lt_rev.2 h)
  · exact fun a => by
      rw [hl]
      simpa only [Fin.rev_rev] using h1 a.rev

end SatakeTheory.MainEquivalence
