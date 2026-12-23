import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellSlice

/-!
# Slice coordinates adapted to an Iwahori orbit

The fields of the root vectors `t^s e_i` with `s < l(α_i)` of the big-cell chart at `t^l` are
numbered so that those of negative affine roots come first. The bracket of two of them is a
multiple of a later one, so the chart has coordinates `z`, `σ` in which they are triangular on `z`
and kill `σ`.

## Main results

* `HopfAlgebra.CellDatum.exists_cellRootOrder`: the numbering.
* `LanglandsStatement.MatrixRealisation.exists_sliceCoordinates_of_lt`: coordinates for a family
  triangular for brackets.
* `LanglandsStatement.MatrixRealisation.exists_rootSlice`: the coordinates.
-/

set_option maxSynthPendingDepth 3

universe u

noncomputable section

open HopfAlgebra

namespace SatakePackage.HopfAlgebra.CellDatum

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {ι : Type*}
  [Finite ι] (D : CellDatum k H ι X (X →+ ℤ)) (b : D.P.Base)
  {φ : H →ₐc[k] AddMonoidAlgebra k X} (F : RootDecomposition φ D.P) (l : X →+ ℤ)

omit [IsAlgClosed k] [Module.Finite ℤ X] in
/-- The affine roots `(i, s)` with `0 ≤ s < l(α_i)` can be numbered with the negative ones first
so that the bracket of two root vectors is a multiple of a later one. -/
theorem exists_cellRootOrder :
    ∃ (d : ℕ) (r : Fin d → ι × ℕ), Function.Injective r ∧
      (∀ p : ι × ℕ, p ∈ Set.range r ↔ (p.2 : ℤ) < l (D.P.root p.1)) ∧
      (∀ a a', D.IsPosAffine b (r a).1 (r a).2 → ¬D.IsPosAffine b (r a').1 (r a').2 → a' < a) ∧
      ∀ a a', a < a' → ⁅F.rootVec (r a).1, F.rootVec (r a').1⁆ = 0 ∨
        ∃ m, a < m ∧ (r m).2 = (r a).2 + (r a').2 ∧
          ∃ c : k, ⁅F.rootVec (r a).1, F.rootVec (r a').1⁆ = c • F.rootVec (r m).1 := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ i, l (D.P.root i) < B := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun i => l (D.P.root i)).bddAbove
    exact ⟨B + 1, fun i => (hB ⟨i, rfl⟩).trans_lt (lt_add_one B)⟩
  let A := {p : ι × ℕ // (p.2 : ℤ) < l (D.P.root p.1)}
  have : Finite A := by
    refine Finite.of_injective (β := ι × Fin B.toNat)
      (fun p => (p.1.1, ⟨p.1.2, by have := p.2; have := hB p.1.1; omega⟩)) fun p q h => ?_
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  have := Fintype.ofFinite A
  let K : A → ℤ := fun p =>
    (if D.IsPosAffine b p.1.1 p.1.2 then B else 0) + l (D.P.root p.1.1)
  let e₀ := (Fintype.equivFin A).symm
  let e : Fin (Fintype.card A) ≃ A := (Tuple.sort (K ∘ e₀)).trans e₀
  have hmono : Monotone (K ∘ e) := Tuple.monotone_sort (K ∘ e₀)
  have hlt : ∀ a a', K (e a) < K (e a') → a < a' := fun a a' h =>
    not_le.1 fun hle => (hmono hle).not_gt h
  refine ⟨Fintype.card A, fun a => (e a).1, Subtype.val_injective.comp e.injective, fun p => ?_,
    fun a a' ha ha' => hlt _ _ ?_, fun a a' haa' => ?_⟩
  · refine ⟨?_, fun h => ⟨e.symm ⟨p, h⟩, by simp⟩⟩
    rintro ⟨a, rfl⟩
    exact (e a).2
  · have h1 := hB (e a').1.1
    have h2 := (e a).2
    simp only [K, if_pos ha, if_neg ha']
    omega
  · refine or_iff_not_imp_left.2 fun h0 => ?_
    set p := e a with hp
    set q := e a' with hq
    have hKle : K p ≤ K q := hmono haa'.le
    have hp2 : ((p.1.2 : ℤ)) < l (D.P.root p.1.1) := p.2
    have hq2 : ((q.1.2 : ℤ)) < l (D.P.root q.1.1) := q.2
    have hw : ∀ t : X →+ k, ⁅torusLie φ t, ⁅F.rootVec p.1.1, F.rootVec q.1.1⁆⁆ =
        t (D.P.root p.1.1 + D.P.root q.1.1) • ⁅F.rootVec p.1.1, F.rootVec q.1.1⁆ := fun t => by
      rw [leibniz_lie, F.lie_torus, F.lie_torus, smul_lie, lie_smul, ← add_smul, map_add]
    rcases F.eigen_cases h0 hw with ⟨hz, -⟩ | ⟨i, hi, hmem⟩
    · have := congrArg l hz
      rw [map_add, map_zero] at this
      omega
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
    have hli : l (D.P.root i) = l (D.P.root p.1.1) + l (D.P.root q.1.1) := by rw [hi, map_add]
    let m : A := ⟨(i, p.1.2 + q.1.2), by push_cast; omega⟩
    have hKm : K p < K m := by
      simp only [K, m]
      by_cases hpP : D.IsPosAffine b p.1.1 p.1.2
      · have hqP : D.IsPosAffine b q.1.1 q.1.2 := by
          by_contra hqN
          simp only [K, if_pos hpP, if_neg hqN] at hKle
          have := hB q.1.1
          omega
        have hmP : D.IsPosAffine b i ((p.1.2 + q.1.2 : ℕ) : ℤ) := by
          rcases hpP with h | ⟨h, hpi⟩
          · left; push_cast; omega
          rcases hqP with h' | ⟨h', hqi⟩
          · left; push_cast; omega
          exact Or.inr ⟨by push_cast; omega,
            D.isPos_of_root_eq le_rfl (p := 1) (q := 1) (by rw [one_smul, one_smul, hi]) hpi hqi⟩
        rw [if_pos hpP, if_pos hmP]
        omega
      · rw [if_neg hpP]
        split_ifs
        · have := hB p.1.1
          omega
        · omega
    exact ⟨e.symm m, hlt _ _ (by simpa [← hp] using hKm), by simp [m, ← hp, ← hq],
      c, by simpa [m, ← hp, ← hq] using hc.symm⟩

end SatakePackage.HopfAlgebra.CellDatum

open AlgebraicGeometry DerivedGeometry MvPolynomial SatakePackage.MvPolynomial

namespace SatakePackage.LanglandsStatement.MatrixRealisation

open _root_.LanglandsStatement _root_.LanglandsStatement.MatrixRealisation

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {ρ : MatrixRealisation k H} {P : BorelTorus k H X}
  (Fw : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (l : X →+ ℤ) (N : ℕ)

/-- The fields of a family of root vectors, each bracket with a later one being in the span of
those after the first, have orbit and slice coordinates. -/
theorem exists_sliceCoordinates_of_lt (hb : ρ.IsBounded N (P.loopPoint l)) {d : ℕ}
    {α : Fin d → X} {s : Fin d → ℕ} {ξ : Fin d → PointDerivation k H}
    (hinj : Function.Injective fun a => (α a, s a)) (hξ : ∀ a, ξ a ∈ P.weightSpace (α a))
    (hne : ∀ a, ξ a ≠ 0) (hs : ∀ a, (s a : ℤ) < l (α a))
    (hbr : ∀ a b, a < b →
      ⁅GrassmannianChart.blockField (cellBlock Fw l N (ξ b) (s b)),
        GrassmannianChart.blockField (cellBlock Fw l N (ξ a) (s a))⁆ ∈ Submodule.span k
          ((fun c => GrassmannianChart.blockField (cellBlock Fw l N (ξ c) (s c))) '' Set.Ioi a)) :
    ∃ (p : ℕ) (φ : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k]
        MvPolynomial (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) k),
      d + p = Fintype.card (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) ∧
      (∀ i, constantCoeff (φ (MvPolynomial.X i)) = 0) ∧
      (∀ a i, GrassmannianChart.blockField (cellBlock Fw l N (ξ a) (s a))
        (φ (MvPolynomial.X (Sum.inr i))) = 0) ∧
      (∀ a b, b < a → GrassmannianChart.blockField (cellBlock Fw l N (ξ a) (s a))
        (φ (MvPolynomial.X (Sum.inl b))) = 0) ∧
      ∀ a, GrassmannianChart.blockField (cellBlock Fw l N (ξ a) (s a))
        (φ (MvPolynomial.X (Sum.inl a))) = 1 := by
  classical
  obtain ⟨J, hJ⟩ := Grassmannian.exists_minor_isUnit
    (linearIndependent_cellBlock Fw l hb hinj hξ hne hs)
  refine exists_slice_coordinates (w := cellWeight Fw l N) (δ := fun a => (l (α a) - s a).toNat)
    (fun i => ?_) (fun a i m hm => ?_) hbr J ?_
  · have := slotLevel_lt Fw l N i.1 i.2.1 i.2.2
    rw [cellWeight]
    omega
  · exact GrassmannianChart.weight_add_of_coeff_blockField_ne_zero
      (g := fun j (q : LatticeSlot Fw l N j) => slotLevel Fw l N j q.1)
      (g' := fun j (q : OtherSlot Fw l N j) => slotLevel Fw l N j q.1)
      (fun j x y hxy => slotLevel_add_of_cellBlock_ne_zero Fw l N (hξ a) (hs a).le j hxy)
      (fun j a b => (slotLevel_lt Fw l N j a b).le) hm
  · convert hJ using 3
    exact Matrix.ext fun a b =>
      GrassmannianChart.constantCoeff_blockField _ (J b).1 (J b).2.1 (J b).2.2

variable {ι : Type*} [Finite ι] (D : CellDatum k H ι X (X →+ ℤ)) (b : D.P.Base)
  (F : RootDecomposition P.torus D.P)

/-- **Orbit and slice coordinates with the negative affine roots first.** -/
theorem exists_rootSlice (hb : ρ.IsBounded N (P.loopPoint l)) :
    ∃ (d p : ℕ) (r : Fin d → ι × ℕ) (φ : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k]
        MvPolynomial (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) k),
      Function.Injective r ∧
      (∀ q : ι × ℕ, q ∈ Set.range r ↔ (q.2 : ℤ) < l (D.P.root q.1)) ∧
      (∀ a a', D.IsPosAffine b (r a).1 (r a).2 → ¬D.IsPosAffine b (r a').1 (r a').2 → a' < a) ∧
      d + p = Fintype.card (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) ∧
      (∀ i, constantCoeff (φ (MvPolynomial.X i)) = 0) ∧
      (∀ a i, GrassmannianChart.blockField (cellBlock Fw l N (F.rootVec (r a).1) (r a).2)
        (φ (MvPolynomial.X (Sum.inr i))) = 0) ∧
      (∀ a a', a' < a → GrassmannianChart.blockField (cellBlock Fw l N (F.rootVec (r a).1) (r a).2)
        (φ (MvPolynomial.X (Sum.inl a'))) = 0) ∧
      ∀ a, GrassmannianChart.blockField (cellBlock Fw l N (F.rootVec (r a).1) (r a).2)
        (φ (MvPolynomial.X (Sum.inl a))) = 1 := by
  obtain ⟨d, r, hinj, hrange, hsep, hbr⟩ := D.exists_cellRootOrder b F l
  have hξ : ∀ a, F.rootVec (r a).1 ∈ P.weightSpace (D.P.root (r a).1) :=
    fun a => P.mem_weightSpace_iff_forall_lie.2 fun t => F.lie_torus t _
  have hs : ∀ a, ((r a).2 : ℤ) < l (D.P.root (r a).1) := fun a => (hrange _).1 ⟨a, rfl⟩
  obtain ⟨p, φ, h⟩ := exists_sliceCoordinates_of_lt Fw l N hb
    (α := fun a => D.P.root (r a).1) (s := fun a => (r a).2)
    (ξ := fun a => F.rootVec (r a).1) (fun a a' h => by
      simp only [Prod.mk.injEq] at h
      exact hinj (Prod.ext (D.P.root.injective h.1) h.2))
    hξ (fun a => F.rootVec_ne_zero _) hs fun a a' haa' => by
      rw [lie_cellBlock Fw l (hξ a') (hξ a) (hs a').le (hs a).le]
      rcases hbr a a' haa' with h0 | ⟨m, hm, hsm, c, hc⟩
      · rw [h0, cellBlock_zero, map_zero]
        exact zero_mem _
      · rw [hc, cellBlock_smul, map_smul, add_comm (r a').2, ← hsm]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨m, hm, rfl⟩)
  exact ⟨d, p, r, φ, hinj, hrange, hsep, h⟩

end SatakePackage.LanglandsStatement.MatrixRealisation
