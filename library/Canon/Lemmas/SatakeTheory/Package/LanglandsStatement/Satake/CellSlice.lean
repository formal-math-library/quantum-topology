import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellNilpotent
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.GradedSlice
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.SliceLocus

/-!
# Orbit and slice coordinates on the big-cell chart

A slot `p` has the level `deg p - N - ν(χ p)`, which is non-negative exactly on the lattice of
`t^ν`. The coordinates of the big-cell chart then have positive weights, the differences of the
levels of their slots, and the field of `t^s e_α` lowers them by `ν α - s`. So the fields of the
cell group have coordinates `z`, `σ` of the chart in which they are triangular on `z` and kill `σ`.

## Main results

* `GrassmannianChart.weight_add_of_coeff_blockField_ne_zero`: fields of graded matrices lower
  weights.
* `LanglandsStatement.MatrixRealisation.exists_slice_cellFields`: the coordinates and the fields.
-/

noncomputable section

universe u

namespace SatakePackage.GrassmannianChart

open _root_.GrassmannianChart

open MvPolynomial _root_.MvPolynomial Matrix

variable {k : Type*} [CommRing k] {J : Type*} {ι κ : J → Type*}
  [∀ j, Fintype (ι j)] [∀ j, Fintype (κ j)]

/-- A family of matrices shifting levels by `δ` gives a field lowering weights by `δ`, if the
coordinates have the differences of levels as weights. -/
theorem weight_add_of_coeff_blockField_ne_zero {A : ∀ j, Matrix (ι j ⊕ κ j) (ι j ⊕ κ j) k}
    {g : ∀ j, ι j → ℤ} {g' : ∀ j, κ j → ℤ} {δ : ℕ}
    (hA : ∀ j x y, A j x y ≠ 0 → Sum.elim (g j) (g' j) y + δ = Sum.elim (g j) (g' j) x)
    (hpos : ∀ j a b, g' j b ≤ g j a) {i : Σ j, ι j × κ j} {m : (Σ j, ι j × κ j) →₀ ℕ}
    (hm : coeff m (blockField A (X i)) ≠ 0) :
    Finsupp.weight (fun i : Σ j, ι j × κ j => (g i.1 i.2.1 - g' i.1 i.2.2).toNat) m + δ =
      (g i.1 i.2.1 - g' i.1 i.2.2).toNat := by
  classical
  obtain ⟨j, a, b⟩ := i
  by_contra hne
  apply hm
  have h0 : A j (Sum.inl a) (Sum.inr b) = 0 ∨ m ≠ 0 := by
    by_contra! h
    refine hne ?_
    have := hA j _ _ h.1
    simp only [Sum.elim_inl, Sum.elim_inr] at this
    rw [h.2]
    simp only [map_zero, zero_add]
    omega
  have h1 : ∀ c, A j (Sum.inr c) (Sum.inr b) = 0 ∨ Finsupp.single ⟨j, a, c⟩ 1 ≠ m := by
    intro c
    by_contra! h
    refine hne ?_
    have := hA j _ _ h.1
    simp only [Sum.elim_inr] at this
    rw [← h.2, Finsupp.weight_single, one_smul]
    have := hpos j a c
    dsimp only
    omega
  have h2 : ∀ c, A j (Sum.inl a) (Sum.inl c) = 0 ∨ Finsupp.single ⟨j, c, b⟩ 1 ≠ m := by
    intro c
    by_contra! h
    refine hne ?_
    have := hA j _ _ h.1
    simp only [Sum.elim_inl] at this
    rw [← h.2, Finsupp.weight_single, one_smul]
    have := hpos j c b
    dsimp only
    omega
  have h3 : ∀ c d, A j (Sum.inr d) (Sum.inl c) = 0 ∨
      Finsupp.single ⟨j, a, d⟩ 1 + Finsupp.single ⟨j, c, b⟩ 1 ≠ m := by
    intro c d
    by_contra! h
    refine hne ?_
    have := hA j _ _ h.1
    simp only [Sum.elim_inl, Sum.elim_inr] at this
    rw [← h.2, map_add, Finsupp.weight_single, Finsupp.weight_single, one_smul, one_smul]
    have := hpos j a d
    have := hpos j c b
    dsimp only
    omega
  rw [blockField_X, velocity]
  simp only [genericBlock, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.of_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, add_mul, Finset.sum_mul]
  rw [coeff_sub, coeff_add, coeff_C, coeff_sum, coeff_sum, Finset.sum_eq_zero, Finset.sum_eq_zero]
  · rcases h0 with h | h
    · simp [h]
    · simp [Ne.symm h]
  · intro c _
    rw [coeff_add, coeff_sum, Finset.sum_eq_zero, add_zero, C_mul_X_eq_monomial, coeff_monomial]
    · rcases h2 c with h | h <;> simp [h]
    · intro d _
      rw [mul_assoc, C_mul_X_eq_monomial, X, monomial_mul, one_mul, coeff_monomial]
      rcases h3 c d with h | h <;> simp [h]
  · intro c _
    rw [mul_comm, C_mul_X_eq_monomial, coeff_monomial]
    rcases h1 c with h | h <;> simp [h]

end SatakePackage.GrassmannianChart

open AlgebraicGeometry CategoryTheory HopfAlgebra DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands MvPolynomial SatakePackage.MvPolynomial

namespace SatakePackage.LanglandsStatement.MatrixRealisation

open _root_.LanglandsStatement _root_.LanglandsStatement.MatrixRealisation

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {ρ : MatrixRealisation k H} {P : BorelTorus k H X}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (ν : X →+ ℤ) (N : ℕ)

/-- The level of a slot: it is non-negative exactly on the lattice of `t^ν`. -/
def slotLevel (j : Fin ρ.count) (p : ρ.Slots j N) : ℤ :=
  (p.down.2 : ℕ) - N - ν ((F j).weight p.down.1)

omit [CharZero k] [Algebra.Smooth k H] in
theorem slotLevel_lt (j : Fin ρ.count) (a : LatticeSlot F ν N j) (b : OtherSlot F ν N j) :
    slotLevel F ν N j b.1 < slotLevel F ν N j a.1 := by
  have ha := a.2
  have hb := b.2
  simp only [InLatticeSlot, not_le] at ha hb
  simp only [slotLevel]
  omega

/-- The field of `t^s ξ`, `ξ` of weight `α`, shifts levels by `ν α - s`. -/
theorem slotLevel_add_of_cellBlock_ne_zero {α : X} {ξ : PointDerivation k H}
    (hξ : ξ ∈ P.weightSpace α) {s : ℕ} (hs : (s : ℤ) ≤ ν α) (j : Fin ρ.count)
    {x y : LatticeSlot F ν N j ⊕ OtherSlot F ν N j} (hxy : cellBlock F ν N ξ s j x y ≠ 0) :
    Sum.elim (fun p : LatticeSlot F ν N j => slotLevel F ν N j p.1)
        (fun p : OtherSlot F ν N j => slotLevel F ν N j p.1) y + ((ν α - s).toNat : ℕ) =
      Sum.elim (fun p : LatticeSlot F ν N j => slotLevel F ν N j p.1)
        (fun p : OtherSlot F ν N j => slotLevel F ν N j p.1) x := by
  have key : ∀ p q : ρ.Slots j N, slotShift N ((F j).lieMatrix ξ) s p q ≠ 0 →
      slotLevel F ν N j q + ((ν α - s).toNat : ℕ) = slotLevel F ν N j p := by
    intro p q hpq
    simp only [slotShift, Matrix.of_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hpq
    have hχ := ((F j).lieMatrix_eq_zero_or (ρ.isComatrix j)
      (P.mem_weightSpace_iff_forall_lie.1 hξ) _ _).resolve_left hpq.2
    simp only [slotLevel, hχ, map_add, hpq.1]
    omega
  rcases x with x | x <;> rcases y with y | y <;> exact key _ _ hxy

/-- The weights of the coordinates. -/
def cellWeight (i : Σ j, LatticeSlot F ν N j × OtherSlot F ν N j) : ℕ :=
  (slotLevel F ν N i.1 i.2.1.1 - slotLevel F ν N i.1 i.2.2.1).toNat

/-- The fields of a triangular family of root vectors have orbit and slice coordinates. -/
theorem exists_sliceCoordinates_cellBlock (hb : ρ.IsBounded N (P.loopPoint ν)) {d : ℕ}
    {α : Fin d → X} {s : Fin d → ℕ} {ξ : Fin d → PointDerivation k H}
    (hinj : Function.Injective fun a => (α a, s a)) (hξ : ∀ a, ξ a ∈ P.weightSpace (α a))
    (hne : ∀ a, ξ a ≠ 0) (hs : ∀ a, (s a : ℤ) < ν (α a))
    (hbr : ∀ a b, ∃ (c : k) (l : Fin d), (a < l ∨ c = 0) ∧
      ⁅GrassmannianChart.blockField (cellBlock F ν N (ξ b) (s b)),
        GrassmannianChart.blockField (cellBlock F ν N (ξ a) (s a))⁆ =
        c • GrassmannianChart.blockField (cellBlock F ν N (ξ l) (s l))) :
    ∃ (p : ℕ) (φ : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k]
        MvPolynomial (Σ j, LatticeSlot F ν N j × OtherSlot F ν N j) k),
      (∀ i, constantCoeff (φ (MvPolynomial.X i)) = 0) ∧
      (∀ a i, GrassmannianChart.blockField (cellBlock F ν N (ξ a) (s a))
        (φ (MvPolynomial.X (Sum.inr i))) = 0) ∧
      (∀ a b, b < a → GrassmannianChart.blockField (cellBlock F ν N (ξ a) (s a))
        (φ (MvPolynomial.X (Sum.inl b))) = 0) ∧
      ∀ a, GrassmannianChart.blockField (cellBlock F ν N (ξ a) (s a))
        (φ (MvPolynomial.X (Sum.inl a))) = 1 := by
  classical
  let M : Matrix (Fin d) (Σ j, LatticeSlot F ν N j × OtherSlot F ν N j) k :=
    Matrix.of fun a i => cellBlock F ν N (ξ a) (s a) i.1 (Sum.inl i.2.1) (Sum.inr i.2.2)
  obtain ⟨J, hJ⟩ := Grassmannian.exists_minor_isUnit (M := M)
    (linearIndependent_cellBlock F ν hb hinj hξ hne hs)
  have hw : ∀ i, 0 < cellWeight F ν N i := fun i => by
    have := slotLevel_lt F ν N i.1 i.2.1 i.2.2
    rw [cellWeight]; omega
  have hδ : ∀ a i m, MvPolynomial.coeff m
      (GrassmannianChart.blockField (cellBlock F ν N (ξ a) (s a)) (MvPolynomial.X i)) ≠ 0 →
      Finsupp.weight (cellWeight F ν N) m + (ν (α a) - s a).toNat = cellWeight F ν N i :=
    fun a i m hm => GrassmannianChart.weight_add_of_coeff_blockField_ne_zero
      (g := fun j (p : LatticeSlot F ν N j) => slotLevel F ν N j p.1)
      (g' := fun j (p : OtherSlot F ν N j) => slotLevel F ν N j p.1)
      (fun j x y hxy => slotLevel_add_of_cellBlock_ne_zero F ν N (hξ a) (hs a).le j hxy)
      (fun j a b => (slotLevel_lt F ν N j a b).le) hm
  have hJ' : IsUnit (Matrix.det (Matrix.of fun a b => constantCoeff
      (GrassmannianChart.blockField (cellBlock F ν N (ξ a) (s a)) (MvPolynomial.X (J b))) :
      Matrix (Fin d) (Fin d) k)) := by
    convert hJ using 3
    exact Matrix.ext fun a b =>
      GrassmannianChart.constantCoeff_blockField _ (J b).1 (J b).2.1 (J b).2.2
  have hbr' : ∀ a b, a < b →
      ⁅GrassmannianChart.blockField (cellBlock F ν N (ξ b) (s b)),
        GrassmannianChart.blockField (cellBlock F ν N (ξ a) (s a))⁆ ∈
      Submodule.span k
        ((fun a => GrassmannianChart.blockField (cellBlock F ν N (ξ a) (s a))) '' Set.Ioi a) := by
    intro a b _
    obtain ⟨c, l, hl, h⟩ := hbr a b
    rw [h]
    rcases hl with hl | rfl
    · exact Submodule.smul_mem _ c (Submodule.subset_span ⟨l, hl, rfl⟩)
    · rw [zero_smul]; exact zero_mem _
  obtain ⟨p, φ, -, h⟩ := exists_slice_coordinates hw hδ hbr' J hJ'
  exact ⟨p, φ, h⟩

/-- The commutator of two fields of a triangular family of root vectors is a multiple of a
later one. -/
theorem exists_lie_blockField_eq_smul {d : ℕ} {α : Fin d → X} {s : Fin d → ℕ}
    {ξ : Fin d → PointDerivation k H} (hξ : ∀ a, ξ a ∈ P.weightSpace (α a))
    (hs : ∀ a, (s a : ℤ) < ν (α a))
    (hbr : ∀ a b, ⁅ξ a, ξ b⁆ = 0 ∨
      ∃ l, a < l ∧ b < l ∧ α l = α a + α b ∧ s l = s a + s b ∧ ∃ c : k, ⁅ξ a, ξ b⁆ = c • ξ l)
    (a b : Fin d) :
    ∃ (c : k) (l : Fin d), (a < l ∨ c = 0) ∧
      ⁅GrassmannianChart.blockField (cellBlock F ν N (ξ b) (s b)),
        GrassmannianChart.blockField (cellBlock F ν N (ξ a) (s a))⁆ =
        c • GrassmannianChart.blockField (cellBlock F ν N (ξ l) (s l)) := by
  rcases hbr a b with h0 | ⟨l, hal, -, -, hsl, c, hc⟩
  · exact ⟨0, a, Or.inr rfl, by
      rw [lie_cellBlock F ν (hξ b) (hξ a) (hs b).le (hs a).le, h0, cellBlock_zero, map_zero,
        zero_smul]⟩
  · exact ⟨c, l, Or.inl hal, by
      rw [lie_cellBlock F ν (hξ b) (hξ a) (hs b).le (hs a).le, hc, cellBlock_smul, map_smul,
        add_comm (s b), ← hsl]⟩

omit [Algebra.Smooth k H] in
/-- The vector fields of multiples have the multiples as commutators. -/
theorem commutator_mem_span {d : ℕ}
    {D : Fin d → Derivation k (MvPolynomial (Σ j, LatticeSlot F ν N j × OtherSlot F ν N j) k)
      (MvPolynomial (Σ j, LatticeSlot F ν N j × OtherSlot F ν N j) k)}
    {v : Fin d → vectorFields (ρ.latticeAmbient N k) (cellOpen F ν N)}
    (hv : ∀ a r, vectorFieldApply (v a) (cellEquiv F ν N r) = cellEquiv F ν N (D a r))
    {a b : Fin d} (h : ∃ (c : k) (l : Fin d), (a < l ∨ c = 0) ∧ ⁅D b, D a⁆ = c • D l) :
    (v b).1 * (v a).1 - (v a).1 * (v b).1 ∈
      Submodule.span k ((fun l => (v l).1) '' Set.Ioi a) := by
  obtain ⟨c, l, hl, h⟩ := h
  rw [coe_bracket_eq_smul (isAffineOpen_cellOpen F ν N) (cellEquiv F ν N) (u := v l) (c := c)
    fun r => by
      rw [hv, hv, hv, hv, hv, ← map_sub, ← Derivation.commutator_apply, h,
        Derivation.smul_apply, map_smul]]
  rcases hl with hl | rfl
  · exact Submodule.smul_mem _ c (Submodule.subset_span ⟨l, hl, rfl⟩)
  · rw [zero_smul]; exact zero_mem _

/-- **Orbit and slice coordinates on the big-cell chart.** -/
theorem exists_slice_cellFields [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
    (hν : P.IsDominant ν) (hb : ρ.IsBounded N (P.loopPoint ν)) :
    ∃ (d p : ℕ) (e : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k]
        Γ((ρ.latticeAmbient N k).left, cellOpen F ν N))
      (v : Fin d → vectorFields (ρ.latticeAmbient N k) (cellOpen F ν N)),
      (d : ℤ) = ν P.twoRho ∧
      (∀ i, ρ.loopClosedPoint N (P.loopPoint ν) ∉
        (ρ.latticeAmbient N k).left.basicOpen (e (MvPolynomial.X i))) ∧
      (∀ a l, vectorFieldApply (v a) (e (MvPolynomial.X (Sum.inr l))) = 0) ∧
      (∀ a, vectorFieldApply (v a) (e (MvPolynomial.X (Sum.inl a))) = 1) ∧
      (∀ a b, b < a → vectorFieldApply (v a) (e (MvPolynomial.X (Sum.inl b))) = 0) ∧
      (∀ a b, a < b → (v b).1 * (v a).1 - (v a).1 * (v b).1 ∈
        Submodule.span k ((fun l => (v l).1) '' Set.Ioi a)) ∧
      (∀ (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))),
        isQuasicoherentDModule (ρ.latticeAmbient N k) M →
        IsInvariantAlong (ρ.ambientAction N) (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M →
        ∀ a, IsNilpotentOn (v a) M) ∧
      ∀ Y : Set (ρ.latticeAmbient N k).left,
        (ρ.ambientAction N).left ⁻¹' Y =
          (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left ⁻¹' Y →
        ∀ a f, (∀ (x) (hx : x ∈ cellOpen F ν N), x ∈ Y →
            f ∈ ((isAffineOpen_cellOpen F ν N).primeIdealOf ⟨x, hx⟩).asIdeal) →
          ∀ (x) (hx : x ∈ cellOpen F ν N), x ∈ Y → vectorFieldApply (v a) f ∈
            ((isAffineOpen_cellOpen F ν N).primeIdealOf ⟨x, hx⟩).asIdeal := by
  refine (P.exists_cellVectors hG hν).elim fun d h => h.elim fun α h => h.elim fun s h =>
    h.elim fun ξ h => ?_
  have hd := h.1
  have hinj := h.2.1
  have hprop := h.2.2.1
  have hbr := h.2.2.2
  have hξ := fun a => (hprop a).2.1
  have hs := fun a => (hprop a).2.2.2.1
  have hsmul := exists_lie_blockField_eq_smul F ν N hξ hs hbr
  refine (exists_sliceCoordinates_cellBlock F ν N hb hinj hξ (fun a => (hprop a).2.2.1) hs
    hsmul).elim fun p hp => hp.elim fun φ hφ => ?_
  choose v hv using fun a => exists_vectorField_chart (isAffineOpen_cellOpen F ν N)
    (cellEquiv F ν N) (GrassmannianChart.blockField (cellBlock F ν N (ξ a) (s a)))
  refine ⟨d, p, φ.trans (cellEquiv F ν N), v, hd, fun i => ?_, fun a l => ?_, fun a => ?_,
    fun a b h => ?_, fun a b _ => ?_, fun M hM hinv a => ?_, fun Y hY a => ?_⟩
  · exact Semipurity.notMem_basicOpen_of_constantCoeff_eq_zero (cellEquiv F ν N)
      (loopClosedPoint_mem_cellOpen F ν hb) (loopClosedPoint_not_mem_basicOpen F ν hb) (hφ.1 i)
  · rw [AlgEquiv.trans_apply, hv, hφ.2.1, map_zero]
  · rw [AlgEquiv.trans_apply, hv, hφ.2.2.2, map_one]
  · rw [AlgEquiv.trans_apply, hv, hφ.2.2.1 a b h, map_zero]
  · exact commutator_mem_span F ν N hv (hsmul a b)
  · exact (cellField_nilpotent_tangent F ν N (hξ a) (hs a) (v a) (hv a)).1 M hM hinv
  · exact (cellField_nilpotent_tangent F ν N (hξ a) (hs a) (v a) (hv a)).2 Y hY

end SatakePackage.LanglandsStatement.MatrixRealisation
