import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInclusion

/-!
# Level points under the inclusion of a level in the next

A loop of level `N + 1` whose point lies in the ambient of level `N` has level `N`. So for a closed
set of points of the affine Grassmannian the closed set of its points of level `N` is the preimage
of that of level `N + 1`, and the semi-infinite cells of level `N` are the preimages of those of
level `N + 1`.

## Main results

* `SatakeTheory.LevelTransfer.isBounded_of_ambientInclusion_eq`
* `SatakeTheory.LevelTransfer.mem_semiInfiniteCell_iff`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsStatement.MatrixRealisation
  HopfAlgebra

namespace SatakeTheory.LevelTransfer

variable {k : Type u} [Field k]

/-- Frames giving the same point of the disjoint union of the Grassmannians have the same span. -/
theorem span_row_eq_of_chartPoint_latticeFactorι_eq {ι : Type u} [Fintype ι]
    {d d' : Fin (Fintype.card ι + 1)} {M : Matrix (Fin d) ι k} {M' : Matrix (Fin d') ι k}
    {J : Fin d → ι} {J' : Fin d' → ι} {h : IsUnit (M.submatrix id J).det}
    {h' : IsUnit (M'.submatrix id J').det}
    (he : Grassmannian.chartPoint (k := k) M J h ≫ latticeFactorι k ι d =
      Grassmannian.chartPoint (k := k) M' J' h' ≫ latticeFactorι k ι d') :
    Submodule.span k (Set.range M.row) = Submodule.span k (Set.range M'.row) := by
  obtain rfl : d = d' := latticeFactorι_eq k ι
    (z := (Grassmannian.chartPoint (k := k) M J h).base (IsLocalRing.closedPoint k))
    (z' := (Grassmannian.chartPoint (k := k) M' J' h').base (IsLocalRing.closedPoint k))
    (congrArg (fun f => f.base (IsLocalRing.closedPoint k)) he)
  exact Grassmannian.span_row_eq_of_chartPoint_eq ((cancel_mono (latticeFactorι k ι d)).1 he)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) {N : ℕ}

open scoped Matrix in
/-- A loop of level `N + 1` whose windows have no bottom slots and contain the new top slots has
level `N`. -/
theorem isBounded_of_window_succ {g : LoopGroup k H k} (hg : ρ.IsBounded (N + 1) g)
    (hbot : ∀ j, ∀ y ∈ ρ.window (N + 1) g j, ∀ a, y ⟨a, ⟨0, by omega⟩⟩ = 0)
    (htop : ∀ j a, Pi.single (ρ.slotInclusion j N (Sum.inr a)) 1 ∈ ρ.window (N + 1) g j) :
    ρ.IsBounded N g := by
  intro j a b n hn
  obtain hn | rfl : n < -((N + 1 : ℕ) : ℤ) ∨ n = -((N + 1 : ℕ) : ℤ) := by
    push_cast
    omega
  · exact hg j a b n hn
  refine ⟨?_, ?_⟩
  · have := hbot j _ (Submodule.subset_span ⟨(b, 0), rfl⟩) a
    simpa [matrix] using this
  · have hA : ∀ a b, ρ.matrix g j a b ∈ LaurentSeries.degreeGE (-(N + 1 : ℕ) : ℤ) ∧
        ρ.matrix g⁻¹ j a b ∈ LaurentSeries.degreeGE (-(N + 1 : ℕ) : ℤ) := fun a b => by
      refine ⟨fun m hm => (hg j a b m hm).1, fun m hm => ?_⟩
      simpa only [matrix, Matrix.of_apply, inv_apply] using (hg j a b m hm).2
    let y : Fin (ρ.size j) × Fin (2 * (N + 1)) → k := Pi.single (b, ⟨2 * N + 1, by omega⟩) 1
    have hy : y ∈ Submodule.span k
        (Set.range (LaurentSeries.truncatedColumn (N + 1) (ρ.matrix g j))) := by
      have h : ρ.window (N + 1) g j = (Submodule.span k (Set.range
          (LaurentSeries.truncatedColumn (N + 1) (ρ.matrix g j)))).map
            (LinearEquiv.funCongrLeft k k Equiv.ulift).toLinearMap := by
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      have h' := htop j b
      rw [h, Submodule.mem_map_equiv] at h'
      convert h' using 1
      refine funext fun p => ?_
      simp [y, slotInclusion, Pi.single_apply, LinearEquiv.funCongrLeft, LinearMap.funLeft]
    have h := (LaurentSeries.mem_span_truncatedColumns_iff (ρ.matrix_inv_mul_matrix g j).2
      (ρ.matrix_inv_mul_matrix g j).1 (fun a b => (hA a b).1) fun a b => (hA a b).2).1 hy a (-1)
        (by omega)
    have hv : LaurentSeries.windowVec (N + 1) y = Pi.single b (HahnSeries.single (N : ℤ) 1) := by
      refine funext fun c => ?_
      simp only [LaurentSeries.windowVec, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single ⟨2 * N + 1, by omega⟩]
      · by_cases hc : c = b
        · simp [y, hc, show 2 * (N : ℤ) - N = N by ring]
        · simp [y, hc]
      · intro s _ hs
        simp [y, hs]
      · simp
    have h' := HahnSeries.coeff_mul_single_add (x := ρ.matrix g⁻¹ j a b) (r := (1 : k))
      (a := -((N + 1 : ℕ) : ℤ)) (b := (N : ℤ))
    rw [hv, Matrix.mulVec_single] at h
    rw [show -((N + 1 : ℕ) : ℤ) + N = -1 by push_cast; ring, mul_one] at h'
    simpa only [matrix, Matrix.of_apply, inv_apply] using h'.symm.trans h

/-- A frame with the new top slots added has an invertible minor at the corresponding slots. -/
theorem isUnit_det_blockMatrix_mul_slotMatrix {j : Fin ρ.count} {d : ℕ}
    {M : Matrix (Fin d) (ρ.Slots j N) k} {J : Fin d → ρ.Slots j N}
    (h : IsUnit (M.submatrix id J).det) :
    IsUnit ((Grassmannian.blockMatrix M (ρ.size j) * ρ.slotMatrix j N k).submatrix id
      (ρ.slotInclusion j N ∘ Sum.map J id ∘ finSumFinEquiv.symm)).det := by
  rw [show ((Grassmannian.blockMatrix M (ρ.size j) * ρ.slotMatrix j N k)).submatrix id
      (ρ.slotInclusion j N ∘ Sum.map J id ∘ finSumFinEquiv.symm) =
      (Grassmannian.blockMatrix M (ρ.size j)).submatrix id (Sum.map J id ∘ finSumFinEquiv.symm) from
    Matrix.ext fun i l => ρ.mul_slotMatrix_slotInclusion N k j _ i _,
    Grassmannian.det_blockMatrix_submatrix]
  exact h

/-- The inclusion of one factor takes the point of a frame to that of the frame with the new top
slots added. -/
theorem chartPoint_factorInclusion {j : Fin ρ.count} {d : Fin (Fintype.card (ρ.Slots j N) + 1)}
    {M : Matrix (Fin d) (ρ.Slots j N) k} {J : Fin d → ρ.Slots j N}
    (h : IsUnit (M.submatrix id J).det) :
    (Grassmannian.chartPoint (k := k) M J h ≫ latticeFactorι k (ρ.Slots j N) d) ≫
        (ρ.factorInclusion j N k).left =
      Grassmannian.chartPoint (k := k) _ _ (isUnit_det_blockMatrix_mul_slotMatrix ρ h) ≫
        latticeFactorι k (ρ.Slots j (N + 1)) ⟨_, ρ.add_size_lt N j d⟩ := by
  have hblock : IsUnit ((Grassmannian.blockMatrix M (ρ.size j)).submatrix id
      (Sum.map J id ∘ finSumFinEquiv.symm)).det := by
    rwa [Grassmannian.det_blockMatrix_submatrix]
  have hid : (algebraMap k k).comp (RingHom.id k) = algebraMap k k := RingHom.comp_id _
  have hmap : (ρ.slotMatrix j N k).map (algebraMap k k) = ρ.slotMatrix j N k := by
    simp
  rw [Category.assoc, latticeFactorι_factorInclusion, ← Category.assoc, ← Category.assoc,
    Grassmannian.chartPoint_extend _ _ _ _ hblock,
    Grassmannian.chartPoint_substitution hid (ρ.slotMatrix j N k)
      (ρ.slotMatrix_rightInverse j N k) _ _ hblock
      (ρ.slotInclusion j N ∘ Sum.map J id ∘ finSumFinEquiv.symm)
      (by rw [hmap]; exact isUnit_det_blockMatrix_mul_slotMatrix ρ h)]
  simp only [hmap]

variable [IsAlgClosed k]

/-- **A loop whose point lies in the ambient of a level has that level.** -/
theorem isBounded_of_ambientInclusion_eq {g : LoopGroup k H k} (hg : ρ.IsBounded (N + 1) g)
    {x : (ρ.latticeAmbient N k).left}
    (hx : (ρ.ambientInclusion N k).left x = ρ.loopClosedPoint (N + 1) g) : ρ.IsBounded N g := by
  have := ρ.isClosedImmersion_ambientInclusion N k
  have hxc : x ∈ closedPoints (ρ.latticeAmbient N k).left := by
    rw [← (ρ.ambientInclusion N k).left.isClosedEmbedding.preimage_closedPoints, Set.mem_preimage,
      hx]
    exact ρ.isClosed_loopClosedPoint g
  obtain ⟨d, J, hJ, p, rfl⟩ := ρ.exists_mem_range_standardChart N k x
  have := ρ.isOpenImmersion_standardChart N k hJ
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  have hp : p ∈ closedPoints _ := by
    rw [← (ρ.standardChart N k hJ).isOpenEmbedding.preimage_closedPoints]
    exact hxc
  obtain ⟨z, rfl⟩ := MvPolynomial.exists_pointToPoint hp
  have hpt : ρ.ambientPoint N (ρ.pointMatrix J z) J (ρ.isUnit_det_pointMatrix hJ z) ≫
      (ρ.ambientInclusion N k).left = (ρ.loopPoint (N + 1) g).left := by
    have h1 : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _ := Spec.map_id _
    refine ext_of_apply_closedPoint_eq (ρ.latticeAmbient (N + 1) k).hom ?_
      ((Over.w (ρ.loopPoint (N + 1) g)).trans h1) (Eq.trans ?_ hx)
    · rw [Category.assoc, Over.w, ambientPoint_hom, h1]
    · rw [← ρ.map_aeval_standardChart hJ, ← aeval_closedPoint]
      rfl
  have key : ∀ j, ρ.window (N + 1) g j = Submodule.span k (Set.range
      (Grassmannian.blockMatrix (ρ.pointMatrix J z j) (ρ.size j) * ρ.slotMatrix j N k).row) := by
    intro j
    have h := congrArg (· ≫ ρ.ambientFactor (N + 1) k j) hpt
    simp only [Category.assoc, ambientInclusion_factor, loopPoint_left_factor] at h
    rw [← Category.assoc, ambientPoint_factor] at h
    obtain ⟨M', J', hM', hspan⟩ := Grassmannian.exists_frame (ρ.window (N + 1) g j)
    rw [subspacePoint_left_eq (d := ⟨_, ρ.finrank_window_lt (N + 1) g j⟩) hM' _ _ hspan.symm,
      chartPoint_factorInclusion] at h
    exact hspan.symm.trans (span_row_eq_of_chartPoint_latticeFactorι_eq
      (d := ⟨_, ρ.finrank_window_lt (N + 1) g j⟩) (d' := ⟨_, ρ.add_size_lt N j (d j)⟩) h.symm)
  refine isBounded_of_window_succ ρ hg (fun j y hy a => ?_) fun j a => ?_
  · rw [key] at hy
    have : Submodule.span k (Set.range (Grassmannian.blockMatrix (ρ.pointMatrix J z j) (ρ.size j) *
      ρ.slotMatrix j N k).row) ≤ LinearMap.ker (LinearMap.proj (R := k) (φ := fun _ => k)
        (⟨a, ⟨0, by omega⟩⟩ : ρ.Slots j (N + 1))) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ρ.mul_slotMatrix_bottom N k j _ i a
    exact this hy
  · rw [key]
    refine Submodule.subset_span ⟨Fin.natAdd _ a, funext fun q => ?_⟩
    have hq : (∃ x, ρ.slotInclusion j N x = q) ∨ ∃ a, q = ⟨a, ⟨0, by omega⟩⟩ := by
      obtain ⟨c, s, hs⟩ := q
      rcases Nat.eq_zero_or_pos s with rfl | h1
      · exact Or.inr ⟨c, rfl⟩
      rcases Nat.lt_or_ge s (2 * N + 1) with h2 | h2
      · exact Or.inl ⟨Sum.inl ⟨c, ⟨s - 1, by omega⟩⟩, by simp [slotInclusion]; omega⟩
      · exact Or.inl ⟨Sum.inr c, by simp [slotInclusion]; omega⟩
    obtain ⟨x, rfl⟩ | ⟨c, rfl⟩ := hq
    · refine (ρ.mul_slotMatrix_slotInclusion N k j _ _ x).trans ?_
      simp only [Pi.single_apply, (ρ.slotInclusion_injective j N).eq_iff]
      rcases x with x | x <;> simp [Grassmannian.blockMatrix, Matrix.one_apply, eq_comm]
    · refine (ρ.mul_slotMatrix_bottom N k j _ _ c).trans ?_
      simp [slotInclusion]

/-- The level points of a set in the next level are those of the level. -/
theorem ambientInclusion_mem_levelPoints_iff
    {s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))} {x : (ρ.latticeAmbient N k).left} :
    (ρ.ambientInclusion N k).left x ∈ ρ.levelPoints (N + 1) s ↔ x ∈ ρ.levelPoints N s := by
  have := ρ.isClosedImmersion_ambientInclusion N k
  constructor
  · rintro ⟨g, ⟨hg, hgs⟩, hx⟩
    have hg' := isBounded_of_ambientInclusion_eq ρ hg hx.symm
    exact ⟨g, ⟨hg', hgs⟩, (ρ.ambientInclusion N k).left.isClosedEmbedding.injective
      ((ρ.ambientInclusion_loopClosedPoint N hg').trans hx)⟩
  · rintro ⟨g, ⟨hg, hgs⟩, rfl⟩
    exact ⟨g, ⟨hg.mono (Nat.le_succ N), hgs⟩, (ρ.ambientInclusion_loopClosedPoint N hg).symm⟩

attribute [local instance] zariskiTopologyPoints

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) (P : BorelTorus k H X)

include hG P in
/-- **The part of a level of a closed set is the preimage of that of the next level.** -/
theorem mem_closure_levelPoints_iff {s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    (hs : IsClosed s) {x : (ρ.latticeAmbient N k).left} :
    x ∈ closure (ρ.levelPoints N s) ↔
      (ρ.ambientInclusion N k).left x ∈ closure (ρ.levelPoints (N + 1) s) := by
  have := ρ.isClosedImmersion_ambientInclusion N k
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  have hB : IsClosed ((ρ.ambientInclusion N k).left ⁻¹' closure (ρ.levelPoints (N + 1) s)) :=
    isClosed_closure.preimage (ρ.ambientInclusion N k).left.continuous
  refine Set.ext_iff.1 (?_ : closure (ρ.levelPoints N s) =
    (ρ.ambientInclusion N k).left ⁻¹' closure (ρ.levelPoints (N + 1) s)) x
  rw [← closure_inter_closedPoints hB, ← closure_inter_closedPoints
    (isClosed_closure (s := ρ.levelPoints N s)),
    ρ.closure_levelPoints_inter_closedPoints_eq hG P hs,
    ← (ρ.ambientInclusion N k).left.isClosedEmbedding.preimage_closedPoints, ← Set.preimage_inter,
    ρ.closure_levelPoints_inter_closedPoints_eq hG P hs]
  exact congrArg closure (Set.ext fun x => (ambientInclusion_mem_levelPoints_iff ρ).symm)

include hG in
/-- **The closure of a semi-infinite orbit in a level and in the next.** -/
theorem mem_semiInfiniteClosure_iff {l : X →+ ℤ} {x : (ρ.latticeAmbient N k).left} :
    x ∈ ρ.semiInfiniteClosure P N l ↔
      (ρ.ambientInclusion N k).left x ∈ ρ.semiInfiniteClosure P (N + 1) l :=
  mem_closure_levelPoints_iff ρ hG P isClosed_closure

include hG in
/-- **A semi-infinite cell in a level and in the next.** -/
theorem mem_semiInfiniteCell_iff {l : X →+ ℤ} {x : (ρ.latticeAmbient N k).left} :
    x ∈ ρ.semiInfiniteCell P N l ↔
      (ρ.ambientInclusion N k).left x ∈ ρ.semiInfiniteCell P (N + 1) l := by
  have hbd : IsClosed (closure (P.semiInfiniteOrbit l) \ P.semiInfiniteOrbit l) :=
    isLocallyClosed_iff_isOpen_coborder.1
      (P.isLocallyClosed_semiInfiniteOrbit_of_isReductive hG l) |> fun h => by
      simpa [coborder, isOpen_compl_iff] using h
  exact and_congr (mem_semiInfiniteClosure_iff ρ hG P)
    (not_congr (mem_closure_levelPoints_iff ρ hG P hbd))

end SatakeTheory.LevelTransfer

end
