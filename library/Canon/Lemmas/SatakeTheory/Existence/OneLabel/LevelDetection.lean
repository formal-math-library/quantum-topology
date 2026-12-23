import Canon.Lemmas.LanglandsSatake.GraphComposition.FactorPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelPoints

/-!
# The level of a loop from its point

A loop of level `N + 1` whose point lies in the lattice ambient of level `N` has level `N`.

## Main results

* `SatakeTheory.OneLabel.HasLevel.of_ambientInclusion`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement Grassmannian LanglandsSatake
open scoped LaurentSeries Matrix

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N : ℕ} {R : Type u} [CommRing R] [Algebra k R] {j : Fin ρ.count}

/-- The submodules of a point are those of its factors. -/
theorem IsLatticePoint.eq_of_isPointOf {W : ∀ j, Submodule R (ρ.Slots j N → R)}
    {x : Spec (.of R) ⟶ (ρ.latticeAmbient N k).left} (hx : IsLatticePoint W x)
    (hW : ∀ j, Module.Projective R ((ρ.Slots j N → R) ⧸ W j))
    {V : Submodule R (ρ.Slots j N → R)} (hV : IsPointOf (x ≫ ρ.ambientFactor N k j) V) :
    W j = V := by
  refine eq_of_forall_exists fun p => ?_
  obtain ⟨g, hg, y, hy⟩ := exists_isFramedPoint k hW p
  have e := hx _ _ hy
  obtain ⟨d, M, J, h, hM, rfl⟩ := hy
  have h1 : IsPointOf (ρ.ambientPoint (K := k) N M J h ≫ ρ.ambientFactor N k j)
      (LinearMap.ker (M j).mulVecLin) :=
    ⟨d j, ⟨chartPoint (M j) (J j) (h j), point_toBase _ _ _ _⟩, pointsEquiv_chartPoint _ _ _ _,
      ρ.ambientPoint_factor N M J h j⟩
  have h2 := hV.map (Localization.Away g)
  rw [← Category.assoc, e] at h2
  exact ⟨g, hg, (hM j).trans (h1.submodule_unique h2)⟩

section Level

variable {g : LoopGroup k H R} (hg : HasLevel ρ (N + 1) g)

/-- If the point of a loop lies in the ambient of a lower level, its window is locally that of a
submodule of that level. -/
theorem HasLevel.exists_nextSubmodule {x : Spec (.of R) ⟶ (ρ.latticeAmbient N k).left}
    (hx : x ≫ (ρ.ambientInclusion N k).left = windowPoint hg) (j : Fin ρ.count)
    (p : PrimeSpectrum R) : ∃ f ∉ p.asIdeal,
      ∃ V : Submodule (Localization.Away f) (ρ.Slots j N → Localization.Away f),
        extendSubmodule (Localization.Away f) (windowKernel ρ (N + 1) g j) = nextSubmodule V := by
  have hb : (x ≫ ρ.ambientFactor N k j) ≫ (latticeFactor k (ρ.Slots j N)).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
    rw [Category.assoc, ρ.ambientFactor_hom, ← windowPoint_hom hg, ← hx, Category.assoc, Over.w]
  obtain ⟨f, hf, d, M, J, h, e, -⟩ := exists_away_isPointOf (x ≫ ρ.ambientFactor N k j) hb p
  refine ⟨f, hf, LinearMap.ker M.mulVecLin, ?_⟩
  refine IsLatticePoint.eq_of_isPointOf (j := j)
    ((isLatticePoint_windowPoint hg).map (Localization.Away f)) (fun j =>
      @projective_quotient_extendSubmodule _ _ _ _ (windowKernel ρ (N + 1) g j)
        (hg.projective j) (Localization.Away f) _ _) ?_
  have hJ := isUnit_det_blockMatrix_mul_slotMatrix h
  refine ⟨⟨d.1 + ρ.size j, ρ.add_size_lt N j d⟩, ⟨chartPoint _ _ hJ, point_toBase _ _ _ _⟩,
    (pointsEquiv_chartPoint _ _ hJ _).trans (ker_blockMatrix_mul_slotMatrix M), ?_⟩
  rw [← chartPoint_factorInclusion ρ N j d M J h _ hJ, ← e, ← hx]
  simp only [Category.assoc, ρ.ambientInclusion_factor]

omit [Algebra k R] in
/-- An element that vanishes locally is zero. -/
theorem eq_zero_of_forall_exists {r : R} (h : ∀ p : PrimeSpectrum R, ∃ f ∉ p.asIdeal,
    algebraMap R (Localization.Away f) r = 0) : r = 0 := by
  have h' : (fun _ : PUnit.{u + 1} => r) ∈ (⊥ : Submodule R (PUnit.{u + 1} → R)) :=
    mem_of_forall_exists fun p => by
      obtain ⟨f, hf, h0⟩ := h p
      refine ⟨f, hf, ?_⟩
      rw [show vectorMap (Localization.Away f) (fun _ : PUnit.{u + 1} => r) = 0 from
        funext fun _ => h0]
      exact zero_mem _
  exact congrFun h' PUnit.unit

variable {x : Spec (.of R) ⟶ (ρ.latticeAmbient N k).left}
  (hx : x ≫ (ρ.ambientInclusion N k).left = windowPoint hg)

include hx

/-- The kernel of the window contains the bottom vectors. -/
theorem HasLevel.single_mem_windowKernel (a : Fin (ρ.size j)) :
    Pi.single ⟨a, ⟨0, by omega⟩⟩ 1 ∈ windowKernel ρ (N + 1) g j :=
  mem_of_forall_exists fun p => by
    obtain ⟨f, hf, V, hV⟩ := hg.exists_nextSubmodule hx j p
    have h0 (q) : vectorMap (Localization.Away f)
        (Pi.single (⟨a, ⟨0, by omega⟩⟩ : ρ.Slots j (N + 1)) (1 : R))
          (ρ.slotInclusion j N q) = 0 := by
      rw [vectorMap_apply, Pi.single_eq_of_ne, map_zero]
      exact fun h => mem_range_slotInclusion_iff.1 ⟨q, h⟩ rfl
    refine ⟨f, hf, hV ▸ mem_nextSubmodule.2 ⟨?_, fun a => h0 _⟩⟩
    simp only [h0]
    exact zero_mem _

/-- The vectors in the kernel of the window have no top terms. -/
theorem HasLevel.apply_top_eq_zero {v : ρ.Slots j (N + 1) → R}
    (hv : v ∈ windowKernel ρ (N + 1) g j) (a : Fin (ρ.size j)) :
    v (ρ.slotInclusion j N (.inr a)) = 0 :=
  eq_zero_of_forall_exists fun p => by
    obtain ⟨f, hf, V, hV⟩ := hg.exists_nextSubmodule hx j p
    exact ⟨f, hf, (mem_nextSubmodule.1 (hV ▸ vectorMap_mem_extendSubmodule hv)).2 a⟩

/-- The inverse of the loop takes the top vectors to power series. -/
theorem HasLevel.inv_mulVec_bandVec_mem (a : Fin (ρ.size j)) :
    ρ.matrix g⁻¹ j *ᵥ bandVec R (-(N + 1 : ℕ)) (ρ.slotInclusion j N (.inr a)) ∈
      orderGE R (ρ.size j) 0 := by
  set A := windowMatrix ρ (N + 1) g j
  set B := bandMatrix (2 * (N + 1)) (-(N + 1 : ℕ)) 0 (ρ.matrix g⁻¹ j *ᵥ ·)
  set t := ρ.slotInclusion j N (.inr a)
  set c := (Pi.single t 1 : ρ.Slots j (N + 1) → R) ᵥ* B with hc
  have hcA : c ᵥ* A = Pi.single t 1 := by
    rw [hc, Matrix.vecMul_vecMul, Matrix.single_one_vecMul]
    refine funext fun q => ?_
    have h := hg.apply_top_eq_zero hx (mulVec_sub_mem_ker (hg.windowMatrix_mul_mul j)
      (Pi.single q 1)) a
    rw [Pi.sub_apply, Matrix.mulVec_single_one, sub_eq_zero] at h
    rw [Pi.single_comm]
    exact h.symm
  set f := ∑ p, c p • bandVec R (L := 2 * (N + 1)) 0 p with hf
  have hf0 : f ∈ orderGE R (ρ.size j) 0 :=
    sum_mem fun p _ => Submodule.smul_mem _ _ (bandVec_mem 0 p)
  have hb : band (2 * (N + 1)) 0 f = c := by
    rw [hf, map_sum]
    simp only [map_smul, band_bandVec]
    exact (pi_eq_sum_univ' _).symm
  have h1 : band (2 * (N + 1)) (-(N + 1 : ℕ)) (ρ.matrix g j *ᵥ f) = Pi.single t 1 := by
    rw [(hg.1.isFiltered j).band_apply (zero_add _).symm hf0, hb]
    exact hcA
  have h2 := (hg.1.isFiltered j).map_mem hf0
  rw [zero_add] at h2
  have h3 := sub_sum_mem (L := 2 * (N + 1)) h2
  rw [h1, Finset.sum_eq_single t (fun p _ hp => by rw [Pi.single_eq_of_ne hp, zero_smul])
    fun h => (h (Finset.mem_univ t)).elim, Pi.single_eq_same, one_smul,
    show -((N + 1 : ℕ) : ℤ) + (2 * (N + 1) : ℕ) = (N + 1 : ℕ) by push_cast; ring] at h3
  have h4 := (hg.2.isFiltered j).map_mem h3
  rw [add_neg_cancel, Matrix.mulVec_sub, Matrix.mulVec_mulVec, matrix_inv_mul,
    Matrix.one_mulVec] at h4
  have := sub_mem hf0 h4
  rwa [sub_sub_cancel] at this

/-- **A loop whose point lies in the ambient of a lower level has that level.** -/
theorem HasLevel.of_ambientInclusion : HasLevel ρ N g := by
  refine ⟨fun j a b i hi => ?_, fun j b a i hi => ?_⟩
  · obtain hi | rfl : i < -((N + 1 : ℕ) : ℤ) ∨ i = -((N + 1 : ℕ) : ℤ) := by omega
    · exact hg.1 j a b i hi
    have h := hg.1.mem_windowKernel_iff.1 (hg.single_mem_windowKernel hx a)
      (Pi.single b 1) fun c l hl => by
        rw [Pi.single_apply]
        split
        · exact HahnSeries.coeff_single_of_ne hl.ne
        · rfl
    rw [dotProduct_single_one, band_apply, Matrix.mulVec_single_one] at h
    simpa using h
  · obtain hi | rfl : i < -((N + 1 : ℕ) : ℤ) ∨ i = -((N + 1 : ℕ) : ℤ) := by omega
    · exact hg.2 j b a i hi
    have h := hg.inv_mulVec_bandVec_mem hx a b (-1) (by omega)
    have e : (-1 : ℤ) = -((N + 1 : ℕ) : ℤ) + ((2 * N + 1 : ℕ) + -((N + 1 : ℕ) : ℤ)) := by
      push_cast
      ring
    rw [bandVec, Matrix.mulVec_single, e] at h
    exact (mul_one _).symm.trans (HahnSeries.coeff_mul_single_add.symm.trans h)

end Level

end SatakeTheory.OneLabel

end
