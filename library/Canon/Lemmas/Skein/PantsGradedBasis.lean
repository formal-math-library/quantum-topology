/-
The leading terms of a basis adapted to the filtration form a basis of the graded algebra.
-/
import Canon.Lemmas.Skein.PantsGraded

/-!
# A basis of the graded algebra of leading terms

Let `f` be a linearly independent family of skeins with a function `d` on its indices such that
`f i` lies in the term `F_{d i}` and such that the `f i` with `d i ≤ n` span `F_n`.  Then, for a
filtration of the algebra, the leading terms of the `f i` form a basis of the graded algebra.

## Main results

* `Skein.pantsLt_eq_pantsGradedProj_of_adapted`: `f i` has the degree `d i`.
* `Skein.span_range_pantsLt_eq_top_of_adapted`,
  `Skein.linearIndependent_pantsLt_of_adapted`: the leading terms span and are independent.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ)
  (𝒜 : Finset (Set F)) {ι : Type*} {f : ι → SkeinModule (thickenedOrientation o) R A} {d : ι → ℕ}
  (hli : LinearIndependent R f) (hmem : ∀ i, f i ∈ intersectionFiltration o R A 𝒜 (d i))
  (hspan : ∀ n, intersectionFiltration o R A 𝒜 n ≤ Submodule.span R (f '' {i | d i ≤ n}))

include hli hmem hspan

/-- A member of an adapted family has the degree given by the function. -/
theorem isLeast_of_adapted (i : ι) :
    IsLeast {m | f i ∈ intersectionFiltration o R A 𝒜 m} (d i) :=
  ⟨hmem i, fun m hm => not_lt.1 fun hlt =>
    hli.notMem_span_image (s := {j | d j ≤ m}) (fun h => Nat.not_le.2 hlt h) (hspan m hm)⟩

/-- The leading term of a member of an adapted family is its class in the given degree. -/
theorem pantsLt_eq_pantsGradedProj_of_adapted (i : ι) :
    pantsLt o R A 𝒜 (f i) = pantsGradedProj o R A 𝒜 (d i) ⟨f i, hmem i⟩ :=
  pantsLt_eq_of_isLeast (isLeast_of_adapted o R A 𝒜 hli hmem hspan i)

variable (Fil : AlgebraFiltration R (SkeinModule (thickenedOrientation o) R A))
  (hFil : ∀ n, Fil.piece n = intersectionFiltration o R A 𝒜 n)

include hFil

/-- The leading terms of an adapted family span the graded algebra. -/
theorem span_range_pantsLt_eq_top_of_adapted :
    Submodule.span R (Set.range fun i => pantsLt o R A 𝒜 (f i)) = ⊤ := by
  refine eq_top_iff.2 fun b _ => ?_
  obtain ⟨N, x, rfl⟩ := exists_eq_sum_pantsGradedProj o R A 𝒜 Fil hFil b
  refine Submodule.sum_mem _ fun n _ => ?_
  have hle : intersectionFiltration o R A 𝒜 n ≤
      ((Submodule.span R (Set.range fun i => pantsLt o R A 𝒜 (f i))).comap
        (pantsGradedProj o R A 𝒜 n)).map (Submodule.subtype _) := by
    refine (hspan n).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨i, hi, rfl⟩
    have hi' : f i ∈ intersectionFiltration o R A 𝒜 n :=
      intersectionFiltration_le_of_le o R A 𝒜 hi (hmem i)
    refine ⟨⟨f i, hi'⟩, ?_, rfl⟩
    rcases (Nat.le_of_eq rfl).trans hi |>.eq_or_lt with h | h
    · subst h
      exact Submodule.subset_span
        ⟨i, pantsLt_eq_pantsGradedProj_of_adapted o R A 𝒜 hli hmem hspan i⟩
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      rw [pantsGradedProj_succ_of_mem o R A 𝒜
        (intersectionFiltration_le_of_le o R A 𝒜 (Nat.lt_succ_iff.1 h) (hmem i))]
      exact Submodule.zero_mem _
  obtain ⟨y, hy, hyx⟩ := hle (x n).2
  rwa [show x n = y from Subtype.ext hyx.symm]

/-- The leading terms of an adapted family are linearly independent. -/
theorem linearIndependent_pantsLt_of_adapted :
    LinearIndependent R fun i => pantsLt o R A 𝒜 (f i) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  let y : ∀ n, intersectionFiltration o R A 𝒜 n := fun n =>
    ⟨∑ v ∈ s.filter (fun v => d v = n), c v • f v, Submodule.sum_mem _ fun v hv =>
      Submodule.smul_mem _ _ (intersectionFiltration_le_of_le o R A 𝒜
        (Finset.mem_filter.1 hv).2.le (hmem v))⟩
  have hy : ∀ n, pantsGradedProj o R A 𝒜 n (y n) =
      ∑ v ∈ s.filter (fun v => d v = n), c v • pantsLt o R A 𝒜 (f v) := by
    intro n
    have hyn : y n = ∑ v ∈ (s.filter (fun v => d v = n)).attach,
        c v.1 • (⟨f v.1, intersectionFiltration_le_of_le o R A 𝒜
          (Finset.mem_filter.1 v.2).2.le (hmem v.1)⟩ : intersectionFiltration o R A 𝒜 n) := by
      refine Subtype.ext ?_
      simp only [y, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul]
      exact (Finset.sum_attach _ fun v => c v • f v).symm
    rw [hyn, map_sum, ← Finset.sum_attach (s.filter fun v => d v = n)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul]
    obtain ⟨v, hv⟩ := v
    obtain rfl := (Finset.mem_filter.1 hv).2
    rw [pantsLt_eq_pantsGradedProj_of_adapted o R A 𝒜 hli hmem hspan v]
  have h0 : ∑ n ∈ s.image d, pantsGradedProj o R A 𝒜 n (y n) = 0 := by
    simp only [hy]
    rw [Finset.sum_fiberwise_of_maps_to fun v hv => Finset.mem_image_of_mem d hv]
    exact hc
  have hd := (sum_pantsGradedProj_eq_zero_iff o R A 𝒜 Fil hFil _ y).1 h0 (d i)
    (Finset.mem_image_of_mem d hi)
  have hlow : (y (d i) : SkeinModule (thickenedOrientation o) R A) ∈
      Submodule.span R (f '' {v | d v < d i}) := by
    revert hd
    generalize d i = n
    intro hd
    rcases n with _ | n
    · rw [show y 0 = 0 from pantsGradedProj_zero_injective o R A 𝒜 (hd.trans (map_zero _).symm)]
      exact Submodule.zero_mem _
    · refine Submodule.span_mono (Set.image_mono fun v hv => ?_)
        (hspan n ((pantsGradedProj_succ_eq_zero_iff o R A 𝒜 Fil hFil _).1 hd))
      exact Nat.lt_succ_iff.2 hv
  have hci : c i • f i ∈ Submodule.span R (f '' {v | v ≠ i}) := by
    rw [eq_sub_of_add_eq (Finset.add_sum_erase (s.filter fun v => d v = d i) (fun v => c v • f v)
      (Finset.mem_filter.2 ⟨hi, rfl⟩))]
    refine Submodule.sub_mem _ (Submodule.span_mono (Set.image_mono fun v hv => ?_) hlow)
      (Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨v, Finset.ne_of_mem_erase hv, rfl⟩))
    rintro rfl
    exact Nat.lt_irrefl _ hv
  refine hli.eq_zero_of_smul_mem_span i (c i) ?_
  convert hci using 4
  ext v
  simp

end Skein

end
