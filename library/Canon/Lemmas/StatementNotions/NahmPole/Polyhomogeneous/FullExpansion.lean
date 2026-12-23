/-
Expansions to every order for functions with values in finite dimensional spaces.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Assembly
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Composition

/-!
# Expansions to every order

A function with values in a real vector space has expansions to every order when all its linear
functionals have.  This holds for functions smooth up to the boundary and for polyhomogeneous
ones, and is kept by bilinear operations.

## Main definitions

* `KapustinWitten.HasFullExpansion W f`: expansions to every order near the boundary of `W`.

## Main results

* `KapustinWitten.IsConormal.of_forall_exists`: conormality is local.
* `KapustinWitten.hasFullExpansion_of_contDiffOn`: Taylor expansions.
* `KapustinWitten.HasFullExpansion.bilinear`: bilinear operations.
* `KapustinWitten.HasFullExpansion.exists_isConormalNear`: such functions are conormal.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H] {W : Set Coord}

/-- Away from the boundary conormality is smoothness. -/
theorem isConormal_of_ne_zero {a : ℝ} {f : Coord → E}
    (h0 : ∀ z ∈ W, z 3 ≠ 0) (hf : ∀ z ∈ W ∩ upperPart, ContDiffAt ℝ ∞ f z) :
    IsConormal a W f := by
  refine fun n => ⟨hf, fun l _ K hK hKW => ?_⟩
  have hKu : K ∩ closedUpperPart = K ∩ upperPart :=
    Subset.antisymm (fun z hz => ⟨hz.1, lt_of_le_of_ne hz.2 (Ne.symm (h0 z (hKW hz.1)))⟩)
      (inter_subset_inter_right K upperPart_subset)
  have hc : ContinuousOn (fun z => ‖conormalDeriv l f z‖ * z 3 ^ (-a)) (K ∩ closedUpperPart) :=
    continuousOn_of_forall_continuousAt fun z hz => by
      rw [hKu] at hz
      exact (contDiffAt_conormalDeriv (hf z ⟨hKW hz.1, hz.2⟩) l).continuousAt.norm.mul
        ((continuous_apply 3).continuousAt.rpow_const (Or.inl (show z 3 ≠ 0 from hz.2.ne')))
  obtain ⟨C, hC⟩ := (hK.inter_right isClosed_closedUpperPart).exists_bound_of_continuousOn hc
  refine ⟨C, fun z hz => ?_⟩
  have h := (le_abs_self _).trans (hC z (hKu.symm ▸ hz))
  rwa [Real.rpow_neg hz.2.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hz.2 _)] at h

/-- **Conormality is local.** -/
theorem IsConormal.of_forall_exists {a : ℝ} {f : Coord → E}
    (h : ∀ z ∈ W, ∃ V, IsOpen V ∧ z ∈ V ∧ IsConormal a V f) : IsConormal a W f := by
  refine fun n => ⟨fun z hz => ?_, fun l hl K hK hKW => ?_⟩
  · obtain ⟨V, -, hzV, hV⟩ := h z hz.1
    exact (hV 0).1 z ⟨hzV, hz.2⟩
  refine hK.induction_on (p := fun A => ∃ C, ∀ z ∈ A ∩ upperPart,
      ‖conormalDeriv l f z‖ ≤ C * z 3 ^ a) ⟨0, by simp⟩
    (fun A B hAB ⟨C, hC⟩ => ⟨C, fun z hz => hC z ⟨hAB hz.1, hz.2⟩⟩)
    (fun A B ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun z hz => hz.1.elim
      (fun hA => (hC z ⟨hA, hz.2⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hz.2.le _)))
      fun hB => (hC' z ⟨hB, hz.2⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hz.2.le _))⟩)
    fun z hz => ?_
  obtain ⟨V, hV, hzV, hfV⟩ := h z (hKW hz)
  obtain ⟨A, hA, hzA, hAV⟩ :=
    exists_compact_between isCompact_singleton hV (singleton_subset_iff.2 hzV)
  exact ⟨A, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hzA rfl)),
    (hfV n).2 l hl A hA hAV⟩

/-- Conormality near the boundary from conormality near each boundary point. -/
theorem IsConormalNear.of_forall_exists {M : ℝ} {f : Coord → E}
    (hf : ∀ z ∈ W ∩ upperPart, ContDiffAt ℝ ∞ f z)
    (h : ∀ x ∈ boundaryPart W, ∃ V, IsOpen V ∧ (Fin.snoc x 0 : Coord) ∈ V ∧ IsConormal M V f) :
    IsConormalNear W M f := fun U Y hU hY hUW => IsConormal.of_forall_exists fun z hz => by
  by_cases h0 : z 3 = 0
  · have hz' : (Fin.snoc (Fin.init z) 0 : Coord) = z := by
      rw [← h0]; exact Fin.snoc_init_self z
    obtain ⟨V, hV, hzV, hfV⟩ := h (Fin.init z) (subset_boundaryPart hY hUW hz.1)
    exact ⟨V, hV, hz' ▸ hzV, hfV⟩
  · exact ⟨boundaryBox U Y ∩ {w | w 3 ≠ 0},
      (isOpen_boundaryBox hU Y).inter (isOpen_ne_fun (continuous_apply 3) continuous_const),
      ⟨hz, h0⟩, isConormal_of_ne_zero (fun w hw => hw.2)
        fun w hw => hf w ⟨hUW hw.1.1, hw.2⟩⟩

/-- The points of `W` over its boundary part. -/
def overBoundary (W : Set Coord) : Set Coord := W ∩ tangentialProj ⁻¹' boundaryPart W

/-- They form an open set. -/
theorem isOpen_overBoundary (hW : IsOpen W) : IsOpen (overBoundary W) :=
  hW.inter ((isOpen_boundaryPart hW).preimage tangentialProj.continuous)

/-- They keep the boundary part. -/
theorem boundaryPart_overBoundary (W : Set Coord) :
    boundaryPart (overBoundary W) = boundaryPart W := by
  ext x
  simp [overBoundary, boundaryPart, tangentialProj_apply, Fin.init_snoc]

/-- Every box in `W` lies in them. -/
theorem boundaryBox_subset_overBoundary {U : Set (Fin 3 → ℝ)} {Y : ℝ} (hY : 0 < Y)
    (hUW : boundaryBox U Y ⊆ W) : boundaryBox U Y ⊆ overBoundary W :=
  fun _ hz => ⟨hUW hz, subset_boundaryPart hY hUW hz.1⟩

/-- An expansion over the boundary part is one on the whole set. -/
theorem HasExpansionTo.of_overBoundary {M : ℝ} {f : Coord → ℂ}
    (h : HasExpansionTo (overBoundary W) M f) : HasExpansionTo W M f := by
  obtain ⟨T, hT, hR⟩ := h
  rw [boundaryPart_overBoundary] at hT
  exact ⟨T, hT, fun U Y hU hY hUW => hR U Y hU hY (boundaryBox_subset_overBoundary hY hUW)⟩

/-- Expansions to every order of all linear functionals. -/
def HasFullExpansion (W : Set Coord) (f : Coord → E) : Prop :=
  ∀ (L : E →L[ℝ] ℝ) (N : ℝ), HasExpansionTo W N fun z => (L (f z) : ℂ)

/-- An expansion to some order is conormal of some order. -/
theorem HasExpansionTo.exists_isConormalNear (hW : IsOpen W) {M : ℝ} {f : Coord → ℂ}
    (hf : HasExpansionTo W M f) : ∃ σ, IsConormalNear W σ f := by
  obtain ⟨T, hT, hR⟩ := hf
  obtain ⟨σ, hσ⟩ := exists_isConormalNear_of_mem hW hT
  exact ⟨min σ M, ((hσ.mono (min_le_left σ M)).add (hR.mono (min_le_right σ M))).congr
    fun z _ => add_sub_cancel _ _⟩

/-- Products of functions with expansions to every order. -/
theorem hasExpansionTo_mul (hW : IsOpen W) {k f : Coord → ℂ} (hk : ∀ N, HasExpansionTo W N k)
    (hf : ∀ N, HasExpansionTo W N f) (N : ℝ) : HasExpansionTo W N fun z => k z * f z := by
  obtain ⟨σ, hσ⟩ := (hk 0).exists_isConormalNear hW
  exact ((hf (N - σ)).mul hW hk hσ).mono (by rw [sub_add_cancel])

/-- **Taylor expansions.** -/
theorem hasExpansionTo_of_contDiffOn (hW : IsOpen W) {f : Coord → ℂ}
    (hf : ContDiffOn ℝ ∞ f (W ∩ closedUpperPart)) (N : ℝ) : HasExpansionTo W N f := by
  refine HasExpansionTo.of_overBoundary ?_
  have hW' := isOpen_overBoundary hW
  have hf' : ContDiffOn ℝ ∞ f (overBoundary W ∩ closedUpperPart) :=
    hf.mono (inter_subset_inter_left _ inter_subset_left)
  obtain ⟨n, hn⟩ := exists_nat_gt N
  set T : Coord → ℂ := ∑ k ∈ Finset.range n,
    complexTerm (k : ℂ) 0 (normalCoeff (overBoundary W) k f)
  refine ⟨T, sum_mem fun k _ => complexTerm_mem _ _ (contDiffOn_normalCoeff hW' hf'), ?_⟩
  have h := (isFlatToOrder_sub_normalTaylor hW' (fun z hz => ?_) hf' (N := n)).isConormal hW'
  · refine IsConormalNear.of_isConormal ((h.mono hn.le).congr hW' fun z hz => ?_)
    simp only [T, normalTaylor, Finset.sum_apply]
    refine congrArg (f z - ·) (Finset.sum_congr rfl fun k _ => ?_)
    simp [complexTerm, Complex.exp_nat_mul, Complex.ofReal_log hz.2.le,
      Complex.exp_log (Complex.ofReal_ne_zero.2 (show z 3 ≠ 0 from hz.2.ne')), Complex.real_smul,
      mul_comm]
  · rw [show overBoundary W = W ∩ tangentialProj ⁻¹' boundaryPart W from rfl, mem_inter_iff,
      mem_preimage, tangentialProj_apply, Fin.init_snoc]
    exact ⟨hz.2, hz.2⟩

namespace HasFullExpansion

variable {f g : Coord → E}

/-- A function equal over the boundary part where `y > 0`. -/
theorem congr (hf : HasFullExpansion W f)
    (he : EqOn f g (W ∩ tangentialProj ⁻¹' boundaryPart W ∩ upperPart)) :
    HasFullExpansion W g :=
  fun L N => (hf L N).congr fun z hz => by simp [he hz]

/-- A bounded linear image. -/
theorem clm (hf : HasFullExpansion W f) (A : E →L[ℝ] F) : HasFullExpansion W fun z => A (f z) :=
  fun L N => hf (L.comp A) N

/-- A sum. -/
theorem add (hf : HasFullExpansion W f) (hg : HasFullExpansion W g) :
    HasFullExpansion W fun z => f z + g z :=
  fun L N => by simpa using (hf L N).add (hg L N)

/-- A function polyhomogeneous on the part `y ≥ 0`. -/
theorem of_isPolyhomogeneousOn (hW : IsOpen W)
    (hf : IsPolyhomogeneousOn (W ∩ closedUpperPart) f) : HasFullExpansion W f :=
  hasExpansionTo_of_isPolyhomogeneousOn hW hf

end HasFullExpansion

/-- **Taylor expansions** of vector valued functions. -/
theorem hasFullExpansion_of_contDiffOn (hW : IsOpen W) {f : Coord → E}
    (hf : ContDiffOn ℝ ∞ f (W ∩ closedUpperPart)) : HasFullExpansion W f :=
  fun L => hasExpansionTo_of_contDiffOn hW
    ((Complex.ofRealCLM.comp L).contDiff.comp_contDiffOn hf)

namespace HasFullExpansion

/-- **Bilinear operations.** -/
theorem bilinear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hW : IsOpen W)
    (B : E →L[ℝ] F →L[ℝ] H) {f : Coord → E} {g : Coord → F} (hf : HasFullExpansion W f)
    (hg : HasFullExpansion W g) : HasFullExpansion W fun z => B (f z) (g z) := by
  intro L N
  set b := Module.finBasis ℝ E
  set c := Module.finBasis ℝ F
  have key : ∀ z, ((L (B (f z) (g z)) : ℝ) : ℂ) = ∑ i, ∑ j,
      ((LinearMap.toContinuousLinearMap (b.coord i) (f z) : ℝ) : ℂ) *
        (((L (B (b i) (c j)) • LinearMap.toContinuousLinearMap (c.coord j)) (g z) : ℝ) : ℂ) :=
    fun z => by
    rw [show B (f z) (g z) = B (∑ i, b.repr (f z) i • b i) (∑ j, c.repr (g z) j • c j) by
      rw [b.sum_repr, c.sum_repr]]
    simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Complex.ofReal_sum,
      Complex.ofReal_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [key]
  exact HasExpansionTo.sum _ fun i _ => HasExpansionTo.sum _ fun j _ =>
    hasExpansionTo_mul hW (hf _) (hg _) N

/-- Functions with expansions are conormal of some order. -/
theorem exists_isConormalNear [FiniteDimensional ℝ E] (hW : IsOpen W) {f : Coord → E}
    (hf : HasFullExpansion W f) : ∃ σ, IsConormalNear W σ f := by
  set b := Module.finBasis ℝ E
  choose σ hσ using fun i =>
    (hf (LinearMap.toContinuousLinearMap (b.coord i)) 0).exists_isConormalNear hW
  obtain ⟨s, hs⟩ := Finite.exists_le fun i => -σ i
  refine ⟨-s, (IsConormalNear.sum Finset.univ fun i _ => ((hσ i).mono (by linarith [hs i])).clm
    (Complex.reCLM.smulRight (b i))).congr fun z _ => ?_⟩
  simp [b.sum_repr]

end HasFullExpansion

end KapustinWitten
