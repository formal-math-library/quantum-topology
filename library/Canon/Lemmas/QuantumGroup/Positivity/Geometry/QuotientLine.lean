/-
The orthogonal line of two sub bundles that differ by one dimension.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.OrthogonalPart
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.SubBundle
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.LineField

/-!
# Orthogonal lines of nested sub bundles

For sub bundles `B ≤ B'` of ranks `k` and `k + 1` the orthogonal part in `B` of a frame vector of
`B'` spans a line field, its curvature is the class of `B'` less that of `B`, and it is orthogonal
to `B`.

* `HodgeRiemann.Configuration.EchelonBundle.Step`: nested sub bundles.
* `HodgeRiemann.Configuration.EchelonBundle.Step.line`: the line field.
* `HodgeRiemann.Configuration.EchelonBundle.Step.curvature_line`: its curvature.
* `HodgeRiemann.Configuration.EchelonBundle.Step.inner_line_eq_zero`: orthogonality along chains.
* `HodgeRiemann.Configuration.EchelonBundle.Step.space_le_sup_line`: the line spans the rest.
-/

open Finset Filter
open scoped ContDiff Topology InnerProductSpace ComplexConjugate

noncomputable section

namespace HodgeRiemann.Configuration.EchelonBundle

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V}
  {h : c.IsValid} {hn : c.IsNested}

/-- Vectors of the sub bundle with a minor of norm one at a tuple of its coordinates have the
norm of its minors. -/
theorem sumNormSq_tupleMinor_eq (B : EchelonBundle h hn) {n : ℕ} (hn' : n = B.rank)
    (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) {A : Fin n → X → ℂ}
    (hA : ∀ i, A i ∈ B.space σ u) {t : Fin n → X} (ht : ∀ i, t i ∈ B.coords σ)
    (hinj : Function.Injective t) (h1 : Complex.normSq (tupleMinor A t) = 1) :
    sumNormSq (tupleMinor A) = sumNormSq (tupleMinor (B.vectors σ u)) := by
  subst hn'
  set P : Matrix (Fin B.rank) (Fin B.rank) ℂ :=
    Matrix.of fun i l => A i (B.numbering σ l : X)
  have hA' : A = fun i => ∑ l, P i l • B.vectors σ u l := funext fun i => by
    conv_lhs => rw [mem_echelonSpace.1 (hA i), ← Finset.sum_coe_sort,
      ← (B.numbering σ).sum_comp]
    rfl
  have hbij : Function.Bijective fun j => (B.numbering σ).symm ⟨t j, ht j⟩ :=
    Finite.injective_iff_bijective.1 fun i j hij =>
      hinj (congrArg Subtype.val ((B.numbering σ).symm.injective hij))
  set π : Equiv.Perm (Fin B.rank) := Equiv.ofBijective _ hbij with hπ
  have hB : tupleMinor (B.vectors σ u) t = ((Equiv.Perm.sign π : ℤ) : ℂ) := by
    have heq : (Matrix.of fun i j => B.vectors σ u i (t j)) =
        (1 : Matrix (Fin B.rank) (Fin B.rank) ℂ).submatrix id π := by
      ext i j
      rw [Matrix.of_apply, Matrix.submatrix_apply, id_eq, ← B.vectors_apply_numbering σ u,
        hπ, Equiv.ofBijective_apply, Equiv.apply_symm_apply]
    rw [tupleMinor, heq, Matrix.det_permute', Matrix.det_one, mul_one]
  rw [hA', tupleMinor_changed] at h1 ⊢
  rw [Pi.smul_apply, smul_eq_mul, map_mul, hB,
    show Complex.normSq ((Equiv.Perm.sign π : ℤ) : ℂ) = 1 by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h], mul_one] at h1
  rw [sumNormSq_smul, h1, one_mul]

/-- Sub bundles `inner ≤ outer` whose ranks differ by one. -/
structure Step (h : c.IsValid) (hn : c.IsNested) where
  /-- The smaller sub bundle. -/
  inner : EchelonBundle h hn
  /-- The larger sub bundle. -/
  outer : EchelonBundle h hn
  coords_subset : ∀ σ, inner.coords σ ⊆ outer.coords σ
  space_le : ∀ σ u, inner.space σ u ≤ outer.space σ u
  rank_eq : outer.rank = inner.rank + 1

namespace Step

variable (S : Step h hn)

theorem exists_extra (σ : c.PickIndex) :
    ∃ b, b ∈ S.outer.coords σ ∧ b ∉ S.inner.coords σ := by
  refine Finset.exists_mem_notMem_of_card_lt_card ?_
  rw [← Fintype.card_coe, ← Fintype.card_coe, ← Fintype.card_congr (S.inner.numbering σ),
    ← Fintype.card_congr (S.outer.numbering σ), Fintype.card_fin, Fintype.card_fin, S.rank_eq]
  exact Nat.lt_succ_self _

/-- The coordinate of the larger sub bundle that the smaller one lacks. -/
def extra (σ : c.PickIndex) : X := (S.exists_extra σ).choose

theorem extra_mem (σ : c.PickIndex) : S.extra σ ∈ S.outer.coords σ :=
  (S.exists_extra σ).choose_spec.1

theorem extra_notMem (σ : c.PickIndex) : S.extra σ ∉ S.inner.coords σ :=
  (S.exists_extra σ).choose_spec.2

theorem coords_outer (σ : c.PickIndex) :
    S.outer.coords σ = insert (S.extra σ) (S.inner.coords σ) := by
  refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset (S.extra_mem σ)
    (S.coords_subset σ)) ?_).symm
  rw [Finset.card_insert_of_notMem (S.extra_notMem σ), ← Fintype.card_coe, ← Fintype.card_coe,
    ← Fintype.card_congr (S.inner.numbering σ), ← Fintype.card_congr (S.outer.numbering σ),
    Fintype.card_fin, Fintype.card_fin, S.rank_eq]

/-- The frame vector of the larger sub bundle at the extra coordinate. -/
def extraVec (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) : X → ℂ :=
  S.outer.frame σ u (S.extra σ)

theorem extraVec_mem (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) :
    S.extraVec σ u ∈ S.outer.space σ u :=
  (S.outer.isEchelon σ u).mem (S.extra_mem σ)

theorem extraVec_apply_of_mem (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) {a : X}
    (ha : a ∈ S.inner.coords σ) : S.extraVec σ u a = 0 := by
  have hne : a ≠ S.extra σ := fun he => S.extra_notMem σ (he ▸ ha)
  rw [extraVec, S.outer.isEchelon σ u _ (S.extra_mem σ) _ (S.coords_subset σ ha),
    Pi.single_eq_of_ne hne]

theorem extraVec_apply_extra (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) :
    S.extraVec σ u (S.extra σ) = 1 := by
  rw [extraVec, S.outer.isEchelon σ u _ (S.extra_mem σ) _ (S.extra_mem σ), Pi.single_eq_same]

theorem det_gram_ne_zero (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) :
    (gramMatrix (S.inner.vectors σ u)).det ≠ 0 :=
  det_gramMatrix_ne_zero (S.inner.minors_ne_zero σ u)

/-- The vector of the line in a chart. -/
def lineVec (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) : X → ℂ :=
  orthogonalPart (S.inner.vectors σ u) (S.extraVec σ u)

theorem hermitianPair_lineVec (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) {y : X → ℂ}
    (hy : y ∈ S.inner.space σ u) : hermitianPair y (S.lineVec σ u) = 0 := by
  rw [← span_vectors] at hy
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hy
  rw [← conj_hermitianPair, hermitianPair_sum_smul]
  refine (map_eq_zero _).2 (Finset.sum_eq_zero fun i _ => ?_)
  rw [← conj_hermitianPair, lineVec, hermitianPair_orthogonalPart (S.det_gram_ne_zero σ u),
    map_zero, mul_zero]

theorem lineVec_mem (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) :
    S.lineVec σ u ∈ S.outer.space σ u := by
  have h1 := S.space_le σ u (span_vectors S.inner σ u ▸
    sub_orthogonalPart_mem (A := S.inner.vectors σ u) (S.extraVec σ u))
  simpa [lineVec] using sub_mem (S.extraVec_mem σ u) h1

theorem lineVec_ne_zero (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) : S.lineVec σ u ≠ 0 := by
  intro h0
  have h1 : S.extraVec σ u ∈ S.inner.space σ u := by
    have h2 := sub_orthogonalPart_mem (A := S.inner.vectors σ u) (S.extraVec σ u)
    rwa [show orthogonalPart _ _ = 0 from h0, sub_zero, span_vectors] at h2
  have h2 := IsEchelon.eq_zero_of_mem (K := S.inner.coords σ) h1 fun a ha =>
    S.extraVec_apply_of_mem σ u ha
  simpa [h2] using S.extraVec_apply_extra σ u

/-- A vector of the larger sub bundle is its residual coordinate times the extra vector, up to
the smaller one. -/
theorem sub_smul_extraVec_mem (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) {y : X → ℂ}
    (hy : y ∈ S.outer.space σ u) :
    y - residual (S.inner.coords σ) (S.inner.frame σ u) y (S.extra σ) • S.extraVec σ u ∈
      S.inner.space σ u := by
  set y' := residual (S.inner.coords σ) (S.inner.frame σ u) y with hy'
  have hin : y - y' ∈ S.inner.space σ u := by
    rw [hy', residual_apply, sub_sub_cancel]
    exact (S.inner.isEchelon σ u).sum_mem y
  have hout : y' ∈ S.outer.space σ u := by
    simpa using sub_mem hy (S.space_le σ u hin)
  have heq : y' = y' (S.extra σ) • S.extraVec σ u := by
    refine IsEchelon.eq_of_mem hout (Submodule.smul_mem _ _ (S.extraVec_mem σ u)) fun a ha => ?_
    rw [S.coords_outer σ, Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · rw [Pi.smul_apply, S.extraVec_apply_extra, smul_eq_mul, mul_one]
    · rw [Pi.smul_apply, S.extraVec_apply_of_mem σ u ha, smul_zero, hy',
        (S.inner.isEchelon σ u).residual_apply_mem y ha]
  rwa [← heq]

theorem contDiff_lineVec (σ : c.PickIndex) (x : X) :
    ContDiff ℝ ∞ fun u => S.lineVec σ u x := by
  have hA : ∀ (i : Fin S.inner.rank) (y : X),
      ContDiff ℝ ∞ fun u => S.inner.vectors σ u i y := fun i y =>
    (S.inner.contDiff_frame σ _ y).restrict_scalars ℝ
  have hw : ∀ y, ContDiff ℝ ∞ fun u => S.extraVec σ u y := fun y =>
    (S.outer.contDiff_frame σ _ y).restrict_scalars ℝ
  have hconj : ∀ {f : (Fin c.nodeDim → ℂ) → ℂ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun u => conj (f u) := fun hf => Complex.conjCLE.contDiff.comp hf
  have hG : ∀ i j, ContDiff ℝ ∞ fun u => gramMatrix (S.inner.vectors σ u) i j := fun i j => by
    simp only [gramMatrix, Matrix.of_apply, hermitianPair]
    exact ContDiff.sum fun y _ => (hconj (hA i y)).mul (hA j y)
  simp only [lineVec, orthogonalPart, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine (hw x).sub (ContDiff.sum fun i _ => (ContDiff.sum fun j _ => ?_).mul (hA i x))
  refine ContDiff.mul (contDiff_iff_contDiffAt.2 fun u =>
    contDiffAt_matrix_inv hG (S.det_gram_ne_zero σ u) i j) ?_
  simp only [hermitianPair]
  exact ContDiff.sum fun y _ => (hconj (hA j y)).mul (hw y)

/-- The line of the larger sub bundle orthogonal to the smaller one. -/
def line : (h.nodeAtlas hn).LineField (EuclideanSpace ℂ X) where
  vec σ u := WithLp.toLp 2 (S.lineVec σ u)
  contDiff_vec σ := (contDiff_piLp 2).2 fun x => S.contDiff_lineVec σ x
  ne_zero σ u h0 := S.lineVec_ne_zero σ u (by simpa using h0)
  exists_factor σ τ u hu := by
    refine ⟨fun y => residual (S.inner.coords σ) (S.inner.frame σ y)
      (S.extraVec τ ((h.nodeAtlas hn).trans σ τ y)) (S.extra σ), ?_, ?_⟩
    · have htr : ContDiffAt ℂ 2 ((h.nodeAtlas hn).trans σ τ) u :=
        (((h.nodeAtlas hn).holomorphic σ τ).contDiffAt
          (((h.nodeAtlas hn).isOpen_dom σ τ).mem_nhds hu)).of_le (WithTop.coe_le_coe.mpr le_top)
      have hw : ∀ a, ContDiffAt ℂ 2 (fun y => S.extraVec τ ((h.nodeAtlas hn).trans σ τ y) a) u :=
        fun a => ((S.outer.contDiff_frame τ _ a).of_le
          (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp u htr
      simp only [residual_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact (hw _).sub (ContDiffAt.sum fun a _ => (hw a).mul
        ((S.inner.contDiff_frame σ a _).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    · filter_upwards [((h.nodeAtlas hn).isOpen_dom σ τ).mem_nhds hu] with y hy
      set w := (h.nodeAtlas hn).trans σ τ y
      set a := residual (S.inner.coords σ) (S.inner.frame σ y) (S.extraVec τ w) (S.extra σ)
      rw [Function.comp_apply, ← WithLp.toLp_smul]
      refine congrArg (WithLp.toLp 2) (eq_orthogonalPart (S.det_gram_ne_zero τ w) (fun i => ?_)
        ?_).symm
      · have hi : S.inner.vectors τ w i ∈ S.inner.space σ y := by
          rw [← S.inner.space_trans hy, ← span_vectors]
          exact Submodule.subset_span ⟨i, rfl⟩
        rw [show hermitianPair (S.inner.vectors τ w i) (a • S.lineVec σ y) =
            a * hermitianPair (S.inner.vectors τ w i) (S.lineVec σ y) by
          simp [hermitianPair, Finset.mul_sum, mul_left_comm],
          S.hermitianPair_lineVec σ y hi, mul_zero]
      · rw [span_vectors, S.inner.space_trans hy]
        have h1 := S.sub_smul_extraVec_mem σ y
          (S.outer.space_trans hy ▸ S.extraVec_mem τ w : S.extraVec τ w ∈ S.outer.space σ y)
        have h2 := Submodule.smul_mem _ a (span_vectors S.inner σ y ▸
          sub_orthogonalPart_mem (A := S.inner.vectors σ y) (S.extraVec σ y))
        have h3 := add_mem h1 h2
        rwa [smul_sub, sub_add_sub_cancel] at h3

theorem norm_sq_line (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) :
    ‖S.line.vec σ u‖ ^ 2 = sumNormSq (S.lineVec σ u) := by
  rw [EuclideanSpace.norm_sq_eq, sumNormSq]
  exact Finset.sum_congr rfl fun x _ => by rw [Complex.normSq_eq_norm_sq]; rfl

theorem inner_line (T : Step h hn) (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) :
    ⟪S.line.vec σ u, T.line.vec σ u⟫_ℂ = hermitianPair (S.lineVec σ u) (T.lineVec σ u) := by
  rw [PiLp.inner_apply, hermitianPair]
  exact Finset.sum_congr rfl fun x _ => by rw [RCLike.inner_apply']; rfl

/-- The norm of the minors of the larger sub bundle is that of the smaller one times that of the
line, up to a constant. -/
theorem sumNormSq_minors_outer (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) :
    sumNormSq (S.outer.minors σ u) =
      (S.inner.rank + 1) * sumNormSq (S.inner.minors σ u) * ‖S.line.vec σ u‖ ^ 2 := by
  rw [S.norm_sq_line, lineVec, minors, minors,
    ← sumNormSq_tupleMinor_snoc (S.det_gram_ne_zero σ u)]
  refine (S.outer.sumNormSq_tupleMinor_eq S.rank_eq.symm σ u (fun i => ?_)
    (t := Fin.snoc (fun i => (S.inner.numbering σ i : X)) (S.extra σ)) (fun i => ?_) ?_ ?_).symm
  · induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact S.extraVec_mem σ u
    | cast i =>
      rw [Fin.snoc_castSucc]
      exact S.space_le σ u ((S.inner.isEchelon σ u).mem (S.inner.numbering σ i).2)
  · induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact S.extra_mem σ
    | cast i => rw [Fin.snoc_castSucc]; exact S.coords_subset σ (S.inner.numbering σ i).2
  · intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd (hij ▸ (S.inner.numbering σ j).2) (S.extra_notMem σ)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd (hij ▸ (S.inner.numbering σ i).2) (S.extra_notMem σ)
      | cast j =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
        rw [(S.inner.numbering σ).injective (Subtype.ext hij)]
  · rw [tupleMinor, Matrix.det_of_isUpperTriangular fun i j hij => ?_]
    · rw [Finset.prod_eq_one fun i _ => ?_, map_one]
      induction i using Fin.lastCases with
      | last => simp [S.extraVec_apply_extra]
      | cast i => simp [vectors_apply_numbering]
    · have hlt : j < i := hij
      induction j using Fin.lastCases with
      | last => exact absurd (Fin.le_last i) (not_le.2 hlt)
      | cast j =>
        induction i using Fin.lastCases with
        | last =>
          simp only [Matrix.of_apply, Fin.snoc_last, Fin.snoc_castSucc]
          exact S.extraVec_apply_of_mem σ u (S.inner.numbering σ j).2
        | cast i =>
          simp [vectors_apply_numbering,
            Matrix.one_apply_ne (Fin.castSucc_lt_castSucc_iff.1 hlt).ne']

theorem contDiff_log_sumNormSq_minors (B : EchelonBundle h hn) (σ : c.PickIndex) :
    ContDiff ℝ ∞ fun u => Real.log (sumNormSq (B.minors σ u)) :=
  contDiff_iff_contDiffAt.2 fun u => contDiffAt_potential
    ((B.contDiff_minors σ).restrict_scalars ℝ).contDiffAt (B.minors_ne_zero σ u)

/-- The curvature of the line is the class of the larger sub bundle less that of the smaller. -/
theorem curvature_line : S.line.curvature = S.outer.curvature - S.inner.curvature := by
  funext σ z
  have hL := S.line.contDiff_logNormSq σ
  have hI := contDiff_log_sumNormSq_minors S.inner σ
  have hsplit : (fun u => Real.log (sumNormSq (S.outer.minors σ u))) = fun u =>
      (S.line.logNormSq σ u + Real.log (sumNormSq (S.inner.minors σ u))) +
        Real.log (S.inner.rank + 1) := by
    funext u
    have h1 : ‖S.line.vec σ u‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.2 (S.line.ne_zero σ u))
    have h2 := (sumNormSq_pos (S.inner.minors_ne_zero σ u)).ne'
    rw [S.sumNormSq_minors_outer, Real.log_mul (mul_ne_zero (by positivity) h2) h1,
      Real.log_mul (by positivity) h2, ChartAtlas.LineField.logNormSq]
    ring
  have hle : ∀ {f : (Fin c.nodeDim → ℂ) → ℝ}, ContDiff ℝ ∞ f → ContDiffAt ℝ 2 f z := fun hf =>
    (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  rw [Pi.sub_apply, Pi.sub_apply, eq_sub_iff_add_eq, curvature, curvature,
    ChartAtlas.LineField.curvature]
  change _ + ddForm _ z = ddForm _ z
  rw [hsplit, ddForm_add (hle (hL.add hI)) contDiffAt_const, ddForm_add (hle hL) (hle hI)]
  exact (add_eq_left.2 (ddForm_const _ z)).symm

/-- Lines of steps along a chain are orthogonal. -/
theorem inner_line_eq_zero (T : Step h hn) (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ)
    (hle : S.outer.space σ u ≤ T.inner.space σ u) :
    ⟪S.line.vec σ u, T.line.vec σ u⟫_ℂ = 0 := by
  rw [inner_line]
  exact T.hermitianPair_lineVec σ u (hle (S.lineVec_mem σ u))

/-- The larger sub bundle is spanned by the smaller one and the line. -/
theorem space_le_sup_line (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) :
    S.outer.space σ u ≤ S.inner.space σ u ⊔ Submodule.span ℂ {S.lineVec σ u} := fun y hy => by
  have h1 := S.sub_smul_extraVec_mem σ u hy
  set a := residual (S.inner.coords σ) (S.inner.frame σ u) y (S.extra σ)
  have h2 := Submodule.smul_mem _ a (span_vectors S.inner σ u ▸
    sub_orthogonalPart_mem (A := S.inner.vectors σ u) (S.extraVec σ u))
  have h3 := add_mem h1 h2
  rw [smul_sub, sub_add_sub_cancel] at h3
  exact Submodule.mem_sup.2 ⟨_, h3, _, Submodule.smul_mem _ a
    (Submodule.mem_span_singleton_self _), sub_add_cancel y (a • S.lineVec σ u)⟩

end Step

end HodgeRiemann.Configuration.EchelonBundle
