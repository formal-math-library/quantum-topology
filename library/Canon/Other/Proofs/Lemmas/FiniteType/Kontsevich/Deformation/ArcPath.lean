import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.ConstantFamily
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.CutTransport
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.PathTransport

/-!
# The rates of the arcs as a path of configurations

At levels that all arcs cross the rates of the pairs, as operators on words, are the KZ form on
the velocity of the configuration of the points of the arcs. So a transport of that path of
configurations carries the solutions of the equation of the rates.

## Main definitions

* `Canon.Kontsevich.Mesh.scaledFamily`: the operators of the arcs, numbered and scaled.

## Main results

* `IsCriticalMesh.sum_pairRate_smul_op`: the rates are the pulled-back form.
* `IsCriticalMesh.sum_pairRate_smul_op_range`: the rates at a level that only some arcs cross.
* `IsCriticalMesh.apply_arcTransport`: transport carries the solutions.
* `IsCriticalMesh.picardSum_cutForm_arcTransport`: it carries the cut transports.
* `IsCriticalMesh.tendsto_readOff_picardSum_smul`: these, scaled by `(2πi)⁻¹`, tend to the term.
-/

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ContDiff

namespace Canon.Kontsevich

open FiniteType NilpotentODE

variable {n N m : ℕ} {M : Mesh n} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The operators of the pairs of arcs numbered by `e`, times `c`. -/
def Mesh.scaledFamily (M : Mesh n) (up : M.Arc → Prop) (m : ℕ) (e : Fin N ≃ M.Arc) (c : ℂ)
    (i j : Fin N) : (M.pairMap up m).Operator :=
  c • M.pairOp up m (e i) (e j)

variable {up : M.Arc → Prop} {e : Fin N ≃ M.Arc} {c : ℂ}

set_option maxSynthPendingDepth 3 in
/-- The scaled operators form an infinitesimal braid family. -/
theorem Mesh.isInfinitesimalBraidFamily_scaledFamily :
    IsInfinitesimalBraidFamily (M.scaledFamily up m e c) := by
  have h := Mesh.isInfinitesimalBraidFamily_arcFamily (M := M) (up := up) (m := m)
  set f := fun i => Fintype.equivFin M.Arc (e i) with hf_def
  have hf : Injective f := (Fintype.equivFin M.Arc).injective.comp e.injective
  have heq : ∀ i j, M.scaledFamily up m e c i j = c • M.arcFamily up m (f i) (f j) := fun i j => by
    simp [Mesh.scaledFamily, Mesh.arcFamily, f]
  exact ⟨fun i j => by rw [heq, heq, h.symm], fun i => by rw [heq, h.diag, smul_zero],
    fun h₁ h₂ h₃ h₄ h₅ h₆ => by
      rw [heq, heq]
      exact ((h.disjoint (hf.ne h₁) (hf.ne h₂) (hf.ne h₃) (hf.ne h₄) (hf.ne h₅)
        (hf.ne h₆)).smul_left c).smul_right c,
    fun h₁ h₂ h₃ => by
      rw [heq, heq, heq, ← smul_add]
      exact ((h.fourTerm (hf.ne h₁) (hf.ne h₂) (hf.ne h₃)).smul_left c).smul_right c⟩

/-- The scaled operators lie in the span of the letters. -/
theorem Mesh.scaledFamily_mem (i j : Fin N) :
    M.scaledFamily up m e c i j ∈ (M.pairMap up m).letters := by
  refine Submodule.smul_mem _ c ?_
  unfold Mesh.pairOp
  split_ifs
  exacts [BoundedWordMap.op_mem_letters _ _, BoundedWordMap.op_mem_letters _ _, zero_mem _]

/-- The position on an arc has the branch derivative as its derivative in the level. -/
theorem IsCriticalMesh.hasDerivAt_positionAt_arcPoint (h : IsCriticalMesh M γ) {b : M.Arc} {t : ℝ}
    (ht : t ∈ Ioo (M.bottom γ b) (M.top γ b)) :
    HasDerivAt (fun u => positionAt γ (M.arcPoint γ b u)) (branchDeriv γ (M.arcPoint γ b t)) t := by
  have hx : ∀ i : Fin 3, ContDiff ℝ ∞ fun s => γ b.1 s i :=
    contDiff_euclidean.1 (h.smooth b.1)
  have hz : ContDiff ℝ ∞ (horizontal ∘ γ b.1) :=
    Complex.equivRealProdCLM.symm.contDiff.comp ((hx 0).prodMk (hx 1))
  refine ((hz.differentiable (by simp) _).hasDerivAt.scomp t
    (h.hasDerivAt_arcParam ht)).congr_deriv ?_
  simp [branchDeriv, Mesh.arcPoint, heightSpeed, div_eq_inv_mul, Complex.real_smul]

set_option maxSynthPendingDepth 3 in
/-- The rates of the pairs, as operators, are the KZ form on the velocity of the points of the
arcs. -/
theorem IsCriticalMesh.sum_pairRate_smul_op (h : IsCriticalMesh M γ) {t : ℝ}
    (ht : ∀ b, t ∈ Ioo (M.bottom γ b) (M.top γ b)) :
    ∑ r, (c * M.pairRate γ r t) • (M.pairMap up m).op r =
      pathForm (M.scaledFamily up m e c) Finset.univ
        (fun i u => positionAt γ (M.arcPoint γ (e i) u)) t := by
  have hrate : ∀ r : M.Pair, M.pairRate γ r t = chordRate γ (M.chordOf γ r t) := fun r => by
    have hr : t ∈ M.pairLevels γ r := by
      simp only [Mesh.pairLevels, mem_Ioo, max_lt_iff, lt_min_iff]
      exact ⟨⟨(ht _).1, (ht _).1⟩, (ht _).2, (ht _).2⟩
    rw [Mesh.pairRate, indicator_of_mem hr]
  have key := Mesh.half_sum_smul_pairOp (M := M) (up := up) (m := m)
    (h := fun a b => c * chordRate γ (M.arcPoint γ a t, M.arcPoint γ b t)) fun a b => by
      simp only [chordRate]
      rw [← neg_sub (branchDeriv γ (M.arcPoint γ b t)),
        ← neg_sub (positionAt γ (M.arcPoint γ b t)), neg_div_neg_eq]
  rw [pathForm, kzForm_eq_half Mesh.isInfinitesimalBraidFamily_scaledFamily]
  refine (Finset.sum_congr rfl fun r _ => by rw [hrate r]; rfl).trans (key.symm.trans ?_)
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h.hasDerivAt_positionAt_arcPoint (ht (e i))).deriv,
    (h.hasDerivAt_positionAt_arcPoint (ht (e j))).deriv, Mesh.scaledFamily, smul_smul, chordRate,
    mul_comm c]

set_option maxSynthPendingDepth 3 in
/-- At a level the rates of the pairs, as operators, are half the sum over ordered pairs of the
arcs that cross it. -/
theorem IsCriticalMesh.sum_pairRate_smul_op_range (h : IsCriticalMesh M γ) {K : ℕ}
    {f : Fin K → M.Arc} (hf : Injective f) {t : ℝ}
    (ht : ∀ b, t ∈ Ioo (M.bottom γ b) (M.top γ b) ↔ b ∈ range f) :
    ∑ r, (c * M.pairRate γ r t) • (M.pairMap up m).op r =
      (1 / 2 : ℂ) • ∑ i, ∑ j, ((deriv (fun u => positionAt γ (M.arcPoint γ (f i) u)) t -
          deriv (fun u => positionAt γ (M.arcPoint γ (f j) u)) t) /
        (positionAt γ (M.arcPoint γ (f i) t) - positionAt γ (M.arcPoint γ (f j) t))) •
          (c • M.pairOp up m (f i) (f j)) := by
  classical
  set g : M.Arc → M.Arc → ℂ := fun a b =>
    if a ∈ range f ∧ b ∈ range f then c * chordRate γ (M.arcPoint γ a t, M.arcPoint γ b t) else 0
    with hg_def
  have hg : ∀ a b, g a b = g b a := fun a b => by
    simp only [hg_def, chordRate, and_comm]
    rw [← neg_sub (branchDeriv γ (M.arcPoint γ b t)),
      ← neg_sub (positionAt γ (M.arcPoint γ b t)), neg_div_neg_eq]
  have hrate : ∀ r : M.Pair, c * M.pairRate γ r t = g r.1.1 r.1.2 := fun r => by
    have hiff : t ∈ M.pairLevels γ r ↔ r.1.1 ∈ range f ∧ r.1.2 ∈ range f := by
      rw [← ht, ← ht]
      simp only [Mesh.pairLevels, mem_Ioo, max_lt_iff, lt_min_iff]
      tauto
    by_cases hr : t ∈ M.pairLevels γ r
    · simp only [hg_def, if_pos (hiff.1 hr), Mesh.pairRate, indicator_of_mem hr, Mesh.chordOf]
    · simp only [hg_def, if_neg (mt hiff.2 hr), Mesh.pairRate, indicator_of_notMem hr, mul_zero]
  simp only [hrate]
  rw [← Mesh.half_sum_smul_pairOp hg]
  congr 1
  have hsum : ∀ F : M.Arc → (M.pairMap up m).Operator, (∀ a, a ∉ range f → F a = 0) →
      ∑ a, F a = ∑ i, F (f i) := fun F hF => by
    rw [← Finset.sum_image (f := F) (g := f) hf.injOn]
    exact (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hF a fun ⟨i, hi⟩ =>
      ha (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)).symm
  rw [hsum _ fun a ha => Finset.sum_eq_zero fun b _ => by simp [hg_def, mem_range] at ha ⊢; simp
      [ha]]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsum _ fun b hb => by simp [hg_def, mem_range] at hb ⊢; simp [hb]]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h.hasDerivAt_positionAt_arcPoint ((ht _).2 (mem_range_self i))).deriv,
    (h.hasDerivAt_positionAt_arcPoint ((ht _).2 (mem_range_self j))).deriv, smul_smul]
  simp only [hg_def, mem_range_self, and_self, if_true, chordRate, mul_comm c]

/-- Across levels that all arcs cross a transport of the points of the arcs carries the solutions
of the equation of the rates. -/
theorem IsCriticalMesh.apply_arcTransport (h : IsCriticalMesh M γ) {p q : ℝ} (hpq : p ≤ q)
    (ht : ∀ t ∈ Icc p q, ∀ b, t ∈ Ioo (M.bottom γ b) (M.top γ b))
    {W : (M.pairMap up m).Operator} (hW : IsPathTransport (M.scaledFamily up m e c) Finset.univ
      (fun i u => positionAt γ (M.arcPoint γ (e i) u)) p q W)
    {Y : ℝ → (M.pairMap up m).Operator}
    (hY : IsSolutionOn (fun t => ∑ r, (c * M.pairRate γ r t) • (M.pairMap up m).op r) Y (Icc p q)) :
    Y q = W * Y p := by
  refine hW.apply (M.pairMap up m).letters_pow_eq_bot Mesh.scaledFamily_mem hpq fun t htI => ?_
  rw [← h.sum_pairRate_smul_op (ht t htI)]
  exact hY t htI

/-- The scalar of the integral. -/
theorem prefactor_eq_pow (m : ℕ) : prefactor m = ((2 * Real.pi * Complex.I)⁻¹) ^ m :=
  (inv_pow _ _).symm

/-- Across levels at which no cut is made and which all arcs cross, the transport of the points of
the arcs carries the cut transports. -/
theorem IsCriticalMesh.picardSum_cutForm_arcTransport (h : IsCriticalMesh M γ) {S : Finset ℝ}
    {δ a p q : ℝ} (hS : ∀ v, M.value γ v ∈ S) (hδ : 0 < δ) (hap : a ≤ p) (hpq : p ≤ q)
    (hcut : ∀ t ∈ Ioo p q, ∀ v ∈ S, δ ≤ |t - v|)
    (ht : ∀ t ∈ Icc p q, ∀ b, t ∈ Ioo (M.bottom γ b) (M.top γ b))
    {W : (M.pairMap up m).Operator} (hW : IsPathTransport (M.scaledFamily up m e c) Finset.univ
      (fun i u => positionAt γ (M.arcPoint γ (e i) u)) p q W) :
    picardSum (m + 1) (fun t => c • M.cutForm up m γ S δ t) a q =
      W * picardSum (m + 1) (fun t => c • M.cutForm up m γ S δ t) a p := by
  obtain ⟨d, hd, hd'⟩ := exists_Ioo_of_forall_eventually (p := p) (q := q)
    (P := fun t => ∀ b, t ∈ Ioo (M.bottom γ b) (M.top γ b))
    fun t htI => eventually_all.2 fun b => isOpen_Ioo.mem_nhds (ht t htI b)
  refine picardSum_eq_transport_mul (c := p - d) (d := q + d)
    (Ω := fun t => ∑ r, (c * M.pairRate γ r t) • (M.pairMap up m).op r)
    (M.pairMap up m).letters_pow_eq_bot
    ((h.integrable_cutForm hS hδ up m).smul c).intervalIntegrable
    (fun t => Submodule.smul_mem _ c (M.cutForm_mem up m S δ t)) hap hpq
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ?_ ?_ ?_ fun Y hY => ?_
  · refine continuousOn_finsetSum _ fun r _ => (continuousOn_const.mul
      ((h.continuousOn_pairRate r).mono fun u hu => ?_)).smul continuousOn_const
    simp only [Mesh.pairLevels, mem_Ioo, max_lt_iff, lt_min_iff]
    exact ⟨⟨(hd' u hu _).1, (hd' u hu _).1⟩, (hd' u hu _).2, (hd' u hu _).2⟩
  · exact fun t _ => Submodule.sum_mem _ fun r _ =>
      Submodule.smul_mem _ _ (BoundedWordMap.op_mem_letters _ r)
  · intro t htI
    show c • ∑ r, M.cutRate γ S δ r t • (M.pairMap up m).op r = _
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_smul, Mesh.cutRate, indicator_of_mem (by exact hcut t htI)]
  · exact h.apply_arcTransport hpq ht hW fun t htI =>
      hY t ⟨by linarith [htI.1], by linarith [htI.2]⟩

/-- A scalar multiple of the coefficients multiplies a Picard term by a power. -/
theorem picard_smul_coeff {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (f : ℝ → 𝔸) (c : ℂ) (a : ℝ) :
    ∀ (k : ℕ) (t : ℝ), picard (fun u => c • f u) a k t = c ^ k • picard f a k t
  | 0, t => by simp [picard]
  | k + 1, t => by
    simp only [picard, picard_smul_coeff f c a k, smul_mul_assoc, mul_smul_comm, smul_smul,
      intervalIntegral.integral_smul]
    rw [← pow_succ]

/-- As the cut shrinks the value of the cut transport scaled by `(2πi)⁻¹` at the empty word tends
to the term of the integral. -/
theorem IsCriticalMesh.tendsto_readOff_picardSum_smul (h : IsCriticalMesh M γ) {S : Finset ℝ}
    (hS : ∀ q, M.value γ q ∈ S) {a b : ℝ} (ha : ∀ v ∈ S, a < v) (hb : ∀ v ∈ S, v < b)
    {x : ChordSpace ℂ (Skeleton.circles n) m} (hx : HasTerm γ m x)
    (φ : ChordSpace ℂ (Skeleton.circles n) m →ₗ[ℂ] ℂ) :
    Tendsto (fun δ => φ ((M.pairMap (M.GoesUp γ) m).readOff (picardSum (m + 1)
      (fun t => (2 * Real.pi * Complex.I)⁻¹ • M.cutForm (M.GoesUp γ) m γ S δ t) a b)))
      (𝓝[>] 0) (𝓝 (φ x)) := by
  classical
  refine Tendsto.congr' ?_ (h.tendsto_readOff_picardSum hS ha hb hx φ)
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  set σ := M.pairMap (M.GoesUp γ) m
  have h0 : ∀ k ∈ Finset.range m,
      σ.readOff (picard (M.cutForm (M.GoesUp γ) m γ S δ) a k b) = 0 := fun k hk => by
    rw [show M.cutForm (M.GoesUp γ) m γ S δ = fun u => ∑ l, M.cutRate γ S δ l u • σ.op l from rfl,
      picard_eq_sum_words (h.integrable_cutRate hS hδ) σ.op a k b, map_sum]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [map_smul, show (List.ofFn fun j => σ.op (w j)) = (List.ofFn w).map σ.op by
      rw [List.map_ofFn]; rfl, σ.readOff_prod]
    rw [show σ.toFun (List.ofFn w) = 0 from dif_neg (by
      simp; exact (Finset.mem_range.1 hk).ne), smul_zero]
  simp only [picardSum, Finset.sum_range_succ, map_add, map_sum, picard_smul_coeff, map_smul]
  rw [Finset.sum_eq_zero fun k hk => by rw [h0 k hk, map_zero],
    Finset.sum_eq_zero fun k hk => by rw [h0 k hk, map_zero, smul_zero], zero_add, zero_add,
    smul_eq_mul, prefactor_eq_pow]

end Canon.Kontsevich
