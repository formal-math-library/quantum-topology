/-
Tame perturbations of the Chern-Simons-Dirac functional through Sobolev completions.
-/
import Canon.Lemmas.Analysis.EllipticFredholm.DenseEstimate
import Canon.Lemmas.MonopoleFloer.Completion.SmoothMaps
import Canon.Lemmas.MonopoleFloer.TameMultiple
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trapezoid
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearPair
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Norms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Slicewise

/-!
# Tame perturbations on Sobolev completions

The definition of a tame perturbation is stated on smooth fields, with Cauchy sequences in place of
the points of the Sobolev completions.  Here the conditions are given back in the words of the
source: the map that applies the perturbation at every time is a smooth map of the `L²_k`
completion, its derivative extends to a smooth map to the bounded operators of the `L²_j`
completions, also for negative `j`, and on the three-manifold the perturbation is of class `C¹`
from `L²_1` to `L²`.

## Main results

* `MonopoleFloer.isTame_iff_exists_completion`: tame perturbations through completions.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter UniformSpace FurtherProofs.MonopoleKnot
open EllipticFredholm (SeminormSpace toCompletion norm_toCompletion denseRange_toCompletion)
open FarTopology.InstantonClosed (exists_derivatives_of_smooth_families)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {q : Field Y → Field Y} {Z : Type*} [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

/-- The derivatives of a smooth map of fields on paths are multilinear, symmetric, and each is the
derivative along lines of the one before. -/
theorem exists_derivatives_onPaths (hq : IsSmoothMap q) {κ : smoothPaths Y →ₗ[ℝ] Z}
    (hκ : IsContinuousOnFamilies κ) :
    ∃ d : ∀ n, smoothPaths Y → MultilinearMap ℝ (fun _ : Fin n => smoothPaths Y) Z,
      (∀ n z h, d n z h = κ (hq.onPaths h z)) ∧
      (∀ n z b (h : Fin n → smoothPaths Y),
        HasDerivAt (fun s : ℝ => d n (z + s • b) h) (d (n + 1) z (Fin.cons b h)) 0) ∧
      ∀ n z (σ : Equiv.Perm (Fin n)) h, d n z (fun i => h (σ i)) = d n z h := by
  obtain ⟨d, h0, hd, hσ, -⟩ := exists_derivatives_of_smooth_families
    (f := fun z : smoothPaths Y => κ (hq.onPaths Fin.elim0 z)) fun n a b => by
      refine contDiff_apply_family hκ (hq.isSmoothFamily_apply ?_)
      have h := isSmoothFamily_add (isSmoothFamily_comp a.2 contDiff_snd) (isSmoothFamily_sum
        Finset.univ fun k : Fin n => isSmoothFamily_smul (isSmoothFamily_comp (b k).2 contDiff_snd)
          ((contDiff_apply ℝ ℝ k).comp contDiff_fst :
            ContDiff ℝ ∞ fun p : (Fin n → ℝ) × ℝ => p.1 k))
      simpa using h
  refine ⟨d, fun n => ?_, hd, hσ⟩
  induction n with
  | zero => exact fun z h => (h0 z h).trans (by rw [Subsingleton.elim h Fin.elim0])
  | succ n ih =>
    intro z h
    have h1 := hd n z (h 0) (Fin.tail h)
    simp only [ih, Fin.cons_self_tail] at h1
    refine h1.unique (hasDerivAt_apply_family hκ ?_ fun t => rfl)
    exact isSmoothFamily_fieldDerivative hq (P := ℝ × ℝ)
      (fun i => isSmoothFamily_comp (Fin.tail h i).2 contDiff_snd)
      (isSmoothFamily_add (isSmoothFamily_comp z.2 contDiff_snd)
        (isSmoothFamily_smul (isSmoothFamily_comp (h 0).2 contDiff_snd) contDiff_fst))

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- Continuous extension, read on the space of smooth paths. -/
theorem extendsContinuously_iff_onPaths (hq : IsSmoothMap q) {k m : ℕ}
    {σ : Fin m → (ℝ → Field Y) → ℝ} {l : (ℝ → Field Y) → ℝ} :
    ExtendsContinuously e q k σ l ↔
      (∀ z : smoothPaths Y, ∃ C : ℝ, ∀ h : Fin m → smoothPaths Y,
        l (hq.onPaths h z).1 ≤ C * ∏ i, σ i (h i).1) ∧
      ∀ z : ℕ → smoothPaths Y, CauchySeq (fun i => toCompletion (pathSeminorm he k) (z i)) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ × ℕ in atTop, ∀ h : Fin m → smoothPaths Y,
          l (hq.onPaths h (z p.1) - hq.onPaths h (z p.2)).1 ≤ ε * ∏ i, σ i (h i).1 := by
  have hc : ∀ z : ℕ → smoothPaths Y,
      CauchySeq (fun i => toCompletion (pathSeminorm he k) (z i)) ↔
        Tendsto (fun p : ℕ × ℕ => pathNormNat e k ((z p.1).1 - (z p.2).1)) atTop (𝓝 0) :=
    fun z => by
      rw [cauchySeq_iff_tendsto_dist_atTop_0]
      simp only [dist_eq_norm, ← map_sub, norm_toCompletion]
      rfl
  refine and_congr ⟨fun h z => ?_, fun h z hz => ?_⟩
    ⟨fun h z hz ε hε => ?_, fun h z hz hc' ε hε => ?_⟩
  · obtain ⟨C, hC⟩ := h z.1 z.2
    exact ⟨C, fun v => hC (fun i => (v i).1) fun i => (v i).2⟩
  · obtain ⟨C, hC⟩ := h ⟨z, hz⟩
    exact ⟨C, fun v hv => hC fun i => ⟨v i, hv i⟩⟩
  · filter_upwards [h (fun i => (z i).1) (fun i => (z i).2) ((hc z).1 hz) ε hε] with p hp v
    exact hp (fun i => (v i).1) fun i => (v i).2
  · filter_upwards [h (fun i => ⟨z i, hz i⟩) ((hc _).2 hc') ε hε] with p hp v hv
    exact hp fun i => ⟨v i, hv i⟩

/-- The `L²_k` completion of the smooth paths of fields on `[0, 1] × Y`. -/
abbrev PathSpace (k : ℕ) : Type _ := Completion (SeminormSpace (pathSeminorm he k))

/-- The norms of smooth paths are continuous along smooth families. -/
theorem isContinuousOnFamilies_toCompletion (k : ℕ) :
    IsContinuousOnFamilies (toCompletion (pathSeminorm he k)) :=
  isContinuousOnFamilies_of_pathNormNat_le he (C := 1) (k := k) fun z =>
    ((norm_toCompletion (pathSeminorm he k) z).trans (one_mul _).symm).le

/-- **Smooth maps of the `L²_k` completion**: the condition on derivatives of all orders says that
the map of paths extends to a smooth map. -/
theorem forall_extendsContinuously_iff_exists_contDiff (hq : IsSmoothMap q) (k : ℕ) :
    (∀ m : ℕ, ExtendsContinuously e q k (fun _ : Fin m => pathNormNat e k) (pathNormNat e k)) ↔
      ∃ G : PathSpace he k → PathSpace he k, ContDiff ℝ ∞ G ∧ ∀ z : smoothPaths Y,
        G (toCompletion _ z) = toCompletion _ (hq.onPaths Fin.elim0 z) := by
  obtain ⟨d, hdQ, hd, -⟩ := exists_derivatives_onPaths hq
    (isContinuousOnFamilies_toCompletion he k)
  have hn : ∀ z : smoothPaths Y, pathNormNat e k z.1 = ‖toCompletion (pathSeminorm he k) z‖ :=
    fun z => (norm_toCompletion (pathSeminorm he k) z).symm
  simp only [← hdQ 0]
  rw [← exists_contDiff_extension_iff (denseRange_toCompletion _) hd]
  refine forall_congr' fun m => ?_
  simp only [extendsContinuously_iff_onPaths he hq, hn, hdQ, map_sub]

/-- **Continuous maps of the `L²_k` completion.** -/
theorem extendsContinuously_iff_exists_continuous (hq : IsSmoothMap q) (k : ℕ) :
    ExtendsContinuously e q k (fun _ : Fin 0 => pathNormNat e k) (pathNormNat e k) ↔
      ∃ G : PathSpace he k → PathSpace he k, Continuous G ∧ ∀ z : smoothPaths Y,
        G (toCompletion _ z) = toCompletion _ (hq.onPaths Fin.elim0 z) := by
  have hn : ∀ z : smoothPaths Y, pathNormNat e k z.1 = ‖toCompletion (pathSeminorm he k) z‖ :=
    fun z => (norm_toCompletion (pathSeminorm he k) z).symm
  rw [← exists_continuous_extension_iff (denseRange_toCompletion _),
    extendsContinuously_iff_onPaths he hq]
  simp only [hn, Finset.univ_eq_empty, Finset.prod_empty, mul_one, map_sub]
  refine ⟨fun h a ha => ?_, fun h => ⟨fun z =>
    ⟨‖toCompletion (pathSeminorm he k) (hq.onPaths Fin.elim0 z)‖, fun v => ?_⟩,
      fun z hz ε hε => ?_⟩⟩
  · refine cauchySeq_iff_tendsto_dist_atTop_0.2 (tendsto_order.2
      ⟨fun b hb => Eventually.of_forall fun p => hb.trans_le dist_nonneg, fun ε hε => ?_⟩)
    filter_upwards [h.2 a ha (ε / 2) (half_pos hε)] with p hp
    rw [dist_eq_norm]
    exact (hp _).trans_lt (half_lt_self hε)
  · rw [Subsingleton.elim v Fin.elim0]
  · filter_upwards [(cauchySeq_iff_tendsto_dist_atTop_0.1 (h z hz)).eventually_lt_const hε] with p
      hp v
    rw [dist_eq_norm] at hp
    rw [Subsingleton.elim v Fin.elim0]
    exact hp.le

/-- **Smooth maps to operators**: the condition on derivatives with one argument in another norm
says that the derivative extends to a smooth map to the bounded operators of its completion. -/
theorem forall_extendsContinuously_cons_iff_exists_contDiff (hq : IsSmoothMap q) (k : ℕ)
    {p : Seminorm ℝ (smoothPaths Y)} {N : (ℝ → Field Y) → ℝ} (hN : ∀ z : smoothPaths Y, p z = N z.1)
    (hp : IsContinuousOnFamilies (toCompletion p)) :
    (∀ m : ℕ, ExtendsContinuously e q k (Fin.cons N fun _ : Fin m => pathNormNat e k) N) ↔
      ∃ T : PathSpace he k →
          Completion (SeminormSpace p) →L[ℝ] Completion (SeminormSpace p),
        ContDiff ℝ ∞ T ∧ ∀ z h : smoothPaths Y,
          T (toCompletion _ z) (toCompletion p h) = toCompletion p (hq.onPaths ![h] z) := by
  obtain ⟨d, hdQ, hd, hσ⟩ := exists_derivatives_onPaths hq hp
  have hn : ∀ z : smoothPaths Y, pathNormNat e k z.1 = ‖toCompletion (pathSeminorm he k) z‖ :=
    fun z => (norm_toCompletion (pathSeminorm he k) z).symm
  have hn' : ∀ z : smoothPaths Y, N z.1 = ‖toCompletion p z‖ :=
    fun z => (hN z).symm.trans (norm_toCompletion p z).symm
  have hD : ∀ n z (m : Fin n → smoothPaths Y) u, (d (n + 1) z).curryRight m u =
      toCompletion p (hq.onPaths (Fin.cons u m : Fin (n + 1) → smoothPaths Y) z) :=
    fun n z m u => by
      rw [MultilinearMap.curryRight_apply, Fin.snoc_eq_cons_rotate, hσ, hdQ]
  have h0 := exists_contDiff_operator_iff (denseRange_toCompletion (pathSeminorm he k))
    (denseRange_toCompletion p) (D := fun n z => (d (n + 1) z).curryRight) fun n a b m u => by
      simp only [MultilinearMap.curryRight_apply]
      have h1 := hd (n + 1) a b (Fin.snoc m u)
      rwa [Fin.cons_snoc_eq_snoc_cons] at h1
  simp only [hD] at h0
  refine Iff.trans (forall_congr' fun m => ?_) h0
  rw [extendsContinuously_iff_onPaths he hq]
  simp only [Fin.forall_fin_succ_pi, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hn, hn',
    map_sub]

section Dual

variable {he}
include he

/-- The dual norms are bounded by the norm of order zero. -/
theorem dualPathNorm_le_pathNormNat (k : ℕ) {z : ℝ → Field Y} (hz : IsSmoothFamily z) :
    dualPathNorm e k z ≤ pathNormNat e 0 z := by
  refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
  rintro _ ⟨w, hw, -, hn, rfl⟩
  have hc : ∀ {x : ℝ → Field Y}, IsSmoothFamily x → Continuous fun t => fieldNorm e 0 (x t) :=
    fun hx => (continuous_fieldNorm_sq he hx 0).sqrt.congr fun t =>
      Real.sqrt_sq (Real.sqrt_nonneg _)
  have hL : ∀ {x : ℝ → Field Y}, IsSmoothFamily x →
      MemLp (fun t => fieldNorm e 0 (x t)) 2 (volume.restrict (Icc (0 : ℝ) 1)) := fun hx =>
    (memLp_two_iff_integrable_sq (hc hx).aestronglyMeasurable).2
      (continuous_fieldNorm_sq he hx 0).integrableOn_Icc
  have hN : ∀ x : ℝ → Field Y, √(∫ t in Icc (0 : ℝ) 1, fieldNorm e 0 (x t) ^ 2) =
      pathNormNat e 0 x := fun x => by
    rw [← pathNormNat_zero_sq, Real.sqrt_sq (show 0 ≤ pathNormNat e 0 x from Real.sqrt_nonneg _)]
  have hw1 : pathNormNat e 0 w ≤ 1 := by
    refine le_trans ?_ hn
    rw [← hN]
    refine Real.sqrt_le_sqrt (le_trans ?_ (Finset.single_le_sum (f := fun j => ∫ t in Icc (0 : ℝ) 1,
      fieldNorm e (k - j) (timeDeriv j w t) ^ 2) (fun j _ => integral_nonneg fun t => sq_nonneg _)
      (Finset.mem_range.2 k.succ_pos)))
    simp only [Nat.sub_zero, show ∀ t, timeDeriv 0 w t = w t from fun t => by simp [timeDeriv]]
    exact setIntegral_mono_on (continuous_fieldNorm_sq he hw 0).integrableOn_Icc
      (continuous_fieldNorm_sq he hw k).integrableOn_Icc measurableSet_Icc fun t _ =>
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (fieldNorm_mono k.zero_le _) 2
  have h1 : pathPairing e z w ≤
      ∫ t in Icc (0 : ℝ) 1, fieldNorm e 0 (z t) * fieldNorm e 0 (w t) :=
    setIntegral_mono_on (contDiff_fieldInner he hz hw).continuous.integrableOn_Icc
      ((hc hz).mul (hc hw)).integrableOn_Icc measurableSet_Icc fun t _ =>
        (le_abs_self _).trans (abs_fieldInner_le he (isSmoothField_slice hz t)
          (isSmoothField_slice hw t))
  refine (h1.trans (integral_mul_le_sqrt_mul_sqrt (hL hz) (hL hw))).trans ?_
  rw [hN, hN]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hw1

end Dual

/-- The `L²_{-k}` norm on `[0, 1] × Y`, as a seminorm on the smooth paths of fields. -/
def dualPathSeminorm (k : ℕ) : Seminorm ℝ (smoothPaths Y) :=
  .ofSMulLE (fun z => dualPathNorm e k z.1) (dualPathNorm_zero_right k)
    (fun z w => dualPathNorm_add_le he k z.2 w.2) fun r z => dualPathNorm_smul_le (he := he) k z.2 r

/-- The `L²_{-k}` completion of the smooth paths of fields on `[0, 1] × Y`. -/
abbrev DualPathSpace (k : ℕ) : Type _ := Completion (SeminormSpace (dualPathSeminorm he k))

/-- The dual norms of smooth paths are continuous along smooth families. -/
theorem isContinuousOnFamilies_toCompletion_dual (k : ℕ) :
    IsContinuousOnFamilies (toCompletion (dualPathSeminorm he k)) :=
  isContinuousOnFamilies_of_pathNormNat_le he (C := 1) (k := 0) fun z => by
    rw [norm_toCompletion, one_mul]
    exact dualPathNorm_le_pathNormNat (he := he) k z.2

section Slice

variable (Y) in
/-- The smooth fields. -/
def smoothFields : Submodule ℝ (Field Y) where
  carrier := {x | IsSmoothField x}
  add_mem' hx hy := ⟨hx.1.add hy.1, hx.2.add hy.2⟩
  zero_mem' := ⟨contMDiff_const, contMDiff_const⟩
  smul_mem' c _ hx :=
    have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun _ : Y => c := contMDiff_const
    ⟨hc.smul hx.1, hc.smul hx.2⟩

variable (Y) in
/-- Smooth fields as constant paths. -/
def constantPath : smoothFields Y →ₗ[ℝ] smoothPaths Y where
  toFun x := ⟨fun _ => x.1, isSmoothFamily_const x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (Y) in
/-- The field at the time `0`. -/
def startField : smoothPaths Y →ₗ[ℝ] smoothFields Y where
  toFun z := ⟨z.1 0, isSmoothField_slice z.2 0⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The `L²_k` norm on `Y`, as a seminorm on the smooth fields. -/
def fieldSeminorm (k : ℕ) : Seminorm ℝ (smoothFields Y) :=
  (pathSeminorm he k).comp (constantPath Y)

/-- The `L²_k` completion of the smooth fields on `Y`. -/
abbrev FieldSpace (k : ℕ) : Type _ := Completion (SeminormSpace (fieldSeminorm he k))

/-- The norm in the completion. -/
theorem norm_toCompletion_fieldSeminorm (k : ℕ) (x : smoothFields Y) :
    ‖toCompletion (fieldSeminorm he k) x‖ = fieldNorm e k x.1 :=
  (norm_toCompletion _ x).trans (pathNormNat_const k x.1)

/-- The map of smooth fields given by a smooth map. -/
def _root_.FurtherProofs.MonopoleKnot.IsSmoothMap.onFields (hq : IsSmoothMap q)
    (x : smoothFields Y) : smoothFields Y :=
  ⟨q x.1, isSmoothField_apply hq x.2⟩

/-- **Maps of class `C¹` on the three-manifold**: the conditions on the slices say that the map of
fields extends to a map of class `C¹` from `L²_1` to `L²`. -/
theorem slice_iff_exists_contDiff_one (hq : IsSmoothMap q) :
    ((∀ x : ℕ → Field Y, (∀ i, IsSmoothField (x i)) →
        Tendsto (fun p : ℕ × ℕ => fieldNorm e 1 (x p.1 - x p.2)) atTop (𝓝 0) →
        Tendsto (fun p : ℕ × ℕ => fieldNorm e 0 (q (x p.1) - q (x p.2))) atTop (𝓝 0)) ∧
      (∀ x, IsSmoothField x → ∃ C : ℝ, ∀ h, IsSmoothField h →
        fieldNorm e 0 (fieldDerivative q ![h] x) ≤ C * fieldNorm e 1 h) ∧
      ∀ x : ℕ → Field Y, (∀ i, IsSmoothField (x i)) →
        Tendsto (fun p : ℕ × ℕ => fieldNorm e 1 (x p.1 - x p.2)) atTop (𝓝 0) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ × ℕ in atTop, ∀ h, IsSmoothField h →
          fieldNorm e 0 (fieldDerivative q ![h] (x p.1) - fieldDerivative q ![h] (x p.2)) ≤
            ε * fieldNorm e 1 h) ↔
      ∃ G : FieldSpace he 1 → FieldSpace he 0, ContDiff ℝ 1 G ∧ ∀ x : smoothFields Y,
        G (toCompletion _ x) = toCompletion _ (hq.onFields x) := by
  set κ : smoothPaths Y →ₗ[ℝ] FieldSpace he 0 := toCompletion (fieldSeminorm he 0) ∘ₗ startField Y
  set c := constantPath Y
  have h0 : ∀ k, fieldNorm e k (0 : Field Y) = 0 := fun k => by
    simpa using (norm_toCompletion_fieldSeminorm he k 0).symm
  have hκ : IsContinuousOnFamilies κ :=
    isContinuousOnFamilies_of_le (N := fun z => fieldNorm e 0 (z 0)) (h0 0)
      (fun n w hw => (continuous_fieldNorm_sq_family he (isSmoothFamily_comp hw
        (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))) 0).sqrt.congr fun p =>
          Real.sqrt_sq (Real.sqrt_nonneg _))
      fun z => (norm_toCompletion_fieldSeminorm he 0 _).le
  obtain ⟨d, hdQ, hd, -⟩ := exists_derivatives_onPaths hq hκ
  have hκn : ∀ z : smoothPaths Y, ‖κ z‖ = fieldNorm e 0 (z.1 0) := fun z =>
    norm_toCompletion_fieldSeminorm he 0 _
  let f' : smoothFields Y → smoothFields Y →ₗ[ℝ] FieldSpace he 0 := fun x =>
    (d 1 (c x)).toLinearMap 0 0 ∘ₗ c
  have hf' : ∀ x h, f' x h = κ (hq.onPaths ![c h] (c x)) := fun x h => by
    show d 1 (c x) (Function.update 0 0 (c h)) = _
    rw [hdQ]
    congr 2
  have h1 := exists_contDiff_one_extension_iff (denseRange_toCompletion (fieldSeminorm he 1))
    (f := fun x => toCompletion (fieldSeminorm he 0) (hq.onFields x)) (f' := f') fun a b => by
      have h1 := hd 0 (c a) (c b) Fin.elim0
      simp only [hdQ] at h1
      rw [hf']
      exact h1
  rw [← h1]
  have hc : ∀ x : ℕ → smoothFields Y, CauchySeq (fun i => toCompletion (fieldSeminorm he 1) (x i)) ↔
      Tendsto (fun p : ℕ × ℕ => fieldNorm e 1 ((x p.1).1 - (x p.2).1)) atTop (𝓝 0) := fun x => by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simp only [dist_eq_norm, ← map_sub, norm_toCompletion_fieldSeminorm]
    rfl
  have hc' : ∀ x : ℕ → smoothFields Y,
      CauchySeq (fun i => toCompletion (fieldSeminorm he 0) (hq.onFields (x i))) ↔
        Tendsto (fun p : ℕ × ℕ => fieldNorm e 0 (q (x p.1).1 - q (x p.2).1)) atTop (𝓝 0) :=
    fun x => by
      rw [cauchySeq_iff_tendsto_dist_atTop_0]
      simp only [dist_eq_norm, ← map_sub, norm_toCompletion_fieldSeminorm]
      rfl
  have h2 : ∀ x h, ‖f' x h‖ = fieldNorm e 0 (fieldDerivative q ![h.1] x.1) := fun x h => by
    rw [hf', hκn]
    rfl
  have h3 : ∀ x x' h, ‖f' x h - f' x' h‖ =
      fieldNorm e 0 (fieldDerivative q ![h.1] x.1 - fieldDerivative q ![h.1] x'.1) :=
    fun x x' h => by
      rw [hf', hf', ← map_sub, hκn]
      rfl
  simp only [hc, hc', h2, h3, norm_toCompletion_fieldSeminorm]
  refine and_congr ⟨fun h x hx => h (fun i => (x i).1) (fun i => (x i).2) hx,
    fun h x hx => h fun i => ⟨x i, hx i⟩⟩ (and_congr ⟨fun h x => ?_, fun h x hx => ?_⟩
      ⟨fun h x hx ε hε => ?_, fun h x hx hc ε hε => ?_⟩)
  · obtain ⟨C, hC⟩ := h x.1 x.2
    exact ⟨C, fun b => hC b.1 b.2⟩
  · obtain ⟨C, hC⟩ := h ⟨x, hx⟩
    exact ⟨C, fun b hb => hC ⟨b, hb⟩⟩
  · filter_upwards [h (fun i => (x i).1) (fun i => (x i).2) hx ε hε] with p hp b
    exact hp b.1 b.2
  · filter_upwards [h (fun i => ⟨x i, hx i⟩) hc ε hε] with p hp b hb
    exact hp ⟨b, hb⟩

end Slice

/-- **Tame perturbations through Sobolev completions.**  A map `q` of fields is a tame perturbation
exactly when it is the gradient of a gauge invariant function, takes smooth families to smooth
families, and
* applied at every time it is a smooth map of the `L²_k` completion of the smooth paths of fields on
  `[0, 1] × Y` for `k ≥ 2`, and a continuous map of the `L²_j` completion for `j ≥ 1`;
* its derivative is a smooth map from the `L²_k` completion, `k ≥ 2`, to the bounded operators of
  the `L²_j` and of the `L²_{-j}` completion, for `j ≤ k`;
* it satisfies the two bounds on its values;
* on `Y` it is a map of class `C¹` from the `L²_1` to the `L²` completion of the smooth fields. -/
theorem isTame_iff_exists_completion [T2Space Y] {u : (x : Y) → TangentSpace (𝓡 3) x} :
    IsTame he u q ↔
      (∃ f : Field Y → ℝ,
        (∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x → f (gaugeField he u g x) = f x) ∧
          ∀ x h, IsSmoothField x → IsSmoothField h →
            HasDerivAt (fun s : ℝ => f (x + s • h)) (fieldInner e (q x) h) 0) ∧
      ∃ hq : IsSmoothMap q,
        (∀ k, 2 ≤ k → ∃ G : PathSpace he k → PathSpace he k, ContDiff ℝ ∞ G ∧ ∀ z : smoothPaths Y,
          G (toCompletion _ z) = toCompletion _ (hq.onPaths Fin.elim0 z)) ∧
        (∀ j, 1 ≤ j → ∃ G : PathSpace he j → PathSpace he j, Continuous G ∧ ∀ z : smoothPaths Y,
          G (toCompletion _ z) = toCompletion _ (hq.onPaths Fin.elim0 z)) ∧
        (∀ k, 2 ≤ k → ∀ j ≤ k,
          (∃ T : PathSpace he k → PathSpace he j →L[ℝ] PathSpace he j, ContDiff ℝ ∞ T ∧
            ∀ z h : smoothPaths Y,
              T (toCompletion _ z) (toCompletion _ h) = toCompletion _ (hq.onPaths ![h] z)) ∧
          ∃ T : PathSpace he k → DualPathSpace he j →L[ℝ] DualPathSpace he j, ContDiff ℝ ∞ T ∧
            ∀ z h : smoothPaths Y,
              T (toCompletion _ z) (toCompletion _ h) = toCompletion _ (hq.onPaths ![h] z)) ∧
        (∃ C : ℝ, ∀ x, IsSmoothField x →
          fieldNorm e 0 (q x) ≤ C * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1)) ∧
        (∀ (c₀ : ℝ → Y → ℝ) (a₀ : ℝ → Y → Fin 3 → ℝ),
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => c₀ p.1 p.2) →
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => a₀ p.1 p.2) →
          ∃ μ : ℝ → ℝ, ∀ (c : ℝ → Y → ℝ) (z : ℝ → Field Y),
            ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => c p.1 p.2) →
            IsSmoothFamily z →
            √(covariantNormSq he u c (fun t => (z t).1) fun t => q (z t)) ≤
              μ √(covariantNormSq he u c₀ a₀ (fun t => ((z t).1 - a₀ t, (z t).2)) +
                functionNormSq e (c - c₀))) ∧
        ∃ G : FieldSpace he 1 → FieldSpace he 0, ContDiff ℝ 1 G ∧ ∀ x : smoothFields Y,
          G (toCompletion _ x) = toCompletion _ (hq.onFields x) := by
  have hj : ∀ (hq : IsSmoothMap q) (k j : ℕ), (∀ m : ℕ, ExtendsContinuously e q k
      (Fin.cons (pathNormNat e j) fun _ : Fin m => pathNormNat e k) (pathNormNat e j)) ↔ _ :=
    fun hq k j => forall_extendsContinuously_cons_iff_exists_contDiff he hq k
      (p := pathSeminorm he j) (fun _ => rfl) (isContinuousOnFamilies_toCompletion he j)
  have hj' : ∀ (hq : IsSmoothMap q) (k j : ℕ), (∀ m : ℕ, ExtendsContinuously e q k
      (Fin.cons (dualPathNorm e j) fun _ : Fin m => pathNormNat e k) (dualPathNorm e j)) ↔ _ :=
    fun hq k j => forall_extendsContinuously_cons_iff_exists_contDiff he hq k
      (p := dualPathSeminorm he j) (fun _ => rfl) (isContinuousOnFamilies_toCompletion_dual he j)
  refine ⟨fun h => ⟨h.exists_gradient, h.isSmoothMap,
    fun k hk => (forall_extendsContinuously_iff_exists_contDiff he _ k).1 (h.smooth_sobolev k hk),
    fun j hj => (extendsContinuously_iff_exists_continuous he _ j).1 (h.continuous_sobolev j hj),
    fun k hk j hjk => ⟨(hj _ k j).1 (h.derivative_sobolev k hk j hjk),
      (hj' _ k j).1 (h.derivative_sobolev_dual k hk j hjk)⟩,
    h.linear_bound, h.covariant_bound, (slice_iff_exists_contDiff_one he _).1
      ⟨h.continuous_slice, h.derivative_slice, h.derivative_slice_continuous⟩⟩, ?_⟩
  rintro ⟨hf, hq, h1, h2, h3, h4, h5, h6⟩
  obtain ⟨h7, h8, h9⟩ := (slice_iff_exists_contDiff_one he hq).2 h6
  exact
    { exists_gradient := hf
      smooth := hq
      smooth_sobolev := fun k hk =>
        (forall_extendsContinuously_iff_exists_contDiff he hq k).2 (h1 k hk)
      continuous_sobolev := fun j hj =>
        (extendsContinuously_iff_exists_continuous he hq j).2 (h2 j hj)
      derivative_sobolev := fun k hk j hjk => (hj hq k j).2 (h3 k hk j hjk).1
      derivative_sobolev_dual := fun k hk j hjk => (hj' hq k j).2 (h3 k hk j hjk).2
      linear_bound := h4
      covariant_bound := h5
      continuous_slice := h7
      derivative_slice := h8
      derivative_slice_continuous := h9 }

end MonopoleFloer
