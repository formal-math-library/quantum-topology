import Canon.Other.Proofs.Lemmas.Analysis.CountableAvoidance
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.CalculusArcs
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Component
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.InsertionFamily
import Canon.Other.Proofs.Lemmas.FiniteType.Tree.Word
import Canon.Other.Proofs.Lemmas.Manifold.Slab.GermPlacement

/-!
# Box moves with given data on every tangle

If some tangle has a box move with given data, every tangle has one. The middles of the slots go
to the same parameters on the components of the new tangle, the diffeomorphism of space with these
germs carries a generic bar that misses the components elsewhere, and the thin box round it is
the chart of the move.

## Main results

* `Canon.SlabTangle.exists_thinChart`: a chart crossed in straight slots at given roots;
* `Canon.SlabTangle.IsDataMove.transfer`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h N : ℕ}

private lemma mem_Ioo_of_component_mem (γ : SlabTangle n h) (k : Fin n ⊕ Fin h) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : γ.component k t 2 ∈ Ioo (0 : ℝ) 1) : t ∈ Ioo (0 : ℝ) 1 := by
  rcases k with i | j
  · obtain ⟨δ, hδ, hv⟩ := γ.vertical
    refine ⟨ht.1.lt_of_ne' ?_, ht.2.lt_of_ne ?_⟩ <;> rintro rfl
    · simp [component, hv i 0 (Or.inl hδ)] at hs
    · simp [component, hv i 1 (Or.inr (by linarith))] at hs
  · simpa [component] using hs

private lemma component_eq_iff (γ : SlabTangle n h) {k k' : Fin n ⊕ Fin h} {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    γ.component k s = γ.component k' t ↔ k = k' ∧ s = t :=
  ⟨component_injective γ hs ht, fun e => by rw [e.1, e.2]⟩

private lemma exists_det_frame_pos (w : V) (hw : w ≠ 0) :
    ∃ a b : V, 0 < Matrix.det !![a 0, b 0, w 0; a 1, b 1, w 1; a 2, b 2, w 2] := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra hn
    simp only [not_exists, not_not] at hn
    exact hw (PiLp.ext hn)
  have hpos : 0 < w i * w i := mul_self_pos.2 hi
  fin_cases i
  · exact ⟨!₂[0, 1, 0], !₂[0, 0, w 0], by simpa [Matrix.det_fin_three] using hpos⟩
  · exact ⟨!₂[0, 0, 1], !₂[w 1, 0, 0], by simpa [Matrix.det_fin_three] using hpos⟩
  · exact ⟨!₂[1, 0, 0], !₂[0, w 2, 0], by simpa [Matrix.det_fin_three] using hpos⟩

/-- A diffeomorphism of space that keeps the slab and takes short vertical pieces at the middles
of the slots onto the components round the roots, and nothing else near them. -/
private lemma exists_rootDiffeomorph (δ : SlabTangle n h) (d : MoveData n h N)
    {u l : Fin (N + 2) → ℝ} (hu : ∀ p, u p ∈ Ioo (0 : ℝ) 1) (hl : ∀ p, l p ≠ 0)
    (hinj : ∀ p q, d.colour p = d.colour q → u p = u q → p = q) :
    ∃ (T : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V) (r : ℝ), Skein.IsPositiveEmbedding (standardOrientation 3) T ∧
      (∀ x : V, x 2 ∈ Ioo (0 : ℝ) 1 → T x 2 ∈ Ioo (0 : ℝ) 1) ∧ 0 < r ∧
      ∀ p : Fin (N + 2), ∀ v : V, ‖v‖ < r →
        (v 0 = 0 → v 1 = 0 → u p + l p * v 2 ∈ Ioo (0 : ℝ) 1 ∧
          T (barPoint ((p : ℕ) + 1) + v) = δ.component (d.colour p) (u p + l p * v 2)) ∧
        ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, T (barPoint ((p : ℕ) + 1) + v) = δ.component k t →
          k = d.colour p ∧ v 0 = 0 ∧ v 1 = 0 := by
  set f := δ.component with hf
  have hfs := contDiff_component δ
  choose a b hab using fun p => exists_det_frame_pos (l p • deriv (f (d.colour p)) (u p))
    (smul_ne_zero (hl p) (deriv_component_ne_zero δ _ (Ioo_subset_Icc_self (hu p))))
  set g : Fin (N + 2) → V → V := fun p v =>
    f (d.colour p) (u p + l p * v 2) + v 0 • a p + v 1 • b p with hg
  have hgs : ∀ p, ContDiff ℝ ∞ (g p) := fun p =>
    (((hfs _).comp (by fun_prop)).add (by fun_prop)).add (by fun_prop)
  have hg0 : ∀ p, g p 0 = f (d.colour p) (u p) := fun p => by simp [hg]
  have hgdet : ∀ p, 0 < LinearMap.det (fderiv ℝ (g p) 0).toLinearMap := fun p => by
    have h2 : HasFDerivAt (fun v : V => u p + l p * v 2)
        (l p • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) 0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_mul (l p)).const_add _
    have h3 := (((hfs (d.colour p)).differentiable (by simp) _).hasDerivAt.hasFDerivAt.comp
      (0 : V) h2).fun_add
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := (0 : V))).smul_const (a p))
    have hd : HasFDerivAt (g p) _ 0 := h3.fun_add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := (0 : V))).smul_const (b p))
    have hv : ∀ v, fderiv ℝ (g p) 0 v =
        v 0 • a p + v 1 • b p + v 2 • (l p • deriv (f (d.colour p)) (u p)) := fun v => by
      rw [hd.fderiv]
      simp [hf, smul_smul, mul_comm (l p)]
      abel
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    convert hab p using 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, hv]
  set P : Fin (N + 2) → V := fun p => barPoint ((p : ℕ) + 1) with hP
  obtain ⟨T, hT, hTs, hTg⟩ := exists_diffeomorph_slabGerms (P := P) (g := g)
    (fun p => by simp [hP, barPoint]; norm_num)
    (fun p q e => Fin.ext (by simpa [hP, barPoint] using congrArg (fun y : V => y 0) e))
    hgs (fun p => hg0 p ▸ component_mem_slab δ _ (hu p))
    (fun p q e => by
      simp only [hg0, component_eq_iff δ (Ioo_subset_Icc_self (hu p)) (Ioo_subset_Icc_self (hu q)),
        hf] at e
      exact hinj p q e.1 e.2)
    hgdet
  -- near each root only the straight line of its component
  have hnear : ∀ p, ∀ᶠ v in 𝓝 (0 : V), T (P p + v) = g p v ∧ u p + l p * v 2 ∈ Ioo (0 : ℝ) 1 ∧
      ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, T (P p + v) = f k t → k = d.colour p ∧ v 0 = 0 ∧ v 1 = 0 := by
    intro p
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hTg p)
    set η := r * |l p| with hη
    have hη0 : 0 < η := mul_pos hr (abs_pos.2 (hl p))
    have hfar : ∀ k, ∀ᶠ v in 𝓝 (0 : V), T (P p + v) ∉
        f k '' (Icc (0 : ℝ) 1 \ if k = d.colour p then ball (u p) η else ∅) := fun k => by
      have hc : IsCompact (Icc (0 : ℝ) 1 \ if k = d.colour p then ball (u p) η else ∅) :=
        isCompact_Icc.diff (by split_ifs; exacts [isOpen_ball, isOpen_empty])
      refine (T.continuous.comp (continuous_const_add (P p))).continuousAt.eventually
        ((hc.image (hfs k).continuous).isClosed.isOpen_compl.mem_nhds ?_)
      rintro ⟨t, ⟨ht, htn⟩, e⟩
      simp only [comp_apply, add_zero] at e
      rw [show T (P p) = g p 0 by simpa using (hTg p).self_of_nhds, hg0,
        component_eq_iff δ ht (Ioo_subset_Icc_self (hu p))] at e
      simp [e.1, e.2, hη0] at htn
    have hpar : ∀ᶠ v in 𝓝 (0 : V), u p + l p * v 2 ∈ Ioo (0 : ℝ) 1 :=
      (show Continuous fun v : V => u p + l p * v 2 by fun_prop).continuousAt.eventually
        (isOpen_Ioo.mem_nhds (by simpa using hu p))
    filter_upwards [ball_mem_nhds (0 : V) hr, hpar, eventually_all.2 hfar] with v hv hv2 hvf
    refine ⟨hball v hv, hv2, fun k t ht hk => ?_⟩
    have hin : t ∈ (if k = d.colour p then ball (u p) η else ∅ : Set ℝ) := by
      by_contra hn
      exact hvf k ⟨t, ⟨ht, hn⟩, hk.symm⟩
    split_ifs at hin with hkc
    · refine ⟨hkc, ?_⟩
      set v' : V := !₂[0, 0, (t - u p) / l p] with hv'
      have hv'r : v' ∈ ball (0 : V) r := by
        rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        rw [mem_ball, Real.dist_eq] at hin
        simp [hv', Real.sqrt_sq_eq_abs, abs_div, div_lt_iff₀ (abs_pos.2 (hl p))]
        exact hin
      have e : T (P p + v') = T (P p + v) := by
        rw [hball v' hv'r, hk, hkc]
        simp [hg, hv', mul_div_cancel₀ _ (hl p)]
      obtain rfl := add_left_cancel (T.injective e)
      simp [hv']
    · exact absurd hin (notMem_empty t)
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 hnear)
  refine ⟨T, r, hT, hTs, hr, fun p v hv => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hr' v (by simpa using hv) p
  exact ⟨fun h0 h1 => ⟨e2, by rw [e1]; simp [hg, h0, h1]⟩, e3⟩

/-- Some arbitrarily flat bar through the middles of the slots meets finitely many curves at
parameters in the unit interval at the middles only. -/
private lemma exists_barOffset {ι : Type*} [Countable ι] {w : ι → ℝ → V}
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : EuclideanSpace ℝ (Fin 2), ‖q‖ < ε ∧
      ∀ x k t, w k t = !₂[x, q 0 * φ x, 1 / 2 + q 1 * φ x] → φ x = 0 := by
  set E : ι → Set ℝ := fun k => {t | φ (w k t 0) ≠ 0}
  set G : ι → ℝ → EuclideanSpace ℝ (Fin 2) := fun k t =>
    !₂[w k t 1 / φ (w k t 0), (w k t 2 - 1 / 2) / φ (w k t 0)]
  have hy : ∀ k i, ContDiff ℝ ∞ fun t => w k t i := fun k i => contDiff_euclidean.1 (hw k) i
  have hdim : ∀ k, dimH (G k '' E k) < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := fun k => by
    refine lt_of_le_of_lt ((dimH_image_le_of_locally_lipschitzOn fun t ht => ?_).trans
      (dimH_mono (subset_univ _))) (by rw [Real.dimH_univ_eq_finrank ℝ]; simp)
    have hcd : ContDiffAt ℝ 1 (G k) t := by
      refine contDiffAt_euclidean.2 fun i => ?_
      fin_cases i <;> simp [G] <;>
        exact (ContDiffAt.div (by first
          | exact ((hy k 1).contDiffAt)
          | exact ((hy k 2).sub contDiff_const).contDiffAt)
          (hφ.comp (hy k 0)).contDiffAt ht).of_le (by simp)
    obtain ⟨C, U, hU, hL⟩ := hcd.exists_lipschitzOnWith
    exact ⟨C, U, mem_nhdsWithin_of_mem_nhds hU, hL⟩
  obtain ⟨q, hq, hqU⟩ := (dense_compl_iUnion_of_dimH_lt hdim).exists_mem_open
    (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := ε)) (nonempty_ball.2 hε)
  refine ⟨q, by simpa using hqU, fun x k t e => ?_⟩
  by_contra hx
  refine hq (mem_iUnion.2 ⟨k, t, ?_, ?_⟩)
  · simpa [E, e] using hx
  · ext i
    fin_cases i <;> simp [G, e, hx]

/-- Space squeezed round a bar and sheared along it is positively embedded. -/
private lemma isPositiveEmbedding_barShear {φ : ℝ → ℝ} (hφs : ContDiff ℝ ∞ φ) {κ : ℝ}
    (hκ0 : 0 < κ) (a b : ℝ) :
    Skein.IsPositiveEmbedding (standardOrientation 3) fun x : V =>
      !₂[x 0, κ * x 1 + a * φ (x 0), 1 / 2 + κ * (x 2 - 1 / 2) + b * φ (x 0)] := by
  set K : V → V := fun x =>
    !₂[x 0, κ * x 1 + a * φ (x 0), 1 / 2 + κ * (x 2 - 1 / 2) + b * φ (x 0)] with hK
  have hKs : ContDiff ℝ ∞ K := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [hK] <;> fun_prop
  refine isPositiveEmbedding_of_det_fderiv_pos hKs (fun x y e => ?_) fun x => ?_
  · have e0 : x 0 = y 0 := by simpa [hK] using congrArg (fun z : V => z 0) e
    have e1 := congrArg (fun z : V => z 1) e
    have e2 := congrArg (fun z : V => z 2) e
    simp [hK, e0, hκ0.ne'] at e1 e2
    ext i
    fin_cases i <;> assumption
  · have hd := (hKs.differentiable (by simp) x).hasFDerivAt
    have hi : ∀ i, HasFDerivAt (fun y => K y i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ K x)) x := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hd
    have hφd : HasFDerivAt (fun y : V => φ (y 0))
        (deriv φ (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
      (hφs.differentiable (by simp) (x 0)).hasDerivAt.comp_hasFDerivAt
        (f := fun y : V => y 0) x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    have e0 := (hi 0).unique (by
      simpa [hK] using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x))
    have e1 := (hi 1).unique (by
      simpa [hK] using ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.const_mul
        κ).fun_add (hφd.const_mul a))
    have e2 := (hi 2).unique (by
      exact ((((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := x)
        ).sub_const (1 / 2)).const_mul κ).const_add (1 / 2)).fun_add
          (hφd.const_mul b)).congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [hK]))
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    have d0 : ∀ v, fderiv ℝ K x v 0 = v 0 := fun v => DFunLike.congr_fun e0 v
    have d1 : ∀ v, fderiv ℝ K x v 1 = κ * v 1 + a * (deriv φ (x 0) * v 0) :=
      fun v => DFunLike.congr_fun e1 v
    have d2 : ∀ v, fderiv ℝ K x v 2 = κ * v 2 + b * (deriv φ (x 0) * v 0) :=
      fun v => DFunLike.congr_fun e2 v
    simp [LinearMap.toMatrix_apply, d0, d1, d2]
    positivity

/-- Given a parameter and a scale on the component of each slot, some chart is crossed by the
tangle and the fixed lines in straight slots, each running on its component round the given
parameter with a small multiple of the given scale. -/
theorem exists_thinChart (δ : SlabTangle n h) (d : MoveData n h N) {u l : Fin (N + 2) → ℝ}
    (hu : ∀ p, u p ∈ Ioo (0 : ℝ) 1) (hl : ∀ p, l p ≠ 0)
    (hinj : ∀ p q, d.colour p = d.colour q → u p = u q → p = q) :
    ∃ (e : V → V) (κ : ℝ), κ ∈ Ioc (0 : ℝ) 1 ∧
      Skein.IsPositiveEmbedding (standardOrientation 3) e ∧
      CrossesStraight e d.obstacles δ ∧
      ∀ p, ∀ z ∈ Icc (-2 : ℝ) 3, u p + κ * l p * (z - 1 / 2) ∈ Ioo (0 : ℝ) 1 ∧
        δ.component (d.colour p) (u p + κ * l p * (z - 1 / 2)) =
          e (BraidWord.strand ([] : BraidWord (N + 2)) p z) := by
  set f := δ.component with hf
  have hfs := contDiff_component δ
  obtain ⟨T, r, hT, hTs, hr, hr'⟩ := exists_rootDiffeomorph δ d hu hl hinj
  set P : Fin (N + 2) → V := fun p => barPoint ((p : ℕ) + 1) with hP
  -- a bar that meets the components only at the middles
  set φ : ℝ → ℝ := fun x => ∏ p : Fin (N + 2), (x - ((p : ℕ) + 1)) with hφ
  have hφs : ContDiff ℝ ∞ φ := contDiff_prod fun p _ => contDiff_id.sub contDiff_const
  have hφ0 : ∀ {x}, φ x = 0 ↔ ∃ p : Fin (N + 2), x = (p : ℕ) + 1 := fun {x} => by
    simp [hφ, Finset.prod_eq_zero_iff, sub_eq_zero]
  set c : EuclideanSpace ℝ (Fin 2) → ℝ → V :=
    fun q x => !₂[x, q 0 * φ x, 1 / 2 + q 1 * φ x] with hc
  obtain ⟨M, hM, hMφ⟩ : ∃ M > 0, ∀ x ∈ Icc (-1 : ℝ) (((N + 2 : ℕ) : ℝ) + 2), |φ x| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφs.continuous.continuousOn
    exact ⟨max M 1, by positivity, fun x hx => (hM x hx).trans (le_max_left _ _)⟩
  obtain ⟨q, hqw, hq⟩ := exists_barOffset (w := fun k t => T.symm (f k t))
    (fun k => T.symm.contMDiff.contDiff.comp (hfs k)) hφs (ε := 1 / (4 * M)) (by positivity)
  have hcP : ∀ p : Fin (N + 2), c q ((p : ℕ) + 1) = P p := fun p => by
    simp [hc, hP, barPoint, hφ0.2 ⟨p, rfl⟩]
  -- the rest of the tangle stays at a distance from the bar
  set Z : Set V := (⋃ k, T.symm '' (f k '' Icc (0 : ℝ) 1)) \ ⋃ p, ball (P p) r
  have hZ : IsCompact Z := (isCompact_iUnion fun k =>
    (isCompact_Icc.image (hfs k).continuous).image T.symm.continuous).diff
      (isOpen_iUnion fun _ => isOpen_ball)
  set bar : Set V := c q '' Icc (-1 : ℝ) (((N + 2 : ℕ) : ℝ) + 2)
  have hcs : ContDiff ℝ ∞ (c q) := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [hc] <;> fun_prop
  have hbar : Disjoint bar Z := Set.disjoint_left.2 fun _ ⟨x, _, hxe⟩ ⟨hxU, hxb⟩ => by
    subst hxe
    obtain ⟨k, _, ⟨t, ht, rfl⟩, e⟩ := mem_iUnion.1 hxU
    obtain ⟨p, rfl⟩ := hφ0.1 (hq x k t e)
    exact hxb (mem_iUnion.2 ⟨p, by rw [hcP]; exact mem_ball_self hr⟩)
  obtain ⟨η, hη, hηZ⟩ := hbar.exists_thickenings (isCompact_Icc.image hcs.continuous) hZ.isClosed
  obtain ⟨κ, hκ0, hκ1, hκη, hκr⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 16 ∧ κ * 5 < η ∧ κ * 5 < r :=
    ⟨min (1 / 16) (min η r / 6), by positivity, min_le_left _ _,
      by linarith [min_le_right (1 / 16 : ℝ) (min η r / 6), min_le_left η r],
      by linarith [min_le_right (1 / 16 : ℝ) (min η r / 6), min_le_right η r]⟩
  set K : V → V := fun x => !₂[x 0, κ * x 1 + q 0 * φ (x 0),
    1 / 2 + κ * (x 2 - 1 / 2) + q 1 * φ (x 0)] with hK
  have hKs : ContDiff ℝ ∞ K := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [hK] <;> fun_prop
  have hKpos : Skein.IsPositiveEmbedding (standardOrientation 3) K :=
    isPositiveEmbedding_barShear hφs hκ0 _ _
  -- what the thin box meets
  have hm : ∀ x ∈ slotMargin (N + 2), x 0 ∈ Icc (-1 : ℝ) (((N + 2 : ℕ) : ℝ) + 2) ∧
      ‖K x - c q (x 0)‖ ≤ κ * 5 ∧ K x 2 ∈ Ioo (0 : ℝ) 1 := by
    rintro x ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff, Fin.sum_univ_three]
      refine ⟨by positivity, ?_⟩
      simp only [Real.norm_eq_abs, sq_abs]
      simp [hK, hc]
      nlinarith [mul_nonneg (sq_nonneg κ) (show (0:ℝ) ≤ 4 - x 1 ^ 2 by nlinarith),
        mul_nonneg (sq_nonneg κ) (show (0:ℝ) ≤ 25/4 - (x 2 - 1 / 2) ^ 2 by nlinarith)]
    · have h1 : |q 1 * φ (x 0)| ≤ 1 / 4 := by
        rw [abs_mul]
        have := (PiLp.norm_apply_le q 1).trans hqw.le
        rw [Real.norm_eq_abs] at this
        calc |q 1| * |φ (x 0)| ≤ 1 / (4 * M) * M := by
              gcongr
              exact hMφ _ ⟨by linarith, by linarith⟩
          _ = 1 / 4 := by field_simp
      rw [abs_le] at h1
      simp [hK]
      constructor <;> nlinarith [mul_lt_mul_of_pos_left c1 hκ0, mul_lt_mul_of_pos_left c2 hκ0]
  have hline : ∀ p, ∀ z ∈ Icc (-2 : ℝ) 3, u p + κ * l p * (z - 1 / 2) ∈ Ioo (0 : ℝ) 1 ∧
      f (d.colour p) (u p + κ * l p * (z - 1 / 2)) =
        T (K (BraidWord.strand ([] : BraidWord (N + 2)) p z)) := fun p z hz => by
    set v : V := !₂[0, 0, κ * (z - 1 / 2)] with hv
    have hvr : ‖v‖ < r := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [hv, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hκ0]
      have : |z - 2⁻¹| ≤ 5 := abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
      nlinarith
    obtain ⟨e2, e1⟩ := (hr' p v hvr).1 (by simp [hv]) (by simp [hv])
    have hKv : K (BraidWord.strand ([] : BraidWord (N + 2)) p z) = P p + v := by
      ext i
      fin_cases i <;>
        simp [hK, hP, hv, barPoint, BraidWord.strand, BraidWord.strandX, BraidWord.strandY,
          hφ0.2 ⟨p, rfl⟩]
    have ev : u p + κ * l p * (z - 1 / 2) = u p + l p * v 2 := by simp [hv]; ring
    rw [hKv, ev, e1]
    exact ⟨e2, rfl⟩
  have hstrand : ∀ x ∈ slotMargin (N + 2), ∀ p : Fin (N + 2), x 0 = (p : ℕ) + 1 → x 1 = 0 →
      x = BraidWord.strand ([] : BraidWord (N + 2)) p (x 2) ∧ x 2 ∈ Icc (-2 : ℝ) 3 :=
    fun x hx p h0 h1 => ⟨by
      rw [BraidWord.strand_nil]
      ext i
      fin_cases i <;> simp [h0, h1], Ioo_subset_Icc_self hx.2.2⟩
  have hmeet : ∀ x ∈ slotMargin (N + 2), ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, T (K x) = f k t →
      ∃ p : Fin (N + 2), k = d.colour p ∧ x 0 = (p : ℕ) + 1 ∧ x 1 = 0 := fun x hx k t ht e => by
    obtain ⟨hx0, hxc, -⟩ := hm x hx
    have hnot : K x ∉ Z := fun hz => Set.disjoint_left.1 hηZ
      (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hx0, by
        rw [dist_eq_norm]; exact hxc.trans_lt hκη⟩) (self_subset_thickening hη _ hz)
    obtain ⟨p, hp⟩ := mem_iUnion.1 (not_not.1 fun hn => hnot
      ⟨mem_iUnion.2 ⟨k, _, mem_image_of_mem _ ht, by rw [← e, T.symm_apply_apply]⟩, hn⟩)
    rw [mem_ball, dist_eq_norm] at hp
    obtain ⟨-, hv⟩ := hr' p (K x - P p) hp
    obtain ⟨hk, hv0, hv1⟩ := hv k t ht (by rw [add_sub_cancel, e])
    have h0 : x 0 = (p : ℕ) + 1 := by simpa [hK, hP, barPoint, sub_eq_zero] using hv0
    refine ⟨p, hk, h0, ?_⟩
    simpa [hK, hP, barPoint, h0, hφ0.2 ⟨p, rfl⟩, hκ0.ne'] using hv1
  have hobst : ∀ p, p ∈ d.obstacles ↔ (d.colour p).isRight = true := fun p => by
    simp [MoveData.obstacles]
  refine ⟨T ∘ K, κ, ⟨hκ0, by linarith⟩,
    Skein.isPositiveEmbedding_of_isOrientationPreserving (hT.2.1.comp hKs.contMDiff)
      (hT.1.injective.comp hKpos.1.injective)
      (hT.isOrientationPreserving.comp hKpos.isOrientationPreserving
        (hT.2.1.mdifferentiable (by simp)) (hKs.contMDiff.mdifferentiable (by simp))),
    ⟨fun x hx => hTs _ (hm x hx).2.2, fun x hx => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩, hline⟩
  · rintro ⟨j, h0, h1⟩
    obtain ⟨p, hk, hp⟩ := hmeet x hx (Sum.inr j) (T (K x) 2)
      (Ioo_subset_Icc_self (hTs _ (hm x hx).2.2)) (by
        show T (K x) = !₂[((n + j : ℕ) : ℝ) + 1, 0, T (K x) 2]
        ext i
        fin_cases i
        · simpa using h0
        · simpa using h1
        · rfl)
    exact ⟨p, (hobst p).2 (by rw [← hk]; rfl), hp⟩
  · rintro ⟨p, hp, h0, h1⟩
    obtain ⟨hxe, hz⟩ := hstrand x hx p h0 h1
    obtain ⟨j, hj⟩ : ∃ j, d.colour p = Sum.inr j := Sum.isRight_iff.1 ((hobst p).1 hp)
    refine ⟨j, ?_⟩
    show T (K x) 0 = _ ∧ T (K x) 1 = 0
    rw [hxe, ← (hline p _ hz).2, hj]
    simp [hf, component]
  · intro hmem
    obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 hmem
    obtain ⟨p, hk, hp⟩ := hmeet x hx (Sum.inl i) t ht e.symm
    exact ⟨p, fun ho => by simp [hobst, ← hk] at ho, hp⟩
  · rintro ⟨p, hp, h0, h1⟩
    obtain ⟨hxe, hz⟩ := hstrand x hx p h0 h1
    obtain ⟨i, hi⟩ : ∃ i, d.colour p = Sum.inl i := by
      rcases e : d.colour p with i | j
      · exact ⟨i, rfl⟩
      · exact absurd ((hobst p).2 (by rw [e]; rfl)) hp
    refine mem_iUnion.2 ⟨i, _, Ioo_subset_Icc_self (hline p _ hz).1, ?_⟩
    show _ = T (K x)
    rw [hxe, ← (hline p _ hz).2, hi]
    rfl

/-- Each slot of a data move is the interval between its ends on its component, and slots on one
component have disjoint intervals. -/
private lemma disjoint_slot_intervals {d : MoveData n h N} {γ γ' : SlabTangle n h}
    {X : Fin (N + 2) → Set V} {e : V → V} {s : Fin (N + 2) × Bool → ℝ}
    (hins : IsInserted e d.obstacles X γ γ')
    (hs : ∀ a, s a ∈ Icc (0 : ℝ) 1 ∧ γ.component (d.colour a.1) (s a) =
      e (BraidWord.strand ([] : BraidWord (N + 2)) a.1 (if a.2 then 2 else -1))) :
    ∀ p q, p ≠ q → d.colour p = d.colour q →
      Disjoint (uIcc (s (p, false)) (s (p, true))) (uIcc (s (q, false)) (s (q, true))) := by
  obtain ⟨he, hslab, hfix, himg, -, -⟩ := hins
  set σ := fun p => BraidWord.strand ([] : BraidWord (N + 2)) p
  have hend : ∀ p (b : Bool), σ p (if b then 2 else -1) ∈ slot p := fun p b =>
    ⟨_, by cases b <;> simp <;> norm_num, rfl⟩
  have hsub : ∀ p, e '' slot p ⊆ γ.component (d.colour p) '' Icc 0 1 := by
    intro p
    have hcl : ∀ k, IsClosed (γ.component k '' Icc 0 1) := fun k =>
      (isCompact_Icc.image (contDiff_component γ k).continuous).isClosed
    have hcover : e '' slot p ⊆ ⋃ k, γ.component k '' Icc 0 1 := by
      rintro _ ⟨x, hx, rfl⟩
      by_cases hp : p ∈ d.obstacles
      · obtain ⟨⟨j, hj0, hj1⟩, y, hy, hye⟩ := hfix.symm.subset
          (mem_image_of_mem e (mem_iUnion₂.2 ⟨p, hp, hx⟩))
        refine mem_iUnion.2 ⟨Sum.inr j, e x 2, ?_, ?_⟩
        · rw [← hye]; exact Ioo_subset_Icc_self (hslab y hy)
        · ext i
          fin_cases i <;> simp [component, hj0, hj1]
      · obtain ⟨i, t, ht, hte⟩ := mem_iUnion.1 (himg.symm.subset
          (mem_image_of_mem e (mem_iUnion₂.2 ⟨p, hp, hx⟩))).1
        exact mem_iUnion.2 ⟨Sum.inl i, t, ht, hte⟩
    have hcon : IsPreconnected (e '' slot p) :=
      (isPreconnected_Icc.image _ (BraidWord.contDiff_strand _ _).continuous.continuousOn).image _
        he.1.continuous.continuousOn
    intro y hy
    by_contra hyn
    obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 hcon _ _ (hcl (d.colour p))
      ((toFinite {k | k ≠ d.colour p}).isClosed_biUnion fun k _ => hcl k)
      (fun z hz => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hcover hz)
        rcases eq_or_ne k (d.colour p) with rfl | hkp
        · exact .inl hk
        · exact .inr (mem_iUnion₂.2 ⟨k, hkp, hk⟩))
      ⟨_, mem_image_of_mem e (hend p false), s (p, false), (hs (p, false)).1, (hs (p, false)).2⟩
      ⟨y, hy, by
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hcover hy)
        exact mem_iUnion₂.2 ⟨k, fun h => hyn (h ▸ hk), hk⟩⟩
    obtain ⟨k, hk, t, ht, hte⟩ := mem_iUnion₂.1 hz'
    obtain ⟨t', ht', hte'⟩ := hz
    exact hk ((component_eq_iff γ ht ht').1 (hte.trans hte'.symm)).1
  have hint : ∀ p, ∀ t ∈ uIcc (s (p, false)) (s (p, true)),
      γ.component (d.colour p) t ∈ e '' slot p := by
    intro p t ht
    set F : Icc (0 : ℝ) 1 → V := fun t => γ.component (d.colour p) t
    have hF : Topology.IsEmbedding F :=
      (((contDiff_component γ (d.colour p)).continuous.comp
        continuous_subtype_val).isClosedEmbedding fun a b hab =>
          Subtype.ext ((component_eq_iff γ a.2 b.2).1 hab).2).isEmbedding
    have hA : IsPreconnected (Subtype.val '' (F ⁻¹' (e '' slot p))) := by
      refine (hF.toIsInducing.isPreconnected_image.1 ?_).image _
        continuous_subtype_val.continuousOn
      rw [image_preimage_eq_of_subset fun y hy => by
        obtain ⟨t, ht, rfl⟩ := hsub p hy; exact ⟨⟨t, ht⟩, rfl⟩]
      exact (isPreconnected_Icc.image _
        (BraidWord.contDiff_strand _ _).continuous.continuousOn).image _
        he.1.continuous.continuousOn
    have hmem : ∀ b, s (p, b) ∈ Subtype.val '' (F ⁻¹' (e '' slot p)) := fun b =>
      ⟨⟨s (p, b), (hs (p, b)).1⟩, ⟨_, hend p b, ((hs (p, b)).2).symm⟩, rfl⟩
    obtain ⟨t', ht', rfl⟩ := hA.ordConnected.uIcc_subset (hmem false) (hmem true) ht
    exact ht'
  intro p q hpq hc
  refine Set.disjoint_left.2 fun t hp hq => hpq ?_
  obtain ⟨x, ⟨z, -, rfl⟩, hx⟩ := hint p t hp
  obtain ⟨y, ⟨z', -, rfl⟩, hy⟩ := hint q t hq
  exact (BraidWord.strand_injective _ (he.1.injective (hx.trans (hc ▸ hy.symm)))).1

/-- If some tangle has a move with given data then every tangle has one. -/
theorem IsDataMove.transfer {d : MoveData n h N} {γ γ' : SlabTangle n h}
    (hm : IsDataMove d γ γ') (δ : SlabTangle n h) : ∃ δ', IsDataMove d δ δ' := by
  obtain ⟨X, e₀, s, hX, hins, hs, hle⟩ := hm
  have hdis := disjoint_slot_intervals hins hs
  have hse : ∀ a, s a ∈ Ioo (0 : ℝ) 1 := fun a =>
    mem_Ioo_of_component_mem γ _ (hs a).1 <| by
      rw [(hs a).2]
      exact hins.2.1 _ (strand_mem_slotBox _ _ (by cases a.2 <;> simp <;> norm_num))
  have hne : ∀ p, s (p, false) ≠ s (p, true) := fun p hp => by
    have h1 := (hs (p, false)).2
    rw [hp, (hs (p, true)).2] at h1
    have := (BraidWord.strand_injective _ (hins.1.1.injective h1)).2
    norm_num at this
  set u : Fin (N + 2) → ℝ := fun p => (s (p, false) + s (p, true)) / 2 with hu
  set l : Fin (N + 2) → ℝ := fun p => (s (p, true) - s (p, false)) / 3 with hl
  have hum : ∀ p, u p ∈ uIcc (s (p, false)) (s (p, true)) := fun p => by
    rw [mem_uIcc]
    simp only [hu]
    rcases le_total (s (p, false)) (s (p, true)) with hh | hh
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr ⟨by linarith, by linarith⟩
  obtain ⟨e, κ, hκ, he, hcross, hline⟩ := exists_thinChart δ d (u := u) (l := l)
    (fun p => ⟨by simp only [hu]; linarith [(hse (p, false)).1, (hse (p, true)).1],
      by simp only [hu]; linarith [(hse (p, false)).2, (hse (p, true)).2]⟩)
    (fun p => by simpa [hl, sub_eq_zero] using (hne p).symm)
    fun p q hc hpq => by
      by_contra hn
      exact Set.disjoint_left.1 (hdis p q hn hc) (hum p) (hpq ▸ hum q)
  obtain ⟨ρ, hρ, hρv⟩ := δ.vertical
  obtain ⟨ε, hε, hεb⟩ : ∃ ε > 0, ∀ x ∈ slotBox (N + 2), e x 2 ∈ Icc ε (1 - ε) := by
    have hcont : Continuous fun x => e x 2 :=
      (PiLp.continuous_apply 2 _ 2).comp he.1.continuous
    have hne' : (slotBox (N + 2)).Nonempty :=
      ⟨_, strand_mem_slotBox ([] : BraidWord (N + 2)) 0 (z := 0) (by norm_num)⟩
    obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_slotBox _).exists_isMinOn hne' hcont.continuousOn
    obtain ⟨x₁, hx₁, hmax⟩ := (isCompact_slotBox _).exists_isMaxOn hne' hcont.continuousOn
    have h0 := (hcross.mem_slab x₀ (slotBox_subset_slotMargin hx₀)).1
    have h1 := (hcross.mem_slab x₁ (slotBox_subset_slotMargin hx₁)).2
    refine ⟨min (e x₀ 2) (1 - e x₁ 2), lt_min h0 (by linarith),
      fun x hx => ⟨(min_le_left _ _).trans (hmin hx), ?_⟩⟩
    linarith [min_le_right (e x₀ 2) (1 - e x₁ 2), show e x 2 ≤ e x₁ 2 from hmax hx]
  have hpure : BraidGroup.toPerm (BraidGroup.ofWord d.word) = 1 := by
    rcases d.isTreeWord with hw | hw
    · exact hw.isPure
    · simpa [BraidWord.braid_invWord] using hw.isPure
  obtain ⟨G, -, -, hG⟩ := exists_insertion_family (e := fun _ => e) (Ψ := fun _ => δ)
    (he.2.1.contDiff.comp contDiff_snd) (fun _ => he) (fun i => (δ.smooth i).comp contDiff_snd)
    (lt_min hρ hε) (fun _ i t ht => by
      have hv := hρv i t (ht.imp (lt_of_lt_of_le · (min_le_left _ _))
        fun hh => lt_of_le_of_lt (by linarith [min_le_left ρ ε]) hh)
      refine ⟨hv, fun ⟨x, hx, hxe⟩ => ?_⟩
      have h2 := hεb x hx
      rw [hxe, hv] at h2
      simp at h2
      rcases ht with ht | ht <;> linarith [min_le_right ρ ε, h2.1, h2.2])
    (fun _ => hcross) hpure hX
  refine ⟨G 0, X, e, fun a => u a.1 + κ * (s a - u a.1), hX, hG 0, fun a => ?_, fun a b => ?_⟩
  · obtain ⟨p, b⟩ := a
    obtain ⟨h1, h2⟩ := hline p (if b then 2 else -1) (by cases b <;> simp <;> norm_num)
    have heq : u p + κ * l p * ((if b then 2 else -1) - 1 / 2) = u p + κ * (s (p, b) - u p) := by
      cases b <;> simp [hu, hl] <;> ring
    rw [heq] at h1 h2
    exact ⟨Ioo_subset_Icc_self h1, h2⟩
  · rw [hle]
    refine and_congr_right fun hc => ?_
    obtain ⟨p, c⟩ := a
    obtain ⟨q, c'⟩ := b
    rcases eq_or_ne p q with rfl | hpq
    · simp [hκ.1]
    · have hin : ∀ (r : Fin (N + 2)) (c : Bool),
          s (r, c) ∈ uIcc (s (r, false)) (s (r, true)) ∧
            u r + κ * (s (r, c) - u r) ∈ uIcc (s (r, false)) (s (r, true)) := fun r c => by
        have h1 : s (r, c) ∈ uIcc (s (r, false)) (s (r, true)) := by cases c <;> simp
        have h2 := convex_iff_segment_subset.1 (convex_uIcc _ _) (hum r) h1
          ⟨1 - κ, κ, by linarith [hκ.2], hκ.1.le, by ring, rfl⟩
        refine ⟨h1, ?_⟩
        convert h2 using 1
        simp only [smul_eq_mul]
        ring
      have key : max (s (p, false)) (s (p, true)) < min (s (q, false)) (s (q, true)) ∨
          max (s (q, false)) (s (q, true)) < min (s (p, false)) (s (p, true)) := by
        by_contra hn
        rw [not_or, not_lt, not_lt] at hn
        exact Set.disjoint_left.1 (hdis p q hpq hc)
          (show max (min (s (p, false)) (s (p, true))) (min (s (q, false)) (s (q, true))) ∈ _ from
            ⟨le_max_left _ _, max_le min_le_max hn.1⟩)
          ⟨le_max_right _ _, max_le hn.2 min_le_max⟩
      obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hin p c
      obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := hin q c'
      rcases key with hh | hh <;> constructor <;> intro hab <;> linarith

end Canon.SlabTangle
